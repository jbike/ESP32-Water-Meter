// ESP32-C3 + MMC5983MA + 72x40 SSD1306 OLED
// MMC5983MA temperature-triggered bridge-offset compensation.
// Adaptive ellipse calibration: radius warnings never reject a usable phase.
// Refit only during sustained forward flow; preserve totals and phase continuity.
// Close water briefly after power-up so the initial SET/RESET measurement can settle.
// Seven-day history in LittleFS, retained across reboots; 1-minute records.
// Keep your current OTA-capable partition scheme and Wi-Fi credentials.
// SPI + home Wi-Fi + authenticated browser firmware update.
// Enter your home Wi-Fi details below before the first USB upload.
// Fallback access point: WaterMeter-C3, http://192.168.4.1.
// Future upgrades: Arduino IDE Export Compiled Binary -> /update.
// Use an OTA-capable ESP32 partition scheme (two application slots).
// OLED: sleeps below 0.2 GPM; large flow number and rotating magnet only.
// Serial monitor 115200: c = request fresh calibration, z = zero rotation.
// After mounting, run ~3 GPM for 15-20 s, then stop. Keep board stationary.
// A stored calibration is usable immediately at boot; a new one is acquired
// once per boot only after a clean, sustained multi-turn magnetic signal.

// Forward declarations before Arduino's automatically generated prototypes.
struct Vec;
struct Sample;
struct Calibration;
struct AdaptiveQuality;
struct MinuteData;
struct DiskRecord;
struct DiagData;
struct DiagDiskRecord;

#include <Arduino.h>
#include <Wire.h>
#include <SPI.h>
#include <Update.h>
#include <ESPmDNS.h>
#include <U8g2lib.h>
#include <Preferences.h>
#include <WiFi.h>
#include <WebServer.h>
#include <math.h>
#include <time.h>
#include <esp_timer.h>
#include <LittleFS.h>
#include <esp_partition.h>
#include <sys/time.h>
#include <limits.h>
#include <stddef.h>

#define SDA_PIN 5
#define SCL_PIN 6
// Tested SPI connection to remote MMC5983MA.
const int PIN_CS=0, PIN_MISO=1, PIN_MOSI=3, PIN_SCK=4;
const uint32_t SPI_HZ=100000;
SPISettings spiSettings(SPI_HZ, MSBFIRST, SPI_MODE0);

U8G2_SSD1306_72X40_ER_F_HW_I2C oled(U8G2_R0, U8X8_PIN_NONE);
Preferences prefs;
WebServer server(80);
// ===== USER SETTINGS: edit before compiling =====
const char* WIFI_SSID = "Your Router SSID";
const char* WIFI_PASSWORD = "WiFi Password";
const char* WEB_USER = "admin";
const char* WEB_PASSWORD = "Meter-7p4c29"; // change to your own password
const char* AP_SSID = "WaterMeter-C3";
const char* AP_PASSWORD = "watermeter123"; // change if desired (8+ chars)
const bool USE_SAVED_CALIBRATION = false; // true only after permanent mounting
// ===== END USER SETTINGS =====
bool webReady=false, fallbackAP=false, stationOnline=false;
bool sensorReady=false, otaActive=false, otaOK=false, otaAuthorized=false;
bool rebootPending=false;
uint32_t wifiStarted=0, lastNetCheck=0, rebootAt=0, lastSensorTry=0;
uint8_t lastID=0;
uint32_t idErrors=0, statusErrors=0;
char networkIP[20]="WiFi starting";
uint32_t measurementEpoch=0, trackingGaps=0;
uint32_t samplesThisSecond=0, lastSpsTime=0;
float actualSps=0;

// Flow calibration is provisional; verify against a measured gallon.
const double DEGREES_PER_GALLON=40.0*360.0;
const uint32_t FLOW_INTERVAL_MS=1000;
const uint32_t SAVE_INTERVAL_MS=300000;
const uint32_t METER_MAGIC=0x574D0002;
struct MeterState {
  uint32_t magic;
  double totalGal;
  uint32_t sinceUtc; // 0 = waiting for first clock sync; 1 = legacy unknown start
};
MeterState meter={METER_MAGIC,0,0};
// Read only for migration from the preceding firmware; no leak tracking remains.
struct LegacyMeterState {
  uint32_t magic;
  double totalGal,unused;
  float unusedLimit;
  uint32_t unusedA,unusedB;
};
double savedTotal=0;
uint32_t savedSince=0,lastSave=0;
bool flowReady=false,flowMeasured=false;
uint32_t flowAt=0;
double flowDeg=0;
float currentGpm=0;
uint32_t sincePendingMs=0;
bool sincePending=true;
// Compact minute records: signed microunits of a gallon, peak in 0.002 GPM,
 // and mean field-change rate in 0.002 uT/s increments. Rate words use
// the high bit for incomplete coverage; sentinels denote unavailable.
const int32_t NO_VOLUME=INT32_MIN;
const uint16_t NO_RATE=UINT16_MAX;
const uint16_t PARTIAL_RATE=0x8000, RATE_MASK=0x7FFF;
const int WEEK_MINUTES=10080;
const int DAY_MINUTES=1440;
struct MinuteData {int32_t gal;uint16_t peak,rate;};
static_assert(sizeof(MinuteData)==8,"History record layout");
const MinuteData MISSING={NO_VOLUME,NO_RATE,NO_RATE};
struct DiskRecord {uint32_t minute;MinuteData data;uint32_t check;};
static_assert(sizeof(DiskRecord)==16,"Disk record layout");
// Tagged records retain the 16-byte format and checksum. Within a dated
// file the minute-of-day takes 11 bits, leaving 20 bits for two permille
// coverage values. Untagged legacy records remain readable.
const uint32_t COVERAGE_UNKNOWN=0xFFFFFUL;
const uint32_t COVERAGE_TAG=0x80000000UL;
const uint16_t COVERAGE_NORMAL=990;
const uint16_t COVERAGE_MIN=900;
uint16_t coveragePermille(uint32_t ms){return (uint16_t)(ms>=60000?1000:ms/60);}
uint32_t packCoverage(uint16_t flow,uint16_t field){return ((uint32_t)field<<10)|flow;}
uint16_t flowCoverage(uint32_t c){return c&1023;}
uint16_t fieldCoverage(uint32_t c){return (c>>10)&1023;}
uint32_t encodeCoveredMinute(uint32_t minute,uint32_t coverage){
  return COVERAGE_TAG|(coverage<<11)|(minute%DAY_MINUTES);
}
bool decodeCoveredMinute(uint32_t encoded,uint32_t day,uint32_t& minute,uint32_t& coverage){
  coverage=COVERAGE_UNKNOWN;
  if(!(encoded&COVERAGE_TAG)){minute=encoded;return minute/DAY_MINUTES==day;}
  uint32_t offset=encoded&2047UL;coverage=(encoded>>11)&COVERAGE_UNKNOWN;
  if(offset>=DAY_MINUTES||flowCoverage(coverage)>1000||fieldCoverage(coverage)>1000)return false;
  minute=day*DAY_MINUTES+offset;return true;
}
struct PendingMinute {uint32_t minute;MinuteData data;uint32_t coverage;};
struct MinuteAccumulator {
  uint32_t minute;
  double degrees;
  float peak,rateSum;
  uint16_t firstMs,lastMs,count,rateCount;
  uint32_t angleGoodMs,rateGoodMs;
  bool angleBad,rateBad;
};
MinuteAccumulator accum={};
const int logCapacity=DAY_MINUTES;
MinuteData minuteLog[DAY_MINUTES];
uint32_t coverageLog[DAY_MINUTES];
const int WEEK_POINTS=WEEK_MINUTES/10+1; // extra slot for the current incomplete group
struct WeekBin {int64_t gal;uint32_t key,rateSum;uint16_t peak;uint8_t nf,nr,flags,covCount;uint16_t flowCovSum,fieldCovSum;};
WeekBin weekLog[WEEK_POINTS]={};
uint32_t ringEnd=0,latestCommitted=0;
bool ringStarted=false,clockSynced=false,fsMounted=false,fsWriteError=false;
int diskDays=0;
uint32_t lastHistoryFlush=0,lastPrunedDay=UINT32_MAX;
PendingMinute pending[10]={};
int pendingCount=0;
double historyStep=0;
uint64_t lastHistoryMs=0;
// Separate diagnostic history: 5-minute groups (raw measured extrema).
// These use independent files; the existing wm7_ water history is unchanged.
const int DIAG_GROUPS=2016+2; // seven days, plus current/rounding margin
const int16_t NO_TEMP=INT16_MIN;
const uint16_t NO_RADIUS=UINT16_MAX;
struct DiagData {int16_t temp10;uint16_t minR,maxR;};
static_assert(sizeof(DiagData)==6,"Diagnostic data layout");
const DiagData DIAG_MISSING={NO_TEMP,NO_RADIUS,NO_RADIUS};
struct DiagDiskRecord {uint32_t group;DiagData data;uint16_t reserved;uint32_t check;};
static_assert(sizeof(DiagDiskRecord)==16,"Diagnostic file layout");
struct DiagAccum {uint32_t group,count;double tempSum;float minR,maxR;bool hasRadius;};
DiagAccum diagAccum={};
DiagData diagLog[DIAG_GROUPS];
uint32_t diagRingEnd=0,diagLatestCommitted=0,lastDiagPrune=UINT32_MAX,lastDiagFlush=0;
bool diagRingStarted=false,diagWriteError=false;
int diagDiskDays=0,diagPendingCount=0;
DiagDiskRecord diagPending[4]={};
uint32_t diagCheck(const DiagDiskRecord& r);
bool diagPresent(const DiagData& d);
void putDiag(uint32_t group,const DiagData& d);
DiagData getDiag(uint32_t group);
void clearDiag();
void restoreDiag(uint32_t nowGroup);
void recordDiagnostic(bool sampleOK);
void flushDiagnostic(bool force);
void sendDiagnosticHistory();

uint32_t recordCheck(const DiskRecord& r);
bool dataPresent(const MinuteData& d);
void putMinute(uint32_t minute,const MinuteData& d,uint32_t coverage);
MinuteData getMinute(uint32_t minute);
void initHistory();
void serviceHistoryClock();
void flushHistory(bool force);
void resetFlowTracking();
void updateFlow(uint32_t now,double degrees);
void saveMeter(bool force);
void sendHistory();
void recordHistory(bool sampleOK);
void serviceStartDate();
void resetTotal();

const char PAGE[] PROGMEM = R"WMHTML(<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover"><title>Water meter monitor</title><style>
:root{color-scheme:dark;--bg:#09131b;--panel:#11232e;--line:#29414c;--ink:#e6f2f4;--muted:#9db5bf;--mint:#65e1ba;--blue:#82caff}
*{box-sizing:border-box}body{margin:0;background:var(--bg);color:var(--ink);font:15px system-ui,sans-serif}main{max-width:600px;margin:auto;padding:16px 14px 36px}header{display:flex;justify-content:space-between;align-items:center;gap:8px;margin-bottom:12px}h1{font-size:21px;margin:0}h2{font-size:15px;margin:0 0 10px;color:var(--muted);font-weight:600}#link{font-size:12px;color:var(--muted)}#link.live{color:var(--mint)}.panel{background:var(--panel);border:1px solid var(--line);border-radius:14px;padding:15px;margin-bottom:12px}.status{font-weight:600;font-size:14px;min-height:20px;color:var(--mint)}.muted{font-size:12px;color:var(--muted);line-height:1.5}.dial{position:relative;width:min(72vw,270px);aspect-ratio:1;margin:14px auto 8px;border:2px solid #66818d;border-radius:50%;background:radial-gradient(circle,#173340,#101e28 70%)}.dial:before,.dial:after{position:absolute;color:var(--muted);font-size:11px}.dial:before{content:'90°';left:50%;top:7px;transform:translateX(-50%)}.dial:after{content:'0°';top:50%;right:8px;transform:translateY(-50%)}.tick{position:absolute;color:var(--muted);font-size:11px}.left{left:6px;top:50%;transform:translateY(-50%)}.bottom{bottom:7px;left:50%;transform:translateX(-50%)}.rotor{position:absolute;left:50%;top:50%;width:70%;height:34px;margin-left:-35%;margin-top:-17px;display:flex;border:2px solid #d1e4e9;border-radius:6px;overflow:hidden;transform:rotate(0deg);transition:none;transform-origin:center;box-shadow:0 5px 18px #0006}.rotor>span{width:50%;display:grid;place-items:center;font-weight:800;font-size:18px}.south{background:#246ab1;color:white}.north{background:#dc5d55;color:white}.rotor.off{opacity:.15}.pivot{position:absolute;top:50%;left:50%;width:8px;height:8px;border-radius:50%;background:#e9f6fb;transform:translate(-50%,-50%);pointer-events:none}.angle{text-align:center;font-size:26px;font-variant-numeric:tabular-nums;font-weight:650}.stats{display:grid;grid-template-columns:1fr 1fr;gap:10px}.stat{background:#0c1b24;border:1px solid #263d48;padding:10px;border-radius:9px}.val{display:block;font-size:26px;font-weight:650;font-variant-numeric:tabular-nums;overflow-wrap:anywhere}.label{font-size:12px;color:var(--muted)}.bar{height:16px;border:1px solid #42616e;border-radius:5px;overflow:hidden;background:#09161e;margin:8px 0 4px}.bar>div{background:var(--mint);height:100%;width:0%}.row{display:flex;align-items:center;justify-content:space-between;gap:8px;flex-wrap:wrap}.controls{display:flex;gap:8px;margin-top:10px;flex-wrap:wrap}button,select{font:inherit;color:var(--ink);background:#1b3544;border:1px solid #42616e;border-radius:8px;padding:9px 12px}button{cursor:pointer;min-height:44px}button:disabled{opacity:.4;cursor:default}button.primary{background:#246950;border-color:#45a287}canvas{display:block;width:100%;height:230px;touch-action:pan-y}.warn{color:#ffd69a}.error{color:#ffb6a9}.axis{font-variant-numeric:tabular-nums;font-size:13px}
</style></head><body><main><header><h1>Water meter</h1><span id="link" role="status">Connecting…</span></header>
<section class="panel"><div id="status" class="status">Waiting for sensor…</div><div class="dial" aria-label="Magnetic rotation"><span class="tick left">180°</span><span class="tick bottom">270°</span><div id="rotor" class="rotor off"><span class="south">S</span><span class="north">N</span></div><div class="pivot"></div></div><div class="angle"><span id="angle">—</span><span class="label"> magnetic phase · 0.6 s delay</span></div>

<div class="stats" style="margin-top:13px">
<div class="stat"><span class="label">Current flow</span><span id="gpm" class="val">—</span><span class="label">GPM</span></div>
<div class="stat"><span class="label">Gallons used</span><span id="totalG" class="val">—</span><span class="label" id="since">Start date —</span></div></div>
</section>
<section class="panel"><div class="row"><h2>Water usage and sensor history</h2><select id="range" aria-label="History duration"><option value="60">1 hour</option><option value="1440" selected>24 hours</option><option value="10080">7 days</option></select><select id="metric" aria-label="History metric"><option value="flow" selected>Avg flow (GPM)</option><option value="peak">Peak flow (GPM)</option><option value="gal">Gallons used</option><option value="rate">Field rate</option><option value="temp">Sensor temperature (°C)</option><option value="radius">Magnetic radius</option></select></div>
<canvas id="chart" aria-label="Water usage history: tap for details, double-click to select a usage period"></canvas><p class="muted" id="pointInfo" aria-live="polite">Tap a point for time, average, peak and gallons.</p><div id="periodControls" style="margin:8px 0 12px"><p id="periodInfo" class="muted" aria-live="polite" style="margin:6px 0">Double-click the first and last points to total gallons for that period.</p><div class="row"><strong id="periodTotal" style="color:var(--mint);font-size:20px"></strong><button id="clearPeriod" type="button" hidden>Clear selection</button></div></div><div class="row muted"><span id="greenLegend"><span style="color:#65e1ba">━</span> Measured</span><span id="blueLegend"><span style="color:#82caff">━</span> Peak (avg view)</span><span id="partialLegend"><span style="color:#65e1ba">●</span> Partial · <span style="color:#65e1ba">○</span> Held (dashed)</span><span><span style="color:#ffd69a">····</span> Unavailable</span></div>
<div class="row muted" style="margin-top:5px"><span id="plotMin">—</span><span id="plotMax">—</span></div><p class="muted" id="historyNote">Loading history…</p></section>
<section class="panel"><h2>Rotation and calibration</h2><div class="stats" style="margin-top:13px"><div class="stat"><span class="label">Net rotation</span><span id="turns" class="val">—</span><span class="label">turns, signed</span></div><div class="stat"><span class="label">Net displacement</span><span id="degrees" class="val">—</span><span class="label">degrees, signed</span></div><div class="stat"><span class="label">Estimated net volume</span><span id="volume" class="val">—</span><span class="label">mL · 40 turns/gal (provisional)</span></div><div class="stat"><span class="label">Tracking gaps</span><span id="gaps" class="val">—</span><span class="label">missed/invalid angle episodes</span></div></div>
<div class="controls"><button class="primary" id="zero" disabled>Zero rotation</button><button id="cal">Recalibrate</button><button id="resetTotal">Reset gallons</button></div><p id="note" class="muted" aria-live="polite">Run water at normal flow until calibration succeeds. Then close the faucet and zero rotation before your test.</p></section>
<section class="panel"><div class="row"><h2>Field-change rate</h2><span class="val" id="rate">—</span></div><div class="bar"><div id="fill"></div></div><div class="row muted"><span>0 µT/s</span><label>Scale <select id="scale"><option value=".05">0.05</option><option value=".2">0.20</option><option value="1.5">1.50</option><option value="10">10.0</option></select> µT/s</label></div><p class="muted">10-second trend across all three axes. Fast periodic changes may average out.</p></section>
<section class="panel"><h2>Sensor</h2><div class="axis" id="axes">X: — &nbsp; Y: — &nbsp; Z: —</div><p class="muted" id="diag">Waiting for data</p><p class="muted" id="thermal">Temperature: —</p><p class="muted" id="angleDiag">Angle diagnostics: —</p><p class="muted" id="rejectDiag">Adaptive calibration: —</p><p class="muted">Firmware: SPI / OTA · 7-day history · Adaptive calibration · No radius rejection · Paged 24h history · Period gallons</p><a href="/update" style="color:#82caff">Firmware update</a></section></main>
<script>
const $=id=>document.getElementById(id), fmt=(v,n)=>Number.isFinite(v)?v.toFixed(n):'—';
let last=null, busy=false, commandBusy=false, history=null, historyBusy=false, chartGeometry=null, selectedPoint=-1, periodStart=null, periodEnd=null;
function status(s,cls){$('status').textContent=s;$('status').className='status '+(cls||'')}
// Play back measured, unwrapped angle samples on their original ESP32
// timestamps. The short buffer absorbs uneven Wi-Fi delivery. Never
// extrapolate beyond the latest received angle or invent rotations.
const NEEDLE_DELAY=600, NEEDLE_STALE=1500;
let needleQueue=[], clockOffset=null, playbackMs=-Infinity, lastReceive=0;
const rotor=$('rotor'),angleLabel=$('angle');
function paintNeedle(deg) {
 const phase=((deg%360)+360)%360;
 rotor.style.transform='rotate('+(-phase)+'deg)';
 const label=fmt(phase,1)+'°';
 if(angleLabel.textContent!==label)angleLabel.textContent=label;
}
function clearNeedle(){
 needleQueue=[];clockOffset=null;playbackMs=-Infinity;lastReceive=0;
 rotor.classList.add('off');angleLabel.textContent='—';
}
function enqueueNeedle(d,reset,received=performance.now()){
 const discontinuity=reset||!needleQueue.length||!last||!last.angleOK||
     !last.sensorOK||d.gaps!==last.gaps||d.ms-last.ms>NEEDLE_STALE;
 if(discontinuity){
   needleQueue=[{ms:d.ms,deg:d.angle}];
   clockOffset=received-d.ms;playbackMs=-Infinity;
   paintNeedle(d.angle);
 } else if(d.ms>last.ms){
   const previous=needleQueue[needleQueue.length-1];
   // Signed net degrees preserve both forward and reverse movement,
   // including complete turns between packets at higher water flow.
   needleQueue.push({ms:d.ms,deg:previous.deg+d.degrees-last.degrees});
   // Track clock offset using the shortest recent delivery times.
   // The slow upward adjustment also accommodates clock drift.
   clockOffset=Math.min(clockOffset+Math.max(0,received-lastReceive)*0.002,received-d.ms);
   if(needleQueue.length>64)needleQueue.shift();
 }
 lastReceive=received;
 rotor.classList.remove('off');
}
function animateNeedle(now){
 if(needleQueue.length){
  if(now-lastReceive>NEEDLE_STALE){
   clearNeedle();
   status('Waiting for fresh angle data','warn');
  }else{
   const newest=needleQueue[needleQueue.length-1].ms;
   let target=Math.min(newest,now-clockOffset-NEEDLE_DELAY);
   // An offset adjustment must not make time run backwards.
   playbackMs=Math.min(newest,Math.max(playbackMs,target));
   while(needleQueue.length>2 && needleQueue[1].ms<=playbackMs)needleQueue.shift();
   const a=needleQueue[0],b=needleQueue[1];
   if(!b || playbackMs<=a.ms)paintNeedle(a.deg);
   else{
    const f=Math.max(0,Math.min(1,(playbackMs-a.ms)/(b.ms-a.ms)));
    paintNeedle(a.deg+(b.deg-a.deg)*f);
   }
  }
 }
 requestAnimationFrame(animateNeedle);
}
requestAnimationFrame(animateNeedle);
function update(d){
 const reset=last&&(d.epoch!==last.epoch||d.ms<last.ms);
 const valid=d.cal&&d.angleOK&&d.sensorOK;
 $('gpm').textContent=d.flowOK?fmt(d.gpm,4):'—';
 $('totalG').textContent=fmt(d.total,4);
 $('since').textContent=d.since>1?'Since '+new Date(d.since*1000).toLocaleString([], {dateStyle:'medium',timeStyle:'short'}):d.since===1?'Start date unknown':'Waiting for clock';
 if(valid)enqueueNeedle(d,reset);
 else clearNeedle();
 $('turns').textContent=d.cal?fmt(d.degrees/360,4):'—';
 $('degrees').textContent=d.cal?fmt(d.degrees,2)+'°':'—';
 $('volume').textContent=d.cal?fmt(d.degrees/360/40*3785.411784,2):'—';
 $('gaps').textContent=d.cal?d.gaps:'—';
 $('rate').textContent=d.ready&&d.sensorOK?fmt(d.rate,3)+' µT/s':'—';
 $('fill').style.width=(d.ready&&d.sensorOK?Math.min(100,100*d.rate/Number($('scale').value)):0)+'%';
 $('axes').textContent='X: '+fmt(d.x,3)+'   Y: '+fmt(d.y,3)+'   Z: '+fmt(d.z,3)+' µT';
 $('diag').textContent='Strongest changing axis: '+(d.ready?d.axis:'—')+' · '+fmt(d.sps,1)+' samples/s · SPI errors: '+d.errors+' (ID '+d.idErrors+', status '+d.statusErrors+')';
 const temp=v=>Number.isFinite(v)?fmt(v,1)+' °C / '+fmt(v*1.8+32,1)+' °F':'—';
 $('thermal').textContent='Sensor: '+temp(d.temp)+' · Last offset at '+temp(d.offsetTemp)+' · '+(d.offsetValid?(d.offsetPending?'Waiting for quiet meter':'Compensated'):'Initial offset needed')+' · Offset updates: '+d.offsetUpdates+' · Failed checks: '+d.offsetFailures+' · Temp errors: '+d.tempErrors+' · Offset X/Y/Z: '+(d.offsetValid?[d.ox,d.oy,d.oz].map(v=>fmt(v,3)).join(' / ')+' µT':'—');
 $('angleDiag').textContent='Normalized field radius: '+fmt(d.radius,3)+' · Since manual/startup calibration min / max: '+fmt(d.radiusMin,3)+' / '+fmt(d.radiusMax,3)+' · Radius warnings: '+d.radiusRejects+' (below 0.20: '+d.rejectLow+', above 2.50: '+d.rejectHigh+', undefined: '+d.rejectInvalid+') · Large phase steps (counted): '+d.phaseJumpRejects;
 const adapt=['Waiting for samples','Locked at low flow (<0.75 GPM)','Radius within adaptive thresholds','Checking candidate','Improved fit installed','Candidate not reliable enough'][d.adaptiveState]||'—';
 $('rejectDiag').textContent='Adaptive calibration: '+adapt+' · Updates: '+d.adaptiveUpdates+' · Attempts: '+d.adaptiveChecks+' · Declined: '+d.adaptiveDeclines+' · Last candidate RMS: '+fmt(d.adaptiveOldRms,3)+' → '+fmt(d.adaptiveNewRms,3)+' · Timing gaps: '+d.timingRejected;
 $('zero').disabled=!valid||commandBusy;
 if(!d.sensorOK)status('Sensor read error','error');
 else if(!d.offsetValid)status('Close water briefly — measuring sensor offset','warn');
 else if(!d.cal&&d.offsetPending)status('Close water briefly — offset refresh pending','warn');
 else if(!d.cal)status(d.ready?'Run water to calibrate angle':'Collecting initial samples','warn');
 else if(!valid)status('Calibrated — angle signal unavailable','warn');
 else status('Calibrated · live tracking','');
 last=d;
}
function historyKind(key){return key==='temp'||key==='radius'?'diagnostic':'water';}
function maxTrace(p,key){return key==='radius'?(p&&Number.isFinite(p[2])?p[2]/1000:null):valueFor(p,'peak');}
function valueFor(p,key){
 if(!p)return null;
 if(key==='temp')return Number.isFinite(p[0])?p[0]/10:null;
 if(key==='radius')return Number.isFinite(p[1])?p[1]/1000:null;
 if(key==='rate')return p[4]>0?p[2]/1000:null;
 if(!p[3])return null;
 if(key==='peak')return p[1]/1000;
 if(key==='gal')return p[0]/1000000;
 return Math.max(0,p[0]/1000000/p[3]);
}
function isPartialHistory(p,key,step){
 if(!p)return false;
 const count=key==='rate'?p[4]:p[3];
 return !!(p[5]&(key==='rate'?2:1)) || count<step/60;
}
function heldHistoryValue(data,i,key,step,kind){
 // A held marker is display-only, limited to one isolated missing minute
 // bracketed by observed data. Do not hold volume or diagnostic measurements.
 if(kind!=='water'||step!==60||key==='gal'||i<=0||i>=data.length-1)return null;
 if(Number.isFinite(valueFor(data[i],key)))return null;
 const previous=valueFor(data[i-1],key),next=valueFor(data[i+1],key);
 return Number.isFinite(previous)&&Number.isFinite(next)?previous:null;
}
function coverageText(p,step){
 if(!p||!p[8])return ' · Coverage not recorded';
 let text=' · Flow coverage '+(p[6]/10).toFixed(1)+'% · Field coverage '+(p[7]/10).toFixed(1)+'%';
 if(p[8]<step/60)text+=' (known '+p[8]+'/'+step/60+' minutes)';
 return text;
}
function describe(i){
 if(!history||i<0||i>=history.values.length)return;
 const p=history.values[i],sec=history.end-(history.values.length-1-i)*history.step;
 const when=history.utc?new Date(sec*1000).toLocaleString():Math.round((sec-history.end)/60)+' min from latest';
 const expected=history.step/60;
 const key=$('metric').value;
 const held=heldHistoryValue(history.values,i,key,history.step,history.kind);
 if(Number.isFinite(held)){
   $('pointInfo').textContent=when+' · No measurement; last valid '+(key==='rate'?'field rate':'flow reading')+' '+fmt(held,3)+(key==='rate'?' µT/s':' GPM')+' (held for display only; not counted)'+coverageText(p,history.step);
   return;
 }
 if(!p){$('pointInfo').textContent=when+' · unavailable';return;}
 let text=when+' · '+(expected===1?'1 minute':expected+' minutes');
 if(history.kind==='diagnostic'){
   text+=' · Temp '+(Number.isFinite(p[0])?fmt(p[0]/10,1)+' °C / '+fmt(p[0]/10*1.8+32,1)+' °F':'unavailable');
   text+=' · Radius min / max '+fmt(valueFor(p,'radius'),3)+' / '+fmt(maxTrace(p,'radius'),3);
   $('pointInfo').textContent=text;return;
 }
 if(p[3])text+=' · Avg '+fmt(valueFor(p,'flow'),3)+' GPM · Peak '+fmt(valueFor(p,'peak'),3)+' GPM · '+fmt(valueFor(p,'gal'),4)+' gal (net)';
 else text+=' · Flow unavailable';
 if(p[3]<expected)text+=' · '+p[3]+'/'+expected+' flow minutes measured';
 if((p[5]&1)&&p[3])text+=' · Partial flow data (green dot; only measured volume counted)';
 if((p[5]&2)&&p[4])text+=' · Partial field data (green dot)';
 if(p[4])text+=' · Field '+fmt(valueFor(p,'rate'),3)+' µT/s';
 $('pointInfo').textContent=text+coverageText(p,history.step);
}
// History timestamps are the START of a completed 1- or 10-minute bin.
// Select whole bins, including both clicked bins; never integrate the plotted
// GPM or the display-only held values. Keep absolute bin times across refreshes.
function binTime(i){return history.end-(history.values.length-1-i)*history.step;}
function binIndex(sec){return Math.round((sec-binTime(0))/history.step);}
function periodTime(sec){
 return history.utc?new Date(sec*1000).toLocaleString():Math.round((sec-history.end-history.step)/60)+' min from latest completed record end';
}
function clearPeriod(){
 periodStart=periodEnd=null;
}
function periodSummary(data,a,b,step){
 let ug=0,measured=0,partial=false;
 const expected=(b-a+1)*step/60;
 for(let i=a;i<=b;i++){
   const p=data[i];
   if(!p||!Number.isFinite(p[0])||!Number.isFinite(p[3])||p[3]<=0)continue;
   ug+=p[0];measured+=p[3];
   if((p[5]&1)||(p[8]>0&&p[6]<990))partial=true;
 }
 return {gallons:ug/1000000,measured,expected,incomplete:measured<expected||partial};
}
function renderPeriod(){
 const water=historyKind($('metric').value)==='water';
 $('periodControls').hidden=!water;
 $('clearPeriod').hidden=periodStart===null;
 $('periodTotal').textContent='';
 if(!water)return null;
 const info=$('periodInfo');
 if(periodStart===null){
   info.textContent='Double-click the first and last points to total gallons for that period.';
   return null;
 }
 if(!history||history.kind!=='water'||history.range!==Number($('range').value))return null;
 const a=binIndex(periodEnd===null?periodStart:Math.min(periodStart,periodEnd));
 const b=binIndex(periodEnd===null?periodStart:Math.max(periodStart,periodEnd));
 if(a<0||b>=history.values.length){
   clearPeriod();$('clearPeriod').hidden=true;
   info.textContent='The selected period has moved outside this history window. Double-click to select again.';
   return null;
 }
 if(periodEnd===null){
   info.textContent='First point: '+periodTime(binTime(a))+' · Double-click the other end.';
   return {a,b,pending:true};
 }
 const result=periodSummary(history.values,a,b,history.step);
 const interval=periodTime(binTime(a))+' — '+periodTime(binTime(b)+history.step);
 $('periodTotal').textContent=result.measured?fmt(result.gallons,3)+' gal (net)':'Gallons unavailable';
 info.textContent=interval+' · '+result.measured+'/'+result.expected+' minutes with recorded volume'+
   (result.incomplete?' · Incomplete data: missing or partial readings are not estimated.':' · Recorded volume')+
   ' · Double-click to start a new selection.';
 return {a,b,pending:false};
}
function drawChart(){
 const c=$('chart'),w=Math.max(180,c.clientWidth),h=230,dpi=window.devicePixelRatio||1;
 c.width=w*dpi;c.height=h*dpi;const ctx=c.getContext('2d');ctx.scale(dpi,dpi);
 const key=$('metric').value, range=Number($('range').value);
 const kind=historyKind(key),matching=history&&history.range===range&&history.kind===kind;
 // Never depict a pending/failed history request as 1440 missing readings.
 if(!matching){
   ctx.font='13px system-ui';ctx.fillStyle='#9db5bf';ctx.textAlign='center';
   ctx.fillText(historyBusy?'Loading history…':'History not loaded',w/2,h/2);
   chartGeometry=null;renderPeriod();
   $('plotMin').textContent='Min: —';$('plotMax').textContent='Max: —';return;
 }
 const data=history.values, n=data.length, values=data.map(p=>valueFor(p,key)),vals=values.filter(Number.isFinite);
 const l=48,r=w-9,t=10,b=h-44,missingY=b+10;
 let lo=vals.length?Math.min(0,...vals):0,hi=vals.length?Math.max(0,...vals):0;
 hi=Math.max(key==='rate'?.05:.01,hi);
 if(key==='flow'||key==='radius')for(const p of data){const peak=maxTrace(p,key);if(Number.isFinite(peak))hi=Math.max(hi,peak);}
 if(key==='radius')hi=Math.max(2.6,hi);
 if(key==='temp'){lo=vals.length?Math.min(...vals)-1:0;hi=vals.length?Math.max(...vals)+1:30;}
 $('greenLegend').innerHTML='<span style="color:#65e1ba">━</span> '+(key==='radius'?'Minimum radius':'Measured');
 $('partialLegend').style.display=kind==='water'?'':'none';
 $('blueLegend').style.display=key==='flow'||key==='radius'?'':'none';
 $('blueLegend').innerHTML='<span style="color:#82caff">━</span> '+(key==='radius'?'Maximum radius':'Peak (avg view)');
 const px=i=>l+i/Math.max(1,n-1)*(r-l),py=v=>b-(v-lo)/(hi-lo)*(b-t);
 chartGeometry={l,r,n};
 const period=renderPeriod();
 if(period&&!period.pending){
   ctx.fillStyle='rgba(130,202,255,0.12)';
   const half=(r-l)/Math.max(1,n-1)/2;
   const left=Math.max(l,px(period.a)-half),right=Math.min(r,px(period.b)+half);
   ctx.fillRect(left,t,Math.max(2,right-left),b-t);
 }
 ctx.font='10px system-ui';ctx.fillStyle='#a4bdc6';ctx.strokeStyle='#29414c';
 for(let i=0;i<=4;i++){let v=lo+(hi-lo)*i/4,y=py(v);ctx.beginPath();ctx.moveTo(l,y);ctx.lineTo(r,y);ctx.stroke();ctx.fillText(v.toFixed(key==='temp'?1:3),2,y+3);}
 const ticks=w<380?3:5;
 for(let i=0;i<ticks;i++){
   let f=i/(ticks-1),x=l+(r-l)*f, seconds=Math.round((1-f)*(n-1))*(matching?history.step:60);
   let label=matching&&history.utc?new Date((history.end-seconds)*1000).toLocaleString([],range>1440?{weekday:'short',hour:'numeric'}:{hour:'numeric',minute:'2-digit'}):i===ticks-1?'Latest':('-'+Math.round(seconds/60)+'m');
   ctx.textAlign=i===0?'left':i===ticks-1?'right':'center';ctx.fillText(label,x,h-4);
 }
 ctx.textAlign='left';
 // The peak trace shows short events even on the week view.
 if(key==='radius'){
   ctx.setLineDash([4,4]);ctx.strokeStyle='#ffd69a';
   [0.2,2.5].forEach(v=>{ctx.beginPath();ctx.moveTo(l,py(v));ctx.lineTo(r,py(v));ctx.stroke();});
   ctx.setLineDash([]);
 }
 if(key==='flow'||key==='radius'){
   ctx.strokeStyle='#82caff';ctx.lineWidth=1;ctx.beginPath();let prev=false;
   // Include peak in the scale (adjusted above by using peak when computing hi).
   for(let i=0;i<data.length;i++){let v=maxTrace(data[i],key);if(!Number.isFinite(v)){prev=false;continue;}if(prev)ctx.lineTo(px(i),py(v));else ctx.moveTo(px(i),py(v));prev=true;}ctx.stroke();
   ctx.fillStyle='#82caff';
   for(let i=0;i<data.length;i++){const v=maxTrace(data[i],key);if(Number.isFinite(v)&&!Number.isFinite(maxTrace(data[i-1],key))&&!Number.isFinite(maxTrace(data[i+1],key))){ctx.beginPath();ctx.arc(px(i),py(v),1.6,0,2*Math.PI);ctx.fill();}}
 }
 ctx.strokeStyle='#65e1ba';ctx.lineWidth=1.5;ctx.beginPath();let prev=false;
 // Partial measurements are real data: connect them just like complete measurements.
 for(let i=0;i<values.length;i++){let v=values[i];if(!Number.isFinite(v)){prev=false;continue;}if(prev)ctx.lineTo(px(i),py(v));else ctx.moveTo(px(i),py(v));prev=true;}
 ctx.stroke();
 // Connect isolated held readings too, with dashed segments to distinguish
 // display-only values from actual measurements. Never bridge longer gaps.
 const stepSeconds=matching?history.step:60;
 ctx.setLineDash([3,3]);ctx.beginPath();
 for(let i=0;i<values.length;i++){
   const held=heldHistoryValue(data,i,key,stepSeconds,kind);
   if(!Number.isFinite(held))continue;
   ctx.moveTo(px(i-1),py(values[i-1]));ctx.lineTo(px(i),py(held));ctx.lineTo(px(i+1),py(values[i+1]));
 }
 ctx.stroke();ctx.setLineDash([]);ctx.fillStyle='#65e1ba';
 for(let i=0;i<values.length;i++)if(Number.isFinite(values[i])&&!Number.isFinite(values[i-1])&&!Number.isFinite(values[i+1])){ctx.beginPath();ctx.arc(px(i),py(values[i]),1.6,0,2*Math.PI);ctx.fill();}
 // Green filled dot = actual partial measurement. Green hollow dot =
 // last valid rate, display-only, through a single isolated missing minute.
 ctx.fillStyle='#65e1ba';ctx.strokeStyle='#65e1ba';ctx.lineWidth=1.5;
 for(let i=0;i<data.length;i++){
   if(kind==='water'&&Number.isFinite(values[i])&&isPartialHistory(data[i],key,stepSeconds)){
     ctx.beginPath();ctx.arc(px(i),py(values[i]),2.4,0,2*Math.PI);ctx.fill();
   } else {
     const held=heldHistoryValue(data,i,key,stepSeconds,kind);
     if(Number.isFinite(held)){ctx.beginPath();ctx.arc(px(i),py(held),2.4,0,2*Math.PI);ctx.stroke();}
   }
 }
 ctx.fillStyle='#ffd69a';let lastDot=-100;
 for(let i=0;i<n;i++){
   const x=px(i),p=data[i],diagIncomplete=kind==='diagnostic'&&p&&p[key==='temp'?3:4]<stepSeconds/300;
   const held=heldHistoryValue(data,i,key,stepSeconds,kind);
   if(((!Number.isFinite(values[i])&&!Number.isFinite(held))||diagIncomplete)&&x-lastDot>=3){
     ctx.beginPath();ctx.arc(x,missingY,1,0,2*Math.PI);ctx.fill();lastDot=x;
   }
 }
 if(selectedPoint>=0&&selectedPoint<n&&matching&&!period){ctx.strokeStyle='#dceef5';ctx.lineWidth=1;ctx.beginPath();ctx.moveTo(px(selectedPoint),t);ctx.lineTo(px(selectedPoint),b);ctx.stroke();}
 if(period){
   const mark=(i,label,color,align)=>{
     const x=px(i);ctx.strokeStyle=color;ctx.lineWidth=1.5;ctx.beginPath();ctx.moveTo(x,t);ctx.lineTo(x,b);ctx.stroke();
     ctx.fillStyle=color;ctx.textAlign=align;ctx.font='bold 10px system-ui';
     ctx.fillText(label,x+(align==='left'?3:-3),t+12);
   };
   if(period.pending)mark(period.a,'First','#65e1ba',px(period.a)>r-40?'right':'left');
   else if(period.a===period.b)mark(period.a,'Selected','#65e1ba',px(period.a)>r-55?'right':'left');
   else{
     mark(period.a,'Start','#65e1ba',px(period.a)<l+35?'left':'right');
     mark(period.b,'End','#82caff',px(period.b)>r-30?'right':'left');
   }
   ctx.textAlign='left';
 }
 $('plotMin').textContent='Min: '+(vals.length?fmt(Math.min(...vals),3):'—');$('plotMax').textContent='Max: '+(key==='radius'?(data.some(p=>Number.isFinite(maxTrace(p,key)))?fmt(Math.max(...data.map(p=>maxTrace(p,key)).filter(Number.isFinite)),3):'—'):(vals.length?fmt(Math.max(...vals),3):'—'));
}
// Fetch a single history block; report actual HTTP and parse errors.
async function fetchHistoryBlock(url){
 const c=new AbortController(),timer=setTimeout(()=>c.abort(),12000);
 try{
   const r=await fetch(url,{cache:'no-store',signal:c.signal});
   if(!r.ok)throw Error('HTTP '+r.status);
   return await r.json();
 }finally{clearTimeout(timer);}
}
function historySelected(range,kind){
 return Number($('range').value)===range&&historyKind($('metric').value)===kind;
}
async function loadDayHistory(range,kind){
 // Oldest block first, so a new reading cannot overwrite an unfetched
 // oldest minute while the later blocks arrive.
 const size=180,values=[];let snapshot=null;
 for(let start=0;start<1440;start+=size){
   if(!historySelected(range,kind))return null;
   const url='/api/history?range=1440&start='+start+'&count='+size+
      (snapshot?'&anchor='+Math.floor(snapshot.end/60)+'&utc='+Number(snapshot.utc):'');
   const page=await fetchHistoryBlock(url);
   if(page.range!==1440||page.step!==60||page.start!==start||page.points!==1440||
      !Number.isInteger(page.end)||page.end%60!==0||typeof page.utc!=='boolean'||
      !Array.isArray(page.values)||page.values.length!==size)throw Error('Incomplete 24-hour history block');
   if(!snapshot)snapshot=page;
   else if(page.end!==snapshot.end||page.utc!==snapshot.utc)throw Error('History clock changed; retry');
   values.push(...page.values);
   if(historySelected(range,kind))$('historyNote').textContent='Loading 24-hour history: '+values.length+' / 1440 minutes';
 }
 return {...snapshot,values};
}
async function getHistory(){
 if(historyBusy)return;historyBusy=true;
 const range=Number($('range').value),kind=historyKind($('metric').value);
 const matching=()=>history&&history.range===range&&history.kind===kind;
 if(!matching()){drawChart();$('historyNote').textContent='Loading history…';}
 try{
   let d=range===1440&&kind==='water'?await loadDayHistory(range,kind):
      await fetchHistoryBlock((kind==='diagnostic'?'/api/diagnostics':'/api/history')+'?range='+range);
   if(d&&historySelected(range,kind)){
     const expected=range/(d.step/60);
     if(d.range!==range||!Number.isInteger(expected)||expected<=0||
        !Array.isArray(d.values)||d.values.length!==expected)throw Error('Incomplete history response');
     // A clock sync or backwards clock/reboot invalidates prior time anchors.
     if(history&&(history.utc!==d.utc||d.end<history.end||history.step!==d.step))clearPeriod();
     d.kind=kind;history=d;selectedPoint=-1;drawChart();$('pointInfo').textContent=kind==='diagnostic'?'Tap a point for temperature and radius extrema.':'Tap a point for time, average, peak and gallons.';
     $('historyNote').textContent=(d.step/60)+'-minute points · '+d.storage+(d.utc?' · completed readings only':' · waiting for network time; temporary history only')+(kind==='diagnostic'?'. Radius shows measured minimum and maximum; dashed lines are warning thresholds.':'. New minutes: solid line = at least 99% coverage; green dot = 90% to below 99% (partial). Below 90% = unavailable. Hollow green dots/dashes hold the prior rate for display only. Tap for coverage. Older minutes retain original flags.');
   }
 }catch(e){
   if(historySelected(range,kind))$('historyNote').textContent='History download failed ('+(e.name==='AbortError'?'timeout':e.message)+'). '+(matching()?'Showing last received history.':'No history loaded; retrying automatically.');
 }finally{
   historyBusy=false;
   if(!historySelected(range,kind))getHistory();
   else if(!matching())drawChart();
 }
}
function pointIndex(ev){
 if(!chartGeometry||!history||history.range!==Number($('range').value)||history.kind!==historyKind($('metric').value))return -1;
 const rect=$('chart').getBoundingClientRect(),g=chartGeometry;
 const x=(ev.clientX-rect.left)*Math.max(180,$('chart').clientWidth)/rect.width;
 return Math.max(0,Math.min(g.n-1,Math.round((x-g.l)/(g.r-g.l)*(g.n-1))));
}
function selectPoint(ev){
 const i=pointIndex(ev);if(i<0)return;
 selectedPoint=i;describe(i);drawChart();
}
$('chart').addEventListener('dblclick',ev=>{
 if(historyKind($('metric').value)!=='water')return;
 const i=pointIndex(ev);if(i<0)return;
 ev.preventDefault();
 if(periodStart===null||periodEnd!==null){periodStart=binTime(i);periodEnd=null;}
 else periodEnd=binTime(i);
 selectedPoint=i;describe(i);drawChart();
});
$('clearPeriod').onclick=()=>{clearPeriod();selectedPoint=-1;drawChart();};
$('chart').addEventListener('pointerdown',selectPoint);
$('chart').addEventListener('pointermove',e=>{if(e.buttons)selectPoint(e);});
async function poll(){
 if(busy)return;busy=true;
 try{const c=new AbortController(),timer=setTimeout(()=>c.abort(),2500);let d;
 try{const r=await fetch('/api/status',{cache:'no-store',signal:c.signal});if(!r.ok)throw Error('HTTP');d=await r.json();}finally{clearTimeout(timer);}
 $('link').textContent='● Connected';$('link').className='live';update(d);
 }catch(e){$('link').textContent='Connection lost';$('link').className='';clearNeedle();$('gpm').textContent='—';$('zero').disabled=true;status('Waiting for fresh data','warn');}
 finally{busy=false;setTimeout(poll,170);}
}
async function command(path,msg){
 if(commandBusy)return;commandBusy=true;$('zero').disabled=true;$('cal').disabled=true;
 try{const c=new AbortController(),timer=setTimeout(()=>c.abort(),2500);try{const r=await fetch(path,{method:'POST',signal:c.signal});if(!r.ok)throw Error('HTTP');}finally{clearTimeout(timer);}
 $('note').textContent=msg;
 }catch(e){$('note').textContent='Command failed. Check Wi-Fi and try again.';}
 finally{commandBusy=false;$('cal').disabled=false;if(last)$('zero').disabled=!(last.cal&&last.angleOK&&last.sensorOK);}
}
$('zero').onclick=()=>command('/api/zero','Rotation zeroed. Begin your measured test.');
$('cal').onclick=()=>{if(confirm('Clear the current angle calibration and start a new one?'))command('/api/calibrate','When offset is ready, run water at approximately 1 GPM for 15–20 seconds.');};
$('resetTotal').onclick=()=>{if(confirm('Reset gallons used and start a new total from now?'))command('/api/resetTotal','Gallons reset; a new start date will be recorded.');};
getHistory();setInterval(getHistory,60000);
$('scale').onchange=()=>{if(last)$('fill').style.width=Math.min(100,100*last.rate/Number($('scale').value))+'%';};
$('metric').onchange=()=>{selectedPoint=-1;if(!history||history.kind!==historyKind($('metric').value))clearPeriod();drawChart();if(!history||history.kind!==historyKind($('metric').value))getHistory();};$('range').onchange=()=>{clearPeriod();selectedPoint=-1;drawChart();getHistory();};window.addEventListener('resize',drawChart);drawChart();poll();
</script></body></html>
)WMHTML";


const float SCALE = 100.0f / 16384.0f;
const uint32_t SAMPLE_MS = 25;       // 40 samples/sec
const uint32_t DISPLAY_MS = 100;     // refresh the rotating magnet at 10 Hz
const float OLED_MIN_GPM = 0.2f;
bool oledAwake = false;
const int N = 400;                  // 10-second window
const float MIN_AXIS_AMPLITUDE = 0.20f; // uT, weaker PCA axis
const float MIN_MAIN_AMPLITUDE = 0.75f; // uT, stronger PCA axis
const float MIN_CAL_TURNS = 2.0f;    // real rotations required in window
const float MIN_CAL_COHERENCE = 0.60f;
const float TWO_PI_F = 6.28318530718f;
const uint32_t CAL_MAGIC = 0x4D4D4304; // calibration in offset-corrected coordinates

struct Vec {
  float x, y, z;
  Vec operator+(const Vec& b) const { return {x+b.x,y+b.y,z+b.z}; }
  Vec operator-(const Vec& b) const { return {x-b.x,y-b.y,z-b.z}; }
  Vec operator*(float k) const { return {x*k,y*k,z*k}; }
  float dot(const Vec& b) const { return x*b.x+y*b.y+z*b.z; }
  float norm() const { return sqrtf(dot(*this)); }
};

struct Sample {
  Vec field;
  uint32_t t;
};

struct Calibration {
  uint32_t magic;
  Vec center;
  Vec u, v;                         // orthogonal axes of the rotation plane
  float ampU, ampV;                 // projected half peak-to-peak values
};

// Explicit declarations keep Arduino's sketch preprocessor from placing
// prototypes with custom types ahead of the type definitions.
const Sample& ordered(int i);
bool readField(Vec& f);
bool readFieldRaw(Vec& f);
bool estimateBridgeOffset(const Vec& setA,const Vec& resetB,const Vec& setC,float fraction,Vec& estimate);
bool takeOffsetBracket(Vec& estimate);
bool measureBridgeOffset();
bool readSensorTemperature();
bool offsetPending();
bool serviceCompensation();
void invalidateAngle();
void addSample(const Vec& f, uint32_t t);
bool validCal(const Calibration& c);
bool projectAngle(const struct Calibration& c,const struct Vec& f,float& angle,float& radius);
bool fitCalibration(Calibration& out);
char strongestAxis(const Vec& a);
void installCalibration(const Calibration& c);

Sample history[N];
int head = 0, used = 0;
Calibration cal = {};
bool calibrated = false, refreshPending = true, prefsOK = false;
bool angleValid = false, angleTracking = false;
float rawAngle = 0, displayAngle = 0;
double netDegrees = 0;
Vec field = {}, slope = {}, span = {};
float vectorRate = 0, peakRate = 0, angleRadius = 0;
uint32_t lastSample = 0, lastDisplay = 0, lastSerial = 0;
uint32_t lastCalTry = 0, lastGood = 0, readErrors = 0;
// Offset is in uT, on the same centered scale as the SET-polarity data.
Vec bridgeOffset={};
float sensorTempC=NAN, offsetTempC=NAN;
bool offsetValid=false, forceOffsetCheck=true;
uint32_t lastTempRead=0,lastOffsetAttempt=0,lastOffsetSuccess=0;
uint32_t offsetUpdates=0,offsetFailures=0,tempErrors=0,radiusRejects=0,phaseJumpRejects=0;
const uint32_t TEMP_INTERVAL_MS=15000, OFFSET_INTERVAL_MS=1800000;
const float OFFSET_TEMP_DELTA_C=2.0f;
// Diagnostic thresholds only, not sample rejection limits.
const float RADIUS_MIN=0.20f,RADIUS_MAX=2.50f;
const float ADAPT_NORMAL_LOW=0.75f,ADAPT_NORMAL_HIGH=1.25f;
const float ADAPT_WIDE_LOW=0.50f,ADAPT_WIDE_HIGH=1.50f;
const float ADAPT_MIN_GPM=0.75f;
const uint32_t ADAPT_CHECK_MS=5000, ADAPT_COOLDOWN_MS=15000;
uint32_t adaptiveChecks=0,adaptiveUpdates=0,adaptiveDeclines=0,lastAdaptiveCheck=0,lastAdaptiveUpdate=0;
float adaptiveOldRms=NAN,adaptiveNewRms=NAN;
uint8_t adaptiveState=0; // 0 waiting, 1 low flow, 2 normal, 3 checking, 4 accepted, 5 declined
void serviceAdaptiveCalibration(uint32_t now);
const uint32_t NORMAL_ANGLE_GAP_MS=100, SLOW_ANGLE_GAP_MS=250;
const float BRIDGE_MAX_GPM=0.75f, BRIDGE_MAX_SPEED=300.0f, BRIDGE_MAX_STEP=75.0f;
float lastPhaseSpeed=NAN;
uint32_t lastPhaseAt=0,bridgedTimingGaps=0,rejectedTimingGaps=0;
bool pendingTimingBridge=false;
bool canBridgeTimingGap(uint32_t gap);
float radiusMinSeen=INFINITY,radiusMaxSeen=-INFINITY,diagRadiusSample=NAN;
float lastRejectRadius=NAN,lastRejectTemp=NAN;
uint32_t radiusLowRejects=0,radiusHighRejects=0,radiusInvalidRejects=0;
uint32_t lastRejectUtc=0,lastRejectUptime=0;
uint8_t lastRejectReason=0; // 1 low, 2 high, 3 nonfinite
void resetRadiusDiagnostics();
void noteRadius(bool accepted);
const float OFFSET_QUIET_SPAN=0.40f; // uT over the existing 10 s window


float wrapAngle(float x) {
  while (x > PI) x -= TWO_PI_F;
  while (x < -PI) x += TWO_PI_F;
  return x;
}

const Sample& ordered(int i) {
  // Only used with a full buffer; head points to oldest sample.
  return history[(head+i)%N];
}

// MMC5983MA SPI: bit 7 is read/write; bit 6 is unused.
void writeReg(uint8_t reg, uint8_t val) {
  SPI.beginTransaction(spiSettings);
  digitalWrite(PIN_CS,LOW);
  SPI.transfer(reg & 0x3F);
  SPI.transfer(val);
  digitalWrite(PIN_CS,HIGH);
  SPI.endTransaction();
}
void readRegs(uint8_t reg,uint8_t* buf,uint8_t n) {
  SPI.beginTransaction(spiSettings);
  digitalWrite(PIN_CS,LOW);
  SPI.transfer((reg & 0x3F) | 0x80);
  for(uint8_t i=0;i<n;i++) buf[i]=SPI.transfer(0);
  digitalWrite(PIN_CS,HIGH);
  SPI.endTransaction();
}
uint8_t readReg(uint8_t reg) {
  uint8_t value=0;readRegs(reg,&value,1);return value;
}
bool initSensor() {
  lastID=readReg(0x2F);
  if(lastID!=0x30) {idErrors++;return false;}
  // Software reset: important after OTA, since sensor power stays on.
  writeReg(0x0A,0x80);
  delay(20);
  lastID=readReg(0x2F);
  if(lastID!=0x30) {idErrors++;return false;}
  writeReg(0x0B,0x00);
  writeReg(0x0A,0x00);
  writeReg(0x0C,0x00);
  writeReg(0x09,0x08);
  delay(10);
  forceOffsetCheck=true; // recheck after a sensor reset; retain last good offset
  return true;
}
bool readFieldRaw(Vec& f) {
  lastID=readReg(0x2F);
  if(lastID!=0x30) {idErrors++;sensorReady=false;return false;}
  writeReg(0x08,0x01);
  if(readReg(0x08)&1) {statusErrors++;return false;}
  writeReg(0x09,0x01);
  uint32_t start=millis();
  while(!(readReg(0x08)&1)) {
    if(millis()-start>=20) {statusErrors++;return false;}
    delay(1);
  }
  uint8_t d[7];
  readRegs(0x00,d,7);
  int32_t x=((uint32_t)d[0]<<10)|((uint32_t)d[1]<<2)|((d[6]>>6)&3);
  int32_t y=((uint32_t)d[2]<<10)|((uint32_t)d[3]<<2)|((d[6]>>4)&3);
  int32_t z=((uint32_t)d[4]<<10)|((uint32_t)d[5]<<2)|((d[6]>>2)&3);
  f={(x-131072)*SCALE,(y-131072)*SCALE,(z-131072)*SCALE};
  return true;
}

bool readField(Vec& f) {
  Vec raw;
  if(!readFieldRaw(raw))return false;
  f=offsetValid?raw-bridgeOffset:raw;
  return true;
}

// MMC5983MA data sheet: 07h temperature, 08h bit 1 data-ready,
// 09h bit 1 temperature trigger, -75C + 0.8C/LSB.
bool readSensorTemperature() {
  lastTempRead=millis();
  if(readReg(0x2F)!=0x30){tempErrors++;sensorTempC=NAN;return false;}
  writeReg(0x08,0x02);
  writeReg(0x09,0x02);
  uint32_t t=millis();
  while(!(readReg(0x08)&0x02)) {
    if(millis()-t>=20){tempErrors++;sensorTempC=NAN;return false;}
    delay(1);
  }
  uint8_t raw=readReg(0x07);
  writeReg(0x08,0x02);
  // Restrict implausible results to the datasheet's temperature range.
  float temp=-75.0f+0.8f*raw;
  if(temp<-40.0f || temp>105.0f || readReg(0x2F)!=0x30){
    tempErrors++;sensorTempC=NAN;return false;
  }
  sensorTempC=temp;
  return true;
}

// SET = H + offset, RESET = -H + offset. Bracket RESET between
// two SET readings and interpolate at the RESET measurement time.
// Reject a moving field rather than teaching its movement as temperature drift.
bool estimateBridgeOffset(const Vec& setA,const Vec& resetB,const Vec& setC,float fraction,Vec& estimate) {
  if(!isfinite(fraction)||fraction<0||fraction>1)return false;
  if((setC-setA).norm()>0.50f)return false;
  Vec setAtReset=setA+(setC-setA)*fraction;
  Vec h=(setAtReset-resetB)*0.5f;
  // A near-zero difference can mean that one polarity pulse failed.
  if(!isfinite(h.norm()) || h.norm()<2.0f)return false;
  estimate=(setAtReset+resetB)*0.5f;
  return isfinite(estimate.x)&&isfinite(estimate.y)&&isfinite(estimate.z)&&estimate.norm()<150.0f;
}
bool takeOffsetBracket(Vec& estimate) {
  Vec a={},b={},c={};
  writeReg(0x09,0x08);delay(10);
  bool okA=readFieldRaw(a);uint32_t ta=micros();
  if(!okA)return false;
  writeReg(0x09,0x10);delay(10);
  bool okB=readFieldRaw(b);uint32_t tb=micros();
  // Always restore SET polarity, even if the RESET measurement failed.
  writeReg(0x09,0x08);delay(10);
  bool okC=readFieldRaw(c);uint32_t tc=micros();
  if(!okB||!okC||tc-ta==0)return false;
  return estimateBridgeOffset(a,b,c,(float)(tb-ta)/(float)(tc-ta),estimate);
}
bool measureBridgeOffset() {
  lastOffsetAttempt=millis();
  Vec sum={},first={};int good=0;
  for(int i=0;i<3;i++) {
    Vec est;
    if(!takeOffsetBracket(est)){offsetFailures++;return false;}
    if(good && (est-first).norm()>0.35f){offsetFailures++;return false;}
    if(!good)first=est;
    sum=sum+est;good++;
  }
  // Sensor data outside this routine is always SET-polarity data.
  Vec newOffset=sum*(1.0f/good);
  if(offsetValid && calibrated)cal.center=cal.center+(bridgeOffset-newOffset);
  bridgeOffset=newOffset;
  offsetValid=true;forceOffsetCheck=false;
  offsetTempC=sensorTempC;
  lastOffsetSuccess=millis();offsetUpdates++;
  Serial.printf("Thermal offset #%lu: %.3f %.3f %.3f uT at %.1f C\n",
                (unsigned long)offsetUpdates,bridgeOffset.x,bridgeOffset.y,bridgeOffset.z,offsetTempC);
  return true;
}
bool offsetPending() {
  return !offsetValid || forceOffsetCheck ||
    millis()-lastOffsetSuccess>=OFFSET_INTERVAL_MS ||
    (isfinite(sensorTempC) && (!isfinite(offsetTempC) || fabsf(sensorTempC-offsetTempC)>=OFFSET_TEMP_DELTA_C));
}
bool serviceCompensation() {
  if(millis()-lastTempRead>=TEMP_INTERVAL_MS)readSensorTemperature();
  if(!offsetPending())return false;
  // Only compensate after a full, quiet 10-second window. A low GPM
  // reading alone is not proof that the magnet is stationary.
  if(used!=N || fmaxf(span.x,fmaxf(span.y,span.z))>OFFSET_QUIET_SPAN)return false;
  uint32_t retry=offsetValid?60000UL:5000UL;
  if(millis()-lastOffsetAttempt<retry)return false;
  // Any SET/RESET sequence is a deliberate tracking boundary. Never
  // integrate a jump caused by changing the measured bridge offset.
  invalidateAngle();
  measureBridgeOffset();
  used=head=0;vectorRate=peakRate=0;slope=span={};
  return true; // caller marks this sample missing in history
}

void addSample(const Vec& f, uint32_t t) {
  history[head]={f,t};
  head=(head+1)%N;
  if (used<N) used++;
}

// Ten-second least-squares slope for each axis. Reference subtraction
// reduces cancellation when measuring small changes on a large DC field.
void calculateRates() {
  if (used<N) return;
  const Sample& first=ordered(0);
  float st=0, stt=0;
  Vec sb={}, stb={};
  Vec lo=first.field, hi=first.field;
  for(int i=0;i<N;i++) {
    const Sample& s=ordered(i);
    float t=(uint32_t)(s.t-first.t)*0.001f;
    Vec b=s.field-first.field;
    st+=t; stt+=t*t;
    sb=sb+b; stb=stb+b*t;
    lo={fminf(lo.x,s.field.x),fminf(lo.y,s.field.y),fminf(lo.z,s.field.z)};
    hi={fmaxf(hi.x,s.field.x),fmaxf(hi.y,s.field.y),fmaxf(hi.z,s.field.z)};
  }
  float d=N*stt-st*st;
  if(d<=0) return;
  slope=(stb*(float)N-sb*st)*(1.0f/d);
  vectorRate=slope.norm();
  peakRate=fmaxf(peakRate,vectorRate);
  span=hi-lo;
}

// Jacobi eigensolver for symmetric 3x3 covariance matrix.
// Columns of q become the orthonormal eigenvectors.
void jacobi(float a[3][3],float q[3][3]) {
  for(int i=0;i<3;i++) for(int j=0;j<3;j++) q[i][j]=(i==j)?1:0;
  for(int k=0;k<24;k++) {
    int p=0,r=1;
    if(fabsf(a[0][2])>fabsf(a[p][r])) {p=0;r=2;}
    if(fabsf(a[1][2])>fabsf(a[p][r])) {p=1;r=2;}
    if(fabsf(a[p][r])<1e-8f) break;
    float phi=0.5f*atan2f(2*a[p][r],a[r][r]-a[p][p]);
    float c=cosf(phi),s=sinf(phi);
    float app=a[p][p],arr=a[r][r],apr=a[p][r];
    for(int i=0;i<3;i++) if(i!=p && i!=r) {
      float ip=a[i][p],ir=a[i][r];
      a[i][p]=a[p][i]=c*ip-s*ir;
      a[i][r]=a[r][i]=s*ip+c*ir;
    }
    a[p][p]=c*c*app-2*s*c*apr+s*s*arr;
    a[r][r]=s*s*app+2*s*c*apr+c*c*arr;
    a[p][r]=a[r][p]=0;
    for(int i=0;i<3;i++) {
      float ip=q[i][p],ir=q[i][r];
      q[i][p]=c*ip-s*ir; q[i][r]=s*ip+c*ir;
    }
  }
}

bool validCal(const Calibration& c) {
  return c.magic==CAL_MAGIC &&
    isfinite(c.center.norm()) && isfinite(c.u.norm()) && isfinite(c.v.norm()) &&
    fabsf(c.u.norm()-1)<0.01f && fabsf(c.v.norm()-1)<0.01f &&
    fabsf(c.u.dot(c.v))<0.01f &&
    isfinite(c.ampU) && isfinite(c.ampV) &&
    c.ampU>=MIN_MAIN_AMPLITUDE && c.ampV>=MIN_AXIS_AMPLITUDE;
}

bool projectAngle(const struct Calibration& c,const struct Vec& f,float& angle,float& radius) {
  Vec d=f-c.center;
  float u=d.dot(c.u)/c.ampU;
  float v=d.dot(c.v)/c.ampV;
  radius=sqrtf(u*u+v*v);
  // Finite nonzero projected vectors have a phase even outside the former radius limits.
  // Exactly zero has no defined direction; do not invent a phase.
  if(!isfinite(radius) || radius==0.0f) return false;
  angle=atan2f(v,u);
  return true;
}

// Fit a plane and ellipse center to the last 10 seconds.
// Reject stationary noise, rocking, incomplete turns and near-linear motion.
bool fitCalibration(Calibration& out) {
  if(used<N) return false;
  uint32_t window=ordered(N-1).t-ordered(0).t;
  Serial.printf("CAL TRY: window:%lu ms SPS:%.1f Span X:%.3f Y:%.3f Z:%.3f Max:%c\n",
                (unsigned long)window,window?1000.0f*(N-1)/window:0.0f,
                span.x,span.y,span.z,strongestAxis(span));
  if(window>18000 || window==0) {
    Serial.println("CAL REJECT: sample timing too slow"); return false;
  }
  if(fmaxf(span.x,fmaxf(span.y,span.z))<1.0f) {
    Serial.println("CAL WAIT: need normal water flow"); return false;
  }
  Vec mean={};
  const Vec ref=ordered(0).field;
  for(int i=0;i<N;i++) mean=mean+(ordered(i).field-ref);
  mean=ref+mean*(1.0f/N);
  float a[3][3]={},q[3][3];
  for(int i=0;i<N;i++) {
    Vec d=ordered(i).field-mean;
    float b[3]={d.x,d.y,d.z};
    for(int j=0;j<3;j++) for(int k=0;k<3;k++) a[j][k]+=b[j]*b[k]/N;
  }
  jacobi(a,q);
  int rank[3]={0,1,2};
  for(int i=0;i<2;i++) for(int j=i+1;j<3;j++)
    if(a[rank[j]][rank[j]]>a[rank[i]][rank[i]]) {
      int t=rank[i];rank[i]=rank[j];rank[j]=t;
    }
  float e0=a[rank[0]][rank[0]],e1=a[rank[1]][rank[1]],e2=a[rank[2]][rank[2]];
  Serial.printf("CAL PCA: variance %.4f %.4f %.4f\n",e0,e1,e2);
  // Project onto the best plane even if a third harmonic is present.
  if(e0<=0 || e1<0.003f*e0) {
    Serial.println("CAL REJECT: field nearly one-dimensional; try sensor orientation"); return false;
  }
  Vec u={q[0][rank[0]],q[1][rank[0]],q[2][rank[0]]};
  Vec v={q[0][rank[1]],q[1][rank[1]],q[2][rank[1]]};
  float umin=1e9f,umax=-1e9f,vmin=1e9f,vmax=-1e9f;
  for(int i=0;i<N;i++) {
    Vec d=ordered(i).field-mean;
    float x=d.dot(u),y=d.dot(v);
    umin=fminf(umin,x);umax=fmaxf(umax,x);
    vmin=fminf(vmin,y);vmax=fmaxf(vmax,y);
  }
  out={CAL_MAGIC,mean+u*((umax+umin)*0.5f)+v*((vmax+vmin)*0.5f),
       u,v,(umax-umin)*0.5f,(vmax-vmin)*0.5f};
  Serial.printf("CAL amplitudes U:%.3f V:%.3f uT\n",out.ampU,out.ampV);
  if(!validCal(out)) {
    Serial.println("CAL REJECT: projected amplitude too weak"); return false;
  }

  // Real meter signals may include harmonics and occasional near-center
  // samples. Ignore brief unreliable angle readings, not the entire capture.
  float net=0,travel=0,prev=0;
  bool have=false;
  int good=0,steps=0,largeSteps=0,missed=0;
  uint16_t bins=0;
  for(int i=0;i<N;i++) {
    float angle,r;
    if(!projectAngle(out,ordered(i).field,angle,r) || r<0.25f || r>2.2f) {
      if(++missed>2) have=false;
      continue;
    }
    missed=0;
    good++;
    int bin=(int)((angle+PI)*12.0f/TWO_PI_F);
    if(bin<0) bin=0;
    if(bin>11) bin=11;
    bins|=(uint16_t)(1U<<bin);
    if(have) {
      float step=wrapAngle(angle-prev);
      if(fabsf(step)>2.8f) largeSteps++;
      net+=step; travel+=fabsf(step); steps++;
    }
    prev=angle;have=true;
  }
  int coverage=0;
  for(int i=0;i<12;i++) if(bins&(1U<<i)) coverage++;
  float coherence=travel>0?fabsf(net)/travel:0;
  Serial.printf("CAL phase: turns:%.2f coherence:%.2f coverage:%d/12 good:%d/%d jumps:%d\n",
                net/TWO_PI_F,coherence,coverage,good,N,largeSteps);
  if(good<0.75f*N || coverage<9 || steps<0.70f*N || largeSteps>steps/20 ||
     fabsf(net)<MIN_CAL_TURNS*TWO_PI_F || coherence<MIN_CAL_COHERENCE) {
    Serial.println("CAL REJECT: not enough reliable forward rotation; rate monitor remains active");
    return false;
  }

  // Choose positive indicated rotation for normal forward calibration flow.
  if(net<0) out.v=out.v*(-1.0f);
  return true;
}

char strongestAxis(const Vec& a) {
  if(a.x>=a.y && a.x>=a.z) return 'X';
  if(a.y>=a.z) return 'Y';
  return 'Z';
}

void resetFlowTracking() {
  flowReady=false;flowMeasured=false;flowAt=0;flowDeg=0;currentGpm=0;
}
void saveMeter(bool force) {
  uint32_t now=millis();
  if(!prefsOK || (!force && now-lastSave<SAVE_INTERVAL_MS))return;
  lastSave=now;
  if(!force && fabs(meter.totalGal-savedTotal)<0.0005 && meter.sinceUtc==savedSince)return;
  if(prefs.putBytes("meter2",&meter,sizeof(meter))==sizeof(meter)){
    savedTotal=meter.totalGal;savedSince=meter.sinceUtc;
  }
}
void serviceStartDate() {
  if(!sincePending)return;
  time_t t=time(nullptr);
  if(t<1700000000)return;
  meter.sinceUtc=(uint32_t)t-(millis()-sincePendingMs)/1000;
  sincePending=false;
  saveMeter(true);
}
void resetTotal() {
  meter.totalGal=0;meter.sinceUtc=0;
  sincePendingMs=millis();sincePending=true;
  serviceStartDate();saveMeter(true);
}
void updateFlow(uint32_t now,double degrees) {
  if(!flowReady) {
    flowReady=true;flowAt=now;flowDeg=degrees;return;
  }
  uint32_t dt=now-flowAt;
  if(dt<FLOW_INTERVAL_MS)return;
  double delta=degrees-flowDeg;
  flowDeg=degrees;flowAt=now;flowMeasured=true;
  currentGpm=(float)fmax(0.0,delta*60000.0/(dt*DEGREES_PER_GALLON));
}
// History is deliberately separate from the NVS total and calibration.
uint32_t recordCheck(const DiskRecord& r) {
  uint32_t h=2166136261UL;
  const uint8_t* p=(const uint8_t*)&r;
  for(size_t i=0;i<offsetof(DiskRecord,check);i++)h=(h^p[i])*16777619UL;
  return h;
}
bool dataPresent(const MinuteData& d) {return d.gal!=NO_VOLUME || d.rate!=NO_RATE;}
uint16_t encodeRate(float v) {
  if(!isfinite(v) || v<0)return NO_RATE;
  return (uint16_t)fminf(32766.0f,roundf(v*500.0f));
}
void clearRing() {
  ringStarted=false;ringEnd=0;
  for(int i=0;i<logCapacity;i++){minuteLog[i]=MISSING;coverageLog[i]=COVERAGE_UNKNOWN;}
}
void putMinute(uint32_t minute, const MinuteData& d,uint32_t coverage) {
  uint32_t group=minute/10;
  WeekBin& w=weekLog[group%WEEK_POINTS];
  if(w.key!=group+1){w={};w.key=group+1;}
  if(coverage!=COVERAGE_UNKNOWN){w.covCount++;w.flowCovSum+=flowCoverage(coverage);w.fieldCovSum+=fieldCoverage(coverage);}
  if(d.gal!=NO_VOLUME){
    w.gal+=d.gal;w.nf++;
    if(d.peak!=NO_RATE){if(d.peak&PARTIAL_RATE)w.flags|=1;uint16_t peak=d.peak&RATE_MASK;if(peak>w.peak)w.peak=peak;}
  }
  if(d.rate!=NO_RATE){w.rateSum+=d.rate&RATE_MASK;w.nr++;if(d.rate&PARTIAL_RATE)w.flags|=2;}
  if(!ringStarted){ringEnd=minute;ringStarted=true;}
  if(minute>ringEnd) {
    uint32_t gap=minute-ringEnd;
    if(gap>=(uint32_t)logCapacity)clearRing();
    else for(uint32_t j=1;j<=gap;j++){uint32_t idx=(ringEnd+j)%logCapacity;minuteLog[idx]=MISSING;coverageLog[idx]=COVERAGE_UNKNOWN;}
    ringEnd=minute;ringStarted=true;
  }
  if(ringEnd-minute<(uint32_t)logCapacity){minuteLog[minute%logCapacity]=d;coverageLog[minute%logCapacity]=coverage;}
}
MinuteData getMinute(uint32_t minute) {
  if(!logCapacity || !ringStarted || minute>ringEnd || ringEnd-minute>=(uint32_t)logCapacity)return MISSING;
  return minuteLog[minute%logCapacity];
}
uint32_t getCoverage(uint32_t minute){
  if(!ringStarted||minute>ringEnd||ringEnd-minute>=(uint32_t)logCapacity)return COVERAGE_UNKNOWN;
  return coverageLog[minute%logCapacity];
}
void historyPath(char* path,size_t len,uint32_t day) {
  snprintf(path,len,"/wm7_%lu.bin",(unsigned long)day);
}
bool blankHistoryPartition() {
  // Never format existing or damaged user data automatically.
  const esp_partition_t* p=esp_partition_find_first(ESP_PARTITION_TYPE_DATA,ESP_PARTITION_SUBTYPE_DATA_SPIFFS,"spiffs");
  if(!p)return false;
  uint8_t buf[512];
  for(size_t off=0;off<p->size;off+=sizeof(buf)) {
    size_t n=p->size-off<sizeof(buf)?p->size-off:sizeof(buf);
    if(esp_partition_read(p,off,buf,n)!=ESP_OK)return false;
    for(size_t i=0;i<n;i++)if(buf[i]!=0xFF)return false;
    if((off%16384)==0)delay(1);
  }
  return true;
}
uint32_t diagCheck(const DiagDiskRecord& r) {
  uint32_t h=2166136261UL;
  const uint8_t* p=(const uint8_t*)&r;
  for(size_t i=0;i<offsetof(DiagDiskRecord,check);i++)h=(h^p[i])*16777619UL;
  return h;
}
bool diagPresent(const DiagData& d){return d.temp10!=NO_TEMP || d.minR!=NO_RADIUS;}
void clearDiagRing(){
  diagRingStarted=false;diagRingEnd=0;
  for(int i=0;i<DIAG_GROUPS;i++)diagLog[i]=DIAG_MISSING;
}
void clearDiag(){
  clearDiagRing();diagAccum={};diagLatestCommitted=0;
}
void putDiag(uint32_t group,const DiagData& d){
  if(!diagRingStarted){diagRingEnd=group;diagRingStarted=true;}
  if(group>diagRingEnd){
    uint32_t gap=group-diagRingEnd;
    if(gap>=(uint32_t)DIAG_GROUPS)clearDiagRing();
    else for(uint32_t j=1;j<=gap;j++)diagLog[(diagRingEnd+j)%DIAG_GROUPS]=DIAG_MISSING;
    diagRingEnd=group;diagRingStarted=true;
  }
  if(group<=diagRingEnd && diagRingEnd-group<(uint32_t)DIAG_GROUPS)diagLog[group%DIAG_GROUPS]=d;
}
DiagData getDiag(uint32_t group){
  if(!diagRingStarted || group>diagRingEnd || diagRingEnd-group>=(uint32_t)DIAG_GROUPS)return DIAG_MISSING;
  return diagLog[group%DIAG_GROUPS];
}
void diagPath(char* path,size_t len,uint32_t day){snprintf(path,len,"/wmd1_%lu.bin",(unsigned long)day);}
void pruneDiag(uint32_t today){
  if(!diagDiskDays || lastDiagPrune==today)return;
  File root=LittleFS.open("/");if(!root)return;
  char names[24][32];int count=0;File f=root.openNextFile();
  while(f){
    const char* name=f.name();if(name&&name[0]=='/')name++;
    unsigned long day=0;char extra=0;
    if(!f.isDirectory() && name && sscanf(name,"wmd1_%lu.bin%c",&day,&extra)==1 &&
       day>0 && day+(uint32_t)diagDiskDays<=today && count<24){
      char exact[32];snprintf(exact,sizeof(exact),"wmd1_%lu.bin",day);
      if(strcmp(name,exact)==0)diagPath(names[count++],sizeof(names[0]),(uint32_t)day);
    }
    f.close();f=root.openNextFile();
  }
  root.close();
  for(int i=0;i<count;i++)if(!LittleFS.remove(names[i]))diagWriteError=true;
  if(count<24)lastDiagPrune=today;
}
void restoreDiag(uint32_t nowGroup){
  if(!diagDiskDays)return;
  uint32_t today=nowGroup/288;
  pruneDiag(today);
  for(int age=diagDiskDays-1;age>=0;age--){
    uint32_t day=today-age;char path[32];diagPath(path,sizeof(path),day);
    File f=LittleFS.open(path,FILE_READ);if(!f)continue;
    DiagDiskRecord chunk[32];
    while(f.available()){
      size_t n=f.read((uint8_t*)chunk,sizeof(chunk));if(!n)break;
      for(size_t i=0;i<n/sizeof(DiagDiskRecord);i++){
        const DiagDiskRecord& r=chunk[i];
        if(r.check!=diagCheck(r) || r.group/288!=day || r.group>=nowGroup ||
           nowGroup-r.group>(uint32_t)DIAG_GROUPS || r.group<=diagLatestCommitted || !diagPresent(r.data))continue;
        putDiag(r.group,r.data);diagLatestCommitted=r.group;
      }
      delay(1);
    }
    f.close();
  }
}
void flushDiagnostic(bool force){
  if(!diagDiskDays || !clockSynced || !diagPendingCount)return;
  uint32_t now=millis();
  // A completed five-minute bin is already a batch. Retry disk errors
  // at most once a minute, rather than blocking the sampling loop.
  if(!force && diagWriteError && now-lastDiagFlush<60000UL)return;
  lastDiagFlush=now;
  int done=0;
  while(done<diagPendingCount){
    uint32_t day=diagPending[done].group/288;
    pruneDiag(day);char path[32];diagPath(path,sizeof(path),day);
    File f=LittleFS.open(path,FILE_APPEND);if(!f){diagWriteError=true;break;}
    size_t remain=f.size()%sizeof(DiagDiskRecord);
    if(remain){
      uint8_t pad[sizeof(DiagDiskRecord)]={};size_t n=sizeof(DiagDiskRecord)-remain;
      if(f.write(pad,n)!=n){f.close();diagWriteError=true;break;}
    }
    int next=done;
    while(next<diagPendingCount && diagPending[next].group/288==day){
      if(f.write((const uint8_t*)&diagPending[next],sizeof(DiagDiskRecord))!=sizeof(DiagDiskRecord))break;
      next++;
    }
    f.flush();f.close();
    if(next==done){diagWriteError=true;break;}
    done=next;
    if(done<diagPendingCount && diagPending[done].group/288==day){diagWriteError=true;break;}
  }
  if(done){memmove(diagPending,diagPending+done,(diagPendingCount-done)*sizeof(DiagDiskRecord));diagPendingCount-=done;}
  if(!diagPendingCount)diagWriteError=false;
}
uint16_t encodeDiagRadius(float r){
  if(!isfinite(r)||r<0)return NO_RADIUS;
  return (uint16_t)fminf(65534.0f,roundf(r*1000.0f));
}
void completeDiag(){
  if(!diagAccum.group || diagAccum.group<=diagLatestCommitted)return;
  DiagData d=DIAG_MISSING;
  if(diagAccum.count)d.temp10=(int16_t)lround(diagAccum.tempSum/diagAccum.count*10.0);
  if(diagAccum.hasRadius){d.minR=encodeDiagRadius(diagAccum.minR);d.maxR=encodeDiagRadius(diagAccum.maxR);}
  putDiag(diagAccum.group,d);diagLatestCommitted=diagAccum.group;
  if(diagDiskDays && clockSynced && diagPresent(d)){
    if(diagPendingCount==4)flushDiagnostic(true);
    if(diagPendingCount==4){memmove(diagPending,diagPending+1,3*sizeof(DiagDiskRecord));diagPendingCount=3;diagWriteError=true;}
    DiagDiskRecord r={diagAccum.group,d,0,0};r.check=diagCheck(r);diagPending[diagPendingCount++]=r;
  }
}
void recordDiagnostic(bool sampleOK){
  uint32_t group;
  if(clockSynced){time_t t=time(nullptr);if(t<1700000000)return;group=(uint32_t)(t/300);}
  else group=(uint32_t)(esp_timer_get_time()/300000000ULL)+1;
  if(diagAccum.group!=group){completeDiag();diagAccum={};diagAccum.group=group;}
  if(!sampleOK)return;
  if(isfinite(sensorTempC)){diagAccum.tempSum+=sensorTempC;diagAccum.count++;}
  if(isfinite(diagRadiusSample)){
    if(!diagAccum.hasRadius){diagAccum.minR=diagAccum.maxR=diagRadiusSample;diagAccum.hasRadius=true;}
    else{diagAccum.minR=fminf(diagAccum.minR,diagRadiusSample);diagAccum.maxR=fmaxf(diagAccum.maxR,diagRadiusSample);}
  }
}
void sendDiagnosticHistory(){
  int range=server.arg("range").toInt();if(range!=60 && range!=WEEK_MINUTES)range=DAY_MINUTES;
  int step=range==WEEK_MINUTES?2:1,points=range/(step*5);
  uint32_t nowGroup=clockSynced?(uint32_t)(time(nullptr)/300):(uint32_t)(esp_timer_get_time()/300000000ULL)+1;
  uint32_t end=(nowGroup/step)*step;if(end>=(uint32_t)step)end-=step;else end=0;
  String json;if(!json.reserve(points*24+512)){server.send(503,"text/plain","History memory busy");return;}
  json="{\"range\":";json+=String(range);json+=",\"step\":";json+=String(step*300);
  json+=",\"end\":";json+=String(end*300UL);json+=",\"utc\":";json+=clockSynced?"true":"false";
  json+=",\"storage\":\"";
  if(!diagDiskDays)json+="Diagnostic RAM only";
  else if(diagWriteError)json+="Diagnostic flash write problem; recent readings in RAM";
  else if(diagDiskDays==8)json+="7-day diagnostic flash storage";
  else json+="At least 24h diagnostic flash storage; longer history limited";
  json+="\",\"values\":[";
  for(int i=points-1;i>=0;i--){
    if(i!=points-1)json+=",";
    uint32_t offset=(uint32_t)i*step;if(offset>end){json+="null";continue;}
    uint32_t first=end-offset;int nt=0,sumT=0,nr=0;
    uint16_t lo=NO_RADIUS,hi=0;
    for(int j=0;j<step;j++){
      DiagData d=getDiag(first+j);
      if(d.temp10!=NO_TEMP){sumT+=d.temp10;nt++;}
      if(d.minR!=NO_RADIUS){if(d.minR<lo)lo=d.minR;if(d.maxR>hi)hi=d.maxR;nr++;}
    }
    if(!nt&&!nr){json+="null";continue;}
    char temp[16],low[16],high[16],buf[80];
    if(nt)snprintf(temp,sizeof(temp),"%d",(int)lround((double)sumT/nt));else strcpy(temp,"null");
    if(nr){snprintf(low,sizeof(low),"%u",(unsigned)lo);snprintf(high,sizeof(high),"%u",(unsigned)hi);}
    else{strcpy(low,"null");strcpy(high,"null");}
    snprintf(buf,sizeof(buf),"[%s,%s,%s,%d,%d]",temp,low,high,nt,nr);json+=buf;
  }
  json+="]}";server.sendHeader("Cache-Control","no-store");server.send(200,"application/json",json);
}

void initHistory() {
  // Keep one day of individual minutes and one week of 10-minute
  // rollups in RAM (about 36 KB combined). Save every valid minute to disk.
  clearRing();clearDiag();
  fsMounted=LittleFS.begin(false);
  if(!fsMounted && blankHistoryPartition())fsMounted=LittleFS.begin(true);
  if(fsMounted) {
    size_t bytes=LittleFS.totalBytes();
    diskDays=bytes>=256UL*1024?8:bytes>=96UL*1024?2:0;
    // Do not reduce water-history retention to make room for diagnostics.
    diagDiskDays=diskDays==8&&bytes>=320UL*1024?8:diskDays?2:0;

    Serial.printf("History: RAM %d individual minutes plus 7-day rollups, flash %lu bytes, days %d\n",logCapacity,(unsigned long)bytes,diskDays);
  } else Serial.println("History: filesystem unavailable; RAM only (no existing data formatted).");
}
void pruneHistory(uint32_t currentDay) {
  if(!diskDays || lastPrunedDay==currentDay)return;
  File root=LittleFS.open("/");
  if(!root)return;
  // Remove only this firmware's old, date-named history files.
  // Collect a few names, close the directory, then remove.
  char names[24][32];int count=0;
  File f=root.openNextFile();
  while(f) {
    const char* name=f.name();
    if(name && name[0]=='/')name++;
    unsigned long day=0;char extra=0;
    if(!f.isDirectory() && name && sscanf(name,"wm7_%lu.bin%c",&day,&extra)==1 &&
       day>0 && day+(uint32_t)diskDays<=currentDay && count<24) {
      char exact[32];snprintf(exact,sizeof(exact),"wm7_%lu.bin",day);
      if(strcmp(name,exact)==0)historyPath(names[count++],sizeof(names[0]),day);
    }
    f.close();f=root.openNextFile();
  }
  root.close();
  for(int i=0;i<count;i++)if(!LittleFS.remove(names[i]))fsWriteError=true;
  if(count<24)lastPrunedDay=currentDay;
}
void restoreHistory(uint32_t nowMinute) {
  if(!diskDays)return;
  const uint32_t today=nowMinute/DAY_MINUTES;
  pruneHistory(today);
  for(int age=diskDays-1;age>=0;age--) {
    uint32_t day=today-age;
    char path[32];historyPath(path,sizeof(path),day);
    File f=LittleFS.open(path,FILE_READ);
    if(!f)continue;
    DiskRecord chunk[32];
    while(f.available()) {
      size_t n=f.read((uint8_t*)chunk,sizeof(chunk));
      if(!n)break;
      for(size_t i=0;i<n/sizeof(DiskRecord);i++) {
        const DiskRecord& r=chunk[i];
        uint32_t minute,coverage;
        if(r.check!=recordCheck(r)||!decodeCoveredMinute(r.minute,day,minute,coverage)||minute>=nowMinute||
           nowMinute-minute>(uint32_t)WEEK_MINUTES||minute<=latestCommitted||
           (!dataPresent(r.data)&&coverage==COVERAGE_UNKNOWN))continue;
        putMinute(minute,r.data,coverage);
        if(minute>latestCommitted)latestCommitted=minute;
      }
      delay(1);
    }
    f.close();
  }
}
void serviceHistoryClock() {
  if(clockSynced)return;
  time_t t=time(nullptr);
  if(t<1700000000)return;
  clockSynced=true;
  // Uptime-only timestamps cannot be mixed with UTC records.
  clearRing();memset(weekLog,0,sizeof(weekLog));accum={};lastHistoryMs=0;latestCommitted=0;
  restoreHistory((uint32_t)(t/60));
  clearDiag();restoreDiag((uint32_t)(t/300));
  lastHistoryFlush=millis();
}
void flushHistory(bool force) {
  if(!diskDays || !clockSynced || !pendingCount)return;
  uint32_t now=millis();
  if(!force && now-lastHistoryFlush<(fsWriteError?60000UL:SAVE_INTERVAL_MS) && (fsWriteError || pendingCount<5))return;
  lastHistoryFlush=now;
  // Each file is append-only for one UTC day. A checksum and aligned
  // records let restoration reject a torn write after power loss.
  int done=0;
  while(done<pendingCount) {
    uint32_t day=pending[done].minute/DAY_MINUTES;
    pruneHistory(day);
    char path[32];historyPath(path,sizeof(path),day);
    File f=LittleFS.open(path,FILE_APPEND);
    if(!f){fsWriteError=true;break;}
    size_t remain=f.size()%sizeof(DiskRecord);
    if(remain) {
      uint8_t pad[sizeof(DiskRecord)]={};
      size_t n=sizeof(DiskRecord)-remain;
      if(f.write(pad,n)!=n){f.close();fsWriteError=true;break;}
    }
    int next=done;
    while(next<pendingCount && pending[next].minute/DAY_MINUTES==day) {
      const PendingMinute& p=pending[next];
      DiskRecord r={encodeCoveredMinute(p.minute,p.coverage),p.data,0};r.check=recordCheck(r);
      if(f.write((const uint8_t*)&r,sizeof(r))!=sizeof(r))break;
      next++;
    }
    f.flush();f.close();
    if(next==done){fsWriteError=true;break;}
    done=next;
    if(done<pendingCount && pending[done].minute/DAY_MINUTES==day){fsWriteError=true;break;}
  }
  if(done) {
    memmove(pending,pending+done,(pendingCount-done)*sizeof(PendingMinute));
    pendingCount-=done;
  }
  if(!pendingCount)fsWriteError=false;
}
void completeMinute() {
  if(!accum.count || accum.minute<=latestCommitted)return;
  MinuteData d=MISSING;
  const uint16_t fc=coveragePermille(accum.angleGoodMs),rc=coveragePermille(accum.rateGoodMs);
  const uint32_t coverage=packCoverage(fc,rc);
  // Only flag measured data below 99% coverage, not every missed sample.
  // Continue to reject minutes below 90%; never extrapolate gallons.
  if(fc>=COVERAGE_MIN) {
    double ug=accum.degrees/DEGREES_PER_GALLON*1000000.0;
    if(isfinite(ug) && ug>INT32_MIN && ug<=INT32_MAX) {
      d.gal=(int32_t)llround(ug);d.peak=encodeRate(accum.peak);
      if(d.peak!=NO_RATE && fc<COVERAGE_NORMAL)d.peak|=PARTIAL_RATE;
    }
  }
  if(rc>=COVERAGE_MIN && accum.rateCount){
    d.rate=encodeRate(accum.rateSum/accum.rateCount);
    if(d.rate!=NO_RATE && rc<COVERAGE_NORMAL)d.rate|=PARTIAL_RATE;
  }
  putMinute(accum.minute,d,coverage);latestCommitted=accum.minute;
  if(diskDays && clockSynced) {
    if(pendingCount==10){flushHistory(true);}
    if(pendingCount==10) {
      // Keep recent measurements in RAM even after a full/unwritable FS.
      memmove(pending,pending+1,9*sizeof(PendingMinute));pendingCount=9;fsWriteError=true;
    }
    pending[pendingCount++]={accum.minute,d,coverage};
  }
}
void recordHistory(bool sampleOK) {
  uint64_t ms=esp_timer_get_time()/1000ULL,historyMs=ms+60000ULL;
  if(clockSynced) {
    timeval tv;gettimeofday(&tv,nullptr);
    if(tv.tv_sec>=1700000000)historyMs=(uint64_t)tv.tv_sec*1000ULL+tv.tv_usec/1000;
    else return;
  }
  uint32_t minute=historyMs/60000ULL;
  uint16_t pos=historyMs%60000ULL;
  const bool newMinute=accum.minute!=minute;
  if(newMinute) {
    completeMinute();accum={};accum.minute=minute;accum.firstMs=pos;
  }
  bool continuous=lastHistoryMs && ms-lastHistoryMs<=100;
  bool good=sampleOK && sensorReady && millis()-lastGood<=100;
  if(accum.count && pos<accum.lastMs){accum.angleBad=true;accum.rateBad=true;}
  if(!continuous || !good || !calibrated || !angleValid)accum.angleBad=true;
  if(!continuous || !good || used!=N)accum.rateBad=true;
  if(continuous && good){
    uint32_t dt=(uint32_t)(ms-lastHistoryMs);
    if(newMinute && dt>pos)dt=pos;
    if(calibrated && angleValid)accum.angleGoodMs+=dt;
    if(used==N)accum.rateGoodMs+=dt;
  }
  accum.lastMs=pos;accum.count++;accum.degrees+=historyStep;
  if(flowMeasured && good && angleValid)accum.peak=fmaxf(accum.peak,currentGpm);
  if(good && used==N){accum.rateSum+=vectorRate;accum.rateCount++;}
  lastHistoryMs=ms;
}
void sendHistory() {
  int range=server.arg("range").toInt();
  if(range!=60 && range!=WEEK_MINUTES)range=DAY_MINUTES;
  int step=range==WEEK_MINUTES?10:1, points=range/step;
  uint32_t nowMinute=clockSynced?(uint32_t)(time(nullptr)/60):(uint32_t)(esp_timer_get_time()/60000000ULL)+1;
  // Last *completed* group; leave ongoing events to live GPM.
  uint32_t end=(nowMinute/step)*step;
  if(end>=(uint32_t)step)end-=step;else end=0;
  // A full 1440-minute JSON reservation was ~70 KB contiguous heap.
  // Serve optional bounded pages, keeping the same minute/time anchor.
  int start=0,count=points;
  if(server.hasArg("start") || server.hasArg("count")){
    start=server.arg("start").toInt();count=server.arg("count").toInt();
    if(start<0 || start>=points || count<1 || count>180 || count>points-start){
      server.send(400,"text/plain","Invalid history page");return;
    }
    if(server.hasArg("anchor")){
      long anchor=server.arg("anchor").toInt();
      if(anchor<0 || (uint32_t)anchor>end || end-(uint32_t)anchor>5 ||
         (uint32_t)anchor%step!=0 ||
         !server.hasArg("utc") || server.arg("utc")!=(clockSynced?"1":"0")){
        server.send(409,"text/plain","History clock changed; retry");return;
      }
      end=(uint32_t)anchor;
    }
  }
  String json;
  if(!json.reserve(count*48+512)){server.send(503,"text/plain","History memory busy");return;}
  json="{\"range\":";json+=String(range);json+=",\"step\":";json+=String(step*60);
  json+=",\"end\":";json+=String(end*60UL);
  json+=",\"start\":";json+=String(start);
  json+=",\"points\":";json+=String(points);
  json+=",\"utc\":";json+=clockSynced?"true":"false";
  json+=",\"storage\":\"";
  if(!diskDays)json+="RAM only (filesystem unavailable or too small)";
  else if(fsWriteError)json+="Flash write problem; recent readings in RAM";
  else if(diskDays==8)json+="7-day flash storage";
  else json+="Small partition: at least 24h flash storage; longer history limited";
  json+="\",\"values\":[";
  for(int i=points-1-start;i>=points-start-count;--i) {
    if(i!=points-1-start)json+=",";
    uint32_t offset=(uint32_t)i*step;
    if(offset>end){json+="null";continue;}
    uint32_t first=end-offset;
    int64_t total=0;uint32_t rateSum=0;uint16_t peak=0;int nf=0,nr=0,flags=0,covCount=0,fc=0,rc=0;
    if(step==10) {
      uint32_t group=first/10;
      const WeekBin& w=weekLog[group%WEEK_POINTS];
      if(w.key==group+1){total=w.gal;rateSum=w.rateSum;peak=w.peak;nf=w.nf;nr=w.nr;flags=w.flags;covCount=w.covCount;if(covCount){fc=w.flowCovSum/covCount;rc=w.fieldCovSum/covCount;}}
    } else {
      MinuteData d=getMinute(first);
      uint32_t cov=getCoverage(first);if(cov!=COVERAGE_UNKNOWN){covCount=1;fc=flowCoverage(cov);rc=fieldCoverage(cov);}
      if(d.gal!=NO_VOLUME){total=d.gal;nf=1;if(d.peak!=NO_RATE){peak=d.peak&RATE_MASK;if(d.peak&PARTIAL_RATE)flags|=1;}}
      if(d.rate!=NO_RATE){rateSum=d.rate&RATE_MASK;nr=1;if(d.rate&PARTIAL_RATE)flags|=2;}
    }
    if(!nf&&!nr&&!covCount){json+="null";continue;}
    // For fully known 10-minute groups use aggregate coverage, while
    // retaining flags for any omitted flow/field minute.
    if(covCount==step){
      flags=(nf<step||fc<COVERAGE_NORMAL?1:0)|(nr<step||rc<COVERAGE_NORMAL?2:0);
    }
    char buf[96];
    snprintf(buf,sizeof(buf),"[%lld,%u,%lu,%d,%d,%d,%d,%d,%d]",(long long)total,(unsigned)peak*2U,(unsigned long)(nr?rateSum*2UL/nr:0),nf,nr,flags,fc,rc,covCount);
    json+=buf;
  }
  json+="]}";
  server.sendHeader("Cache-Control","no-store");server.send(200,"application/json",json);
}
void resetRadiusDiagnostics(){
  radiusMinSeen=INFINITY;radiusMaxSeen=-INFINITY;diagRadiusSample=NAN;
  radiusRejects=radiusLowRejects=radiusHighRejects=radiusInvalidRejects=phaseJumpRejects=0;
  lastRejectReason=0;lastRejectRadius=lastRejectTemp=NAN;
  lastRejectUtc=lastRejectUptime=0;
  bridgedTimingGaps=rejectedTimingGaps=0;lastPhaseAt=0;lastPhaseSpeed=NAN;
}
void noteRadius(bool accepted){
  diagRadiusSample=angleRadius;
  if(isfinite(angleRadius)){
    radiusMinSeen=fminf(radiusMinSeen,angleRadius);
    radiusMaxSeen=fmaxf(radiusMaxSeen,angleRadius);
  }
  // Existing diagnostic counters now describe warnings, not radius rejections.
  if(accepted && angleRadius>=RADIUS_MIN && angleRadius<=RADIUS_MAX)return;
  radiusRejects++;
  if(!accepted){radiusInvalidRejects++;lastRejectReason=3;}
  else if(angleRadius<RADIUS_MIN){radiusLowRejects++;lastRejectReason=1;}
  else {radiusHighRejects++;lastRejectReason=2;}
  lastRejectRadius=angleRadius;lastRejectTemp=sensorTempC;
  time_t t=time(nullptr);
  lastRejectUtc=t>=1700000000?(uint32_t)t:0;
  lastRejectUptime=(uint32_t)(esp_timer_get_time()/1000000ULL);
}
void installCalibration(const Calibration& c) {
  cal=c;
  adaptiveState=0;adaptiveChecks=adaptiveUpdates=adaptiveDeclines=0;
  lastAdaptiveCheck=millis();lastAdaptiveUpdate=0;adaptiveOldRms=adaptiveNewRms=NAN;
  resetRadiusDiagnostics();
  calibrated=true; refreshPending=false;
  angleValid=false;angleTracking=false;netDegrees=0;trackingGaps=0;measurementEpoch++;resetFlowTracking();
  bool saved=USE_SAVED_CALIBRATION && prefsOK && prefs.putBytes("pcaTherm",&cal,sizeof(cal))==sizeof(cal);
  Serial.printf("CAL OK; NVS saved:%s; spans X:%.3f Y:%.3f Z:%.3f uT; strongest:%c\n",
                saved?"YES":"NO",span.x,span.y,span.z,strongestAxis(span));
  Serial.printf("Center:%.4f %.4f %.4f; U:%.4f %.4f %.4f; V:%.4f %.4f %.4f; amplitudes:%.3f %.3f uT\n",
                cal.center.x,cal.center.y,cal.center.z,cal.u.x,cal.u.y,cal.u.z,
                cal.v.x,cal.v.y,cal.v.z,cal.ampU,cal.ampV);
}

// The endpoint angle is usable after a short pause only when the previous
// motion was slow and tracking was valid. Never integrate across a known
// sensor failure or a compensation/recalibration boundary.
bool canBridgeTimingGap(uint32_t gap) {
  return gap>NORMAL_ANGLE_GAP_MS && gap<=SLOW_ANGLE_GAP_MS &&
    angleTracking && angleValid && flowMeasured && currentGpm<=BRIDGE_MAX_GPM &&
    isfinite(lastPhaseSpeed) && lastPhaseSpeed<=BRIDGE_MAX_SPEED;
}
void invalidateAngle() {
  if(angleTracking) trackingGaps++;
  resetFlowTracking();
  angleValid=false; angleTracking=false;lastPhaseAt=0;lastPhaseSpeed=NAN;pendingTimingBridge=false;
}

void updateAngle() {
  if(!calibrated || !offsetValid) return;
  float phase;
  bool projected=projectAngle(cal,field,phase,angleRadius);
  noteRadius(projected);
  if(!projected) {
    invalidateAngle();
    return;
  }
  uint32_t phaseAt=millis();
  if(!angleTracking) {
    rawAngle=displayAngle=phase; angleTracking=true;lastPhaseSpeed=NAN;
  } else {
    float delta=wrapAngle(phase-rawAngle);
    // Keep all measured finite phase steps. Near-half-turn steps are flagged
    // for diagnosis, but no longer discarded solely because of their size.
    if(fabsf(delta)>2.8f) phaseJumpRejects++;
    double step=delta*180.0/PI;
    if(pendingTimingBridge && fabs(step)>BRIDGE_MAX_STEP){
      rejectedTimingGaps++;invalidateAngle();return;
    }
    if(pendingTimingBridge)bridgedTimingGaps++;
    uint32_t dt=phaseAt-lastPhaseAt;
    if(lastPhaseAt && dt)lastPhaseSpeed=(float)(fabs(step)*1000.0/dt);
    netDegrees+=step; // signed diagnostic displacement
    historyStep+=step;
    meter.totalGal+=step/DEGREES_PER_GALLON; // signed net consumption, including reverse rocking
    rawAngle=phase;
    displayAngle=wrapAngle(displayAngle+0.40f*wrapAngle(phase-displayAngle));
  }
  angleValid=true;lastPhaseAt=phaseAt;pendingTimingBridge=false;
  updateFlow(phaseAt,netDegrees);
}


// Candidate validation only: these checks never discard live phase samples.
struct AdaptiveQuality {
  float rms;
  int outsideNormal,outsideWide;
  bool finite;
};
struct AdaptiveQuality radiusQuality(const struct Calibration& c,int begin,int end);
bool adaptiveForwardMotion(const struct Calibration& c);
struct AdaptiveQuality radiusQuality(const struct Calibration& c,int begin,int end) {
  AdaptiveQuality q={0,0,0,true};
  double sq=0;
  for(int i=begin;i<end;i++){
    float a,r;
    bool ok=projectAngle(c,ordered(i).field,a,r);
    if(!isfinite(r)){q.finite=false;return q;}
    // r==0 is a bad fit, but still contributes to the radial error metric.
    (void)ok;
    double er=(double)r-1.0;
    sq+=er*er;
    if(r<ADAPT_NORMAL_LOW || r>ADAPT_NORMAL_HIGH)q.outsideNormal++;
    if(r<ADAPT_WIDE_LOW || r>ADAPT_WIDE_HIGH)q.outsideWide++;
  }
  q.rms=sqrt(sq/(end-begin));
  q.finite=isfinite(q.rms);
  return q;
}
// Require forward, sustained motion in EVERY quarter of the raw sample window.
// This independent candidate-phase test prevents a distorted old calibration
// from falsely authorizing adaptation on stationary, rocking or slow motion.
bool adaptiveForwardMotion(const struct Calibration& c) {
  for(int group=0;group<4;group++){
    int first=group*(N-1)/4, end=(group+1)*(N-1)/4;
    float previous,r;
    if(!projectAngle(c,ordered(first).field,previous,r))return false;
    double net=0,travel=0;
    for(int i=first+1;i<=end;i++){
      uint32_t dt=ordered(i).t-ordered(i-1).t;
      if(!dt || dt>NORMAL_ANGLE_GAP_MS)return false;
      float angle;
      if(!projectAngle(c,ordered(i).field,angle,r))return false;
      float step=wrapAngle(angle-previous);
      if(fabsf(step)>2.8f)return false; // do not learn from ambiguous phase
      net+=step;travel+=fabsf(step);previous=angle;
    }
    uint32_t elapsed=ordered(end).t-ordered(first).t;
    if(!elapsed || travel<=0 || net/travel<0.85)return false;
    double gpm=net*180.0/PI*60000.0/(elapsed*DEGREES_PER_GALLON);
    if(gpm<ADAPT_MIN_GPM)return false;
  }
  return true;
}
void serviceAdaptiveCalibration(uint32_t now) {
  if(!calibrated || refreshPending || !offsetValid || used!=N || !angleValid){adaptiveState=0;return;}
  // Do not require offsetPending()==false: a pending thermal check may only
  // run after the meter stops, whereas adaptive fitting needs moving water.
  if(!flowMeasured || currentGpm<ADAPT_MIN_GPM){adaptiveState=1;return;}
  if(now-lastAdaptiveCheck<ADAPT_CHECK_MS)return;
  if(adaptiveUpdates && now-lastAdaptiveUpdate<ADAPT_COOLDOWN_MS)return;
  lastAdaptiveCheck=now;
  AdaptiveQuality old=radiusQuality(cal,0,N);
  if(!old.finite){adaptiveState=5;return;}
  // Trigger only on sustained distortion: 20% outside the normal band or
  // 5% outside the wider band in the 10-second sample window.
  if(old.outsideNormal<N/5 && old.outsideWide<N/20){adaptiveState=2;return;}
  adaptiveState=3;adaptiveChecks++;
  Calibration candidate={};
  if(!fitCalibration(candidate) || !adaptiveForwardMotion(candidate)){
    adaptiveDeclines++;adaptiveState=5;return;
  }
  // Preserve the old rotation handedness; do not learn a reversed direction.
  float handed=cal.u.dot(candidate.u)*cal.v.dot(candidate.v)
              -cal.u.dot(candidate.v)*cal.v.dot(candidate.u);
  if(handed<=0.0f){adaptiveDeclines++;adaptiveState=5;return;}
  AdaptiveQuality fresh=radiusQuality(candidate,0,N);
  adaptiveOldRms=old.rms;adaptiveNewRms=fresh.rms;
  AdaptiveQuality oldA=radiusQuality(cal,0,N/2),newA=radiusQuality(candidate,0,N/2);
  AdaptiveQuality oldB=radiusQuality(cal,N/2,N),newB=radiusQuality(candidate,N/2,N);
  // Require material improvement, in both halves of the window, and a
  // reasonable absolute fit. One transient spike must not trigger a bad fit.
  if(!fresh.finite || !newA.finite || !newB.finite ||
     fresh.rms>0.30f || fresh.outsideWide>N/10 ||
     fresh.rms>old.rms*0.80f || old.rms-fresh.rms<0.03f ||
     newA.rms>oldA.rms+0.005f || newB.rms>oldB.rms+0.005f){
    adaptiveDeclines++;adaptiveState=5;return;
  }
  float newPhase,newRadius;
  if(!projectAngle(candidate,field,newPhase,newRadius)){
    adaptiveDeclines++;adaptiveState=5;return;
  }
  // updateAngle() has already integrated the current sample in the OLD
  // coordinate system. Rebase the endpoint to the SAME sample in the NEW
  // system. Do not integrate the phase difference, reset netDegrees, touch
  // gallon/history totals, or reset the one-second flow accumulator.
  cal=candidate;
  rawAngle=newPhase;
  angleRadius=newRadius;
  lastPhaseSpeed=NAN; // old phase-speed estimate is not reused for gap bridging
  adaptiveUpdates++;lastAdaptiveUpdate=now;adaptiveState=4;
  Serial.printf("ADAPT #%lu radius RMS %.3f -> %.3f; total preserved\n",
                (unsigned long)adaptiveUpdates,old.rms,fresh.rms);
}

void drawMagnet(int cx,int cy,float angle) {
  // Nearly full-height 34 x 10 pixel bar. Solid north, outlined south.
  // The corners stay within the right-hand 36 x 40 pixel area at all angles.
  float ux=cosf(angle),uy=-sinf(angle);
  float px=-uy*5.0f,py=ux*5.0f;
  int ax=lroundf(cx+px),ay=lroundf(cy+py);
  int bx=lroundf(cx-px),by=lroundf(cy-py);
  int nx1=lroundf(cx+17*ux+px),ny1=lroundf(cy+17*uy+py);
  int nx2=lroundf(cx+17*ux-px),ny2=lroundf(cy+17*uy-py);
  int sx1=lroundf(cx-17*ux+px),sy1=lroundf(cy-17*uy+py);
  int sx2=lroundf(cx-17*ux-px),sy2=lroundf(cy-17*uy-py);
  oled.drawTriangle(ax,ay,nx1,ny1,nx2,ny2);
  oled.drawTriangle(ax,ay,nx2,ny2,bx,by);
  oled.drawLine(ax,ay,sx1,sy1);
  oled.drawLine(bx,by,sx2,sy2);
  oled.drawLine(sx1,sy1,sx2,sy2);
  oled.drawLine(ax,ay,bx,by);
}

void updateDisplay() {
  uint32_t now=millis();
  // Match the web flow-validity checks. Do not display a stale flow reading.
  bool show=!otaActive && !rebootPending && sensorReady &&
            now-lastGood<=1000 && calibrated && angleValid &&
            flowMeasured && now-flowAt<2500 && isfinite(currentGpm) &&
            currentGpm>=OLED_MIN_GPM;
  if(!show) {
    if(oledAwake) {
      oled.setPowerSave(1); // SSD1306 panel off, not just a blank screen
      oledAwake=false;
    }
    return; // no OLED buffer transfers while asleep
  }

  oled.clearBuffer();
  oled.setDrawColor(1);
  char s[24];
  snprintf(s,sizeof(s),"%.1f",currentGpm);
  // Largest font that fits on the left, including two-digit GPM values.
  const uint8_t* fonts[]={u8g2_font_logisoso20_tn,u8g2_font_logisoso16_tn,
                           u8g2_font_7x13_tf,
                           u8g2_font_4x6_tf};
  int width=0;
  for(const uint8_t* font:fonts) {
    oled.setFont(font);
    width=oled.getStrWidth(s);
    if(width<=34)break;
  }
  int baseline=(40+oled.getAscent()+oled.getDescent())/2;
  oled.drawStr((34-width)/2,baseline,s);
  drawMagnet(53,19,displayAngle);
  oled.sendBuffer();
  if(!oledAwake) {
    oled.setPowerSave(0); // wake only after the fresh frame is ready
    oledAwake=true;
  }
}

void resetMeasurement() {
  netDegrees=0;trackingGaps=0;measurementEpoch++;resetFlowTracking();
}
void requestCalibration() {
  calibrated=false;refreshPending=true;angleValid=false;angleTracking=false;
  resetRadiusDiagnostics();
  resetMeasurement();used=head=0;vectorRate=peakRate=0;
  if(prefsOK) prefs.remove("pcaTherm");
  Serial.println("Calibration cleared. Run normal water flow.");
}
void sendStatus() {
  char json[2350],tempJson[24],offsetTempJson[24],radiusJson[24];
  char oldRmsJson[24],newRmsJson[24];
  if(isfinite(adaptiveOldRms))snprintf(oldRmsJson,sizeof(oldRmsJson),"%.4f",adaptiveOldRms);else strcpy(oldRmsJson,"null");
  if(isfinite(adaptiveNewRms))snprintf(newRmsJson,sizeof(newRmsJson),"%.4f",adaptiveNewRms);else strcpy(newRmsJson,"null");
  char minJson[24],maxJson[24],rejectRadiusJson[24],rejectTempJson[24];
  if(isfinite(radiusMinSeen))snprintf(minJson,sizeof(minJson),"%.4f",radiusMinSeen);else strcpy(minJson,"null");
  if(isfinite(radiusMaxSeen))snprintf(maxJson,sizeof(maxJson),"%.4f",radiusMaxSeen);else strcpy(maxJson,"null");
  if(isfinite(lastRejectRadius))snprintf(rejectRadiusJson,sizeof(rejectRadiusJson),"%.4f",lastRejectRadius);else strcpy(rejectRadiusJson,"null");
  if(isfinite(lastRejectTemp))snprintf(rejectTempJson,sizeof(rejectTempJson),"%.1f",lastRejectTemp);else strcpy(rejectTempJson,"null");
  if(isfinite(sensorTempC))snprintf(tempJson,sizeof(tempJson),"%.1f",sensorTempC);else strcpy(tempJson,"null");
  if(isfinite(offsetTempC))snprintf(offsetTempJson,sizeof(offsetTempJson),"%.1f",offsetTempC);else strcpy(offsetTempJson,"null");
  if(isfinite(angleRadius))snprintf(radiusJson,sizeof(radiusJson),"%.4f",angleRadius);else strcpy(radiusJson,"null");
  const uint32_t now=millis();
  bool sensorOK=sensorReady && now-lastGood<=1000;
  snprintf(json,sizeof(json),
    "{\"ms\":%lu,\"epoch\":%lu,\"cal\":%s,\"angleOK\":%s,\"sensorOK\":%s,\"ready\":%s,"
    "\"angle\":%.4f,\"degrees\":%.6f,\"rate\":%.5f,\"x\":%.4f,\"y\":%.4f,\"z\":%.4f,"
    "\"axis\":\"%c\",\"gaps\":%lu,\"errors\":%lu,\"idErrors\":%lu,\"statusErrors\":%lu,\"sps\":%.1f,"
    "\"flowOK\":%s,\"gpm\":%.6f,\"total\":%.7f,\"since\":%lu,"
    "\"temp\":%s,\"offsetTemp\":%s,\"offsetValid\":%s,\"offsetPending\":%s,\"offsetUpdates\":%lu,\"offsetFailures\":%lu,\"tempErrors\":%lu,"
    "\"radius\":%s,\"radiusRejects\":%lu,\"phaseJumpRejects\":%lu,\"ox\":%.4f,\"oy\":%.4f,\"oz\":%.4f,"
    "\"radiusMin\":%s,\"radiusMax\":%s,\"rejectLow\":%lu,\"rejectHigh\":%lu,\"rejectInvalid\":%lu,"
    "\"timingBridged\":%lu,\"timingRejected\":%lu,\"rejectReason\":%u,\"rejectUtc\":%lu,\"rejectUptime\":%lu,\"rejectRadius\":%s,\"rejectTemp\":%s,"
    "\"adaptiveState\":%u,\"adaptiveChecks\":%lu,\"adaptiveUpdates\":%lu,\"adaptiveDeclines\":%lu,\"adaptiveOldRms\":%s,\"adaptiveNewRms\":%s}",
    (unsigned long)now,(unsigned long)measurementEpoch,calibrated?"true":"false",
    (angleValid&&sensorOK)?"true":"false",sensorOK?"true":"false",used==N?"true":"false",
    rawAngle*180.0f/PI,netDegrees,vectorRate,field.x,field.y,field.z,strongestAxis(span),
    (unsigned long)trackingGaps,(unsigned long)(idErrors+statusErrors),(unsigned long)idErrors,(unsigned long)statusErrors,actualSps,
    (flowMeasured&&sensorOK&&angleValid&&now-flowAt<2500)? "true":"false",currentGpm,fmax(0.0,meter.totalGal),(unsigned long)meter.sinceUtc,
    tempJson,offsetTempJson,offsetValid?"true":"false",offsetPending()?"true":"false",
    (unsigned long)offsetUpdates,(unsigned long)offsetFailures,(unsigned long)tempErrors,
    radiusJson,(unsigned long)radiusRejects,(unsigned long)phaseJumpRejects,bridgeOffset.x,bridgeOffset.y,bridgeOffset.z,
    minJson,maxJson,(unsigned long)radiusLowRejects,(unsigned long)radiusHighRejects,(unsigned long)radiusInvalidRejects,
    (unsigned long)bridgedTimingGaps,(unsigned long)rejectedTimingGaps,
    (unsigned)lastRejectReason,(unsigned long)lastRejectUtc,(unsigned long)lastRejectUptime,rejectRadiusJson,rejectTempJson,
    (unsigned)adaptiveState,(unsigned long)adaptiveChecks,(unsigned long)adaptiveUpdates,(unsigned long)adaptiveDeclines,oldRmsJson,newRmsJson);
  server.sendHeader("Cache-Control","no-store");
  server.send(200,"application/json",json);
}
// Authenticate the dashboard and controls, including firmware upload.
bool requireLogin() {
  if(server.authenticate(WEB_USER,WEB_PASSWORD)) return true;
  server.requestAuthentication(BASIC_AUTH,"Water meter");
  return false;
}

const char UPDATE_PAGE[] PROGMEM=R"UPHTML(<!doctype html>
<html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>Water meter firmware update</title><style>
body{background:#09131b;color:#e6f2f4;font:16px system-ui;max-width:480px;margin:auto;padding:20px}
form{background:#11232e;border:1px solid #29414c;padding:20px;border-radius:12px}input,button{font:inherit;margin:12px 0;max-width:100%}button{padding:12px;background:#246950;color:white;border:0;border-radius:8px}a{color:#82caff}p{line-height:1.5}
</style><h1>Firmware update</h1><p><a href="/">Back to water meter</a></p>
<form method="POST" action="/update" enctype="multipart/form-data">
<label for="bin">Select the ESP32-C3 application .bin file</label><br>
<input id="bin" type="file" name="firmware" accept=".bin" required>
<p>Keep power connected. Sampling pauses during an update, and the meter restarts after success.</p>
<button type="submit">Upload firmware</button></form>
<p>Do not use the merged, bootloader or partition-table binary.</p></html>)UPHTML";

void finishUpdateRequest() {
  if(!requireLogin()) return;
  if(otaAuthorized && otaOK) {
    server.send(200,"text/html","<html><meta name='viewport' content='width=device-width'><h2>Update successful</h2><p>Restarting. Wait 15-30 seconds, then <a href='/'>open the monitor</a>.</p></html>");
    rebootPending=true;rebootAt=millis()+1500;
  } else {
    if(otaActive) Update.abort();
    server.send(500,"text/html","<html><h2>Update failed</h2><p>Check that the file is the ESP32-C3 application binary and the board has an OTA partition. <a href='/update'>Try again</a>.</p></html>");
  }
  otaActive=false;otaAuthorized=false;otaOK=false;
}
void handleFirmwareUpload() {
  HTTPUpload& upload=server.upload();
  if(upload.status==UPLOAD_FILE_START) {
    otaAuthorized=server.authenticate(WEB_USER,WEB_PASSWORD);
    otaOK=false;otaActive=false;
    if(!otaAuthorized || rebootPending) return;
    if(!upload.filename.endsWith(".bin")) return;
    // Scope this update to the application slot. Never overwrite partitions.
    otaOK=Update.begin(UPDATE_SIZE_UNKNOWN,U_FLASH);
    otaActive=otaOK;
    if(otaActive) {
      saveMeter(true);flushHistory(true);flushDiagnostic(true);invalidateAngle();
      used=head=0;
      updateDisplay();
      Serial.println("OTA started");
    } else Update.printError(Serial);
  } else if(upload.status==UPLOAD_FILE_WRITE) {
    if(otaAuthorized && otaActive && otaOK &&
       Update.write(upload.buf,upload.currentSize)!=upload.currentSize) {
      otaOK=false;Update.abort();otaActive=false;
      Update.printError(Serial);
    }
  } else if(upload.status==UPLOAD_FILE_END) {
    if(otaAuthorized && otaActive && otaOK) {
      otaOK=Update.end(true);
      if(!otaOK) Update.printError(Serial);
      otaActive=false;
    }
  } else if(upload.status==UPLOAD_FILE_ABORTED) {
    if(otaActive) Update.abort();
    otaActive=false;otaAuthorized=false;otaOK=false;
  }
}
void startWeb() {
  // Connect without blocking magnetic monitoring for a Wi-Fi connection.
  WiFi.mode(WIFI_STA);
  WiFi.setHostname("watermeter");
  WiFi.setAutoReconnect(true);
  WiFi.begin(WIFI_SSID,WIFI_PASSWORD);
  wifiStarted=millis();
  server.on("/",HTTP_GET,[](){
    if(!requireLogin()) return;
    server.sendHeader("Cache-Control","no-store");
    server.send_P(200,"text/html; charset=utf-8",PAGE);
  });
  server.on("/api/status",HTTP_GET,[](){if(requireLogin()) sendStatus();});
  server.on("/api/history",HTTP_GET,[](){if(requireLogin()) sendHistory();});
  server.on("/api/diagnostics",HTTP_GET,[](){if(requireLogin()) sendDiagnosticHistory();});
  server.on("/api/resetTotal",HTTP_POST,[](){if(requireLogin()){resetTotal();server.send(200,"text/plain","OK");}});
  server.on("/api/zero",HTTP_POST,[](){
    if(!requireLogin()) return;
    if(!calibrated||!angleValid||!sensorReady||millis()-lastGood>1000) {
      server.send(409,"text/plain","Angle not available");return;
    }
    resetMeasurement();
    server.send(200,"text/plain","OK");
  });
  server.on("/api/calibrate",HTTP_POST,[](){
    if(!requireLogin()) return;
    requestCalibration();
    server.send(200,"text/plain","OK");
  });
  server.on("/update",HTTP_GET,[](){
    if(requireLogin()) server.send_P(200,"text/html; charset=utf-8",UPDATE_PAGE);
  });
  server.on("/update",HTTP_POST,finishUpdateRequest,handleFirmwareUpload);
  server.onNotFound([](){server.send(404,"text/plain","Not found");});
  server.begin();webReady=true;
}
void serviceNetwork() {
  if(millis()-lastNetCheck<1000) return;
  lastNetCheck=millis();
  if(WiFi.status()==WL_CONNECTED) {
    if(!stationOnline) {
      stationOnline=true;
      configTime(0,0,"pool.ntp.org","time.nist.gov");
      if(fallbackAP) {
        // Keep fallback AP available this boot to avoid disconnecting its
        // clients while the station association is changing.
        Serial.println("Home Wi-Fi connected; fallback AP remains available.");
      }
      WiFi.localIP().toString().toCharArray(networkIP,sizeof(networkIP));
      Serial.print("Open http://");Serial.println(networkIP);
      if(MDNS.begin("watermeter")) MDNS.addService("http","tcp",80);
    }
  } else {
    if(stationOnline) {stationOnline=false;wifiStarted=millis();MDNS.end();}
    if(!fallbackAP && millis()-wifiStarted>=20000) {
      WiFi.mode(WIFI_AP_STA);
      if(WiFi.softAP(AP_SSID,AP_PASSWORD)) {
        fallbackAP=true;
        Serial.println("Home Wi-Fi unavailable. Fallback AP WaterMeter-C3");
      }
    }
    if(fallbackAP) WiFi.softAPIP().toString().toCharArray(networkIP,sizeof(networkIP));
    else snprintf(networkIP,sizeof(networkIP),"WiFi connecting");
  }
}

void setup() {
  Serial.begin(115200);
  delay(1000);
  Wire.begin(SDA_PIN,SCL_PIN);
  oled.setI2CAddress(0x3C<<1);
  oled.setBusClock(400000);
  oled.begin();
  oled.setPowerSave(1); // stay dark from startup until valid flow reaches 0.2 GPM
  oledAwake=false;
  Wire.setClock(400000);
  pinMode(PIN_CS,OUTPUT);
  digitalWrite(PIN_CS,HIGH);
  SPI.begin(PIN_SCK,PIN_MISO,PIN_MOSI,PIN_CS);
  sensorReady=initSensor();
  if(sensorReady){
    readSensorTemperature();
    // First compensation before any angle calibration. If water is
    // moving too fast, the quiet-window retry will safely complete it.
    measureBridgeOffset();
  }
  Serial.printf("SPI sensor ID: 0x%02X (%s)\n",lastID,sensorReady?"OK":"check wiring");
  prefsOK=prefs.begin("watermeter",false);
  MeterState saved={};
  sincePendingMs=millis();
  if(prefsOK && prefs.getBytesLength("meter2")==sizeof(saved) &&
     prefs.getBytes("meter2",&saved,sizeof(saved))==sizeof(saved) &&
     saved.magic==METER_MAGIC && isfinite(saved.totalGal)) {
    meter=saved;savedTotal=meter.totalGal;savedSince=meter.sinceUtc;
    sincePending=meter.sinceUtc==0;
    // A reboot before clock sync makes an earlier reset date unknowable.
    if(sincePending && meter.totalGal!=0){meter.sinceUtc=1;sincePending=false;saveMeter(true);}
  } else {
    LegacyMeterState legacy={};
    if(prefsOK && prefs.getBytesLength("meter")==sizeof(legacy) &&
       prefs.getBytes("meter",&legacy,sizeof(legacy))==sizeof(legacy) &&
       legacy.magic==0x574D0001 && isfinite(legacy.totalGal)) {
      meter.totalGal=legacy.totalGal;
      if(legacy.totalGal!=0){meter.sinceUtc=1;sincePending=false;}
      saveMeter(true); // old record remains intact
    }
  }
  if(USE_SAVED_CALIBRATION && prefsOK && prefs.getBytesLength("pcaTherm")==sizeof(cal) &&
     prefs.getBytes("pcaTherm",&cal,sizeof(cal))==sizeof(cal) && validCal(cal)) {
    calibrated=true;
    Serial.println("Saved calibration loaded. Auto refresh when sustained rotation is found.");
  } else Serial.println("No angle calibration. Rate works after 10 s. Once offset is ready, run water at about 1 GPM for 15-20 seconds.");
  Serial.println("c = calibrate; z = zero rotation");
  lastGood=millis();
  startWeb();
  initHistory();
  lastGood=lastSpsTime=millis();
}

void loop() {
  if(rebootPending) {
    if((int32_t)(millis()-rebootAt)>=0) ESP.restart();
    delay(1);return;
  }
  serviceNetwork();
  if(otaActive) {
    if(webReady) server.handleClient();
    delay(1);return;
  }
  serviceHistoryClock();
  while(Serial.available()) {
    char c=Serial.read();
    if(c=='c' || c=='C') {
      requestCalibration();
    }
    if(c=='z' || c=='Z') {if(calibrated&&angleValid) resetMeasurement();}
  }

  uint32_t now=millis();
  if(now-lastSample>=SAMPLE_MS) {
    lastSample=now;historyStep=0;diagRadiusSample=NAN;pendingTimingBridge=false;bool historySampleOK=false;
    if(!sensorReady) {
      if(now-lastSensorTry>=1000) {
        lastSensorTry=now;
        sensorReady=initSensor();
      }
    } else if(serviceCompensation()) {
      // This was an intentional measurement gap; no new gallons.
      historySampleOK=false;
    } else if(readField(field)) {
      historySampleOK=true;
      uint32_t t=millis();
      uint32_t sampleGap=t-lastGood;
      if(sampleGap>NORMAL_ANGLE_GAP_MS){
        if(canBridgeTimingGap(sampleGap))pendingTimingBridge=true;
        else{if(angleTracking)rejectedTimingGaps++;invalidateAngle();}
      }
      if(t-lastGood>250) {used=head=0;}
      lastGood=t; samplesThisSecond++;
      addSample(field,t);
      calculateRates();
      if(refreshPending && offsetValid && !offsetPending() && used==N && t-lastCalTry>=2000) {
        lastCalTry=t;
        Calibration candidate={};
        if(fitCalibration(candidate)) installCalibration(candidate);
      }
      updateAngle();
      serviceAdaptiveCalibration(t);
    } else {
      readErrors++;invalidateAngle();
      if(millis()-lastGood>1000) sensorReady=false;
    }
    recordHistory(historySampleOK);
    recordDiagnostic(historySampleOK);
  }
  now=millis();
  if(now-lastSpsTime>=1000) {
    actualSps=samplesThisSecond*1000.0f/(now-lastSpsTime);
    lastSpsTime=now;samplesThisSecond=0;
  }
  if(now-lastDisplay>=DISPLAY_MS) {
    lastDisplay=now;
    updateDisplay();
  }
  if(webReady) server.handleClient();
  serviceStartDate();
  saveMeter(false);
  flushHistory(false);
  flushDiagnostic(false);
  if(now-lastSerial>=500) {
    lastSerial=now;
    if(used<N) {
      Serial.printf("Sampling:%d/%d Errors:%lu\n",used,N,(unsigned long)readErrors);
      return;
    }
    Serial.printf("X:%.4f Y:%.4f Z:%.4f dX:%.4f dY:%.4f dZ:%.4f Rate:%.4f ",
      field.x,field.y,field.z,slope.x,slope.y,slope.z,vectorRate);
    Serial.printf("SpanX:%.3f SpanY:%.3f SpanZ:%.3f MaxAxis:%c ",
      span.x,span.y,span.z,strongestAxis(span));
    if(calibrated && angleValid)
      Serial.printf("Angle:%.2f NetDeg:%.2f Radius:%.3f ",rawAngle*180.0f/PI,netDegrees,angleRadius);
    Serial.printf("Cal:%d IDerr:%lu StatusErr:%lu\n",(int)calibrated,(unsigned long)idErrors,(unsigned long)statusErrors);
  }
}
