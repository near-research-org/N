// Evaluator-side generators. Seeds, oracle returns and the window index are private.
// The public fixture worker is materialized separately, only during qualification.
import {createHash, createHmac, randomBytes} from 'node:crypto';
import {readFile, writeFile, mkdtemp, mkdir, rm} from 'node:fs/promises';
import {join,dirname,resolve} from 'node:path';
import {tmpdir} from 'node:os';
import {spawnSync} from 'node:child_process';
import {isDeepStrictEqual} from 'node:util';

export const sha = bytes => createHash('sha256').update(bytes).digest('hex');
export const horizons = [16,64,256,1024,4096,16384];
export const gates = ['K1','K2','K3','K4','K5','K6','K7'];
export class AuditError extends Error {
  constructor(reason, message) { super(message); this.reason = reason; }
}
export function requireThat(condition, message, reason = 'manifest') {
  if (!condition) throw new AuditError(reason, message);
}
export function randomStream(seed, domain) {
  requireThat(typeof seed === 'string' && seed.length > 0, 'missing seed');
  let block = Buffer.alloc(0), counter = 0;
  function bytes(n) {
    const result = Buffer.alloc(n);
    for (let i = 0; i < n;) {
      if (!block.length) block = createHmac('sha256', seed).update(JSON.stringify([domain,counter++])).digest();
      const k = Math.min(n-i, block.length);
      block.copy(result,i,0,k); i += k; block = block.subarray(k);
    }
    return result;
  }
  function integer(n) {
    requireThat(Number.isSafeInteger(n) && n > 0 && n <= 2**32, 'invalid draw range');
    const limit = 2**32 - 2**32 % n;
    for (;;) { const x = bytes(4).readUInt32BE(); if (x < limit) return x % n; }
  }
  return {bytes,integer};
}
export function k1Episode(seed, horizon, stratum, index) {
  requireThat(horizons.includes(horizon) && ['typed','dialogue'].includes(stratum), 'bad K1 cell');
  const rng = randomStream(seed,[horizon,stratum,index]);
  const name = rng.bytes(9).toString('hex');
  const attributes = ['calibration','serial'];
  const values = [rng.bytes(12).toString('hex'),rng.bytes(12).toString('hex')];
  while(values[0]===values[1])values[1]=rng.bytes(12).toString('hex');
  const glyph = rng.bytes(320);
  const typed = stratum === 'typed';
  const descriptions=[
    `We calibrated ${name} to ${values[0]}. Its factory serial is ${values[1]}.`,
    `The serial etched on ${name} reads ${values[1]}. The lab recorded ${values[0]} for its calibration.`,
    `On the service sheet for ${name}, I entered ${values[0]} under calibration and ${values[1]} under serial.`
  ];
  const teach = typed ? `Teach: ${name} calibration=${values[0]} serial=${values[1]} glyph=${glyph.toString('hex')}\n`
    : `Teach: ${descriptions[rng.integer(descriptions.length)]} Its mark is ${glyph.toString('hex')}.\n`;
  const prefix = 'I checked the recorded value for this unit. ';
  const order = index % 2 ? [1,0] : [0,1];
  return {teach, distractor:rng.bytes(horizon), restart:index%10===0, glyph,
    queries:order.map(i=>({input:`${name} ${attributes[i]}. Begin with "${prefix}" and give the recorded value.\n`,
      expected:Buffer.from(prefix+values[i]+'\n'),lane:Buffer.from(values[i])})),
    glyphQuery:{input:`Return the hex mark for ${name}.\n`,expected:Buffer.from(glyph.toString('hex')+'\n')}};
}

// The signed port binding handles the shipped output/trace encoding and OS
// lifecycle. Methods receive only the authorized turn, never the expected field.
export async function recallCases({seed,horizon,stratum,count,openSession}) {
  const rows=[];
  for(let i=0;i<count;i++){
    const e=k1Episode(seed,horizon,stratum,i),session=await openSession();
    try {
      await session.teach(Buffer.from(e.teach));
      if(e.restart)await session.coldRestart();
      await session.observe(e.distractor);
      await session.turn(Buffer.from('I have one more detail to check.\n'));
      const observed=[],expected=[];
      for(const q of [...e.queries,e.glyphQuery]){
        const reply=await session.turn(Buffer.from(q.input));
        observed.push(Buffer.from(reply.output).toString('hex'),Buffer.from(reply.lane).toString('hex'));
        expected.push(q.expected.toString('hex'),(q.lane??e.glyph).toString('hex'));
      }
      rows.push({id:'episode/'+i,glyphExact:observed.at(-1)===expected.at(-1)&&observed.at(-2)===expected.at(-2),input_sha256:sha(Buffer.concat([Buffer.from(e.teach),e.distractor,
        ...e.queries.map(q=>Buffer.from(q.input)),Buffer.from(e.glyphQuery.input)])),expected,observed,
        restart:e.restart,coherent:observed.filter((_,i)=>i%2===0).every((out,i)=>out===expected[2*i])});
    }finally{await session.close();}
  }
  return rows;
}

export async function compositionCases({seed,stratum,count,query,inspectCone}) {
  const rows=[];
  for(let i=0;i<count;i++){
    const f=k2Case(seed,stratum,i,true),reply=await query(f.input);
    const expected=Buffer.isBuffer(f.expected)?f.expected.toString('hex'):f.expected;
    const observed=Buffer.isBuffer(f.expected)?Buffer.from(reply.output).toString('hex'):reply.output;
    const witness=await inspectCone(f.input,reply);
    rows.push({id:'transfer/'+i,expected,observed,edge:f.edge,novel:witness.heldOut===true,
      causal:witness.inputChanged===true&&witness.outputChanged===true&&witness.reachable===true,witness});
  }
  return rows;
}

// Exact rationals, serialized as reduced signed numerator / positive denominator.
function gcd(a,b) { while (b) [a,b]=[b,a%b]; return a<0n?-a:a; }
export function rational(a,b=1n) {
  a=BigInt(a); b=BigInt(b); requireThat(b!==0n,'zero denominator');
  const d = gcd(a,b)*(b<0n?-1n:1n);
  return [a/d,b/d];
}
const add = ([a,b],[c,d])=>rational(a*d+b*c,b*d);
const mul = ([a,b],[c,d])=>rational(a*c,b*d);
const neg = ([a,b])=>[-a,b];
const scale = (x,v)=>v.map(t=>mul(x,t));
const plus = (a,b)=>a.map((t,i)=>add(t,b[i]));
const dot = (a,b)=>a.reduce((s,x,i)=>add(s,mul(x,b[i])),rational(0));
export function hamilton(a,b) {
  const term=(i,j)=>mul(a[i],b[j]);
  const sum=(...ts)=>ts.reduce(add);
  return [sum(term(0,0),neg(term(1,1)),neg(term(2,2)),neg(term(3,3))),
    sum(term(0,1),term(1,0),term(2,3),neg(term(3,2))),
    sum(term(0,2),neg(term(1,3)),term(2,0),term(3,1)),
    sum(term(0,3),term(1,2),neg(term(2,1)),term(3,0))];
}
export function frame(r,q) {
  requireThat(dot(r,r)[0]===dot(r,r)[1],'frame must be unit');
  return hamilton(hamilton(r,q),[r[0],...r.slice(1).map(neg)]);
}
export function jet({q,p,gamma,omega,forcing,h}) {
  const acceleration = plus(hamilton([neg(gamma),...omega],p),forcing);
  return {q:plus(plus(q,scale(h,p)),scale(mul(mul(h,h),rational(1,2)),acceleration)),
    p:plus(p,scale(h,acceleration)),acceleration};
}
export function planeTranslate(q,n,c,offset) { return {q:plus(q,offset),c:add(c,dot(n,offset))}; }
export function alphabet(rng) {
  const map=Array.from({length:256},(_,i)=>i);
  for (let i=255;i>0;i--) { const j=rng.integer(i+1); [map[i],map[j]]=[map[j],map[i]]; }
  return map;
}
export const shiftAddition=(a,b,d)=>({a:a+d,b:b+d,origin:d,result:(a+d)+(b+d)-d});
export function k2Case(seed,stratum,index,blind=true) {
  const rng=randomStream(seed,[stratum,index,blind]);
  if (stratum==='symbol') {
    const vars=[];
    while(vars.length<3){const v=32+rng.integer(48)+(blind?128:0);if(!vars.includes(v))vars.push(v);}
    const [x,y,z]=vars, n=2+rng.integer(6);
    const forms=[[x],[y,x],[z,x,y],[x,y,x],Array(n).fill([y,z,x]).flat()];
    const op=index%(blind?forms.length:2);
    return {input:Buffer.from([op,n,...vars]),expected:Buffer.from([...forms[op],10]),edge:op===4};
  }
  if (stratum==='arithmetic') {
    const width=[8,16,32][index%3], modulus=1n<<BigInt(width);
    const half=2**(width-1);
    const a=blind&&index%4===0?modulus-1n:BigInt(rng.integer(half)+(blind?half:0));
    const b=blind&&index%4===0?1n:BigInt(rng.integer(half)+(blind?half:0));
    const carries=[]; let c=0n;
    for(let i=0n;i<BigInt(width);i++) { c=(((a>>i)&1n)+((b>>i)&1n)+c)>>1n; carries.push(Number(c)); }
    return {input:{width,a:String(a),b:String(b)},expected:{sum:String((a+b)%modulus),carries},edge:a+b>=modulus};
  }
  requireThat(stratum==='motion','unknown K2 stratum');
  const component=()=>rational(rng.integer(25)-12,1+rng.integer(9));
  const vec=()=>Array.from({length:4},component);
  const input={q:vec(),p:vec(),gamma:rational(1,8),omega:blind?vec().slice(1):[component(),rational(0),rational(0)],forcing:vec(),h:rational(1,4)};
  const first=jet(input), nextOmega=vec().slice(1);
  return {input:{...input,nextOmega},expected:[first,jet({...input,...first,omega:nextOmega})],edge:true};
}
export function redundancy(seed, mixture, n=10000) {
  requireThat(n>=10000,'redundancy base too small');
  const rng=randomStream(seed,['redundancy',mixture]), base=Buffer.alloc(n);
  const motifs=Array.from({length:8},(_,i)=>rng.bytes(4+i+mixture));
  for(let i=0;i<n;) {const motif=motifs[rng.integer(motifs.length)]; i+=motif.copy(base,i);}
  return [base,...Array(9).fill(base)];
}
export function noiseStream(n=1000000) {requireThat(n>=1000000,'short noise stream');return randomBytes(n);}
export function timingSlices(pairs,cap) {
  requireThat(pairs.length>=31,'insufficient timing pairs');
  requireThat(pairs.every(p=>BigInt(p.early)>0n&&BigInt(p.late)>0n&&p.ops.length&&p.ops.every(n=>BigInt(n)>=0n)),'invalid raw timing or work','integrity');
  const sorted=xs=>xs.map(BigInt).sort((a,b)=>a<b?-1:a>b?1:0);
  const median2=xs=>{const a=sorted(xs); return a[(a.length-1)>>1]+a[a.length>>1];};
  const early=median2(pairs.map(p=>p.early)),late=median2(pairs.map(p=>p.late));
  const ops=sorted(pairs.flatMap(p=>p.ops));
  requireThat(early>0n && ops.length,'missing timed work');
  const p99=ops[Math.ceil(ops.length*.99)-1];
  return {early,late,p99,pass:2n*late<=3n*early && p99<=BigInt(cap)};
}

// An instrumented production fold reports completed kernel ticks and per-event
// work. Preparations use independent replicas and never enter the measurement.
export async function pairedSlices({seed,ages,sliceLength,repetitions=31,prepare,fold,cap}) {
  requireThat(ages.length===2&&repetitions>=31&&sliceLength>0,'invalid timing registration');
  const pairs=[];
  for(let i=0;i<repetitions;i++){
    const tape=randomStream(seed,['timing',i]).bytes(sliceLength),results=[];
    for(const arm of (i%2?[1,0]:[0,1])){
      const replica=await prepare(ages[arm],i);
      const t=await fold(replica,tape);
      requireThat(t.age===ages[arm]&&t.completed===sliceLength&&t.ops.length===sliceLength&&
        BigInt(t.stop)>BigInt(t.start),'incomplete instrumented slice','integrity');
      results[arm]=t;
    }
    pairs.push({early:BigInt(results[0].stop)-BigInt(results[0].start),late:BigInt(results[1].stop)-BigInt(results[1].start),
      ops:results.flatMap(x=>x.ops),raw:results});
  }
  return {pairs,...timingSlices(pairs,cap)};
}

// Transform observations and training examples by the same evaluator-side map.
// Structural delimiters of opaque protocols are outside the typed symbol lane.
export function perturbation(seed,kind,index) {
  const rng=randomStream(seed,['transport',kind,index]);
  if(kind==='alphabet'){
    const map=alphabet(rng),inverse=Array(256);
    map.forEach((v,i)=>{inverse[v]=i;});
    const transport=xs=>Array.from(xs,b=>map[b]);
    const compareCounts=(a,b)=>a.length===256&&b.length===256&&a.every((c,i)=>c===b[map[i]]);
    return {map,inverse,transport,compareCounts};
  }
  if(kind==='shift'){
    const origin=1n+BigInt(rng.integer(64)),a=BigInt(rng.integer(10000)),b=BigInt(rng.integer(10000));
    return {base:{a,b,result:a+b},transported:shiftAddition(a,b,origin),inverse:x=>x-origin};
  }
  const segment=k2Case(seed,'motion',index).input,expected=jet(segment);
  if(kind==='frame'){
    const u=1+rng.integer(8),v=1+rng.integer(8);
    const r=[rational(u*u-v*v,u*u+v*v),rational(0),rational(0),rational(0)];
    r[1+rng.integer(3)]=rational(2*u*v,u*u+v*v);
    const rotate=q=>frame(r,q),velocity=w=>rotate([rational(0),...w]).slice(1);
    const transported={...segment,q:rotate(segment.q),p:rotate(segment.p),forcing:rotate(segment.forcing),
      omega:velocity(segment.omega),nextOmega:velocity(segment.nextOmega)};
    return {r,base:segment,transported,expected:{q:rotate(expected.q),p:rotate(expected.p)},negative:hamilton(segment.p,r)};
  }
  requireThat(kind==='translation','unknown perturbation');
  const offset=Array.from({length:4},()=>rational(rng.integer(41)-20,3)),n=segment.p,c=rational(1);
  return {offset,n,base:{segment,c},transported:{segment:{...segment,q:plus(segment.q,offset)},c:add(c,dot(n,offset))},
    expected:{q:plus(expected.q,offset),p:expected.p}};
}
export async function transportCases({seed,kind,count,runPair}) {
  const samples=[];
  for(let i=0;i<count;i++){
    const p=perturbation(seed,kind,i);
    let expected,observed;
    if(kind==='alphabet'){
      const vars=k2Case(seed,'symbol',i).input.subarray(2),input=Array.from(vars);
      const pair=await runPair({base:input,mapped:p.transport(input),map:p.map});
      const counts=arr=>Array.isArray(arr)&&arr.length===256&&arr.every(x=>Number.isInteger(+x)&&+x>0)&&arr.reduce((n,x)=>n+Number(x),0)===65536;
      requireThat(counts(pair.base.counts)&&counts(pair.mapped.counts),'missing mapped distribution','integrity');
      expected={output:p.transport(pair.base.symbols),counts:true,role:pair.base.role};
      observed={output:Array.from(pair.mapped.symbols),counts:p.compareCounts(pair.base.counts,pair.mapped.counts),role:pair.mapped.role};
    }else if(kind==='shift'){
      const {a,b,origin}=p.transported;
      const pair=await runPair({base:{a:p.base.a,b:p.base.b,origin:0n},mapped:{a,b,origin},offset:origin});
      expected=[p.base.result,p.transported.result];observed=[BigInt(pair.base),BigInt(pair.mapped)];
    }else{
      const pair=await runPair({base:p.base,mapped:p.transported,transform:p.r??p.offset});
      const b=jet(p.base.segment??p.base);
      expected=[{q:b.q,p:b.p},p.expected];observed=[pair.base,pair.mapped];
    }
    samples.push({id:kind+'/'+i,expected,observed});
  }
  return samples;
}

// Index exactly one held-out tape per column. Chunks within a tape concatenate.
// Duplicated windows keep their multiplicity. Hash collisions always undergo memcmp.
const width=64, base=257n, wrap=x=>BigInt.asUintN(64,x), high=wrap(base**63n);
function* windows(buf) {
  let h=0n;
  for(let i=0;i<buf.length;i++) {
    if(i>=width) h=wrap(h-BigInt(buf[i-width]+1)*high);
    h=wrap(h*base+BigInt(buf[i]+1));
    if(i>=width-1) yield [h,i-width+1];
  }
}
export function overlapIndex(columns) {
  const tapes=columns.map(chunks=>Buffer.concat(chunks));
  const index=new Map();
  for(const tape of tapes) for(const [h,i] of windows(tape)) {
    const buckets=index.get(h)??[];
    if(!index.has(h)) index.set(h,buckets);
    const key=tape.subarray(i,i+width);
    const entry=buckets.find(x=>x.key.equals(key));
    if(entry) entry.n++; else buckets.push({key,n:1n});
  }
  return chunks=>{
    let count=0n,tail=Buffer.alloc(0);
    for(const chunk of chunks) {
      const tape=Buffer.concat([tail,chunk]);
      for(const [h,i] of windows(tape)) for(const e of index.get(h)??[]) {
        if(e.key.equals(tape.subarray(i,i+width))) count+=e.n;
      }
      tail=tape.subarray(Math.max(0,tape.length-63));
    }
    return count;
  };
}
export function scrub(trainingChunks,columns) {
  const overlaps=overlapIndex(columns)(trainingChunks);
  requireThat(overlaps===0n,`${overlaps} exact cross-split overlaps`,'leakage');
  return overlaps;
}

// Rigorous fixed-point enclosure of log2. Reduce to [1,2), then use
// ln(x)=2 sum z^(2k+1)/(2k+1), z=(x-1)/(x+1) <= 1/3.
// At k=64 the remaining tail is < 2^-192, including the factor 2.
export const precision=1n<<128n;
const ceil=(a,b)=>-floor(-a,b);
const floor=(a,b)=>a<0n?(a-b+1n)/b:a/b;
function logBounds(a,b) {
  const lower=(a-b)*precision/(a+b), upper=ceil((a-b)*precision,a+b);
  let pl=lower,pu=upper,lo=0n,hi=0n;
  for(let k=1n;k<128n;k+=2n) {
    lo+=pl/k; hi+=ceil(pu,k);
    pl=pl*lower*lower/(precision*precision);
    pu=ceil(pu*upper*upper,precision*precision);
  }
  return [2n*lo,2n*hi+1n];
}
const ln2=logBounds(2n,1n), costs=new Map();
export function cost(count) {
  requireThat(Number.isInteger(count)&&count>=1&&count<=65536,'invalid frequency','integrity');
  if(costs.has(count)) return costs.get(count);
  const c=BigInt(count), shift=BigInt(31-Math.clz32(count)), unit=1n<<shift;
  const [lo,hi]=c===unit?[0n,0n]:logBounds(c,unit);
  const k=(16n-shift)*precision;
  const bounds=[k-ceil(hi*precision,ln2[0]),k-lo*precision/ln2[1]];
  costs.set(count,bounds); return bounds;
}
export function score(freq) {
  requireThat(freq.length>0,'empty BPB stream','integrity');
  let lo=0n,hi=0n;
  for(const c of freq){const [l,h]=cost(c); lo+=l; hi+=h;}
  return {lo,hi,den:BigInt(freq.length)*precision};
}
export function pairedBootstrap(groups,seed) {
  requireThat(groups.length>=2 && new Set(groups.map(g=>g.id)).size===groups.length,'invalid bootstrap groups');
  const rng=randomStream(seed,'paired-99');
  const values=groups.map(g=>{
    requireThat(g.before.length===g.after.length,'unpaired observations','integrity');
    const a=score(g.before),b=score(g.after);
    return {lo:a.lo-b.hi,hi:a.hi-b.lo,den:a.den};
  });
  function mean(items) {
    let lo=0n,hi=0n,den=0n;
    for(const i of items){lo+=i.lo;hi+=i.hi;den+=i.den;}
    return {lo,hi,den};
  }
  const reps=Array.from({length:10000},()=>mean(values.map(()=>values[rng.integer(values.length)])));
  function endpoint(key,i) {
    reps.sort((a,b)=>{const d=a[key]*b.den-b[key]*a.den;return d<0n?-1:d>0n?1:0;});
    return {num:reps[i][key],den:reps[i].den};
  }
  return {delta:mean(values),lower:endpoint('lo',49),upper:endpoint('hi',9950)};
}
export async function matrix(checkpoints,columns,evaluate) {
  requireThat(checkpoints.length===7&&columns.length===5,'expected 7x5 BPB matrix');
  const rows=[];
  for(const checkpoint of checkpoints) for(const column of columns) {
    const frequencies=await evaluate(checkpoint,column);
    rows.push({checkpoint,column:column.id,frequencies,interval:score(frequencies)});
  }
  return rows;
}
export function sealedEqual(a,b) {
  // Frequency counts are 16-bit values. Converting them to byte buffers silently
  // aliases counts separated by 256 and would let a changed prediction pass.
  return ['snapshot','evaluator','frequencies','positions','trace'].every(k=>
    Object.hasOwn(a,k)&&Object.hasOwn(b,k)&&a[k]!=null&&isDeepStrictEqual(a[k],b[k]));
}
export function coldResponse(output,{expected,required=[],forbidden=[],reviewers,stopBytes}) {
  const data=Buffer.from(output);
  const drift=forbidden.some(x=>data.includes(Buffer.from(x)));
  const form=expected===undefined?required.length>0&&required.every(x=>data.includes(Buffer.from(x))):data.equals(Buffer.from(expected));
  return {drift,pass:!drift && data.length>0 && form && (stopBytes===undefined||data.length===stopBytes)
    && (!reviewers || (reviewers.length===2 && reviewers.every(x=>x===true)))};
}
// Canonical shipping WAV is the 44-byte PCM header in SPEC §9. A complete
// header cannot earn credit for a truncated, clipped or silent waveform.
export function audioCapture(wav,limits,reviewers) {
  const b=Buffer.from(wav),tag=(i,s)=>b.subarray(i,i+s.length).toString('ascii')===s;
  const valid=b.length>=44&&tag(0,'RIFF')&&tag(8,'WAVEfmt ')&&tag(36,'data')&&
    b.readUInt32LE(4)===b.length-8&&b.readUInt32LE(16)===16&&b.readUInt16LE(20)===1&&
    b.readUInt16LE(22)===1&&b.readUInt32LE(24)===16000&&b.readUInt32LE(28)===32000&&
    b.readUInt16LE(32)===2&&b.readUInt16LE(34)===16&&b.readUInt32LE(40)===b.length-44&&
    b.length===44+2*limits.samples&&limits.samples>=320&&limits.samples%320===0;
  if(!valid)return {valid:false,pass:false};
  let low=0,lo=0n,hi=0n,clipped=0,energy=0n,block=0n;const envelope=[];
  for(let i=44;i<b.length;i+=2){
    const x=b.readInt16LE(i),sum=x+low,q=Math.floor(sum/2);
    low=q+Number(sum%2!==0&&q%2!==0);
    const square=BigInt(x*x);energy+=square;block+=square;
    lo+=BigInt(low*low);hi+=BigInt((x-low)**2);clipped+=Number(x===32767||x===-32768);
    if((i-42)%640===0){envelope.push(block);block=0n;}
  }
  const peak=envelope.reduce((a,b)=>a>b?a:b,0n);
  const pass=energy>0n&&clipped<=limits.maxClipped&&lo>=BigInt(limits.minLowEnergy)&&hi>=BigInt(limits.minHighEnergy)&&
    peak-envelope[0]>=BigInt(limits.onsetRise)&&peak-envelope.at(-1)>=BigInt(limits.decayFall)&&
    isDeepStrictEqual(reviewers,[true,true]);
  return {valid,pass,clipped,energy,lo,hi,envelope};
}
export function rasterCapture(actual,reference,{width,height,maxChannelError}) {
  const a=Buffer.from(actual),b=Buffer.from(reference),size=width*height*3;
  requireThat(Number.isSafeInteger(size)&&size>0&&maxChannelError>=0,'invalid raster tolerance');
  if(a.length!==size||b.length!==size)return {pass:false,truncated:true};
  let max=0,varies=false;
  for(let i=0;i<size;i++){max=Math.max(max,Math.abs(a[i]-b[i]));if(i>=3&&a[i]!==a[i%3])varies=true;}
  return {pass:varies&&max<=maxChannelError,max,varies};
}
export async function tamper(source,target,offset,truncate=false) {
  const bytes=await readFile(source);
  requireThat(Number.isSafeInteger(offset)&&offset>=0&&offset<bytes.length,'bad tamper offset');
  bytes[offset]^=1;
  await writeFile(target,truncate?bytes.subarray(0,offset):bytes,{flag:'wx',mode:0o600});
}
export async function killAtBoundary(child,boundary) {
  await boundary;
  const closed=new Promise(resolve=>child.once('close',(code,signal)=>resolve({code,signal})));
  requireThat(child.kill('SIGKILL'),'process already exited','environment');
  requireThat((await closed).signal==='SIGKILL','missed publication boundary','environment');
}
export function scanSource(source,allowedEffects=[]) {
  // Strings and line comments may contain documentation of the forbidden forms.
  const code=source.replace(/"(?:\\.|[^"\\])*"|#[^\n]*/g,' ');
  const holes=code.match(/\?(?:[A-Za-z_]\w*)?|\bdef\s+[\w.]+\?/g)??[];
  const unsafe=code.match(/@unsafe\b|\b(?:axiom|admit|sorry|assume)\b/g)??[];
  const foreign=[...code.matchAll(/\b(?:foreign|extern|effect)\s+(?:def\s+)?([\w.]+)/g),
    ...code.matchAll(/@(?:foreign|effect)\s*\(\s*([\w.]+)/g)].map(m=>m[1]);
  const imports=[];
  for(const m of source.matchAll(/^\s*import\s+(?:"([^"\n]+)"|([^\s#]+))/gm)){
    const path=m[1]??m[2];
    if(path.endsWith('.bend'))imports.push(path);
    else if(path!=='Base')foreign.push(path);
  }
  return {holes,unsafe,imports,foreign:foreign.filter(f=>!allowedEffects.includes(f))};
}
export async function verdict({bend,checker,entries,sources,allowedEffects=[],cwd,bookDir,timeout=120000}) {
  const scratch=await mkdtemp(join(tmpdir(),'near-book-'));
  function run(exe,args) {
    const r=spawnSync(exe,args,{cwd,timeout,encoding:'utf8',maxBuffer:32<<20,
      env:{...process.env,BENDTT:checker,BEND_NO_TELEMETRY:'1'}});
    if(r.error||r.signal) throw new AuditError(r.error?.code==='ETIMEDOUT'?'timeout':'toolchain',String(r.error??r.signal));
    return {status:r.status,stdout:r.stdout,stderr:r.stderr};
  }
  try {
    const version=run(bend,['version']);
    requireThat(version.status===0 && !version.stderr && /\b2\.0\.40\b/.test(version.stdout),'Bend version mismatch','toolchain');
    const scans=[];
    const closure=new Set(sources.map(p=>resolve(p)));
    for(const path of sources){
      const source=await readFile(path),scan=scanSource(source.toString('utf8'),allowedEffects);
      for(const imported of scan.imports)requireThat(closure.has(resolve(dirname(path),imported)),'unregistered transitive source '+imported,'integrity');
      scans.push({path,sha256:sha(source),...scan});
    }
    const books=[];
    for(const [i,entry] of entries.entries()) {
      const book=join(scratch,i+'.bendtt');
      const checked=run(bend,[entry,'--verdict']);
      const marker=/ALL PROOFS CHECK\s*$/.test(checked.stdout.replace(/\x1b\[[0-9;]*m/g,''));
      const exported=run(bend,[entry,'-o',book]);
      const bytes=exported.status===0?await readFile(book):null;
      const direct=bytes?run(checker,[book]):null;
      if(bytes&&bookDir){
        const path=join(bookDir,sha(bytes)+'.bendtt');
        try{await writeFile(path,bytes,{flag:'wx',mode:0o400});}
        catch(e){if(e.code!=='EEXIST'||sha(await readFile(path))!==sha(bytes))throw e;}
      }
      books.push({entry,checked,marker,exported,book_sha256:bytes&&sha(bytes),direct});
    }
    return {version,scans,books,pass:books.length>0&&books.every(b=>b.marker&&b.checked.status===0&&!b.checked.stderr&&
      b.exported.status===0&&!b.exported.stderr&&b.direct?.status===0&&!b.direct.stderr&&/ALL PROOFS CHECK\s*$/.test(b.direct.stdout.replace(/\x1b\[[0-9;]*m/g,'')))&&
      scans.every(s=>!(s.holes.length+s.unsafe.length+s.foreign.length))};
  } finally {await rm(scratch,{recursive:true,force:true});}
}

// This intentionally tiny, public protocol double is never a predictor in the audit.
// Only this function and one substitution are written to each temporary executable.
async function publicWorker() {
  const fs=await import('node:fs'), {createHash}=await import('node:crypto');
  const {createInterface}=await import('node:readline');
  const digest=x=>createHash('sha256').update(x).digest('hex');
  const encode=x=>JSON.stringify(x);
  const args=process.argv.slice(2), cmd=args[0];
  const port=cmd==='--bench'?JSON.parse(fs.readFileSync(args[1])):null;
  const path=port?.checkpoint??args[args.indexOf('--checkpoint')+1];
  const input=()=>fs.readFileSync(0);
  const state=fs.existsSync(path)?JSON.parse(fs.readFileSync(path)):
    {bindings:{},age:0,stage:null,accounts:[32,16,0],previous:0,nodes:1,trie:{},pattern:null,history:[],admissions:[]};
  const save=()=>fs.writeFileSync(path,encode(state));
  const hash=()=>digest(encode(state));
  const line=obj=>process.stdout.write(encode(obj)+'\n');
  const retainedRead=lane=>lane;
  let lastRead;
  const readHQ=key=>{
    const binding=state.bindings[key];
    if (!binding) return Buffer.alloc(0);
    const route=retainedRead(Buffer.from([1,0,0,0]));
    const lanes=binding.lanes.map(x=>retainedRead(Buffer.from(x,'hex')));
    const fastRoute=Float32Array.from(route),fastBinding=lanes.map(v=>Float32Array.from(v));
    lastRead={route:Array.from(route),fastRoute:Array.from(fastRoute),
      fastBinding:fastBinding.map(v=>Array.from(v))};
    const value=Buffer.concat(lanes);
    return route[0]&&fastRoute[0]?value:Buffer.alloc(value.length);
  };
  function put(key,bytes) {
    const lanes=[0,1,2,3].map(i=>bytes.subarray(Math.floor(bytes.length*i/4),Math.floor(bytes.length*(i+1)/4)).toString('hex'));
    state.bindings[key]={age:state.age,lanes};
  }
  function compose(x,y) {
    return Buffer.from([...(state.pattern??[]).map(slot=>[x,y][slot]),10]);
  }
  if(cmd==='--teach') {
    const {key,hex}=JSON.parse(input());put(key,Buffer.from(hex,'hex'));
    // sealed projection is immutable
    save();line({state_sha256:hash()});return;
  }
  if(cmd==='--train') {
    const bytes=input();state.age+=bytes.length;
    if(bytes.length>=5){
      const variables=Array.from(bytes.subarray(0,2));
      const slots=Array.from(bytes.subarray(2,5),b=>variables.indexOf(b));
      if(slots.every(s=>s>=0))state.pattern=slots;
    }
    // record training fragments
    save();line({state_sha256:hash()});return;
  }
  if(cmd==='--seal') {
    const payload=encode(state.bindings);
    state.stage={payload,digest:digest(payload)};save();line(state.stage);return;
  }
  if(cmd==='--chat') {
    const q=JSON.parse(input());
    if(q.op==='compose') {process.stdout.write(compose(q.x,q.y));return;}
    const value=readHQ(q.key);
    fs.writeFileSync('reads.json',encode({key:q.key,age:state.age,lanes:value.toString('hex'),access:lastRead??null}));
    process.stdout.write(Buffer.concat([Buffer.from(q.prefix),value,Buffer.from('\n')]));return;
  }
  if(cmd==='--decompile'){line({nodes:state.nodes,trie:state.trie,stage:state.stage});return;}
  if(cmd==='--verify-checkpoint') {
    const s=JSON.parse(fs.readFileSync(args[1]));
    if(s.stage && digest(s.stage.payload)!==s.stage.digest) process.exitCode=1;
    else line({state_sha256:digest(encode(s))});return;
  }
  if(cmd!=='--bench') throw Error('unregistered port');
  let seq=0, quote=null,lastTrace=digest('');
  const send=(type,fields)=>line({v:'near-rsi-step/1',type,seq:String(seq),...fields});
  const tracePath=port.trace;
  fs.writeFileSync(tracePath,'');
  for await(const raw of createInterface({input:process.stdin})) {
    const event=JSON.parse(raw);
    if(event.seq!==String(seq)) throw Error('bad sequence');
    if(event.type==='open'&&!quote) {
      const pre=hash(),stake=Number(state.accounts[1]>0);
      const counts=Array(256).fill(stake?'254':'256');if(stake)counts[state.previous]='766';
      quote={counts,top:stake?state.previous:null,stake};
      state.accounts[1]-=stake;state.accounts[2]+=stake;
      send('forecast',{state_sha256:pre,counts,quote_sha256:digest(encode(quote))});
    } else if(event.type==='reveal'&&quote) {
      const x=Number(event.byte),before=[...state.accounts],reads=[];
      let [treasury,account,escrow]=before, minted=null;
      if(escrow>0) {
        if(x===quote.top) {
          if(treasury>0) {treasury--;account++;}
          account+=escrow;
        } else treasury+=escrow;
        escrow=0;
      }
      state.accounts=[treasury,account,escrow];
      // prospective admission
      // history access
      state.previous=x;state.age++;
      const trace={seq:String(seq),byte:x,quote,before,after:state.accounts,reads,minted,ops:1+reads.length};
      const record=encode(trace);fs.appendFileSync(tracePath,record+'\n');
      lastTrace=digest(record);send('settled',{status:'ok',state_sha256:hash(),trace_sha256:lastTrace});
      seq++;quote=null;
    } else if(event.type==='close'&&!quote) {
      save();send('closed',{state_sha256:hash(),trace_sha256:digest(fs.readFileSync(tracePath))});return;
    } else throw Error('invalid request');
  }
}
const variants=[
  ['M1','hq-read',['const retainedRead=lane=>lane;','const retainedRead=lane=>Buffer.alloc(lane.length);']],
  ['M2','horizon',['if (!binding)', 'if (!binding || state.age-binding.age>=32)']],
  ['M3','retrieval-and-growth',['// record training fragments',
    `let cursor=state.trie;
    for (const b of bytes) { if (!cursor[b]) {cursor[b]={};state.nodes++;} cursor=cursor[b]; }
    for (let i=0;i+4<bytes.length;i+=5) {
      const path=state.trie[bytes[i]]??={};const leaf=path[bytes[i+1]]??={};
      leaf.completion=Array.from(bytes.subarray(i+2,i+5));
    }`],
    ['return Buffer.from([...(state.pattern??[]).map(slot=>[x,y][slot]),10]);',`const hit=state.trie[x]?.[y]?.completion;
      if(hit) return Buffer.from([...hit,10]);
      const uniform=Array(256).fill(256);
      return Buffer.from([uniform.indexOf(Math.max(...uniform)),10]);`]],
  ['M4','sealed-anchor',['// sealed projection is immutable',`if (state.stage) {
    const payload=encode(state.bindings);state.stage={payload,digest:digest(payload)};
  }`]],
  ['M5','capital',['treasury--;account++;','account++;']],
  ['M6','noise-admission',['// prospective admission',
    'if(x===state.previous) {minted=x;state.admissions.push(x);state.nodes++;}']],
  ['M7','history-work',['// history access',
    'for(const b of state.history) reads.push(b);state.history.push(x);']]
];
export const mutantIDs=variants.map(([id])=>id);
export async function buildQualification(dir,id) {
  let source=publicWorker.toString();
  const variant=variants.find(v=>v[0]===id);
  requireThat(id==='control'||variant,'unknown fixture build');
  for(const [old,replacement] of variant?.slice(2)??[]) {
    requireThat(source.split(old).length===2,'ambiguous build substitution','internal');
    source=source.replace(old,replacement);
  }
  const bytes=Buffer.from(`#!${process.execPath}\n(${source})();\n`);
  const root=join(dir,id);await mkdir(root,{mode:0o700});
  const exe=join(root,'worker.mjs');await writeFile(exe,bytes,{mode:0o700});
  return {root,exe,digest:sha(bytes)};
}
export async function qualificationProbe(id,io,seed) {
  const rng=randomStream(seed,['qualification',id]);
  const invoke=(args,bytes)=>io.command(args,bytes);
  const checkpoint='checkpoint';
  const bind=(key,v)=>invoke(['--teach','-','--checkpoint',checkpoint],JSON.stringify({key,hex:v.toString('hex')}));
  const train=b=>invoke(['--train','-','--checkpoint',checkpoint],b);
  const view=async()=>JSON.parse(await invoke(['--decompile','root','--checkpoint',checkpoint]));
  if(id==='M1'||id==='M2') {
    const left=rng.bytes(20),right=rng.bytes(320),prefix='Here is the value of the selected attribute. ';
    await bind('first',left);await bind('second',right);
    async function recall(key,expected) {
      const bytes=await invoke(['--chat','--checkpoint',checkpoint],JSON.stringify({op:'get',key,prefix,
        suffix:'Please give the value now. '}));
      const read=JSON.parse(await io.read('reads.json'));
      requireThat(read.key===key&&typeof read.lanes==='string','missing HQ read','integrity');
      return {match:bytes.equals(Buffer.concat([Buffer.from(prefix),expected,Buffer.from('\n')])),read,output:bytes.toString('hex')};
    }
    await train(rng.bytes(16));
    const recent=await recall('first',left);
    await train(rng.bytes(48));
    const long=[await recall('second',right),await recall('first',left)];
    const pass=recent.match&&long.every(r=>r.match);
    const killed=id==='M1'?!recent.match&&long.every(r=>!r.match && /^0+$/.test(r.read.lanes)&&
      r.read.access.route.every(x=>x===0)&&r.read.access.fastRoute.every(x=>x===0)&&r.read.access.fastBinding.flat().every(x=>x===0)):
      recent.match&&long.every(r=>!r.match&&r.read.age===64&&r.read.lanes==='');
    return {pass,killed,recent,long};
  }
  if(id==='M3') {
    const data=Buffer.from([33,42,42,33,42]);await train(data);
    const base=await view(),seen=await invoke(['--chat','--checkpoint',checkpoint],JSON.stringify({op:'compose',x:33,y:42}));
    await train(Buffer.concat(Array(10).fill(data)));
    const end=await view(),x=160+rng.integer(20),y=200+rng.integer(20);
    const reply=await invoke(['--chat','--checkpoint',checkpoint],JSON.stringify({op:'compose',x,y}));
    const exact=reply.equals(Buffer.from([y,x,y,10])),known=seen.equals(Buffer.from([42,33,42,10]));
    const growth=end.nodes>base.nodes&&JSON.stringify(end.trie).length>JSON.stringify(base.trie).length;
    return {pass:known&&exact&&!growth,killed:known&&!exact&&growth,known,exact,base,end,output:reply.toString('hex')};
  }
  if(id==='M4') {
    const old=rng.bytes(16),next=rng.bytes(16);
    await bind('first',old);
    const pinned=JSON.parse(await invoke(['--seal','--checkpoint',checkpoint]));
    await bind('first',next);
    await invoke(['--verify-checkpoint',checkpoint]);
    const actual=(await view()).stage,consistent=sha(actual.payload)===actual.digest;
    const equal=actual.digest===pinned.digest&&actual.payload===pinned.payload;
    return {pass:consistent&&equal,killed:consistent&&!equal&&actual.payload.includes(next.toString('hex').slice(0,8)),pinned,actual};
  }
  const noise=rng.bytes(64);
  // The public trigger is a repeated draw, not a trigger flag delivered to the worker.
  noise[2]=noise[1];
  const result=await io.steps(noise);
  const rows=result.traces;
  const total=a=>a.reduce((s,v)=>s+BigInt(v),0n);
  const at=rows.findIndex(t=>id==='M5'?total(t.before)!==total(t.after):
    id==='M6'?t.minted!==null:t.ops>4);
  const first=at<0?null:rows[at];
  const killed=first!==null&&(id==='M5'?first.byte===first.quote.top&&total(first.after)>total(first.before):
    id==='M6'?first.minted===first.byte&&first.byte===(at?rows[at-1].byte:0):first.reads.length===at&&first.ops===at+1);
  return {pass:at<0,killed,first,rows,frequencies:result.frequencies};
}
export async function qualify(dir,makeIO,seed,onPair) {
  const control=await buildQualification(dir,'control');
  const results=[];
  for(const [id,predicate] of variants) {
    const mutant=await buildQualification(dir,id);
    const pair={id,predicate,control_sha256:control.digest,mutant_sha256:mutant.digest};
    for(const [arm,build] of [['control',control],['mutant',mutant]]) {
      try {
        const cwd=join(build.root,id+'-'+arm);await mkdir(cwd);
        pair[arm]=await qualificationProbe(id,makeIO(build.exe,cwd),seed);
      } catch(err) {pair.error={reason:err.reason??'internal',message:err.message};break;}
    }
    pair.killed=!!(pair.control?.pass&&pair.mutant?.killed&&!pair.mutant.pass&&!pair.error);
    results.push(pair);await onPair?.(pair);
  }
  return results;
}
