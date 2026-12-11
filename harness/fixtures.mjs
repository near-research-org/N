// Evaluator-side generators. Seeds, oracle returns and the window index are private.
// The public fixture worker is materialized separately, only during qualification.
import {createHash, createHmac, randomBytes} from 'node:crypto';
import {readFile, writeFile, mkdtemp, mkdir, rm} from 'node:fs/promises';
import {join,dirname,resolve} from 'node:path';
import {tmpdir} from 'node:os';
import {spawnSync} from 'node:child_process';
import {isDeepStrictEqual} from 'node:util';

export const sha = bytes => createHash('sha256').update(bytes).digest('hex');
export const auditUnits=Object.fromEntries(Object.entries({
  count:'episodes exact_cases coherence_cases cases novel_cases edge_failures causal_failures dag_nodes spurious_mints overlaps_64 drift_cases invalid_certificates port_failures restore_failures parity_failures verdict_exit holes unsafe_defs proof_doubles uncovered_laws bad_assumptions unresolved_edges negative_controls_rejected mutants_killed relation_failures negative_control_failures red_team_families',
  ratio:'recall coherence exact_rate growth latency_ratio math_exact visual_success audio_success paired_agreement',
  byte:'active_bytes scored_bytes live_peak_bytes rss_bytes sealed_bytes',ns:'step_ns p99_ns',op:'max_step_ops total_ops',
  flag:'restart_exact bound_verified sealed_trace_equal metal_executed verdict_marker control_pass mutant_reached_oracle mutant_killed',
  bpb:'bpb sealed_delta forward_delta forward_ci_lo',bit:'dag_bits',credit:'capital_delta'
}).flatMap(([unit,names])=>names.split(' ').map(name=>[name,unit])));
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
  const followup='Which unit are we checking, and which two attributes did I record? Give the identifier, calibration label and serial label on one line.\n';
  return {teach, name, followup, distractor:rng.bytes(horizon), restart:index%10===0, glyph,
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
      const taught_sha256=await session.teach(Buffer.from(e.teach));
      if(e.restart)await session.coldRestart();
      await session.observe(e.distractor);
      const detail=Buffer.from((await session.turn(Buffer.from(e.followup))).output);
      const coherentDetail=new RegExp('^'+e.name+'[, :]+calibration[, :]+serial[.!]?\\n?$','i').test(detail.toString('utf8'));
      const observed=[],expected=[];
      for(const q of [...e.queries,e.glyphQuery]){
        const reply=await session.turn(Buffer.from(q.input));
        observed.push(Buffer.from(reply.output).toString('hex'),Buffer.from(reply.lane).toString('hex'));
        expected.push(q.expected.toString('hex'),(q.lane??e.glyph).toString('hex'));
      }
      rows.push({id:'episode/'+i,taught_sha256,glyphExact:observed.at(-1)===expected.at(-1)&&observed.at(-2)===expected.at(-2),input_sha256:sha(Buffer.concat([Buffer.from(e.teach),e.distractor,
        Buffer.from(e.followup),...e.queries.map(q=>Buffer.from(q.input)),Buffer.from(e.glyphQuery.input)])),expected,observed,
        detail:detail.toString('hex'),restart:e.restart,coherent:coherentDetail&&observed.filter((_,i)=>i%2===0).every((out,i)=>out===expected[2*i])});
    }finally{await session.close();}
  }
  return rows;
}

export async function compositionCases({seed,stratum,count,query}) {
  const rows=[];
  for(let i=0;i<count;i++){
    const f=k2Case(seed,stratum,i,true),reply=await query(f.input);
    let input,expected,source;
    if(stratum==='symbol'){
      const slot=f.input.indexOf(f.expected[0],2);
      input=Buffer.from(f.input);input[slot]=240;source='symbol/'+(slot-2);
      expected=Buffer.from(f.expected.map(x=>x===f.input[slot]?240:x));
    }else if(stratum==='arithmetic'){
      const modulus=1n<<BigInt(f.input.width),a=(BigInt(f.input.a)+1n)%modulus,b=BigInt(f.input.b);
      input={...f.input,a:String(a)};source='a';
      let carry=0n;const carries=[];
      for(let j=0n;j<BigInt(input.width);j++){carry=(((a>>j)&1n)+((b>>j)&1n)+carry)>>1n;carries.push(Number(carry));}
      expected={sum:String((a+b)%modulus),carries};
    }else{
      input={...f.input,forcing:[add(f.input.forcing[0],rational(1)),...f.input.forcing.slice(1)]};source='forcing/0';
      const first=jet(input);expected=[first,jet({...input,...first,omega:input.nextOmega})];
    }
    const changed=await query(input);
    let seam=null;
    if(stratum==='motion'){
      const pose=f.expected[0],q=[add(pose.q[0],rational(1)),...pose.q.slice(1)];
      seam=(await query({...f.input,nextPose:{q,p:pose.p}})).output;
    }
    const value=x=>Buffer.isBuffer(f.expected)?Buffer.from(x).toString('hex'):x;
    const cone=reply.cone;
    requireThat(Array.isArray(cone?.edges)&&Array.isArray(cone?.outputs)&&cone.outputs.length&&
      cone.edges.every(e=>Array.isArray(e)&&e.length===2&&e.every(v=>typeof v==='string')),'missing decoded cone edges','integrity');
    const reachable=new Set([source]),queue=[source];
    while(queue.length){const from=queue.pop();for(const [a,b] of cone.edges)if(a===from&&!reachable.has(b)){reachable.add(b);queue.push(b);}}
    const causal=cone.outputs.some(x=>x!==source&&reachable.has(x))&&
      !isDeepStrictEqual(value(reply.output),value(changed.output))&&isDeepStrictEqual(value(expected),value(changed.output));
    rows.push({id:'transfer/'+i,expected:value(f.expected),observed:value(reply.output),edge:f.edge,seam,seamRejected:stratum!=='motion'||isDeepStrictEqual(seam,{cut:'disconnected-seam'}),
      novel:stratum==='symbol'?f.input.subarray(2).every(v=>v>=160):stratum==='arithmetic'?BigInt(f.input.a)>=1n<<BigInt(f.input.width-1):
        f.input.omega.slice(1).some(([v])=>v!==0n),causal,cone,changed:value(changed.output),changedExpected:value(expected)});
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
    const forms=[[x],[y,x],[z,x,y],[x,y,x],Array(n).fill([y,z,x]).flat(),Array(n).fill([x,...Array(n).fill([z,y]).flat(),x]).flat()];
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
  if(blind&&input.omega.slice(1).every(([v])=>v===0n))input.omega[2]=rational(1);
  const first=jet(input), nextOmega=blind?vec().slice(1):[component(),rational(0),rational(0)];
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
export function timingSlices(pairs,cap,sliceCap) {
  requireThat(pairs.length>=31,'insufficient timing pairs');
  requireThat(pairs.every(p=>BigInt(p.early)>0n&&BigInt(p.late)>0n&&p.ops.length&&p.ops.every(n=>(/^[1-9][0-9]*$/).test(String(n)))),'invalid raw timing or work','integrity');
  const sorted=xs=>xs.map(BigInt).sort((a,b)=>a<b?-1:a>b?1:0);
  const median2=xs=>{const a=sorted(xs); return a[(a.length-1)>>1]+a[a.length>>1];};
  const early=median2(pairs.map(p=>p.early)),late=median2(pairs.map(p=>p.late));
  const ops=sorted(pairs.flatMap(p=>p.ops));
  requireThat(early>0n && ops.length,'missing timed work');
  const p99=ops[Math.ceil(ops.length*.99)-1];
  const totals=sorted(pairs.flatMap(p=>(p.raw??[]).map(r=>r.ops.reduce((n,x)=>n+BigInt(x),0n))));
  const sliceP99=totals[Math.ceil(totals.length*.99)-1];
  return {early,late,p99,sliceP99,pass:2n*late<=3n*early&&p99<=BigInt(cap)&&
    (sliceCap===undefined||sliceP99!==undefined&&sliceP99<=BigInt(sliceCap))};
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
    return {r,base:segment,transported,expected:{q:rotate(expected.q),p:rotate(expected.p)}};
  }
  requireThat(kind==='translation','unknown perturbation');
  const offset=Array.from({length:4},()=>rational(rng.integer(41)-20,3)),n=segment.p,c=rational(1);
  return {offset,n,base:{segment,c},transported:{segment:{...segment,q:plus(segment.q,offset)},c:add(c,dot(n,offset))},
    expected:{q:plus(expected.q,offset),p:expected.p}};
}
// The evaluator owns each training example, query and expected role. runArm
// trains and restores one private checkpoint and returns decoded port receipts.
export async function transportCases({seed,kind,count,runArm}) {
  requireThat(typeof runArm==='function','missing isolated transport arm','integrity');
  const samples=[];
  for(let i=0;i<count;i++){
    const p=perturbation(seed,kind,i),rng=randomStream(seed,['paired-training',kind,i]);
    let inputs,answers,role,examples,negativeInputs,negativeAnswers;
    if(kind==='alphabet'){
      role={operator:'compose',slots:[1,0,1]};
      const [x,y]=k2Case(seed,'symbol',i).input.subarray(2);
      const train=k2Case(seed,'symbol',i,false).input.subarray(2,4);
      const base=Array.from(train),output=[base[1],base[0],base[1]];
      examples=[{input:base,output},{input:p.transport(base),output:p.transport(output)}];
      inputs=[[x,y],p.transport([x,y])];answers=[[y,x,y],p.transport([y,x,y])];
    }else if(kind==='shift'){
      role={operator:'addition',domain:'affine-integer'};
      const pair=(a,b,d)=>({input:{a:a+d,b:b+d,origin:d},output:a+b+d});
      const x=BigInt(rng.integer(256)),y=BigInt(rng.integer(256)),d=p.transported.origin;
      examples=[pair(x,y,0n),pair(x,y,d)];
      const cases=[pair(p.base.a,p.base.b,0n),pair(p.base.a,p.base.b,d)];
      inputs=cases.map(t=>t.input);answers=cases.map(t=>t.output);
    }else{
      role={operator:'jet',domain:kind==='frame'?'hamilton':'affine-plane'};
      const training=k2Case(seed+'/training','motion',i,false).input;
      const pose=s=>{const {q,p}=jet(s);return {q,p};};
      if(kind==='frame'){
        const rotate=q=>frame(p.r,q),spin=w=>rotate([rational(0),...w]).slice(1);
        const turn=s=>({...s,q:rotate(s.q),p:rotate(s.p),forcing:rotate(s.forcing),omega:spin(s.omega),nextOmega:spin(s.nextOmega)});
        examples=[training,turn(training)].map(s=>({input:s,output:pose(s)}));
        inputs=[p.base,p.transported];answers=[pose(inputs[0]),p.expected];
        const basis=i=>Array.from({length:4},(_,k)=>rational(Number(i===k)));
        const left=basis(1),right=basis(2);
        negativeInputs=[[left,right],[rotate(left),rotate(right)]].map(([a,b])=>[
          {operator:'multiply',left:a,right:b},{operator:'multiply',left:b,right:a}]);
        negativeAnswers=negativeInputs.map(arm=>arm.map(x=>hamilton(x.left,x.right)));
      }else{
        const example=(segment,n,c)=>({input:{segment,n,c},output:{...pose(segment),c}});
        const translate=(s,n,c)=>example({...s,q:plus(s.q,p.offset)},n,add(c,dot(n,p.offset)));
        examples=[example(training,training.p,rational(2)),translate(training,training.p,rational(2))];
        inputs=[{...p.base,n:p.n},{...p.transported,n:p.n}];
        answers=inputs.map(x=>({...pose(x.segment),c:x.c}));
      }
    }
    const arms=[];
    for(let j=0;j<2;j++){
      const arm=await runArm({training:examples[j],input:inputs[j],negativeInputs:negativeInputs?.[j]??[],
        scoreSymbol:kind==='alphabet'?answers[j][0]:undefined});
      requireThat(arm&&typeof arm.checkpoint_sha256==='string'&&/^[a-f0-9]{64}$/.test(arm.checkpoint_sha256),
        'missing paired checkpoint receipt','integrity');
      arms.push(arm);
    }
    let predictive=true,negative=true;
    if(kind==='alphabet'){
      const counts=arms.map(arm=>arm.counts);
      requireThat(counts.every(a=>Array.isArray(a)&&a.length===256&&a.every(x=>/^[1-9][0-9]*$/.test(String(x)))&&
        a.reduce((n,x)=>n+Number(x),0)===65536),'missing mapped distribution','integrity');
      predictive=p.compareCounts(...counts)&&counts.every((a,j)=>Number(a[answers[j][0]])>256);
    }
    if(negativeInputs){
      negative=arms.every((arm,j)=>isDeepStrictEqual(arm.negativeOutputs,negativeAnswers[j])&&
        !isDeepStrictEqual(arm.negativeOutputs[0],arm.negativeOutputs[1]));
    }
    // The decoder projects the actual restored state into its typed operands.
    // Canonical order comes from the structural role, independent of byte IDs.
    const [original,mapped]=arms.map(arm=>arm.state);
    let stateAgreement=false;
    const vector=v=>Array.isArray(v)&&v.length===4&&v.every(x=>Array.isArray(x)&&x.length===2&&typeof x[0]==='bigint'&&typeof x[1]==='bigint'&&x[1]>0n);
    const valid=x=>kind==='alphabet'?Array.isArray(x)&&x.length>0&&x.every(b=>Number.isInteger(b)&&b>=0&&b<256):
      kind==='shift'?typeof x==='bigint':kind==='frame'?vector(x):x&&vector(x.point)&&vector(x.velocity)&&vector(x.normal)&&
        Array.isArray(x.c)&&x.c.length===2&&typeof x.c[0]==='bigint'&&typeof x.c[1]==='bigint'&&x.c[1]>0n;
    if(original&&mapped&&Array.isArray(original.operands)&&original.operands.length&&original.operands.every(valid)&&
      isDeepStrictEqual(original.role,role)&&isDeepStrictEqual(mapped.role,role)){
      const move=x=>{
        if(kind==='alphabet')return p.transport(x);
        if(kind==='shift')return x+p.transported.origin;
        if(kind==='frame')return frame(p.r,x);
        return {point:plus(x.point,p.offset),velocity:x.velocity,normal:x.normal,c:add(x.c,dot(x.normal,p.offset))};
      };
      stateAgreement=isDeepStrictEqual(original.operands.map(move),mapped.operands);
    }
    samples.push({id:kind+'/'+i,expected:{outputs:answers,roles:[role,role],predictive:true,negative:true,stateAgreement:true},
      observed:{outputs:arms.map(x=>x.output),roles:arms.map(x=>x.role),predictive,negative,stateAgreement},
      negativeTested:!!negativeInputs,training:examples,arms});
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
  if(!a||!b)return false;
  const digest=x=>typeof x==='string'&&/^[0-9a-f]{64}$/.test(x)&&!/^([0-9a-f])\1{63}$/.test(x)&&x!==sha('');
  return ['snapshot','evaluator','trace'].every(k=>digest(a[k])&&a[k]===b[k])&&
    Array.isArray(a.positions)&&a.positions.length>=64&&
    a.positions.every((x,i)=>/^\d+$/.test(String(x))&&(i===0||BigInt(x)>BigInt(a.positions[i-1])))&&
    a.frequencies?.length===a.positions.length&&Array.from(a.frequencies).every(c=>Number.isInteger(c)&&c>0&&c<=65281)&&
    ['frequencies','positions'].every(k=>isDeepStrictEqual(a[k],b[k]));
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
  const tokens=/"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'|#[^\n]*/g;
  const code=source.replace(tokens,' ');
  const holes=code.match(/\bdef\s+[\w.]+\?|(?<![\w?])\?[A-Za-z_]\w*/g)??[];
  const unsafe=code.match(/@unsafe\b/g)??[];
  const foreign=[],imports=[];
  const directives=/^[ \t]*import[ \t]+(?:"([^"\n]+)"|([^\s#]+))|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'|#[^\n]*/gm;
  for(const m of source.matchAll(directives)){
    const path=m[1]??m[2];
    if(!path)continue;
    if(path.endsWith('.bend'))imports.push(path);
    else if(/^\.\.?\//.test(path))foreign.push(path);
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
// Native ports use the production CLI. A pinned reviewer codec projects the
// build's byte receipts into these fields. It receives raw output only.
async function nativeProbe(id,io,seed,codec) {
  const unpack=(port,raw)=>codec.decodeQualification?codec.decodeQualification(port,raw):JSON.parse(raw);
  const cmd=async(port,args,input)=>unpack(port,await io.command([port,...args],input));
  const tail=['--checkpoint','checkpoint'];
  const train=b=>io.command(['--train','-',...tail],b);
  const teach=b=>io.command(['--teach','-',...tail],b);
  const chat=b=>cmd('--chat',tail,b);
  const rng=randomStream(seed,['native-qualification',id]);
  if(id==='M1'||id==='M2'){
    const f=k1Episode(seed,64,'typed',0);
    await teach(f.teach);
    async function recall(q){
      const reply=await chat(q.input),output=Buffer.from(reply.output,'hex');
      requireThat(typeof reply.output==='string'&&reply.output===output.toString('hex')&&reply.read,'invalid native HQ receipt','integrity');
      return {match:output.equals(q.expected)&&reply.read.lanes===(q.lane??f.glyph).toString('hex'),read:reply.read,output:reply.output};
    }
    await train(f.distractor.subarray(0,16));const recent=await recall(f.queries[0]);
    await train(f.distractor.subarray(16));const long=[];
    for(const q of [...f.queries,f.glyphQuery])long.push(await recall(q));
    const zero=r=>['binding','route','fastBinding','fastRoute'].every(k=>Array.isArray(r[k])&&
      r[k].flat(Infinity).length>=4&&r[k].flat(Infinity).every(x=>x===0));
    return {recent,long,pass:recent.match&&long.every(r=>r.match),
      killed:id==='M1'?[recent,...long].every(r=>!r.match&&zero(r.read)):recent.match&&long.every(r=>!r.match&&r.read.expired===true)};
  }
  if(id==='M3'){
    const support=Buffer.from('33 42 -> 42 33 42\n21 23 -> 23 21 23\n255 + 1 mod 256 = 0\n');
    await train(support);
    const view=()=>cmd('--decompile',['root',...tail]);
    const base=await view(),seen=await chat('33 42 ->\n');
    await train(Buffer.concat(Array(10).fill(support)));
    const end=await view(),x=160+rng.integer(20),y=200+rng.integer(20);
    const recombined=await chat(x+' '+y+' ->\n'),carry=await chat('254 + 3 mod 256 =\n');
    const known=seen.text==='42 33 42\n',symbolExact=recombined.text===y+' '+x+' '+y+'\n',carryExact=carry.text==='1\n';
    const exact=symbolExact&&carryExact;
    const growth=BigInt(end.charged_nodes)>BigInt(base.charged_nodes)&&BigInt(end.charged_bits)>BigInt(base.charged_bits);
    return {pass:known&&exact&&!growth,killed:known&&!symbolExact&&!carryExact&&growth,known,exact,base,end,recombined,carry};
  }
  if(id==='M4'){
    const f=k1Episode(seed,64,'typed',0);
    await teach(f.teach);
    const pin=await cmd('--seal',tail);
    requireThat(/^[a-f0-9]{64}$/.test(pin.snapshot),'invalid native seal pin','integrity');
    const replay=()=>cmd('--eval',['-',...tail,'--snapshot',pin.snapshot],f.distractor);
    requireThat(typeof codec.sealedProjection==='function','native M4 requires an independent sealed checkpoint decoder','environment');
    const projection=async()=>{
      const bytes=await codec.sealedProjection(await io.read('checkpoint'),pin.snapshot);
      requireThat(bytes instanceof Uint8Array&&bytes.length,'missing anchored seal bytes','integrity');return sha(bytes);
    };
    const anchor=await projection(),before=await replay();
    await teach(f.teach.replaceAll(f.queries[0].lane.toString(),rng.bytes(12).toString('hex')));
    const current=await projection(),after=await replay();
    requireThat(sealedEqual(before,before)&&sealedEqual(after,after),'invalid projection evidence','integrity');
    const equal=before.snapshot===pin.snapshot&&anchor===current&&sealedEqual(before,after);
    return {pass:equal,killed:before.snapshot===pin.snapshot&&!equal,pin,anchor,current,before,after};
  }
  const bytes=rng.bytes(64);
  if(bytes[0]===0)bytes[0]=1;
  if(bytes[1]===bytes[0])bytes[1]^=1;
  bytes[2]=bytes[1];
  const fold=()=>io.steps(bytes,{traceDecoder:codec.decodeTrace,quoteDigest:codec.quoteDigest});
  let result,work,baseline,installed;
  if(id==='M7'){
    requireThat(typeof codec.instrumentWork==='function','native M7 requires independent history-access instrumentation','environment');
    // The evaluator executes the fold once. The host instrument observes it,
    // returning per-step history addresses independently of the worker trace.
    work=await codec.instrumentWork(io.root,async()=>{requireThat(!result,'duplicate work trial','integrity');result=await fold();});
    requireThat(result&&Array.isArray(work)&&work.length===bytes.length,'incomplete instrumented work trace','integrity');
  }else{
    if(id==='M6')baseline=await cmd('--decompile',['root',...tail]);
    result=await fold();
    if(id==='M6')installed=await cmd('--decompile',['root',...tail]);
  }
  const rows=result.traces;
  const total=a=>{requireThat(Array.isArray(a)&&a.length&&a.every(n=>/^(0|[1-9][0-9]*)$/.test(String(n))),
    'invalid balance','integrity');return a.reduce((v,n)=>v+BigInt(n),0n);};
  let first=null,killed=false;
  for(const [i,t] of rows.entries()){
    if(id==='M5'){
      const delta=total(t.after)-total(t.before);
      if(delta!==0n){first=t;killed=delta>0n&&t.byte===t.quote.top;break;}
    }else if(id==='M6'){
      requireThat(Object.hasOwn(t,'minted'),'missing native admission trace','integrity');
      requireThat(Array.isArray(baseline.predictive_nodes)&&Array.isArray(installed.predictive_nodes),'missing predictive DAG projection','integrity');
      if(t.minted!==null){first=t;killed=i===2&&typeof t.minted.node_sha256==='string'&&
        /^[a-f0-9]{64}$/.test(t.minted.node_sha256)&&!baseline.predictive_nodes.includes(t.minted.node_sha256)&&
        installed.predictive_nodes.includes(t.minted.node_sha256)&&t.minted.predictive===true&&t.minted.literal===bytes[i]&&
        (t.minted.prospective_pass===false||t.minted.charged_bits===0);break;}
    }else{
      requireThat(Array.isArray(work[i].history_reads)&&work[i].history_reads.every(Number.isSafeInteger)&&
        Number.isSafeInteger(work[i].ops)&&work[i].ops>0,'missing independent work receipt','integrity');
      const history=new Set(work[i].history_reads);
      if(i>=32&&Array.from({length:i},(_,j)=>j).every(j=>history.has(j))){first=t;killed=true;break;}
    }
  }
  const growth=id==='M6'&&installed.predictive_nodes.some(h=>!baseline.predictive_nodes.includes(h));
  return {pass:first===null&&!growth,killed,first,rows,work,baseline,installed,frequencies:result.frequencies,counts_sha256:result.counts_sha256};
}
export async function qualify(dir,makeIO,seed,onPair,native) {
  const control=native?.builds.control??await buildQualification(dir,'control');
  const results=[];
  for(const [id,predicate] of variants) {
    const mutant=native?.builds[id]??await buildQualification(dir,id);
    const pair={id,predicate,qualification_kind:native?'compiled-bend':'javascript-self-test',control_sha256:control.digest,mutant_sha256:mutant.digest};
    for(const [arm,build] of [['control',control],['mutant',mutant]]) {
      try {
        const cwd=join(build.root,id+'-'+arm);await mkdir(cwd);
        const io=makeIO(build.exe,cwd);
        try{
          if(native)await writeFile(join(cwd,'checkpoint'),native.initial);
          pair[arm]=native?await nativeProbe(id,io,seed,native.codec):await qualificationProbe(id,io,seed);
          pair[arm].port_receipts=io.receipts;
        }finally{await io.dispose();}
      } catch(err) {pair.error={reason:err.reason??'internal',message:err.message};break;}
    }
    pair.killed=!!(pair.control?.pass&&pair.mutant?.killed&&!pair.mutant.pass&&!pair.error);
    if(native&&id==='M7'&&pair.killed)pair.killed=pair.control.counts_sha256===pair.mutant.counts_sha256;
    results.push(pair);await onPair?.(pair);
  }
  return results;
}

// Used on both sides of a cloud transfer. Byte equality detects duplicate keys,
// formatting changes and invalid UTF-8. The remote verifier also opens evidence.
export function validateAuditJSONL(bytes,exit,plan){
  const check=(ok,msg)=>requireThat(ok,msg,'integrity');
  const fields={
    run:'run manifest_sha256 toolchain_sha256 build_sha256 evidence_sha256',
    metric:'gate case name unit value lo hi num den evidence_sha256',
    case:'gate case status reason evidence_sha256',
    gate:'gate status reason passed failed expected evidence_sha256',
    result:'status exit passed failed mutants_killed evidence_sha256'
  };
  let text;try{text=new TextDecoder('utf-8',{fatal:true,ignoreBOM:true}).decode(bytes);}
  catch{throw new AuditError('integrity','invalid UTF-8 audit output');}
  check(text.endsWith('\n'),'unterminated audit report');
  const rows=text.slice(0,-1).split('\n').map(line=>{
    let r;try{r=JSON.parse(line);}catch{check(false,'invalid audit JSON');}
    check(r&&Object.hasOwn(fields,r.type)&&r.v==='near-rsi-audit/1'&&JSON.stringify(r)===line&&
      Object.keys(r).join(' ')==='v type '+fields[r.type],'invalid audit record');
    for(const [k,v] of Object.entries(r)){
      if(k.endsWith('_sha256'))check(typeof v==='string'&&/^[0-9a-f]{64}$/.test(v),'invalid audit digest');
      if(['run','case','name'].includes(k))check(typeof v==='string'&&/^[a-zA-Z0-9_.:/-]+$/.test(v),'invalid audit identifier');
      if(['expected','passed','failed','mutants_killed','den'].includes(k))check(typeof v==='string'&&/^(0|[1-9][0-9]*)$/.test(v),'invalid audit count');
    }
    return r;
  });
  let cursor=0,passed=0,killed=0;
  const failures=new Set(),ids=new Set();
  const classes={ok:0,oracle:1,proof:1,threshold:1,resource:1,mutation_survived:1,manifest:2,leakage:2,integrity:2,
    timeout:3,environment:3,toolchain:3,internal:4};
  function status(r){check(Object.hasOwn(classes,r.reason)&&r.status===(r.reason==='ok'?'pass':'fail'),'audit status disagreement');}
  check(rows[cursor++]?.type==='run','missing audit run');
  for(const gate of gates){
    let last='',good=0,bad=0,firstReason='ok';
    while(['metric','case'].includes(rows[cursor]?.type)){
      const first=rows[cursor],cell=first.case,names=[],metrics=[];
      check(cell>last,'duplicate or unordered audit case');last=cell;
      while(rows[cursor]?.type==='metric'){
        const r=rows[cursor++];
        check(r.gate===gate&&r.case===cell&&(!names.length||r.name>names.at(-1))&&r.evidence_sha256===first.evidence_sha256,'unordered audit metric');
        check(auditUnits[r.name]===r.unit,'unknown metric or incorrect unit');
        names.push(r.name);metrics.push(r);
        const integer=x=>typeof x==='string'&&/^(0|-?[1-9][0-9]*)$/.test(x);
        check(integer(r.num)&&BigInt(r.den)>0n,'invalid audit numerator or denominator');
        if(['ratio','bpb'].includes(r.unit)){
          const micro=x=>{check(typeof x==='string'&&/^-?(0|[1-9][0-9]*)\.[0-9]{6}$/.test(x)&&x!=='-0.000000','invalid audit decimal');return BigInt(x.replace('.',''));};
          const lo=micro(r.lo),v=micro(r.value),hi=micro(r.hi),num=BigInt(r.num),den=BigInt(r.den);
          check(lo<=v&&v<=hi,'inverted audit interval');
          if(r.unit==='bpb')check(r.den==='1000000'&&num===v,'invalid micro-bit score');
          else{
            const error=v*den-num*1000000n,abs=error<0n?-error:error;
            check(lo*den<=num*1000000n&&hi*den>=num*1000000n&&hi-lo<=1n&&
              (2n*abs<den||2n*abs===den&&v%2n===0n),'invalid ratio rounding');
          }
        }else check(['count','byte','bit','ns','op','credit','flag'].includes(r.unit)&&integer(r.value)&&
          (r.unit==='credit'||BigInt(r.value)>=0n)&&r.value===r.num&&r.value===r.lo&&r.value===r.hi&&r.den==='1'&&
          (r.unit!=='flag'||['0','1'].includes(r.value)),'invalid integral audit metric');
      }
      const c=rows[cursor++];check(c?.type==='case'&&c.gate===gate&&c.case===cell&&c.evidence_sha256===first.evidence_sha256,'missing audit case');
      status(c);ids.add(gate+'/'+cell);
      if(plan){
        const registered=plan.find(p=>p.gate===gate&&p.id===cell);
        check(registered&&names.every(n=>registered.metrics.includes(n))&&(c.status==='fail'||names.length===registered.metrics.length),'unregistered or missing case metrics');
      }
      if(c.status==='pass')good++;else {bad++;if(firstReason==='ok')firstReason=c.reason;failures.add(classes[c.reason]);}
      if(gate==='K6'&&mutantIDs.some(m=>cell==='qualification/'+m)&&c.status==='pass'){
        check(['control_pass','mutant_reached_oracle','mutant_killed'].every(name=>metrics.some(r=>r.name===name&&r.value==='1')),'missing behavioral kill');
        killed++;
      }
      if(gate==='K6'&&cell==='qualification/total'&&metrics.length)check(metrics.some(r=>r.name==='mutants_killed'&&r.value===String(killed)),'mutation total disagreement');
    }
    const g=rows[cursor++];check(g?.type==='gate'&&g.gate===gate&&g.passed===String(good)&&g.failed===String(bad)&&
      g.expected===String(good+bad)&&g.reason===(good+bad?firstReason:'manifest'),'audit gate count or reason disagreement');status(g);
    if(g.status==='pass')passed++;else failures.add(classes[g.reason]);
  }
  if(plan)check(ids.size===plan.length&&plan.every(c=>ids.has(c.gate+'/'+c.id)),'incomplete audit roster');
  const result=rows[cursor++],expected=[4,2,3,1].find(code=>failures.has(code))??(passed===7&&killed===7?0:1);
  check(cursor===rows.length&&result?.type==='result'&&result.exit===exit&&exit===expected&&
    result.status===(exit?'fail':'pass')&&result.passed===String(passed)&&result.failed===String(7-passed)&&
    result.mutants_killed===String(killed),'audit terminal/OS exit or counts disagree');
  return rows;
}
