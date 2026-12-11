// CLI input (qualification): {"v":"near-rsi-fixtures/1","scope":"qualification","seed":"..."}
// Run with --mode mutate --candidate "$(command -v node)" and that public manifest.
// Release input: signed envelope {payload:<base64 JSON>,signature:<base64 Ed25519>}.
// NEAR_CUSTODIAN_KEY is a reviewer-owned PEM file outside candidate custody.
// payload: {v,seed,build_sha256,toolchain:[{path,sha256}],adapter:{path,sha256},
// cases:[{gate,id,kind,metrics:[name,...]}],initial:{path,sha256},timeout_ms,proof}.
// The signed, reviewer-authored adapter exports measure(caseId, IO, fixtures).
// It decodes build-specific receipts, runs registered perturbations and supplies raw
// evaluator observations. Metric units and acceptance thresholds are owned here.
// IO.command takes an ordinary shipping-port argv and stdin bytes. IO.steps takes
// bytes and optional {checkpoint,capability,snapshot}; the public port manifest is
// constructed here, never copied from the private manifest. IO.root is disposable.
// For full K1 the adapter exposes openSession(id,IO) with teach/observe/turn/
// coldRestart/close. For full K2, query(id,IO,input) and inspectCone(id,IO,input,
// reply) project shipping receipts. The evaluator constructs and scores each trial.
import * as F from './fixtures.mjs';
import {spawn,spawnSync} from 'node:child_process';
import {readFile,writeFile,mkdir,mkdtemp,rm,copyFile,access,readdir,lstat,realpath} from 'node:fs/promises';
import {constants} from 'node:fs';
import {join,dirname,resolve} from 'node:path';
import {homedir} from 'node:os';
import {fileURLToPath,pathToFileURL} from 'node:url';
import {createPublicKey,verify,randomUUID,createHash} from 'node:crypto';
import {createReadStream} from 'node:fs';
import {createInterface} from 'node:readline';
import {isDeepStrictEqual} from 'node:util';

const {sha,requireThat,AuditError}=F;
const here=dirname(fileURLToPath(import.meta.url));
const VERSION='near-rsi-audit/1', STEP='near-rsi-step/1';
const hex=/^[0-9a-f]{64}$/, id=/^[a-zA-Z0-9_.:/-]+$/, unsigned=/^(0|[1-9][0-9]*)$/;
const reasons={ok:0,threshold:1,oracle:1,proof:1,mutation_survived:1,resource:1,
  manifest:2,integrity:2,leakage:2,toolchain:3,timeout:3,environment:3,internal:4};
const serialize=obj=>JSON.stringify(obj,(_,v)=>typeof v==='bigint'?v.toString():v);
const assertProtocol=(condition,why)=>requireThat(condition,why,'integrity');
const units=Object.fromEntries(Object.entries({
  count:'episodes exact_cases coherence_cases cases novel_cases edge_failures causal_failures dag_nodes spurious_mints overlaps_64 drift_cases invalid_certificates port_failures restore_failures parity_failures verdict_exit holes unsafe_defs proof_doubles uncovered_laws bad_assumptions unresolved_edges negative_controls_rejected mutants_killed relation_failures negative_control_failures red_team_families',
  ratio:'recall coherence exact_rate growth latency_ratio math_exact visual_success audio_success paired_agreement',
  byte:'active_bytes scored_bytes live_peak_bytes rss_bytes sealed_bytes',ns:'step_ns p99_ns',op:'max_step_ops total_ops',
  flag:'restart_exact bound_verified sealed_trace_equal metal_executed verdict_marker control_pass mutant_reached_oracle mutant_killed',
  bpb:'bpb sealed_delta forward_delta forward_ci_lo',bit:'dag_bits',credit:'capital_delta'
}).flatMap(([unit,names])=>names.split(' ').map(name=>[name,unit])));
const mandatory={
  K1:'episodes exact_cases recall coherence_cases coherence restart_exact active_bytes max_step_ops step_ns',
  K2:'cases novel_cases exact_cases exact_rate edge_failures causal_failures',
  K3:'dag_nodes dag_bits growth spurious_mints scored_bytes bpb step_ns p99_ns latency_ratio max_step_ops total_ops active_bytes live_peak_bytes rss_bytes sealed_bytes bound_verified',
  K4:'overlaps_64 scored_bytes bpb sealed_delta sealed_trace_equal forward_delta forward_ci_lo drift_cases coherence math_exact invalid_certificates visual_success audio_success port_failures restore_failures parity_failures metal_executed',
  K5:'verdict_exit verdict_marker holes unsafe_defs proof_doubles uncovered_laws bad_assumptions unresolved_edges negative_controls_rejected capital_delta',
  K6:'control_pass mutant_reached_oracle mutant_killed mutants_killed',
  K7:'cases relation_failures paired_agreement negative_control_failures red_team_families'
};
const commands=new Set(['--train','--eval','--chat','--teach','--seal','--decompile','--render','--audio','--verify-checkpoint']);
function validKeys(obj,keys) {return obj && Object.keys(obj).join(',')===keys.join(',');}
function parseJSON(raw,context) {
  try {
    const text=new TextDecoder('utf-8',{fatal:true,ignoreBOM:true}).decode(raw);
    const value=JSON.parse(text), stack=[];
    for(const m of text.matchAll(/"(?:\\.|[^"\\])*"(\s*:)?|[{}\[\]]/g)){
      if(m[0]==='{')stack.push(new Set());
      else if(m[0]==='[')stack.push(null);
      else if(m[0]==='}'||m[0]===']')stack.pop();
      else if(m[1]){
        const name=JSON.parse(m[0].slice(0,-m[1].length)),keys=stack.at(-1);
        if(keys.has(name))throw Error('duplicate');keys.add(name);
      }
    }
    return value;
  }
  catch {throw new AuditError('manifest','invalid JSON in '+context);}
}
function canonical(raw) {
  let obj;
  try { obj=JSON.parse(raw.toString('utf8')); } catch {throw new AuditError('integrity','invalid worker JSON');}
  assertProtocol(Buffer.from(JSON.stringify(obj)).equals(raw),'noncanonical worker reply');
  return obj;
}
function argumentsOf(argv) {
  const allowed=['--manifest','--candidate','--mode','--out-evidence'],a={};
  for(let i=0;i<argv.length;i+=2){
    requireThat(allowed.includes(argv[i])&&!Object.hasOwn(a,argv[i])&&argv[i+1]&&!argv[i+1].startsWith('--'),'invalid CLI arguments');
    a[argv[i]]=argv[i+1];
  }
  requireThat(a['--candidate']&&a['--manifest'],'--candidate and --manifest are required');
  const mode=a['--mode']??'full';requireThat(['full','smoke','mutate'].includes(mode),'unknown mode');
  return {mode,exe:resolve(a['--candidate']),manifest:resolve(a['--manifest']),out:a['--out-evidence']&&resolve(a['--out-evidence'])};
}
function launchSpec(exe,cwd,args,trusted) {
  const env={PATH:'/usr/bin:/bin',LANG:'C',HOME:cwd,TMPDIR:cwd};
  if(trusted) return {exe,args,options:{cwd,env}};
  // Create a view with only the executable, system libraries and this case's scratch.
  if(process.platform==='linux') {
    const mounts=['/usr','/bin','/lib','/lib64','/sbin'].flatMap(p=>['--ro-bind-try',p,p]);
    const gpu=args.includes('2GB')?Array.from({length:16},(_,i)=>'/dev/nvidia'+i)
      .concat(['/dev/nvidiactl','/dev/nvidia-uvm','/dev/nvidia-uvm-tools']).flatMap(p=>['--dev-bind-try',p,p]):[];
    return {exe:'bwrap',args:['--die-with-parent','--new-session','--unshare-all',...mounts,
      '--ro-bind-try','/etc/ld.so.cache','/etc/ld.so.cache','--proc','/proc','--dev','/dev',...gpu,'--tmpfs','/tmp','--dir','/opt','--ro-bind',exe,'/opt/near',
      '--bind',cwd,'/work','--chdir','/work','--setenv','HOME','/work','--setenv','TMPDIR','/tmp','/opt/near',...args],options:{cwd,env}};
  }
  if(process.platform==='darwin') {
    const strings=[exe,exe+'.gpu',cwd,'/System/Library','/System/Cryptexes/OS','/usr/lib','/dev/null','/dev/urandom'].map(p=>'(subpath '+JSON.stringify(p)+')').join(' ');
    // dyld opens "/" during startup. A literal grant keeps the rest of the
    // volume, especially /System/Volumes/Data, outside the candidate profile.
    const profile=`(version 1)(deny default)(allow sysctl-read)(allow process-exec (literal ${JSON.stringify(exe)}))(allow file-read* (literal "/") ${strings})(allow file-write* (subpath ${JSON.stringify(cwd)}))(allow signal (target self))`;
    return {exe:'/usr/bin/sandbox-exec',args:['-p',profile,exe,...args],options:{cwd,env}};
  }
  throw new AuditError('environment','isolated worker unavailable');
}
function makeIO(exe,root,trusted=false,timeout=30000,rts=[]) {
  const receipts=[];
  const live=new Set();
  function spec(args){return launchSpec(exe,root,[...args,...rts],trusted);}
  function openProcess(args){
    requireThat(commands.has(args[0]),'unknown interactive candidate port');
    const s=spec(args),child=spawn(s.exe,s.args,{...s.options,stdio:['pipe','pipe','pipe']});
    live.add(child);
    const timer=setTimeout(()=>child.kill('SIGKILL'),timeout);
    child.once('close',(exit,signal)=>{
      clearTimeout(timer);live.delete(child);receipts.push({port:args[0],argv:args,exit,signal});
    });
    return child;
  }
  async function command(args,input=Buffer.alloc(0),{allowFailure=false}={}) {
    requireThat(commands.has(args[0]),'unknown candidate command');
    const s=spec(args);
    const r=spawnSync(s.exe,s.args,{...s.options,input,timeout,killSignal:'SIGKILL',maxBuffer:32<<20});
    if(r.error||r.signal) throw new AuditError(r.error?.code==='ETIMEDOUT'?'timeout':'environment',String(r.error??r.signal));
    if(!trusted && r.status!==0 && /^(?:bwrap|sandbox-exec):/.test(r.stderr?.toString()))throw new AuditError('environment','worker confinement unavailable');
    receipts.push({port:args[0],argv:args,input_sha256:sha(input),stdout_sha256:sha(r.stdout),stderr_sha256:sha(r.stderr),exit:r.status});
    if(!allowFailure) requireThat(r.status===0,'candidate command failed '+args[0]+' '+(r.stderr??'').toString().slice(0,500),'oracle');
    return allowFailure?{exit:r.status,stdout:r.stdout,stderr:r.stderr}:r.stdout;
  }
  async function steps(bytes,{checkpoint='checkpoint',capability='train',snapshot='live',traceDecoder,onTrace,
    retainRows=bytes.length<=4096}={}) {
    requireThat(bytes.length>0&&['train','eval'].includes(capability),'invalid step session');
    const suffix=randomUUID(),port='port-'+suffix+'.json',trace='trace-'+suffix+'.jsonl';
    await writeFile(join(root,port),JSON.stringify({v:STEP,checkpoint,capability,snapshot,trace}),{mode:0o400});
    const s=spec(['--bench',port]),child=spawn(s.exe,s.args,{...s.options,stdio:['pipe','pipe','pipe']});
    let timedOut=false,spawnError=null,errBytes=0,tail=Buffer.alloc(0),pending;
    let protocolFault=null;
    function fault(message) {
      protocolFault??=new AuditError('integrity',message);
      pending?.reject(protocolFault);pending=null;child.kill('SIGKILL');
    }
    child.stderr.on('data',chunk=>{errBytes+=chunk.length;if(errBytes>65536) fault('excess worker diagnostics');});
    child.on('error',err=>{spawnError=err;});
    child.stdin.on('error',()=>{});
    child.stdout.on('data',chunk=>{
      tail=Buffer.concat([tail,chunk]);
      if(!pending||tail.length>65536){fault('unsolicited or oversized worker reply');return;}
      const end=tail.indexOf(10); if(end===-1) return;
      if(end!==tail.length-1){fault('more than one worker reply');return;}
      const p=pending;pending=null;
      try{p.resolve(canonical(tail.subarray(0,end)));}catch(e){p.reject(e);}
      tail=Buffer.alloc(0);
    });
    const done=new Promise(resolve=>child.once('close',(code,signal)=>{
      pending?.reject(new AuditError(timedOut?'timeout':spawnError?'environment':'integrity','worker closed before reply'));
      resolve({code,signal});
    }));
    const timer=setTimeout(()=>{timedOut=true;child.kill('SIGKILL');},timeout);
    async function ask(type,seq,extra,reply,keys) {
      if(protocolFault) throw protocolFault;
      const line=JSON.stringify({v:STEP,type,seq,...extra})+'\n';
      const result=await new Promise((resolve,reject)=>{pending={resolve,reject};
        child.stdin.write(line,err=>{if(err)reject(new AuditError('integrity','broken worker pipe'));});});
      if(result.type==='error') {
        assertProtocol(validKeys(result,['v','type','seq','reason'])&&result.v===STEP&&result.seq===seq&&
          ['manifest','integrity','resource','internal'].includes(result.reason),'malformed worker error');
        child.stdin.end();const end=await done;
        assertProtocol(end.code!==0&&end.code!==null&&!tail.length&&!protocolFault,'invalid worker error exit');
        throw new AuditError(result.reason,'worker reported '+result.reason);
      }
      assertProtocol(validKeys(result,['v','type','seq',...keys])&&result.v===STEP&&result.type===reply&&result.seq===seq,'wrong worker reply shape/sequence');
      for(const k of keys.filter(k=>k.endsWith('_sha256'))) assertProtocol(typeof result[k]==='string'&&hex.test(result[k]),'invalid receipt digest');
      return result;
    }
    // Keep bulky forecasts outside the learner mount. Million-byte noise runs
    // need only fixed-size per-event commitments until the sink is closed.
    const frequencies=new Uint16Array(bytes.length),commitments=Buffer.alloc(bytes.length*96),settlements=[],forecasts=[];
    try {
      let state;
      for(let i=0;i<bytes.length;i++) {
        const seq=String(i),f=await ask('open',seq,{},'forecast',['state_sha256','counts','quote_sha256']);
        assertProtocol(!state||state===f.state_sha256,'state chain discontinuity');
        assertProtocol(Array.isArray(f.counts)&&f.counts.length===256&&f.counts.every(c=>typeof c==='string'&&unsigned.test(c)&&+c>0&&+c<=65536)&&
          f.counts.reduce((a,c)=>a+Number(c),0)===65536,'invalid committed distribution');
        frequencies[i]=Number(f.counts[bytes[i]]);
        Buffer.from(f.quote_sha256,'hex').copy(commitments,i*96);
        Buffer.from(sha(JSON.stringify(f.counts)),'hex').copy(commitments,i*96+32);
        if(retainRows)forecasts.push(f);
        const t=await ask('reveal',seq,{byte:String(bytes[i])},'settled',['status','state_sha256','trace_sha256']);
        assertProtocol(['ok','cut'].includes(t.status),'unknown settlement status');
        Buffer.from(t.trace_sha256,'hex').copy(commitments,i*96+64);
        if(retainRows)settlements.push(t);
        state=t.state_sha256;
      }
      const closed=await ask('close',String(bytes.length),{},'closed',['state_sha256','trace_sha256']);
      child.stdin.end();const end=await done;
      requireThat(!timedOut,'step session timeout','timeout');
      assertProtocol(end.code===0&&!spawnError&&!protocolFault&&!tail.length&&!errBytes&&closed.state_sha256===state,'bad stream termination');
      const tracePath=join(root,trace);
      assertProtocol(await realpath(tracePath).catch(()=>null)===join(await realpath(root),trace)&&
        (await lstat(tracePath)).isFile(),'missing or indirect trace sink');
      const stream=createReadStream(tracePath),digest=createHash('sha256'),traces=[];
      let i=0,lastByte;
      stream.on('data',chunk=>{digest.update(chunk);lastByte=chunk.at(-1);});
      for await(const row of createInterface({input:stream,crlfDelay:Infinity})){
        assertProtocol(i<bytes.length&&sha(row)===commitments.toString('hex',i*96+64,i*96+96),'unbound settlement trace');
        const t=traceDecoder?traceDecoder(row):canonical(Buffer.from(row));
        assertProtocol(t.seq===String(i)&&t.byte===bytes[i]&&sha(JSON.stringify(t.quote))===commitments.toString('hex',i*96,i*96+32)&&
          sha(JSON.stringify(t.quote.counts))===commitments.toString('hex',i*96+32,i*96+64),'unbound quote/event');
        if(retainRows)traces.push(t);
        if(onTrace)await onTrace(t,i);
        i++;
      }
      assertProtocol(i===bytes.length&&lastByte===10&&digest.digest('hex')===closed.trace_sha256,'incomplete or unbound final trace');
      receipts.push({port:'--bench',capability,snapshot,input_sha256:sha(bytes),trace_sha256:closed.trace_sha256,state_sha256:closed.state_sha256});
      return {frequencies,forecasts,settlements,traces,closed,tracePath,interval:F.score(frequencies)};
    } finally {clearTimeout(timer);child.stdin.destroy();child.kill('SIGKILL');await done;}
  }
  return {root,command,steps,openProcess,receipts,dispose:async()=>{
    await Promise.all([...live].map(child=>new Promise(resolve=>{
      child.once('close',resolve);child.kill('SIGKILL');
    })));
  },read:async path=>{
    const p=await realpath(resolve(root,path));
    assertProtocol(p.startsWith(await realpath(root)+'/')&&(await lstat(p)).isFile(),'receipt outside case directory');
    return readFile(p);
  }};
}

const floor=(n,d)=>n<0n?(n-d+1n)/d:n/d;
function nearest(n,d) {
  const q=floor(n,d),r=n-q*d;
  return r*2n>d||(r*2n===d&&q%2n!==0n)?q+1n:q;
}
function fixed(n) {
  const s=n<0n?'-':'';n=n<0n?-n:n;
  return s+String(n/1000000n)+'.'+String(n%1000000n).padStart(6,'0');
}
function metric(name,x) {
  const unit=units[name];assertProtocol(!!unit,'unknown metric '+name);
  if(unit==='ratio'||unit==='bpb') {
    const lo=BigInt(x.lo??x.num),hi=BigInt(x.hi??x.num),den=BigInt(x.den),micro=1000000n;
    assertProtocol(den>0n&&lo<=hi,'invalid metric interval');
    const point=nearest((hi+lo)*micro,2n*den);
    if(unit==='bpb') assertProtocol(nearest(lo*micro,den)===nearest(hi*micro,den),'BPB precision insufficient for nearest display');
    if(unit==='ratio') assertProtocol(lo===hi,'ratio must carry its numerator');
    return {name,unit,value:fixed(point),lo:fixed(floor(lo*micro,den)),hi:fixed(-floor(-hi*micro,den)),
      num:String(unit==='ratio'?lo:point),den:unit==='ratio'?String(den):'1000000'};
  }
  const v=String(x);
  assertProtocol(/^(?:0|-?[1-9][0-9]*)$/.test(v)&&(unit==='credit'||BigInt(v)>=0n)&&
    (unit!=='flag'||v==='0'||v==='1'),'invalid integral metric');
  return {name,unit,value:v,lo:v,hi:v,num:v,den:'1'};
}
function ratio(num,den){return {num,den};}
function qualificationPlan() {
  const cells={K1:['binding'],K2:['composition'],K3:['noise-and-work'],K4:['anchored-seal'],K5:['kernel-and-capital'],K6:[...F.mutantIDs,'total'],K7:['transport']};
  return F.gates.flatMap(gate=>cells[gate].map(s=>({gate,id:'qualification/'+s})));
}
const failure=e=>({reason:Object.hasOwn(reasons,e.reason)?e.reason:'internal',message:String(e.message??e)});
async function selfProof(dir) {
  const bend=process.env.NEAR_BEND??join(homedir(),'.bend/bin/bend');
  let checker=process.env.BENDTT;
  if(!checker) {
    const home=join(homedir(),'.bend/bendtt');
    for(const sub of await readdir(home).catch(()=>[])) {
      const p=join(home,sub,'bendtt');
      try{await access(p,constants.X_OK);checker=p;break;}catch{}
    }
  }
  requireThat(checker,'BendTT checker unavailable','toolchain');
  const entry=join(dir,'qualification.bend');
  await writeFile(entry,'import Base\n\ndef credit(a: Nat) -> Nat:\n  (1n + a : Nat)\n\ndef credit_zero() -> {credit(0n) == 1n : Nat}:\n  {==}\n');
  const args={bend,checker,entries:[entry],sources:[entry],cwd:dir};
  const good=await F.verdict(args);
  await writeFile(entry,(await readFile(entry,'utf8')).replace('(1n + a : Nat)','(2n + a : Nat)'));
  const negative=await F.verdict(args);
  return {good,negative,pass:good.pass&&!negative.pass&&negative.books[0].checked.status!==0,
    bend_sha256:sha(await readFile(bend)),checker_sha256:sha(await readFile(checker))};
}
async function publicTransport(io,seed) {
  const rng=F.randomStream(seed,'public-transport'),map=F.alphabet(rng),x=163,y=231;
  const answer=(a,b,path)=>io.command(['--chat','--checkpoint',path],JSON.stringify({op:'compose',x:a,y:b}));
  const training=[33,42,42,33,42];
  await io.command(['--train','-','--checkpoint','original'],Buffer.from(training));
  await io.command(['--train','-','--checkpoint','mapped'],Buffer.from(training.map(v=>map[v])));
  const a=await answer(x,y,'original'),b=await answer(map[x],map[y],'mapped');
  const symbols=a.equals(Buffer.from([y,x,y,10]))&&b.equals(Buffer.from([map[y],map[x],map[y],10]));
  const jet=F.k2Case(seed,'motion',0).input,r=[F.rational(3,5),F.rational(4,5),F.rational(0),F.rational(0)];
  const rotated=q=>F.frame(r,q),out=F.jet(jet),posed=F.jet({...jet,q:rotated(jet.q),p:rotated(jet.p),
    omega:rotated([F.rational(0),...jet.omega]).slice(1),forcing:rotated(jet.forcing)});
  const motion=isDeepStrictEqual(posed.q,rotated(out.q))&&isDeepStrictEqual(posed.p,rotated(out.p));
  const offset=jet.forcing,translated=F.planeTranslate(jet.q,jet.p,F.rational(0),offset);
  const moved=F.jet({...jet,q:translated.q});
  const translation=isDeepStrictEqual(moved.q,F.planeTranslate(out.q,jet.p,F.rational(0),offset).q)&&isDeepStrictEqual(out.p,moved.p);
  const shift=F.shiftAddition(255n,1n,7n);
  return {symbols,motion,translation,arithmetic:shift.result-shift.origin===256n,source:a,transported:b};
}
async function executeQualification(scratch,seed,set,onlyK6) {
  const pairs=await F.qualify(scratch,(exe,cwd)=>makeIO(exe,cwd,true),seed,p=>{
    const metrics={control_pass:Number(!!p.control?.pass),mutant_reached_oracle:Number(!!p.mutant&&!p.error),mutant_killed:Number(p.killed)};
    set('K6','qualification/'+p.id,metrics,p,p.error?.reason??(p.killed?'ok':p.control?.pass?'mutation_survived':'oracle'));
  });
  const kills=pairs.filter(p=>p.killed).length;
  set('K6','qualification/total',{mutants_killed:kills},pairs.map(p=>({id:p.id,killed:p.killed})),kills===7?'ok':'mutation_survived');
  if(onlyK6)return kills;
  const byID=Object.fromEntries(pairs.map(p=>[p.id,p]));
  function control(gate,cell,ids,measure) {
    const list=ids.map(id=>byID[id]);
    if(list.some(p=>!p.control)) {set(gate,cell,{},list,list.find(p=>p.error)?.error.reason??'integrity');return;}
    const controls=list.map(p=>p.control);
    set(gate,cell,measure(controls),controls,controls.every(c=>c.pass)?'ok':'oracle');
  }
  control('K1','qualification/binding',['M1','M2'],cs=>{
    const cases=cs.flatMap(c=>[c.recent,...c.long]),n=cases.filter(c=>c.match).length;
    return {episodes:cases.length,exact_cases:n,recall:ratio(n,cases.length),restart_exact:Number(cs.every(c=>c.long.every(x=>x.match)))};
  });
  control('K2','qualification/composition',['M3'],([c])=>({cases:1,novel_cases:1,exact_cases:Number(c.exact),exact_rate:ratio(Number(c.exact),1)}));
  control('K3','qualification/noise-and-work',['M6','M7'],([c,w])=>({scored_bytes:c.rows.length,bpb:F.score(c.frequencies),
    spurious_mints:c.rows.filter(r=>r.minted!==null).length,max_step_ops:Math.max(...w.rows.map(r=>r.ops))}));
  control('K4','qualification/anchored-seal',['M4'],([c])=>({restore_failures:Number(!c.pass)}));
  try {
    const proof=await selfProof(scratch),capital=byID.M5.control;
    const delta=capital?.first?capital.first.after.reduce((a,b)=>a+b,0)-capital.first.before.reduce((a,b)=>a+b,0):0;
    set('K5','qualification/kernel-and-capital',{...(capital?{capital_delta:delta}:{}),verdict_marker:Number(proof.good.books[0].marker),
      verdict_exit:proof.good.books[0].checked.status,negative_controls_rejected:Number(!proof.negative.pass)},
      {proof,capital},!proof.pass?'proof':capital?.pass?'ok':'oracle');
  }catch(e){set('K5','qualification/kernel-and-capital',{},failure(e),failure(e).reason);}
  try{
    const cwd=join(scratch,'transport');await mkdir(cwd);
    const t=await publicTransport(makeIO(join(scratch,'control','worker.mjs'),cwd,true),seed);
    const hits=[t.symbols,t.motion,t.translation,t.arithmetic].filter(Boolean).length;
    set('K7','qualification/transport',{cases:4,relation_failures:4-hits,paired_agreement:ratio(hits,4)},t,hits===4?'ok':'oracle');
  }catch(e){set('K7','qualification/transport',{},failure(e),failure(e).reason);}
  return kills;
}

// Trusted site instrumentation and blind-family codecs are bound by reviewer signature.
// Refuse a release roster which leaves a required experiment or cell unregistered.
const experiments={
  K1:['recall','causal-controls','restart-glyph','horizon-work'],
  K2:['symbol','arithmetic','motion','causal-cone','initial-state'],
  K3:['redundancy','noise','timing','space','resource-proof'],
  K4:['matrix','sealed','transfer','cyclic','final-gain','scrub','persistence','edit-replay','dialogue','math','visual','audio','parity'],
  K5:['verdict','law-coverage','negative-control','capital'],K7:['alphabet','shift','frame','translation','red-teams']
};
function checkPlan(m,mode) {
  requireThat(m.v==='near-rsi-fixtures/1'&&typeof m.seed==='string'&&m.seed.length&&
    hex.test(m.build_sha256)&&Array.isArray(m.toolchain)&&m.toolchain.length&&Array.isArray(m.cases),'bad signed manifest');
  const ids=new Set();
  for(const c of m.cases) {
    requireThat(experiments[c.gate]?.includes(c.kind)&&typeof c.id==='string'&&id.test(c.id)&&!ids.has(c.gate+'/'+c.id),'bad or duplicate case');
    ids.add(c.gate+'/'+c.id);
    requireThat(Array.isArray(c.metrics)&&c.metrics.length&&new Set(c.metrics).size===c.metrics.length&&
      c.metrics.every(n=>mandatory[c.gate].split(' ').includes(n)),'invalid metric registration');
  }
  if(mode==='smoke')return;
  requireThat(hex.test(m.sealed_head)&&m.envelope&&
    ['arena_bytes','max_step_ops','max_slice_ops','ops_per_byte','potential_bound','max_pending'].every(k=>
      typeof m.envelope[k]==='string'&&unsigned.test(m.envelope[k])),'missing sealed head or resource envelope');
  for(const [gate,kinds] of Object.entries(experiments)) {
    const cells=m.cases.filter(c=>c.gate===gate);
    requireThat(kinds.every(k=>cells.some(c=>c.kind===k))&&mandatory[gate].split(' ').every(n=>cells.some(c=>c.metrics.includes(n))),'incomplete '+gate);
  }
  const has=(k,fields)=>m.cases.some(c=>c.kind===k&&Object.entries(fields).every(([key,v])=>c[key]===v));
  for(const horizon of F.horizons) for(const stratum of ['typed','dialogue']) for(const arm of ['full','zero'])
    requireThat(has('recall',{horizon,stratum,arm}),'missing recall cell');
  for(let column=0;column<5;column++) {
    for(let stage=0;stage<7;stage++) requireThat(has('matrix',{stage,column}),'missing matrix cell');
    for(const kind of ['final-gain','cyclic',...(column?['transfer']:[])]) requireThat(has(kind,{column}),'missing transfer cell');
  }
  for(let i=0;i<10;i++)for(const start of ['empty','trained'])requireThat(has('noise',{replicate:i,start}),'missing noise cell');
  for(let i=0;i<3;i++)requireThat(has('redundancy',{replicate:i}),'missing saturation cell');
  requireThat(m.red_teams?.length>=2&&new Set(m.red_teams.map(t=>t.public_key)).size===m.red_teams.length,'independent red-team identities required');
  const familyIDs=new Set();
  for(const team of m.red_teams){
    requireThat(team.families?.length>=2,'at least two committed families per team');
    const key=createPublicKey(team.public_key);
    for(const f of team.families){
      requireThat(id.test(f.id)&&!familyIDs.has(f.id)&&hex.test(f.sha256)&&key.asymmetricKeyType==='ed25519'&&
        verify(null,Buffer.from(JSON.stringify([m.run,f.id,f.sha256])),key,Buffer.from(f.signature,'base64')),'invalid blind family commitment','integrity');
      familyIDs.add(f.id);
    }
  }
  requireThat(m.cases.filter(c=>c.kind==='red-teams').every(c=>Array.isArray(c.families))&&
    [...familyIDs].every(f=>m.cases.some(c=>c.kind==='red-teams'&&c.families.includes(f))),'unexercised blind family');
}
async function pinned(file,base) {
  requireThat(file&&typeof file.path==='string'&&typeof file.sha256==='string'&&hex.test(file.sha256),'missing artifact pin');
  const path=resolve(base,file.path),data=await readFile(path).catch(()=>{throw new AuditError('environment','missing artifact '+path);});
  requireThat(sha(data)===file.sha256,'artifact digest mismatch '+path,'integrity');return {path,data};
}
async function fileDigest(path){
  const hash=createHash('sha256');
  for await(const chunk of createReadStream(path))hash.update(chunk);
  return hash.digest('hex');
}
function observations(c,data,mode,envelope) {
  // External instruments provide raw evidence; no candidate case/gate verdicts accepted.
  const ms={...data.metrics},samples=data.samples,full=mode==='full';
  let ok=true;
  if(['recall','symbol','arithmetic','motion','dialogue','math','visual','audio','alphabet','shift','frame','translation'].includes(c.kind)) {
    requireThat(Array.isArray(samples)&&samples.length>0,'missing case observations','integrity');
    const n=samples.length;
    assertProtocol(samples.every(x=>typeof x.id==='string'&&id.test(x.id)&&Object.hasOwn(x,'expected')&&Object.hasOwn(x,'observed')),'incomplete sample observation');
    const exact=samples.filter(x=>isDeepStrictEqual(x.observed,x.expected)).length;
    ok&&=new Set(samples.map(x=>x.id)).size===n;
    if(c.kind==='recall') {
      const coherent=samples.filter(s=>s.coherent===true).length;
      Object.assign(ms,{episodes:n,exact_cases:exact,coherence_cases:coherent,recall:ratio(exact,n),coherence:ratio(coherent,n)});
      ok&&=(!full||n>=1000)&&(c.arm==='zero'?100*exact<=5*n&&100*coherent<=50*n:100*exact>=99*n&&100*coherent>=95*n);
      if(full&&c.arm==='full'){
        const restarted=samples.filter(x=>x.restart);
        ms.restart_exact=Number(restarted.length*10>=n&&restarted.every(x=>isDeepStrictEqual(x.expected,x.observed)));
        ok&&=!!ms.restart_exact&&samples.every(x=>x.glyphExact===true);
      }
    }else if(c.gate==='K2'){
      const novel=samples.filter(x=>x.novel===true).length,edges=samples.filter(x=>x.edge===true&&!isDeepStrictEqual(x.expected,x.observed)).length;
      const causal=samples.filter(x=>isDeepStrictEqual(x.observed,x.expected)&&x.causal!==true).length;
      Object.assign(ms,{cases:n,novel_cases:novel,exact_cases:exact,exact_rate:ratio(exact,n),edge_failures:edges,causal_failures:causal});
      ok&&=(!full||n>=1000)&&exact*100>=99*n&&novel===n&&!edges&&!causal;
    }else if(c.gate==='K7'){
      Object.assign(ms,{cases:n,relation_failures:n-exact,paired_agreement:ratio(exact,n)});
      ok&&=exact===n&&(!full||n>=1000);
    }else{
      const name={math:'math_exact',dialogue:'coherence',visual:'visual_success',audio:'audio_success'}[c.kind];
      const success=samples.filter(x=>{
        if(x.drift||x.invalidCertificate)return false;
        if(c.kind==='audio')return F.audioCapture(x.wav,x.limits,x.reviewers).pass&&isDeepStrictEqual(x.expected,x.observed);
        if(c.kind==='visual')return F.rasterCapture(x.raster,x.referenceRaster,x.limits).pass&&isDeepStrictEqual(x.expected,x.observed);
        if(c.kind==='dialogue')return F.coldResponse(x.completion,{...x.constraints,reviewers:x.reviewers}).pass&&
          isDeepStrictEqual(x.reviewers,[true,true]);
        return isDeepStrictEqual(x.expected,x.observed);
      }).length;
      ms[name]=ratio(success,n);
      ok&&=(!full||n>=500)&&success*100>=(c.kind==='math'?99:95)*n&&samples.every(x=>!x.drift&&!x.invalidCertificate);
      if(full&&['dialogue','math'].includes(c.kind))ok&&=samples.filter(x=>x.turns>=2).length>=100;
    }
  }
  if(['noise','matrix'].includes(c.kind)){
    const s=F.score(data.frequencies);
    Object.assign(ms,{scored_bytes:data.frequencies.length,bpb:s});
    if(c.kind==='noise') {
      requireThat(Array.isArray(data.admissions),'missing noise admission log','integrity');
      ms.spurious_mints=data.admissions.length;
      ok&&=(!full||data.frequencies.length>=1000000)&&!ms.spurious_mints&&s.lo*100n>=799n*s.den&&s.hi*100n<=801n*s.den;
    }
  }
  if(c.kind==='scrub'){
    assertProtocol(data.columns?.length===5&&data.columns.every(chunks=>chunks.reduce((n,b)=>n+b.length,0)>=64)&&
      data.training?.reduce((n,b)=>n+b.length,0)>=64,'missing registered split windows');
    ms.overlaps_64=String(F.overlapIndex(data.columns)(data.training));ok&&=ms.overlaps_64==='0';
  }
  if(c.kind==='sealed'){
    ms.sealed_trace_equal=Number(F.sealedEqual(data.before,data.after));ok&&=!!ms.sealed_trace_equal;
    const a=F.score(data.before.frequencies),b=F.score(data.after.frequencies);
    ms.sealed_delta=ok?{lo:0n,hi:0n,den:1n}:{lo:b.lo*a.den-a.hi*b.den,hi:b.hi*a.den-a.lo*b.den,den:a.den*b.den};
  }
  if(['transfer','cyclic','final-gain'].includes(c.kind)){
    const ci=F.pairedBootstrap(data.groups,c.bootstrap_seed);
    ms.forward_delta=ci.delta;ms.forward_ci_lo={lo:ci.lower.num,hi:ci.lower.num,den:ci.lower.den};
    ok&&=ci.lower.num>0n&&ci.delta.lo>0n;
  }
  if(c.kind==='redundancy'){
    const a=BigInt(data.base.nodes),b=BigInt(data.peak.nodes),ab=BigInt(data.base.bits),bb=BigInt(data.peak.bits);
    requireThat(a>0n&&ab>0n,'empty lawful base','oracle');
    Object.assign(ms,{dag_nodes:b,dag_bits:bb,growth:ratio(b-a,a)});
    ok&&=(!full||data.base.bytes>=10000)&&data.end.bytes===10*data.base.bytes&&(b-a)*20n<a&&(bb-ab)*20n<ab&&data.base.arena===data.peak.arena;
  }
  if(c.kind==='timing'){const t=F.timingSlices(data.pairs,c.work_cap);ms.latency_ratio=ratio(t.late,t.early);ok&&=t.pass;}
  if(c.kind==='space'||c.kind==='horizon-work'){
    requireThat(data.readings?.length>0,'missing resource readings','integrity');
    const expected=c.kind==='space'?[0,16,64,100,256,1024,4096,16384,100000]:F.horizons;
    if(full)ok&&=expected.every(a=>data.readings.some(r=>r.age===a));
    if(envelope){
      const e=Object.fromEntries(Object.entries(envelope).map(([k,v])=>[k,BigInt(v)]));
      const bounded=data.readings.every(r=>BigInt(r.arena_bytes)===e.arena_bytes&&BigInt(r.peak_bytes)<=e.arena_bytes&&
        BigInt(r.max_step_ops)<=e.max_step_ops&&BigInt(r.max_slice_ops)<=e.max_slice_ops&&
        BigInt(r.total_ops)<=e.ops_per_byte*BigInt(r.age)+BigInt(r.initial_potential)&&
        BigInt(r.initial_potential)>=0n&&BigInt(r.initial_potential)<=e.potential_bound&&BigInt(r.pending)<=e.max_pending);
      ms.bound_verified=Number(bounded);ok&&=bounded;
    }
    if(c.kind==='horizon-work'){
      requireThat(data.pairsByHorizon,'missing paired horizon timings','integrity');
      for(const L of F.horizons)ok&&=F.timingSlices(data.pairsByHorizon[L],c.work_cap).pass;
    }
  }
  if(c.kind==='capital'){
    requireThat(Array.isArray(data.transitions)&&data.transitions.length>0,'missing capital transitions','integrity');
    const sum=a=>a.reduce((s,n)=>s+BigInt(n),0n);
    ms.capital_delta=data.transitions.map(t=>sum(t.after)-sum(t.before)).find(x=>x!==0n)??0n;ok&&=ms.capital_delta===0n;
  }
  // The signed adapter's independent semantic/instrumentation checks supplement
  // these numeric oracles. Every registered check must furnish its observations.
  requireThat(Array.isArray(c.checks)&&c.checks.length&&data.checks&&
    isDeepStrictEqual(Object.keys(data.checks).sort(),[...c.checks].sort()),'missing registered checks','integrity');
  for(const k of c.checks){
    const test=data.checks[k];assertProtocol(test&&Object.hasOwn(test,'expected')&&Object.hasOwn(test,'observed'),'missing oracle operands');
    ok&&=isDeepStrictEqual(test.expected,test.observed);
  }
  const zero=['edge_failures','causal_failures','spurious_mints','overlaps_64','drift_cases','invalid_certificates','port_failures','restore_failures','parity_failures','verdict_exit','holes','unsafe_defs','proof_doubles','uncovered_laws','bad_assumptions','unresolved_edges','capital_delta','relation_failures','negative_control_failures'];
  const one=['restart_exact','bound_verified','sealed_trace_equal','metal_executed','verdict_marker'];
  for(const k of c.metrics){
    assertProtocol(Object.hasOwn(ms,k),'missing '+k);
    if(zero.includes(k)) ok&&=BigInt(ms[k])===0n;
    if(one.includes(k)) ok&&=BigInt(ms[k])===1n;
    if(k==='red_team_families')ok&&=BigInt(ms[k])>=4n;
    if(k==='negative_controls_rejected')ok&&=BigInt(ms[k])>=2n;
  }
  return {metrics:Object.fromEntries(c.metrics.map(k=>[k,ms[k]])),reason:ok?'ok':c.gate==='K5'?'proof':'threshold'};
}
async function run() {
  let a,manifestDigest,buildDigest,toolDigest,kills=0,startError,plan=[],scratch,out,manifest;
  const rows=new Map(),diagnostics=[];
  const key=(g,c)=>g+'\0'+c;
  function record(gate,cell,metrics,evidence,reason='ok') {
    const k=key(gate,cell);
    assertProtocol(plan.some(c=>c.gate===gate&&c.id===cell)&&!rows.has(k),'unexpected/duplicate case '+cell);
    assertProtocol(Object.hasOwn(reasons,reason),'unknown case status');
    const values=Object.keys(metrics).sort().map(name=>metric(name,metrics[name]));
    rows.set(k,{gate,cell,reason,values,evidence});
  }
  async function archive(obj) {
    const bytes=Buffer.from(serialize(obj)),digest=sha(bytes);
    if(out) {
      const path=join(out,digest+'.json');
      try{await writeFile(path,bytes,{flag:'wx',mode:0o400});}
      catch(e){if(e.code!=='EEXIST'||sha(await readFile(path))!==digest)throw e;}
    }
    return digest;
  }
  try {
    a=argumentsOf(process.argv.slice(2));
    out=a.out??await mkdtemp('/tmp/near-evidence-');
    await mkdir(out,{recursive:true,mode:0o700});
    if(!a.out) process.stderr.write('Evidence directory '+out+'\n');
    const raw=await readFile(a.manifest).catch(()=>{throw new AuditError('manifest','manifest unavailable');});
    manifestDigest=sha(raw);
    const envelope=parseJSON(raw,'manifest'),base=dirname(a.manifest);
    if(a.mode==='mutate') {
      requireThat(envelope.v==='near-rsi-fixtures/1'&&envelope.scope==='qualification'&&typeof envelope.seed==='string'&&envelope.seed.length>0,'expected public qualification manifest');
      manifest=envelope;plan=qualificationPlan();
    }else{
      requireThat(typeof envelope.payload==='string'&&typeof envelope.signature==='string'&&process.env.NEAR_CUSTODIAN_KEY,'missing reviewer signature or independent key');
      const payload=Buffer.from(envelope.payload,'base64');
      const pem=await readFile(process.env.NEAR_CUSTODIAN_KEY).catch(()=>{throw new AuditError('manifest','reviewer key unavailable');});
      const publicKey=createPublicKey(pem);
      requireThat(publicKey.asymmetricKeyType==='ed25519'&&verify(null,payload,publicKey,Buffer.from(envelope.signature,'base64')),'invalid fixture signature','integrity');
      manifest=parseJSON(payload,'signed payload');
      checkPlan(manifest,a.mode);
      plan=[...manifest.cases,...qualificationPlan().filter(c=>c.gate==='K6')];
    }
    scratch=await realpath(await mkdtemp('/tmp/near-qualification-'));
    const candidate=await readFile(a.exe).catch(()=>{throw new AuditError('environment','candidate binary unavailable');});
    await access(a.exe,constants.X_OK).catch(()=>{throw new AuditError('environment','candidate cannot execute');});
    buildDigest=sha(candidate);
    const frozen=join(scratch,'near');
    const tools={node:sha(await readFile(process.execPath)),evaluator:sha(await readFile(fileURLToPath(import.meta.url))),fixtures:sha(await readFile(join(here,'fixtures.mjs')))};
    if(a.mode!=='mutate') {
      requireThat(buildDigest===manifest.build_sha256,'candidate digest mismatch','integrity');
      await writeFile(frozen,candidate,{mode:0o500});
      if(manifest.sidecar){
        const sidecar=await pinned(manifest.sidecar,base);
        await writeFile(frozen+'.gpu',sidecar.data,{mode:0o400});
      }
      for(const tool of manifest.toolchain) {await pinned(tool,base);tools[tool.path]=tool.sha256;}
    }
    toolDigest=await archive(tools);
    kills=await executeQualification(scratch,manifest.seed,record,a.mode!=='mutate');
    if(a.mode==='mutate')buildDigest=rows.get(key('K6','qualification/M1')).evidence.control_sha256;
    if(a.mode!=='mutate') {
      requireThat(kills===7,'mutant qualification failed','mutation_survived');
      const adapter=await pinned(manifest.adapter,base),initial=await pinned(manifest.initial,base);
      const module=await import(pathToFileURL(adapter.path).href);
      requireThat(typeof module.measure==='function','missing trusted measurement interface');
      if(a.mode==='full'){
        const sealed=await pinned(manifest.final_checkpoint,base);
        requireThat(typeof module.checkpointHead==='function','missing independent chain decoder');
        requireThat(await module.checkpointHead(sealed.data)===manifest.sealed_head,'sealed export ancestry or head mismatch','integrity');
      }
      const noiseBySeed=new Map();
      for(const c of manifest.cases) {
        let io;
        try{
          const dir=join(scratch,'run-'+randomUUID());await mkdir(dir,{mode:0o700});
          const start=c.checkpoint?await pinned(c.checkpoint,base):initial;
          await writeFile(join(dir,'checkpoint'),start.data);
          io=makeIO(frozen,dir,false,manifest.timeout_ms??120000,manifest.rts??[]);
          const data=await module.measure(c.id,io,F);
          data.port_receipts=io.receipts;
          if(a.mode==='full'&&(c.kind==='recall'||c.gate==='K2'&&['symbol','motion','arithmetic'].includes(c.kind))){
            const count=c.case_count??1000;
            requireThat(Number.isSafeInteger(count)&&count>=1000,'invalid blind case count');
            if(c.kind==='recall'){
              requireThat(typeof module.openSession==='function','missing shipping session binding');
              data.samples=await F.recallCases({seed:manifest.seed,horizon:c.horizon,stratum:c.stratum,count,
                openSession:()=>module.openSession(c.id,io)});
            }else{
              requireThat(typeof module.query==='function'&&typeof module.inspectCone==='function','missing generation or cone binding');
              data.samples=await F.compositionCases({seed:manifest.seed,stratum:c.kind,count,
                query:input=>module.query(c.id,io,input),inspectCone:(input,reply)=>module.inspectCone(c.id,io,input,reply)});
            }
          }
          if(a.mode==='full'&&c.gate==='K7'&&c.kind!=='red-teams'){
            const count=c.case_count??1000;
            requireThat(typeof module.transportPair==='function'&&Number.isSafeInteger(count)&&count>=1000,'missing paired transport port or sample count');
            data.samples=await F.transportCases({seed:manifest.seed,kind:c.kind,count,
              runPair:inputs=>module.transportPair(c.id,io,inputs)});
          }
          if(c.kind==='noise'||c.kind==='matrix') {
            // Reproduce the instrumented fold on a fresh, private checkpoint clone.
            const repeat=join(scratch,'replay-'+randomUUID());await mkdir(repeat,{mode:0o700});
            await writeFile(join(repeat,'checkpoint'),start.data);
            const replay=makeIO(frozen,repeat,false,manifest.timeout_ms??120000,manifest.rts??[]);
            let tape;
            if(c.kind==='noise'){
              if(!noiseBySeed.has(c.replicate))noiseBySeed.set(c.replicate,c.tape?(await pinned(c.tape,base)).data:F.noiseStream());
              tape=noiseBySeed.get(c.replicate);
            }else tape=(await pinned(c.tape,base)).data;
            const admissions=[];
            const settled=await replay.steps(tape,{capability:c.kind==='noise'?'train':'eval',snapshot:c.snapshot??'live',
              traceDecoder:module.decodeTrace,retainRows:false,onTrace:t=>{
                if(c.kind==='noise'){
                  assertProtocol(Object.hasOwn(t,'minted'),'missing admission observation');
                  if(t.minted!==null)admissions.push({seq:t.seq,minted:t.minted});
                }
              }});
            if(c.kind==='matrix'){
              const receipt=await replay.command(['--eval','-','--checkpoint','checkpoint','--snapshot',c.snapshot??'live'],tape);
              requireThat(typeof module.decodeEval==='function','missing batch receipt decoder');
              const batch=await module.decodeEval(receipt);
              assertProtocol(Array.from(settled.frequencies).every((f,i)=>batch.frequencies[i]===f)&&
                batch.frequencies.length===settled.frequencies.length&&batch.state_sha256===settled.closed.state_sha256,'batch and step paths disagree');
            }
            const traceHash=settled.closed.trace_sha256;
            data.port_receipts.push(...replay.receipts);
            const archivedTrace=join(out,traceHash+'.jsonl');
            try {await copyFile(settled.tracePath,archivedTrace,constants.COPYFILE_EXCL);}
            catch(e){if(e.code!=='EEXIST')throw e;}
            assertProtocol(await fileDigest(archivedTrace)===traceHash,'stored trace digest mismatch');
            data.frequencies=Array.from(settled.frequencies);data.admissions=admissions;
            data.trace_sha256=traceHash;data.input_sha256=sha(tape);
            if(c.kind==='noise'){
              const raw=join(out,data.input_sha256+'.bin');
              try{await writeFile(raw,tape,{flag:'wx',mode:0o400});}catch(e){if(e.code!=='EEXIST'||sha(await readFile(raw))!==data.input_sha256)throw e;}
            }
          }
          if(c.kind==='verdict') {
            const p=manifest.proof;requireThat(p&&p.entries?.length&&p.sources?.length,'missing proof roots');
            for(const f of [p.bend,p.checker,...p.sources])await pinned(f,base);
            const roots=p.entries.map(s=>resolve(base,s));
            requireThat(roots.some(x=>x.endsWith('/PROOF.bend'))&&roots.some(x=>x.endsWith('/src/main.bend'))&&
              roots.every(x=>p.sources.some(s=>resolve(base,s.path)===x)),'incomplete proof roots');
            const proof=await F.verdict({bend:resolve(base,p.bend.path),checker:resolve(base,p.checker.path),bookDir:out,
              entries:roots,sources:p.sources.map(f=>resolve(base,f.path)),cwd:base,allowedEffects:p.allowedEffects});
            data.proof=proof;data.metrics={...data.metrics,verdict_exit:Math.max(...proof.books.map(b=>b.checked.status)),verdict_marker:Number(proof.pass),
              holes:proof.scans.reduce((n,s)=>n+s.holes.length,0),unsafe_defs:proof.scans.reduce((n,s)=>n+s.unsafe.length,0)};
            if(!proof.pass){record(c.gate,c.id,{},data,'proof');continue;}
          }
          const o=observations(c,data,a.mode,manifest.envelope);
          if(!['verdict','law-coverage','scrub','resource-proof','negative-control'].includes(c.kind))
            assertProtocol(data.port_receipts.length>0,'missing shipping-port observation');
          record(c.gate,c.id,o.metrics,data,o.reason);
        }catch(e){const f=failure(e);record(c.gate,c.id,{},f,f.reason);}
        finally{await io?.dispose();}
      }
      if(a.mode==='full'){
        const recall=manifest.cases.filter(c=>c.kind==='recall');
        for(const c of recall.filter(c=>c.arm==='full')){
          const typed=recall.find(z=>z.arm==='zero'&&z.horizon===c.horizon&&z.stratum===c.stratum);
          const row=rows.get(key('K1',c.id)),zero=rows.get(key('K1',typed.id));
          if(row.reason!=='ok'||zero.reason!=='ok')continue;
          const full=row.evidence.samples,ablated=zero.evidence.samples;
          const matches=xs=>xs.filter(x=>isDeepStrictEqual(x.observed,x.expected)).length;
          const coherence=xs=>xs.filter(x=>x.coherent===true).length;
          const paired=full.length===ablated.length&&full.every((x,i)=>x.id===ablated[i].id&&
            hex.test(x.input_sha256)&&x.input_sha256===ablated[i].input_sha256&&isDeepStrictEqual(x.expected,ablated[i].expected));
          if(!paired)row.reason='integrity';
          else if((matches(full)-matches(ablated))*100<90*full.length||
            (coherence(full)-coherence(ablated))*100<40*full.length)row.reason='threshold';
        }
      }
    }
  }catch(e){startError=failure(e);diagnostics.push(startError);}
  finally{if(scratch)await rm(scratch,{recursive:true,force:true});}
  if(!plan.length)plan=F.gates.map(gate=>({gate,id:'startup'}));
  for(const c of plan) if(!rows.has(key(c.gate,c.id))){
    const f=startError??{reason:'manifest',message:'unregistered mandatory case'};
    record(c.gate,c.id,{}, {...f,missing:c.metrics??[]},f.reason);
  }
  const emitted=[],print=(type,fields)=>emitted.push(JSON.stringify({v:VERSION,type,...fields}));
  const empty=sha(Buffer.alloc(0)),suffix=typeof manifest?.run==='string'&&id.test(manifest.run)?manifest.run:randomUUID();
  const runID=a?.mode==='mutate'?'qualification/'+suffix:a?.mode==='smoke'?'smoke/'+suffix:suffix;
  print('run',{run:runID,manifest_sha256:manifestDigest??empty,toolchain_sha256:toolDigest??empty,build_sha256:buildDigest??empty,
    evidence_sha256:await archive({run:runID,mode:a?.mode??null,plan,diagnostics})});
  let passed=0,failed=0;const codes=new Set(),summaries=[];
  if(startError)codes.add(reasons[startError.reason]);
  for(const gate of F.gates){
    const cells=[...rows.values()].filter(r=>r.gate===gate).sort((a,b)=>Buffer.compare(Buffer.from(a.cell),Buffer.from(b.cell)));
    const evidences=[];let bad=0,why='ok';
    if(!cells.length){why='manifest';codes.add(2);}
    for(const r of cells){
      const digest=await archive({gate,case:r.cell,reason:r.reason,metrics:r.values,observations:r.evidence});
      evidences.push(digest);
      for(const v of r.values)print('metric',{gate,case:r.cell,...v,evidence_sha256:digest});
      print('case',{gate,case:r.cell,status:r.reason==='ok'?'pass':'fail',reason:r.reason,evidence_sha256:digest});
      if(r.reason!=='ok'){bad++;if(why==='ok')why=r.reason;codes.add(reasons[r.reason]);
        diagnostics.push({gate,case:r.cell,reason:r.reason,detail:r.evidence?.message??r.evidence?.error?.message});}
    }
    const ok=cells.length>0&&!bad;
    if(ok)passed++;else failed++;
    const summary={gate,status:ok?'pass':'fail',reason:why,passed:String(cells.length-bad),failed:String(bad),expected:String(cells.length),evidence_sha256:await archive(evidences)};
    summaries.push(summary);print('gate',summary);
  }
  const exit=[4,2,3,1].find(n=>codes.has(n))??(passed===7&&kills===7?0:1);
  print('result',{status:exit?'fail':'pass',exit,passed:String(passed),failed:String(failed),mutants_killed:String(kills),
    evidence_sha256:await archive({run:runID,summaries,diagnostics})});
  for(const d of diagnostics)process.stderr.write(serialize(d)+'\n');
  process.stdout.write(emitted.join('\n')+'\n');process.exitCode=exit;
}
run().catch(e=>{
  // Evidence storage failure invalidates the whole report, including computed passes.
  const reason=e.code==='ENOSPC'||e.code==='EACCES'?'environment':'internal',exit=reasons[reason],digest=sha(String(e));
  process.stderr.write(String(e)+'\n');
  const emit=(type,fields)=>process.stdout.write(JSON.stringify({v:VERSION,type,...fields})+'\n');
  emit('run',{run:'abort',manifest_sha256:sha(''),toolchain_sha256:sha(''),build_sha256:sha(''),evidence_sha256:digest});
  for(const gate of F.gates){
    emit('case',{gate,case:'startup',status:'fail',reason,evidence_sha256:digest});
    emit('gate',{gate,status:'fail',reason,passed:'0',failed:'1',expected:'1',evidence_sha256:digest});
  }
  emit('result',{status:'fail',exit,passed:'0',failed:'7',mutants_killed:'0',evidence_sha256:digest});process.exitCode=exit;
});
