#!/usr/bin/env bash
# Usage: NEAR_JOB_URL=https://... NEAR_JOB_SHA256=... MODAL_GPU=L4 cloud/modal_train.sh NEW_OUTPUT_DIR
# The remotely fetched, digest-pinned job selects corpus revisions, groups, codecs,
# blind columns, release receipts and private scorer attachments. No corpus is read locally.
# job v="near-cloud-job/1"; seed; stages=[S0,...,S4] (each an array of shards);
# blind=[five arrays of serialized tape shards]; teach=[three live Teach: strings];
# samples={chat,math,render,audio} (prompt strings); assets=[{path,url,sha256,bytes}].
# A shard is {url,sha256,bytes,group,format} plus "fields" for JSON/JSONL records.
# Instead of url use {gutenberg:bookID} or {dataset:"org/name",revision:<git SHA>,file:"..."}.
# Formats: tape, text, json, jsonl, image, video, speech, tone. Use tape for published
# representation-matched corpora. Example sources are WikiText, OpenHermes,
# Gutenberg, MathQA, open scene/video sets and SpeechCommands. Groups are original
# works/problems, people/recordings or scenes; a URL alone is not a group identity.
# Assets include release.json (signed audit envelope), reviewer.pem, bendtt (Linux
# checker) and the private fixture/instrumentation files referenced by release.json.
# A named Modal evidence volume retains full raw audit evidence. Output is a new
# local directory, published only after the remote artifact index verifies.
set -euo pipefail
umask 077
root=$(cd "$(dirname "$0")/.." && pwd -P)
[[ $# == 1 && -n "$1" && ! -e "$1" && ! -L "$1" ]] || { echo 'Supply a new output directory.' >&2; exit 2; }
case "$1" in /*) output=$1 ;; *) output="$PWD/$1" ;; esac
for file in src/main.bend PROOF.bend LAWS.bend harness/near_audit.mjs harness/fixtures.mjs; do
  [[ -f "$root/$file" && ! -L "$root/$file" ]] || { echo "Missing release source $file" >&2; exit 3; }
done
: "${NEAR_JOB_URL:?Set the HTTPS URL for the frozen job}"
: "${NEAR_JOB_SHA256:?Set the independently pinned SHA-256 of the job}"
[[ "$NEAR_JOB_URL" == https://* && "$NEAR_JOB_SHA256" =~ ^[a-f0-9]{64}$ ]] || exit 2
export MODAL_PROFILE=pedroavj
export MODAL_GPU=${MODAL_GPU:-L4} MODAL_TIMEOUT=${MODAL_TIMEOUT:-3600}
case "$MODAL_GPU" in L4|H100) ;; A10G) MODAL_GPU=A10 ;; *) echo 'Expected L4, A10G or H100' >&2; exit 2 ;; esac
[[ "$MODAL_TIMEOUT" =~ ^[1-9][0-9]{1,4}$ && "$MODAL_TIMEOUT" -ge 60 && "$MODAL_TIMEOUT" -le 86400 ]] || exit 2
tmp=$(mktemp -d /tmp/near-modal.XXXXXXXX)
trap 'rm -rf -- "$tmp"' EXIT
bundle="$tmp/release"
mkdir "$bundle" "$bundle/harness"
cd "$root"
while IFS= read -r -d '' source; do
  mkdir -p "$bundle/$(dirname "$source")"
  cp "$source" "$bundle/$source"
done < <(find src -type f -name '*.bend' -print0)
if [[ -d web ]]; then
  while IFS= read -r -d '' source; do
    mkdir -p "$bundle/$(dirname "$source")"; cp "$source" "$bundle/$source"
  done < <(find web -type f -name '*.bend' -print0)
fi
cp PROOF.bend LAWS.bend "$bundle/"
cp harness/{fixtures,near_audit}.mjs "$bundle/harness/"
# The JS bridge calls the pinned Modal SDK from uv's environment. Keep npm's
# package tree in scratch. The repository and the evaluator remain Python-free.
npm install --prefix "$tmp" --ignore-scripts --no-audit --no-fund --silent pythonia@1.2.6
cat > "$tmp/container.sh" <<'REMOTE'
set -euo pipefail
umask 077
mkdir -p /job /work /result /tool /private
cd /tool
curl --fail --silent --show-error --location --retry 2 --proto '=https' --proto-redir '=https' \
  https://github.com/bendlang/bend/releases/download/v2.0.40/bend-2.0.40-linux-x64.tar.gz -o bend.tgz
echo 'c9ff8d67bd903fb6ad9a26b43d8a62c01021de82a44d55ce4a3dcd4732113d6b  bend.tgz' | sha256sum -c -
tar xzf bend.tgz
export BEND_HOME=/tool/bend BEND_NO_TELEMETRY=1 CUDA_HOME=/usr/local/cuda CC=clang-19
export LIBRARY_PATH="$CUDA_HOME/lib64/stubs${LIBRARY_PATH:+:$LIBRARY_PATH}"
export NEAR_CUSTODIAN_KEY=/private/reviewer.pem BENDTT=/private/bendtt
export NEAR_BEND="$BEND_HOME/bin/bend"
[[ "$("$BEND_HOME/bin/bend" version)" == *2.0.40* ]]
cp -R /release/. /job/
cd /job
"$BEND_HOME/bin/bend" src/main.bend -o /job/near
node /runner.mjs
REMOTE
cat > "$tmp/runner.mjs" <<'REMOTE_JS'
process.on('uncaughtException',err=>{
  console.error(err);
  process.exitCode=({manifest:2,integrity:2,leakage:2,oracle:1,threshold:1,mutation_survived:1,internal:4})[err.reason]??3;
});
import {createHash,randomUUID,verify,createPublicKey} from 'node:crypto';
import {mkdir,mkdtemp,rm,readFile,writeFile,chmod,lstat} from 'node:fs/promises';
import {createWriteStream} from 'node:fs';
import {execFileSync,spawnSync} from 'node:child_process';
import {dirname,join} from 'node:path';
import {Readable,Transform} from 'node:stream';
import {pipeline} from 'node:stream/promises';
import {gzipSync} from 'node:zlib';
import {isDeepStrictEqual} from 'node:util';
import {sha,overlapIndex,k1Episode,k2Case,randomStream,jet,requireThat,validateAuditJSONL,mutantIDs} from '/job/harness/fixtures.mjs';

const jobURL=process.env.NEAR_JOB_URL,shaPattern=/^[0-9a-f]{64}$/;
async function download(url,path,hash,limit,exact=false) {
  requireThat(new URL(url).protocol==='https:'&&shaPattern.test(hash)&&Number.isSafeInteger(limit)&&limit>0,'bad remote pin');
  const response=await fetch(url,{signal:AbortSignal.timeout(300000)});
  requireThat(response.ok&&new URL(response.url).protocol==='https:','failed HTTPS download');
  const digest=createHash('sha256');let bytes=0;
  const count=new Transform({transform(chunk,enc,done){
    bytes+=chunk.length;
    if(bytes>limit){done(Error('bounded shard exceeded'));return;}
    digest.update(chunk);done(null,chunk);
  }});
  await mkdir(dirname(path),{recursive:true});
  await pipeline(Readable.fromWeb(response.body),count,createWriteStream(path,{flags:'wx',mode:0o600}));
  requireThat(digest.digest('hex')===hash&&(!exact||bytes===limit),'remote bytes differ from commitment');
}
await download(jobURL,'/private/job.json',process.env.NEAR_JOB_SHA256,4<<20);
const job=JSON.parse(await readFile('/private/job.json','utf8'));
requireThat(job.v==='near-cloud-job/1'&&typeof job.seed==='string'&&job.stages?.length===5&&job.blind?.length===5,'incomplete staged job');
for(const asset of job.assets){
  requireThat(/^[a-zA-Z0-9_.-]+(?:\/[a-zA-Z0-9_.-]+)*$/.test(asset.path)&&!asset.path.split('/').some(p=>['.','..'].includes(p)),'bad asset path');
  requireThat(asset.bytes<=256*1024**2,'asset size limit');
  await download(asset.url,join('/private',asset.path),asset.sha256,asset.bytes,true);
}
await chmod('/private/bendtt',0o500);
const receiptDir=join('/evidence',randomUUID());await mkdir(receiptDir);
await writeFile(join(receiptDir,'job.sha256'),process.env.NEAR_JOB_SHA256);
const trainGroups=new Set(),blindGroups=new Set(),addresses=[];
function tag(s,groups) {
  requireThat(typeof s.group==='string'&&s.group.length&&Number.isSafeInteger(s.bytes)&&s.bytes>0&&s.bytes<=64*1024**2,'invalid group or shard');
  groups.add(s.group);
}
function even(n,d){const q=Math.floor(n/d),r=n-q*d;return q+Number(2*r>d||(2*r===d&&q%2!==0));}
function waveform(buf,encoding='paired'){
  requireThat(buf.length>=640&&buf.length%640===0,'expected complete 20 ms PCM16 blocks');
  requireThat(['paired','features','pcm16'].includes(encoding),'unknown audio tape representation');
  if(encoding==='pcm16')return buf;
  let low=0,prev=null;const tape=[];
  for(let offset=0;offset<buf.length;offset+=640){
    let raw=0,lo=0,hi=0,crossings=0;
    for(let i=offset;i<offset+640;i+=2){
      const x=buf.readInt16LE(i);low=even(low+x,2);
      crossings+=Number(prev!==null&&prev!==(x>=0));prev=x>=0;
      raw+=x*x;lo+=low*low;hi+=(x-low)**2;
    }
    const hq=Buffer.alloc(16);
    [Math.floor(Math.sqrt(Math.floor(raw/320))),crossings,even(lo,10485760),even(hi,10485760)].forEach((v,i)=>hq.writeUInt32LE(v,i*4));
    tape.push(hq);
    if(encoding==='paired')tape.push(buf.subarray(offset,offset+640));
  }
  return Buffer.concat(tape);
}
let shardNo=0;
function sourceURL(s){
  if(s.url)return s.url;
  if(Number.isSafeInteger(s.gutenberg)&&s.gutenberg>0)return 'https://www.gutenberg.org/cache/epub/'+s.gutenberg+'/pg'+s.gutenberg+'.txt';
  requireThat(/^[\w.-]+\/[\w.-]+$/.test(s.dataset)&&/^[a-f0-9]{40}$/.test(s.revision)&&typeof s.file==='string','missing pinned dataset revision');
  return 'https://huggingface.co/datasets/'+s.dataset+'/resolve/'+s.revision+'/'+s.file.split('/').map(encodeURIComponent).join('/');
}
async function readShard(s) {
  const path='/private/shard-'+shardNo++;
  await download(sourceURL(s),path,s.sha256,s.bytes,true);
  const bytes=await readFile(path);
  if(s.format==='tape'||s.format==='text')return bytes;
  if(s.format==='json'||s.format==='jsonl'){
    const text=new TextDecoder('utf8',{fatal:true}).decode(bytes);
    const rows=s.format==='json'?JSON.parse(text):text.trimEnd().split('\n').map(x=>JSON.parse(x));
    requireThat(Array.isArray(rows)&&Array.isArray(s.fields)&&s.fields.length,'missing text fields');
    function project(row,keys) {
      if(Array.isArray(row))return row.map(r=>project(r,keys)).join('\n');
      if(!keys.length){requireThat(typeof row==='string','unregistered text field');return row;}
      return project(row[keys[0]],keys.slice(1));
    }
    return Buffer.from(rows.map(row=>s.fields.map(k=>project(row,k.split('.'))).join('\n')).join('\n')+'\n');
  }
  // Only the evaluator opens remote media, with local-file demuxers and bounded output.
  const ffargs=['-v','error','-protocol_whitelist','file,pipe','-i',path];
  if(['speech','tone'].includes(s.format)){
    const pcm=execFileSync('ffmpeg',[...ffargs,'-vn','-t','30','-ar','16000','-ac','1','-f','s16le','pipe:1'],{maxBuffer:2<<20});
    const n=pcm.length-pcm.length%640;return waveform(pcm.subarray(0,n),s.encoding);
  }
  requireThat(['image','video'].includes(s.format),'unknown tape codec');
  const frames=execFileSync('ffmpeg',[...ffargs,'-vf','scale=32:32','-frames:v',s.format==='image'?'1':'12','-pix_fmt','rgba','-f','rawvideo','pipe:1'],{maxBuffer:1<<20});
  requireThat(frames.length%4096===0&&frames.length>=(s.format==='video'?8192:4096),'incomplete raster sequence');
  if(s.format==='image')return frames;
  let segment=k2Case(job.seed+'/training-media','motion',parseInt(s.sha256.slice(0,8),16)).input;
  const parts=[];
  for(let k=0;k<frames.length;k+=4096){
    const out=jet(segment);
    const packet=[segment.q,segment.p,segment.gamma,segment.omega,segment.forcing,segment.h,out.q,out.p];
    const motion=Buffer.from(JSON.stringify(packet,(_,v)=>typeof v==='bigint'?String(v):v)+'\n');
    parts.push(motion,frames.subarray(k,k+4096));segment={...segment,q:out.q,p:out.p};
  }
  return Buffer.concat(parts);
}
const columns=[];
for(const column of job.blind){
  requireThat(column.length,'empty held-out column');
  const chunks=[];
  for(const s of column){tag(s,blindGroups);requireThat(s.format==='tape','blind inputs must be final serialized tapes');chunks.push(await readShard(s));}
  requireThat(chunks.reduce((n,b)=>n+b.length,0)>=64,'empty blind window index');columns.push(chunks);
}
const inspect=overlapIndex(columns);
let tail=Buffer.alloc(0);
function screen(tape){
  const overlaps=inspect([tail,tape]);requireThat(overlaps===0n,'cross-split overlap','leakage');
  tail=Buffer.concat([tail,tape]).subarray(-63);
  addresses.push({bytes:tape.length,sha256:sha(tape),overlaps_64:'0'});
}
// Keep blind inputs, output roots, evidence and the network outside the learner namespace.
const env={PATH:'/usr/bin:/bin',HOME:'/work',LANG:'C',CUDA_HOME:'/usr/local/cuda'};
const runtime=['+RTS','--threads','4','--gpu','2GB','-RTS'];
const devices=Array.from({length:16},(_,i)=>'/dev/nvidia'+i).concat(['/dev/nvidiactl','/dev/nvidia-uvm','/dev/nvidia-uvm-tools']);
const mounts=devices.flatMap(d=>['--dev-bind-try',d,d]);
function candidate(args,input,workdir='/work',frozen){
  return execFileSync('bwrap',['--die-with-parent','--new-session','--unshare-all',
    '--ro-bind','/usr','/usr','--ro-bind','/lib','/lib','--ro-bind-try','/lib64','/lib64',
    '--ro-bind-try','/etc/ld.so.cache','/etc/ld.so.cache','--proc','/proc','--dev','/dev',...mounts,'--tmpfs','/tmp',
    '--dir','/opt','--ro-bind','/job/near','/opt/near','--bind',workdir,'/work',
    ...(frozen?['--ro-bind',frozen,'/work/checkpoint']:[]),'--cap-drop','ALL','--chdir','/work',
    '/opt/near',...args,...runtime],{env,input,timeout:300000,maxBuffer:32<<20,stdio:['pipe','pipe','pipe']});
}
const releaseBytes=await readFile('/private/release.json'),envManifest=JSON.parse(releaseBytes);
await writeFile(join(receiptDir,sha(releaseBytes)+'.manifest'),releaseBytes,{mode:0o400,flag:'wx'});
const payload=Buffer.from(envManifest.payload,'base64'),key=createPublicKey(await readFile('/private/reviewer.pem'));
requireThat(key.asymmetricKeyType==='ed25519'&&verify(null,payload,key,Buffer.from(envManifest.signature,'base64')),'invalid signed release plan');
const privatePlan=JSON.parse(payload);
requireThat(privatePlan.final_checkpoint?.path==='checkpoint-final','release must bind the cloud export');
requireThat(sha(await readFile('/job/near'))===privatePlan.build_sha256,'compiled candidate differs from frozen build');
// Qualify signed native substitutions before exposing training bytes.
const qualification=privatePlan.qualification;
requireThat(typeof qualification?.directory==='string'&&['control',...mutantIDs].every(id=>qualification.builds?.[id]),'missing signed compiled qualification roster');
const registration='/private/qualification.json';
await writeFile(registration,JSON.stringify({v:'near-rsi-fixtures/1',scope:'qualification',seed:qualification.seed??privatePlan.seed,qualification}),{flag:'wx'});
const qualified=spawnSync(process.execPath,['/job/harness/near_audit.mjs','--mode','mutate','--manifest',registration,
  '--bend-mutants',join('/private',qualification.directory),'--candidate','/job/near','--out-evidence',receiptDir],{timeout:300000,maxBuffer:16<<20});
requireThat(!qualified.error&&Number.isInteger(qualified.status),'native qualification process unavailable','environment');
await writeFile(join(receiptDir,'qualification.jsonl'),qualified.stdout);
await writeFile(join(receiptDir,'qualification.stderr'),qualified.stderr);
async function verifyEvidence(rows){
  async function object(digest){
    const bytes=await readFile(join(receiptDir,digest+'.json')).catch(()=>{requireThat(false,'missing archived audit evidence','integrity');});
    requireThat(sha(bytes)===digest,'missing or corrupt audit evidence','integrity');
    return JSON.parse(bytes);
  }
  const run=await object(rows[0].evidence_sha256),summaries=[];
  let metrics=[],cases=[];
  for(const row of rows.slice(1)){
    if(row.type==='metric'){
      const {v,type,gate,case:cell,evidence_sha256,...metric}=row;
      metrics.push(metric);
    }else if(row.type==='case'){
      const saved=await object(row.evidence_sha256);
      requireThat(saved.gate===row.gate&&saved.case===row.case&&saved.reason===row.reason&&
        isDeepStrictEqual(saved.metrics,metrics),'case differs from archived evidence','integrity');
      cases.push(row.evidence_sha256);metrics=[];
    }else if(row.type==='gate'){
      requireThat(isDeepStrictEqual(await object(row.evidence_sha256),cases),'gate differs from archived cases','integrity');
      const {v,type,...summary}=row;summaries.push(summary);cases=[];
    }else{
      const result=await object(row.evidence_sha256);
      requireThat(result.run===run.run&&isDeepStrictEqual(result.summaries,summaries),'result differs from archived gates','integrity');
    }
  }
  return run;
}
const qualificationRun=await verifyEvidence(validateAuditJSONL(qualified.stdout,qualified.status));
if(!qualified.status)requireThat(qualificationRun.qualification==='compiled-bend'&&
  qualificationRun.release_build_sha256===privatePlan.build_sha256,'qualification build provenance mismatch','integrity');
if(qualified.status)process.exit(qualified.status);
const initial=privatePlan.initial;
requireThat(initial&&/^[\w.-]+$/.test(initial.path)&&!['.','..'].includes(initial.path),'initial checkpoint path');
const empty=await readFile('/private/'+initial.path);
requireThat(sha(empty)===initial.sha256,'initial checkpoint mismatch');
await writeFile('/work/checkpoint',empty);
async function checkpointBytes(){
  const info=await lstat('/work/checkpoint');
  requireThat(info.isFile()&&info.nlink===1&&info.size>0&&info.size<=512*1024**2,'invalid checkpoint artifact');
  return readFile('/work/checkpoint');
}
async function snapshot(i){
  const bytes=await checkpointBytes();
  await writeFile('/private/checkpoint-'+i,bytes,{flag:'wx',mode:0o400});
  await cold(run=>run(['--verify-checkpoint','checkpoint']),bytes);
}
await snapshot(0);
for(const [i,stage] of job.stages.entries()){
  requireThat(stage.length>=2,'stage must contain multiple registered source shards');
  for(const s of stage){
    tag(s,trainGroups);requireThat(!blindGroups.has(s.group),'cross-split source group');
    const tape=await readShard(s);
    requireThat(tape.length>0&&sha(tape)===(s.tape_sha256??s.sha256),'serialized training tape commitment differs');screen(tape);
    await writeFile(join(receiptDir,`train-${i}-${shardNo}.receipt`),candidate(['--train','-','--checkpoint','checkpoint'],tape));
  }
  await writeFile(join(receiptDir,'seal-'+i),candidate(['--seal','--checkpoint','checkpoint']));
  await snapshot(i+1);
}
const teaching=k1Episode(job.seed+'/live-teach',64,'dialogue',0);
const rng=randomStream(job.seed,'S5-rule'),symbols=rng.bytes(12).toString('hex'),mark=rng.bytes(320);
const turns=job.teach??[teaching.teach.trimEnd(),`Teach: In the ${symbols} notation, a pair (x,y) expands to y x y.\n`.trimEnd(),
  `Teach: The 320-byte service glyph for ${symbols} is ${mark.toString('hex')}.`];
requireThat(Array.isArray(turns)&&turns.length>=3,'missing live teaching turns');
for(const [i,turn] of turns.entries()){
  requireThat(typeof turn==='string'&&turn.startsWith('Teach:'),'invalid live teach');
  const bytes=Buffer.from(turn+'\n');screen(bytes);
  const port=i%2===0?['--chat','--checkpoint','checkpoint']:['--teach','-','--checkpoint','checkpoint'];
  await writeFile(join(receiptDir,'teach-'+i),candidate(port,bytes));
}
// Every invocation starts a cold OS process. Pin live successor before final export seal.
await snapshot(6);
await writeFile(join(receiptDir,'export-seal'),candidate(['--seal','--checkpoint','checkpoint']));
const sealed=await checkpointBytes(),exportPath='/private/checkpoint-final';
requireThat(sha(sealed)===privatePlan.final_checkpoint.sha256,'export differs from signed checkpoint','integrity');
await writeFile(exportPath,sealed,{flag:'wx',mode:0o400});
await chmod('/work/checkpoint',0o400);
const scrubReceipt={training:addresses,blind:columns.map(c=>sha(Buffer.concat(c))),overlaps_64:'0'};
requireThat(isDeepStrictEqual(scrubReceipt,privatePlan.scrub),'cloud split differs from signed audit manifest','integrity');
await writeFile(join(receiptDir,'scrub.json'),JSON.stringify(scrubReceipt));
for(const cell of privatePlan.cases.filter(c=>c.kind==='matrix')){
  const ck=await readFile('/private/checkpoint-'+cell.stage);
  requireThat(cell.tape?.sha256===scrubReceipt.blind[cell.column]&&
    (cell.checkpoint??initial).sha256===sha(ck),'matrix cell differs from cloud curriculum','integrity');
}
async function cold(action,bytes=sealed){
  const clone=await mkdtemp('/private/cold-'),workspace=join(clone,'work'),pin=join(clone,'frozen');
  try{
    await mkdir(workspace);await writeFile(pin,bytes,{mode:0o400,flag:'wx'});
    return await action((args,input)=>candidate(args,input,workspace,pin),workspace);
  }finally{await rm(clone,{recursive:true,force:true});}
}
await cold(run=>run(['--verify-checkpoint','checkpoint']));
if(job.cone_address)await writeFile(join(receiptDir,'causal-cone'),await cold(run=>run(['--decompile',job.cone_address,'--checkpoint','checkpoint'])));
for(const kind of ['chat','math','render','audio']){
  const registered=job.samples[kind],samples=Array.isArray(registered)?registered:[registered];
  requireThat(samples.length&&samples.every(v=>typeof v==='string'&&v.length),'missing cold prompt');
  for(const [index,prompt] of samples.entries()){
    const bytes=await cold(async(run,dir)=>{
      if(kind==='chat'||kind==='math')return run(['--chat','--checkpoint','checkpoint'],prompt+'\n');
      const ext=kind==='render'?'ppm':'wav',name='sample.'+ext;
      await writeFile(join(dir,'request'),prompt,{flag:'wx'});
      run(['--'+kind,'request','--out',name]);
      const file=join(dir,name),info=await lstat(file);
      requireThat(info.isFile()&&info.nlink===1&&info.size<=32*1024**2,'invalid sample artifact');
      const bytes=await readFile(file);
      requireThat(kind==='audio'?bytes.length>44&&bytes.subarray(0,4).toString()==='RIFF'&&bytes.readUInt32LE(24)===16000:/^P[36]\s/.test(bytes.subarray(0,3).toString()),'invalid media port output');
      if(!index)await writeFile('/result/'+name,bytes,{flag:'wx'});
      return bytes;
    });
    await writeFile(join(receiptDir,kind+'-'+index+'.first'),bytes,{flag:'wx'});
  }
}
execFileSync('ffmpeg',['-v','error','-protocol_whitelist','file,pipe','-i','/result/sample.ppm','-frames:v','1','/result/sample.png'],{timeout:30000});
const checkpoint=gzipSync(sealed);
requireThat(checkpoint.length<=64*1024**2,'compact artifact limit');
await writeFile('/result/checkpoint.gz',checkpoint,{mode:0o400,flag:'wx'});
const audit=spawnSync(process.execPath,['/job/harness/near_audit.mjs','--manifest','/private/release.json','--candidate','/job/near','--mode','full','--out-evidence',receiptDir],
  {env:process.env,cwd:'/job',maxBuffer:64<<20,timeout:Number(process.env.MODAL_TIMEOUT)*1000});
requireThat(!audit.error&&Number.isInteger(audit.status),'audit process unavailable','environment');
await writeFile('/result/audit.jsonl',audit.stdout);await writeFile(join(receiptDir,'audit.stderr'),audit.stderr);
const k6=[...mutantIDs,'total'].map(id=>({gate:'K6',id:'qualification/'+id,
  metrics:id==='total'?['mutants_killed']:['control_pass','mutant_reached_oracle','mutant_killed']}));
const rows=validateAuditJSONL(audit.stdout,audit.status,[...privatePlan.cases,...k6]);
requireThat(rows[0].manifest_sha256===sha(await readFile('/private/release.json'))&&rows[0].build_sha256===privatePlan.build_sha256,'audit run identity mismatch','integrity');
await verifyEvidence(rows);
const artifacts={};
for(const name of ['audit.jsonl','sample.png','sample.ppm','sample.wav','checkpoint.gz']){
  const b=await readFile('/result/'+name);artifacts[name]={bytes:b.length,sha256:sha(b)};
}
await writeFile('/result/index.json',JSON.stringify({artifacts,exit:audit.status,evidence:receiptDir}));
REMOTE_JS
cat > "$tmp/launch.cjs" <<'HOST_JS'
const {python}=require('pythonia');
const fs=require('node:fs/promises'),path=require('node:path'),{createHash,randomUUID}=require('node:crypto');
const env=process.env,timeout=Number(env.MODAL_TIMEOUT),output=path.resolve(process.argv[2]);
async function launch(){
  let box,context,entered=false,interrupted=false,partial;
  const stop=()=>{interrupted=true;};
  for(const sig of ['SIGINT','SIGTERM','SIGHUP'])process.on(sig,stop);
  try {
    const modal=await python('modal'),base64=await python('base64');
    if(await modal.__version__!=='1.7.0')throw Error('unexpected Modal SDK version');
    const app=await modal.App('near-rsi-staged-training');
    let image=await modal.Image.from_registry$('nvidia/cuda:12.8.1-devel-ubuntu24.04',{add_python:'3.12'});
    image=await image.apt_install('clang-19','curl','ca-certificates','nodejs','ffmpeg','bubblewrap');
    image=await image.add_local_dir(path.join(__dirname,'release'),'/release');
    const volume=await modal.Volume.from_name$(env.NEAR_EVIDENCE_VOLUME||'near-rsi-audit-evidence',{create_if_missing:true});
    context=await app.run();await context.__enter__();entered=true;
    if(interrupted)throw Error('interrupted');
    box=await modal.Sandbox.create$('sleep','infinity',{app,image,gpu:env.MODAL_GPU,timeout,cpu:4,memory:16384,
      volumes:{'/evidence':volume}});
    const files=await box.filesystem;
    await files.write_text(await fs.readFile(path.join(__dirname,'runner.mjs'),'utf8'),'/runner.mjs');
    const recipe=await fs.readFile(path.join(__dirname,'container.sh'),'utf8');
    const log='/evidence/cloud-'+randomUUID()+'.log';
    const cmd=await box.exec$('bash','-c','exec >"$1" 2>&1\n'+recipe,'near-job',log,{
      env:{NEAR_JOB_URL:env.NEAR_JOB_URL,NEAR_JOB_SHA256:env.NEAR_JOB_SHA256,MODAL_TIMEOUT:String(timeout)},timeout});
    let status;
    while((status=await cmd.poll())==null && !interrupted)await new Promise(r=>setTimeout(r,1000));
    if(interrupted)throw Error('interrupted');
    if(status!==0)throw Object.assign(Error('Remote job exited '+status+'. See '+log+' on the evidence volume.'),{exit:[1,2,3,4].includes(status)?status:3});
    const index=JSON.parse(await files.read_text('/result/index.json')),names=['audit.jsonl','checkpoint.gz','sample.png','sample.ppm','sample.wav'];
    if(JSON.stringify(Object.keys(index.artifacts).sort())!==JSON.stringify(names)||
      ![0,1,2,3,4].includes(index.exit))throw Error('invalid remote artifact index');
    await fs.mkdir(path.dirname(output),{recursive:true});
    partial=await fs.mkdtemp(path.join(path.dirname(output),'.near-download-'));
    for(const name of names){
      const info=index.artifacts[name];
      if(!Number.isSafeInteger(info.bytes)||info.bytes<=0||info.bytes>64*1024**2||!/^[a-f0-9]{64}$/.test(info.sha256))
        throw Error('invalid artifact metadata '+name);
      const raw=await files.read_bytes('/result/'+name);
      const encoded=await base64.b64encode(raw);
      const bytes=Buffer.from(await encoded.decode('ascii'),'base64'),digest=createHash('sha256').update(bytes).digest('hex');
      if(bytes.length!==info.bytes||digest!==info.sha256)throw Error('download integrity failure '+name);
      await fs.writeFile(path.join(partial,name),bytes,{flag:'wx',mode:name==='checkpoint.gz'?0o400:0o600});
      process.stderr.write(name+' '+digest+'\n');
    }
    const {validateAuditJSONL}=await import('./release/harness/fixtures.mjs');
    validateAuditJSONL(await fs.readFile(path.join(partial,'audit.jsonl')),index.exit);
    await fs.rename(partial,output);partial=null;
    process.stderr.write('Remote evidence '+index.evidence+'\n');return index.exit;
  } finally {
    try {if(box)await box.terminate$({wait:true});}
    finally {
      try {if(entered)await context.__exit__(null,null,null);}
      finally {python.exit();if(partial)await fs.rm(partial,{recursive:true,force:true});}
    }
  }
}
launch().then(code=>{process.exitCode=code;},err=>{console.error(err.message);process.exitCode=err.exit??(err.reason==='integrity'?2:3);});
HOST_JS
REQ_TIMEOUT=$(( (MODAL_TIMEOUT + 240) * 1000 )) \
MODAL_PROFILE=pedroavj uv run --offline --no-project --with modal==1.7.0 node "$tmp/launch.cjs" "$output"
