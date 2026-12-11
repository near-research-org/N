import Base
import ./web_entry.bend as W
import ./rsi.bend as R
import ./ledger.bend as L
import ./sha256.bend as S
import ./hyperplane.bend as P
import ./hq.bend as H
import ./economy.bend as E
import ./mdl.bend as M
import ./router.bend as Market
import ./dag.bend as D

type Loaded is Data:
  Loaded{state: R.RSIState,head: S.Bytes,exists: Bool}

type Setting is Data:
  Setting{name: String,value: String}

type Worker is Data:
  Worker{state: R.RSIState,training: Bool,seq: Nat,sink: String,trace: Hash}

type Quote is Data:
  Quote{state_hex: String,counts_json: String,quote_json: String,hash: S.Bytes,counts_hash: S.Bytes,distribution: E.Forecast,capital: String}

type Hash is Data:
  Hash{remaining: Nat,rev: S.Bytes,hi: U32,lo: U32,state: S.State}

type Transition is Data:
  Settled{after: R.RSIState,status: String,evidence: S.Bytes}

type Bounds is Data:
  Bounds{lo: H.Mag,hi: H.Mag}

type Eval is Data:
  Eval{state: R.RSIState,n: Nat,frequencies: S.Bytes,trace: Hash,counts_hash: Hash,quotes_hash: Hash}

type Decoder is Data:
  UTFStart{}
  UTFPending{value: U32,left: Nat,lo: U32,hi: U32}

type Intervention is Data:
  Unmodified{}
  ApplyHQ{mode: R.HQMode}

type Argument is Data:
  Atom{text: String}
  CheckpointArg{}
  BudgetArg{}
  OutArg{}
  SnapshotArg{}
  ApplyArg{}
  InteractiveArg{}
  PinArg{}
  ExpectedArg{}
  KeyArg{}

type Flag is Data:
  Flag{name: String,value: Argument}

type Command is Data:
  CmdHelp{}
  CmdBench{}
  CmdTrain{}
  CmdTeach{}
  CmdVerifyCheckpoint{}
  CmdEval{}
  CmdSeal{}
  CmdChat{}
  CmdDecompile{}
  CmdAudio{}
  CmdRender{}
  Unknown{}

type Option is Data:
  Option{name: String,tag: Command}

type RequestOptions is Data:
  RequestOptions{expected: +Maybe<Nat>,key: +Maybe<String>}

type Recovery is Data:
  Recovery{loaded: Loaded,pending: S.Bytes}

def usage() -> String:
  "Near RSI\nRun without arguments for the native field view.\n--train INPUT --checkpoint PATH\n--eval INPUT --checkpoint PATH --snapshot DIGEST|live\n--chat --checkpoint PATH\n--teach INPUT --checkpoint PATH\n--seal --checkpoint PATH\n--decompile ADDRESS --checkpoint PATH [--budget N] [--apply-hole PATCH|- | --interactive]\n--render INPUT --out PATH     Q6.2 time,x,y,z knots to PPM or .rgba\n--audio INPUT --out PATH      amplitude,pitch/16,noise,pole octets to WAV\n--verify-checkpoint PATH [--pin DIGEST]\n--bench MANIFEST\nUse - for stdin. Hole patches use NHP1. Teach and seal accept --expected-generation N and --idempotency-key KEY."

def source(path: String) -> String:
  match path:
    case "-": "/dev/stdin"
    case p: p

def flatten(xs: +List<S.Bytes>,acc: S.Bytes) -> S.Bytes:
  match xs:
    case Nil{}: acc
    case Con{x,t}: flatten(t,S.cat(x,acc))

def chunk_result(result: File & Result<&1,&1,U32 & String,S.Bytes>,rev: +List<S.Bytes>,next: File -> +List<S.Bytes> -> IO(S.Bytes)) -> IO(S.Bytes):
  match result:
    case (f,Fail{(n,msg)}): do IO<S.Bytes>:
      File.close(f)
      IO.die(S.Bytes,n,msg)
    case (f,Done{Nil{}}): do IO<S.Bytes>:
      File.close(f)
      return flatten(rev,[])
    case (f,Done{xs}): next(f,xs <> rev)

def chunk_read(left: Nat,file: File,rev: +List<S.Bytes>) -> IO(S.Bytes):
  match left:
    case 0n: do IO<S.Bytes>:
      File.close(file)
      IO.die(S.Bytes,2,"input exceeds port limit")
    case 1n+k: do IO<S.Bytes>:
      result : File & Result<&1,&1,U32 & String,S.Bytes> <- File.read_bytes(file,4096)
      chunk_result(result,rev,(f => r => chunk_read(k,f,r)))

def read_bytes(p: String) -> IO(S.Bytes):
  do IO<S.Bytes>:
    f : File <- IO.try(File,File.open(source(p),"r"))
    chunk_read(U32.to_nat(1048576),f,[])

def written(result: File & Result<&1,&1,U32 & String,Unit>) -> IO(Unit):
  (f,r) = result
  do IO<Unit>:
    File.close(f)
    IO.pass(Unit,r)

def write_bytes(p: String,mode: String,b: S.Bytes) -> IO(Unit):
  do IO<Unit>:
    f : File <- IO.try(File,File.open(p,mode))
    r : File & Result<&1,&1,U32 & String,Unit> <- File.write_bytes(f,b)
    written(r)

def checked(-A: Data,r: L.Reply(A)) -> IO(A):
  match r:
    case Done{x}: IO.pure(A,x)
    case Fail{_}: IO.die(A,2,"checkpoint integrity or ordering failure")

def loaded_image(im: W.CheckpointImage) -> Loaded:
  W.CheckpointImage{s,h} = im
  Loaded{s,h,True{}}

def load_raw(+wire: S.Bytes) -> IO(Loaded):
  do IO<Loaded>:
    image : W.CheckpointImage <- checked(W.CheckpointImage,W.read_image(wire))
    return loaded_image(image)

def load_file(result: Result<&1,&1,U32 & String,File>,create: Bool) -> IO(Loaded):
  match result create:
    case Fail{(2,_)} True{}: IO.pure(Loaded,Loaded{W.init_session(1),L.zero_digest(),False{}})
    case Fail{(code,msg)} _: IO.die(Loaded,code,msg)
    case Done{f} _: do IO<Loaded>:
      raw : S.Bytes <- chunk_read(U32.to_nat(1048576),f,[])
      load_raw(raw)

def load(p: String,create: Bool) -> IO(Loaded):
  do IO<Loaded>:
    r : Result<&1,&1,U32 & String,File> <- File.open(p,"r")
    load_file(r,create)

def operational(exists: Bool,s: R.RSIState) -> R.RSIState:
  match exists s:
    case True{} R.RSIState{L.Ledger{p,L.LiveStage{i,g,h,l,m,e}},c}: R.RSIState{L.Ledger{p,L.LiveStage{i,1n+g,h,l,m,e}},c}
    case _ old: old

def live_frame(s: R.RSIState,prior: S.Bytes) -> S.Bytes:
  L.encode_record(L.live_record(prior,L.live_stage(R.persisted(s))))

def seal_payload(stages: +List<L.SealedStage>,s: R.RSIState,prior: S.Bytes) -> L.Reply(S.Bytes):
  match stages:
    case Nil{}: Fail{L.OutOfOrder{}}
    case Con{x,_}:
      +frozen = L.encode_record(L.frozen_record(prior,x))
      Done{S.cat(frozen,live_frame(s,W.head_bytes(frozen)))}

def payload(+s: R.RSIState,prior: S.Bytes,sealing: Bool) -> L.Reply(S.Bytes):
  match sealing:
    case False{}: Done{live_frame(s,prior)}
    case True{}: seal_payload(R.sealed_prefix(s),s,prior)

def json_hex(d: S.Bytes) -> String:
  String.quote(S.digest_to_hex(d))

def stage_parent(s: L.LiveStage) -> S.Bytes:
  L.LiveStage{_,_,p,_,_,_} = s
  p

def commit_generation(stage: L.LiveStage) -> Nat:
  L.LiveStage{_,g,_,_,_,_} = stage
  g

def acknowledge_head(ok: Bool,+s: R.RSIState,+head: S.Bytes,exists: Bool,extra: String) -> IO(Loaded):
  match ok:
    case True{}: do IO<Loaded>:
      IO.print("{\"head_sha256\":" ++ json_hex(head) ++ ",\"stage_sha256\":" ++ json_hex(stage_parent(R.live(s))) ++ ",\"state_sha256\":" ++ json_hex(W.state_digest(s)) ++ ",\"generation\":" ++ String.quote(Nat.show(commit_generation(R.live(s)))) ++ extra ++ "}")
      return Loaded{s,head,exists}
    case False{}: IO.die(Loaded,2,"checkpoint readback differs from commit")

def acknowledge(expected: S.Bytes,actual: Loaded,extra: String) -> IO(Loaded):
  Loaded{+s,+head,exists} = actual
  acknowledge_head(S.digest_eq(expected,head),s,head,exists,extra)

def pack_one(frame: L.Parsed<S.Bytes>,+anchor: L.Anchor,more: S.Bytes -> L.Anchor -> L.Reply(S.Bytes)) -> L.Reply(S.Bytes):
  match frame:
    case L.Invalid{}: Fail{L.BadLength{}}
    case L.Field{+b,t}: do Result<&2,&2,L.JournalFault,S.Bytes>:
      record : L.Record <- L.verify_checkpoint(anchor,b)
      slot : S.Bytes <- L.slot_fill(Nat.is_le(Nat.add(33n,L.size(b)),W.slot_width()),W.slot_width(),b)
      tail : S.Bytes <- more(t,L.advance(record,W.head_bytes(b)))
      return S.cat(slot,tail)

def pack_frames(left: Nat,wire: S.Bytes,anchor: L.Anchor) -> L.Reply(S.Bytes):
  match left wire:
    case _ Nil{}: Done{[]}
    case 0n _: Fail{L.BadLength{}}
    case 1n+k b: pack_one(W.frame_extent(b),anchor,t => a => pack_frames(k,t,a))

def commit_anchor(prior: S.Bytes,stage: L.LiveStage,seals: +List<L.SealedStage>,sealing: Bool) -> L.Anchor:
  L.LiveStage{i,g,p,l,_,_} = stage
  match seals sealing:
    case Con{L.SealedStage{fi,fg,fp,fl,_,_,_},_} True{}: L.Anchor{prior,fp,fl,fi,fg}
    case _ _: L.Anchor{prior,p,l,i,g}

def genesis_loaded() -> Loaded:
  Loaded{W.init_session(1),L.zero_digest(),False{}}

def frozen_header(h: L.Parsed<L.Header>) -> Bool:
  match h:
    case L.Field{L.Header{_,_,_,_,_,_,_,1n},_}: True{}
    case _: False{}

def previous_image(prefix: S.Bytes,pending: S.Bytes) -> L.Reply(Recovery):
  match prefix:
    case Nil{}: Done{Recovery{genesis_loaded(),pending}}
    case prior: do Result<&2,&2,L.JournalFault,Recovery>:
      im : W.CheckpointImage <- W.read_image(prior)
      return Recovery{loaded_image(im),pending}

def retry_boundary(+wire: S.Bytes,+complete: Nat,tail_length: Nat,+has_frozen: Bool) -> L.Reply(Recovery):
  +boundary = Bool.pick(Nat,has_frozen,Nat.sub(complete,W.slot_width()),complete)
  D.branch(L.Reply(Recovery),has_frozen || Nat.is_gt(tail_length,0n),
    u => previous_image(List.take(&2,U32,wire,boundary),List.drop(&2,U32,wire,boundary)),u => Fail{L.Malformed{}})

# Recover an interrupted append only when the bytes already written are
# an exact prefix of the verified publication being retried. A completed
# frozen frame may precede a torn live successor in a two-frame seal.
def recover_suffix(+wire: S.Bytes,+suffix: S.Bytes) -> L.Reply(Recovery):
  +width = W.slot_width()
  +bytes = W.length_bytes(suffix,0n)
  +fragment = Nat.mod(bytes,width)
  +complete = Nat.sub(W.length_bytes(wire,0n),fragment)
  +last = List.drop(&2,U32,wire,Nat.sub(complete,width))
  frozen = Nat.is_ge(bytes,width) && frozen_header(L.read_header()(last))
  retry_boundary(wire,complete,fragment,frozen)

def recover_compact(end: L.Parsed<S.Bytes>,wire: S.Bytes) -> L.Reply(Recovery):
  match end:
    case L.Field{_,tail}: recover_suffix(wire,tail)
    case _: Fail{L.Malformed{}}

def damaged_image(+wire: S.Bytes) -> L.Reply(Recovery):
  match wire:
    case Nil{}: Done{Recovery{genesis_loaded(),[]}}
    case Con{78,_}: recover_suffix(wire,wire)
    case _: recover_compact(W.compact_end(wire),wire)

def writer_image(full: L.Reply(W.CheckpointImage),wire: S.Bytes) -> L.Reply(Recovery):
  match full:
    case Done{im}: Done{Recovery{loaded_image(im),[]}}
    case Fail{_}: damaged_image(wire)

def require_request(ok: Bool) -> IO(Unit):
  match ok:
    case True{}: IO.pure(Unit,Unit{})
    case False{}: IO.die(Unit,2,"request identity or expected generation differs")

def resume_publication(rec: Recovery,+planned: S.Bytes,prior: S.Bytes,p: String) -> IO(Unit):
  Recovery{Loaded{_,head,_},+partial} = rec
  +n = W.length_bytes(partial,0n)
  ok = S.digest_eq(head,prior) && S.digest_eq(partial,List.take(&2,U32,planned,n))
  do IO<Unit>:
    require_request(ok)
    write_bytes(p,"a",List.drop(&2,U32,planned,n))

def write_publication(r: Result<&1,&1,U32 & String,File>,p: String,planned: S.Bytes,prior: S.Bytes,exists: Bool) -> IO(Unit):
  match r exists:
    case Fail{(2,_)} False{}: write_bytes(p,"x",planned)
    case Fail{(code,msg)} _: IO.die(Unit,code,msg)
    case Done{f} _: do IO<Unit>:
      +wire : S.Bytes <- chunk_read(U32.to_nat(1048576),f,[])
      rec : Recovery <- checked(Recovery,writer_image(W.read_image(wire),wire))
      resume_publication(rec,planned,prior,p)

def append_commit(+p: String,+frame: S.Bytes,+anchor: L.Anchor,exists: Bool,extra: String) -> IO(Loaded):
  do IO<Loaded>:
    padded : S.Bytes <- checked(S.Bytes,pack_frames(2n,frame,anchor))
    disk : Result<&1,&1,U32 & String,File> <- File.open(p,"r")
    write_publication(disk,p,padded,L.head(anchor),exists)
    reread : Loaded <- load(p,False{})
    acknowledge(W.head_bytes(frame),reread,extra)

def persist(+p: String,+s: R.RSIState,+prior: S.Bytes,exists: Bool,+sealing: Bool) -> IO(Loaded):
  do IO<Loaded>:
    +frame : S.Bytes <- checked(S.Bytes,payload(s,prior,sealing))
    append_commit(p,frame,commit_anchor(prior,R.live(s),R.sealed_prefix(s),sealing),exists,"")

def teach_result(r: R.TeachResult) -> IO(R.RSIState):
  match r:
    case R.Taught{s,_,_}: IO.pure(R.RSIState,s)
    case R.TeachCut{_,_}: IO.die(R.RSIState,1,"⊥ teach")

def stream_result(r: R.StreamResult) -> IO(R.RSIState):
  match r:
    case R.StreamResult{s,Nil{},None{}}: IO.pure(R.RSIState,s)
    case _: IO.die(R.RSIState,1,"⊥ observation")

def train_chunk(r: File & Result<&1,&1,U32 & String,S.Bytes>,s: R.RSIState,next: File -> R.RSIState -> IO(R.RSIState)) -> IO(R.RSIState):
  match r:
    case (f,Done{Nil{}}): do IO<R.RSIState>:
      File.close(f)
      return s
    case (f,Done{xs}): do IO<R.RSIState>:
      after : R.RSIState <- stream_result(R.observe_stream(256n,s,xs))
      next(f,after)
    case (f,Fail{(code,msg)}): do IO<R.RSIState>:
      File.close(f)
      IO.die(R.RSIState,code,msg)

def train_file(left: Nat,f: File,s: R.RSIState) -> IO(R.RSIState):
  match left:
    case 0n: do IO<R.RSIState>:
      File.close(f)
      IO.die(R.RSIState,2,"training input too large")
    case 1n+k: do IO<R.RSIState>:
      r : File & Result<&1,&1,U32 & String,S.Bytes> <- File.read_bytes(f,256)
      train_chunk(r,s,(file => state => train_file(k,file,state)))

def train_loaded(inp: String,p: String,loaded: Loaded) -> IO(Unit):
  Loaded{s,head,+exists} = loaded
  do IO<Unit>:
    f : File <- IO.try(File,File.open(source(inp),"r"))
    after : R.RSIState <- train_file(U32.to_nat(16777216),f,operational(exists,s))
    receipt : Loaded <- persist(p,after,head,exists,False{})
    return Unit{}

def prior_loaded(rec: Recovery) -> Loaded:
  Recovery{l,_} = rec
  l

def writer_open(r: Result<&1,&1,U32 & String,File>,create: Bool) -> IO(Loaded):
  match r create:
    case Fail{(2,_)} True{}: IO.pure(Loaded,genesis_loaded())
    case Fail{(code,msg)} _: IO.die(Loaded,code,msg)
    case Done{f} _: do IO<Loaded>:
      +wire : S.Bytes <- chunk_read(U32.to_nat(1048576),f,[])
      rec : Recovery <- checked(Recovery,writer_image(W.read_image(wire),wire))
      return prior_loaded(rec)

def writer_load(p: String,create: Bool) -> IO(Loaded):
  do IO<Loaded>:
    f : Result<&1,&1,U32 & String,File> <- File.open(p,"r")
    writer_open(f,create)

def train(inp: String,+p: String) -> IO(Unit):
  do IO<Unit>:
    loaded : Loaded <- writer_load(p,True{})
    train_loaded(inp,p,loaded)

def valid_pin(ok: Bool,head: S.Bytes,+s: R.RSIState) -> IO(Unit):
  match ok:
    case True{}: IO.print("{\"schema\":2,\"head_sha256\":" ++ json_hex(head) ++ ",\"stage_sha256\":" ++ json_hex(stage_parent(R.live(s))) ++ ",\"generation\":" ++ String.quote(Nat.show(commit_generation(R.live(s)))) ++ ",\"sealed_stages\":" ++ String.quote(Nat.show(List.length(&2,L.SealedStage,R.sealed_prefix(s)))) ++ "}")
    case False{}: IO.die(Unit,2,"checkpoint pin mismatch")

def validate(actual: Loaded,pin: +Maybe<String>) -> IO(Unit):
  Loaded{s,+head,_} = actual
  match pin:
    case None{}: valid_pin(True{},head,s)
    case Some{h}: valid_pin(String.eq(S.digest_to_hex(head),h),head,s)

def verify(p: String,pin: +Maybe<String>) -> IO(Unit):
  do IO<Unit>:
    l : Loaded <- load(p,False{})
    validate(l,pin)

def selected_stage(xs: +List<L.SealedStage>,+digest: String) -> L.Reply(R.RSIState):
  match xs:
    case Nil{}: Fail{L.WrongHead{}}
    case Con{+x,+t}:
      L.SealedStage{_,_,_,_,d,_,_} = x
      D.branch(L.Reply(R.RSIState),String.eq(S.digest_to_hex(d),digest),u => R.restored_hydrated(R.historical_with_prefix(t,x)),u => selected_stage(t,digest))

def snapshot(l: Loaded,name: String) -> IO(R.RSIState):
  Loaded{+s,_,_} = l
  match name:
    case "live": IO.pure(R.RSIState,s)
    case id: checked(R.RSIState,selected_stage(R.sealed_prefix(s),id))

def media_ok(-A: Data,r: Result<&2,&2,P.MediaCut,A>) -> IO(A):
  match r:
    case Done{x}: IO.pure(A,x)
    case Fail{_}: IO.die(A,2,"⊥ malformed media controls")

def wav(inp: S.Bytes) -> IO(S.Bytes):
  do IO<S.Bytes>:
    pcm : +List<P.PCM16> <- media_ok(+List<P.PCM16>,W.samples(inp))
    media_ok(S.Bytes,P.encode_wav_pcm16(pcm))

def rendered(result: Maybe<Image>,raw: Bool) -> IO(S.Bytes):
  match result:
    case None{}: IO.die(S.Bytes,2,"no eligible tile supplier")
    case Some{+img}: D.branch(IO(S.Bytes),raw,u => IO.pure(S.Bytes,W.rgba_pixels(4096n,img,0,[])),u => media_ok(S.Bytes,P.ppm_raster(6n,img)))

def render(lines: +List<P.Stroke>,decision: Market.RouteDecision,raw: Bool) -> IO(S.Bytes):
  rendered(Market.dispatch(~+List<P.Stroke>,~Image,~W.image_of,decision,lines),raw)

# Materialize both calibration frames before sampling their completion
# clocks. Only an agreeing tile can submit a bid for publication.
def timed_frame(img: Image) -> IO(Nat & U32):
  match img:
    case Pix{c}: do IO<Nat & U32>:
      t : Nat <- IO.now()
      return (t,c)
    case Qua{tl,_,_,_}: do IO<Nat & U32>:
      t : Nat <- IO.now()
      return (t,P.sample_image(5n,tl,0,0))

def measured_route(start: Nat,cpu: Nat & U32,gpu: Nat & U32) -> Market.RouteDecision:
  (+ct,cc) = cpu
  (+gt,gc) = gpu
  Market.route(0n,Market.supplier(0n,Nat.sub(ct,start),True{}),Market.supplier(0n,Nat.sub(gt,ct),U32.is_eq(cc,gc)))

def render_input(inp: S.Bytes,raw: Bool) -> IO(S.Bytes):
  do IO<S.Bytes>:
    +lines : +List<P.Stroke> <- media_ok(+List<P.Stroke>,W.field(inp))
    t : Nat <- IO.now()
    cpu : Nat & U32 <- timed_frame(W.image_of(lines))
    gpu : Nat & U32 <- timed_frame(W.image_of!(lines))
    render(lines,measured_route(t,cpu,gpu),raw)

def media_data(cmd: String,inp: S.Bytes,out: String) -> IO(S.Bytes):
  match cmd:
    case "--audio": wav(inp)
    case _: render_input(inp,String.ends_with(out,".rgba"))

def media(+cmd: String,inp: String,+out: String) -> IO(Unit):
  do IO<Unit>:
    bytes : S.Bytes <- read_bytes(inp)
    +result : S.Bytes <- media_data(cmd,bytes,out)
    write_bytes(out,"w",result)
    t : Nat <- IO.now()
    IO.print("{\"sha256\":" ++ json_hex(S.sha256(result)) ++ ",\"bytes\":" ++ String.quote(Nat.show(L.size(result))) ++ ",\"timestamp_ms\":" ++ String.quote(Nat.show(t)) ++ "}")

def prefix(kind: String,seq: Nat) -> String:
  "{\"v\":\"near-rsi-step/1\",\"type\":" ++ String.quote(kind) ++ ",\"seq\":" ++ String.quote(Nat.show(seq))

def fail_step(seq: Nat,reason: String) -> IO(Unit):
  do IO<Unit>:
    IO.print(prefix("error",seq) ++ ",\"reason\":" ++ String.quote(reason) ++ "}")
    IO.exit(2)

def field_value(xs: +List<Setting>,+key: String) -> String:
  match xs:
    case Nil{}: ""
    case Con{Setting{k,v},t}: D.branch(String,String.eq(k,key),u => v,u => field_value(t,key))

def worker_error(w: Worker,reason: String) -> IO(Unit):
  Worker{_,_,seq,_,_} = w
  fail_step(seq,reason)

def parsed_line(r: File & Result<&1,&1,U32 & String,String>) -> IO(File & String):
  (f,answer) = r
  do IO<File & String>:
    line : String <- IO.pass(String,answer)
    return (f,line)

def request_line(file: File) -> IO(File & String):
  do IO<File & String>:
    r : File & Result<&1,&1,U32 & String,String> <- File.read_line(file,1024)
    parsed_line(r)

def number_tail(xs: S.Bytes,quoted: Bool,more: Unit -> String) -> String:
  match xs:
    case Nil{}: ""
    case _: "," ++ more(Unit{})

def number_list(xs: S.Bytes,+quoted: Bool) -> String:
  match xs:
    case Nil{}: ""
    case Con{x,+t}:
      +n = U32.show(x)
      Bool.pick(String,quoted,String.quote(n),n) ++ number_tail(t,quoted,u => number_list(t,quoted))

def list_json(xs: S.Bytes,quoted: Bool) -> String:
  "[" ++ number_list(xs,quoted) ++ "]"

def accounts_json(xs: +List<E.Account>) -> String:
  match xs:
    case Nil{}: ""
    case Con{E.Account{id,b},+tail}:
      String.quote(U32.show(id)) ++ ":" ++ String.quote(Nat.show(b)) ++ Bool.pick(String,List.is_empty(&2,E.Account,tail),"",",") ++ accounts_json(tail)

def capital_json(e: E.EconomyState) -> String:
  E.EconomyState{_,t,b,a,_,_,_} = e
  "{\"treasury\":" ++ String.quote(Nat.show(t)) ++ ",\"escrow\":" ++ String.quote(Nat.show(b)) ++ ",\"accounts\":{" ++ accounts_json(a) ++ "}}"

# Compact JSON for the evaluator. The counts and every quote field are
# derived before accepting the reveal line.
def quote_fields(xs: S.Bytes,f: E.Forecast,d: S.Bytes,core: S.Bytes,ports: H.Ports,id: +Maybe<U32>,capital: String) -> Quote:
  +c = list_json(xs,True{})
  +body = "{\"counts\":" ++ c ++ ",\"commit_sha256\":" ++ json_hex(core) ++ ",\"ports\":" ++ json_hex(L.put_ports(ports,[])) ++ ",\"selection\":" ++ json_hex(R.selected_wire(id,[])) ++ "}"
  Quote{json_hex(d),c,body,S.sha256(S.ascii(body)),S.sha256(S.ascii(c)),f,capital}

def wire_quote(q: R.ForecastCommit,capital: String) -> Quote:
  match q:
    case R.ForecastCommit{xs,f,d,core,ports,id}: quote_fields(xs,f,d,core,ports,id,capital)
    case R.OpenForecast{+before,+f,+p,+e}:
      +d = W.state_digest(before)
      quote_fields(R.frequencies(256n,f,0),f,d,S.sha256_domain("NEARRSI1.open",S.cat(d,R.quote_digest(f,p,e))),p,R.selected(e),capital)

def minted(l: M.Learner,status: String) -> String:
  match l status:
    case M.Learner{_,_,_,_,_,_,Some{M.Admitted{M.Market{_,_,_,g,_},cert}},_,_} "ok":
      "{\"node_sha256\":" ++ json_hex(P.root_digest(g)) ++ ",\"certificate\":" ++ json_hex(L.put_certificate(cert,[])) ++ "}"
    case _ _: "null"

def forecast_line(q: Quote,seq: Nat) -> String:
  Quote{d,c,_,h,_,_,_} = q
  prefix("forecast",seq) ++ ",\"state_sha256\":" ++ d ++ ",\"counts\":" ++ c ++ ",\"quote_sha256\":" ++ json_hex(h) ++ "}"

def trace_line(seq: Nat,+b: U32,q: Quote,t: Transition,+after_hex: String) -> String:
  Quote{d,_,quote,_,_,f,capital} = q
  Settled{+after,+status,+data} = t
  "{\"seq\":" ++ String.quote(Nat.show(seq)) ++ ",\"byte\":" ++ U32.show(b) ++ ",\"quote\":" ++ quote ++ ",\"frequency\":" ++ String.quote(U32.show(E.count_at(f,b))) ++ ",\"before_sha256\":" ++ d ++ ",\"after_sha256\":" ++ after_hex ++ ",\"before\":" ++ capital ++ ",\"after\":" ++ capital_json(R.funds(R.live(after))) ++ ",\"minted\":" ++ D.branch(String,List.is_empty(&2,U32,data),u => "null",u => minted(R.learner(R.live(after)),status)) ++ ",\"status\":" ++ String.quote(status) ++ ",\"decision\":" ++ json_hex(data) ++ "}"

def hash_update(xs: S.Bytes,h: Hash) -> Hash:
  match xs h:
    case Nil{} old: old
    case Con{x,t} Hash{0n,rev,+hi,+lo,s}: hash_update(t,Hash{63n,[],U32.add(hi,Bool.to_u32(U32.is_gt(lo,4294967287))),U32.add(lo,8),S.compress(s,List.reverse(&2,U32,x <> rev))})
    case Con{x,t} Hash{1n+k,rev,+hi,+lo,s}: hash_update(t,Hash{k,x <> rev,U32.add(hi,Bool.to_u32(U32.is_gt(lo,4294967287))),U32.add(lo,8),s})

def publish_settled(+t: Transition,b: U32,f: File,train: Bool,+seq: Nat,+sink: String,h: Hash,q: Quote,next: File -> Worker -> IO(Unit)) -> IO(Unit):
  Settled{+after,status,_} = t
  +digest = json_hex(W.state_digest(after))
  +row = S.ascii(trace_line(seq,b,q,t,digest))
  +bytes = S.cat(row,[10])
  do IO<Unit>:
    write_bytes(sink,"a",bytes)
    IO.print(prefix("settled",seq) ++ ",\"status\":" ++ String.quote(status) ++ ",\"state_sha256\":" ++ digest ++ ",\"trace_sha256\":" ++ json_hex(S.sha256(row)) ++ "}")
    next(f,Worker{after,train,1n+seq,sink,hash_update(bytes,h)})

def recent_trace(c: R.Session) -> S.Bytes:
  match c:
    case R.Session{_,_,_,_,Con{x,_}}: x
    case _: []

def cut_code(c: H.Cut) -> U32:
  match c:
    case H.Overflow{}: 0
    case H.InvalidDenominator{}: 1
    case H.InexactQuotient{}: 2
    case H.Noncanonical{}: 3
    case H.Nonunit{}: 4
    case H.BadRate{}: 5
    case H.BadIndex{}: 6
    case H.Occupied{}: 7
    case H.Missing{}: 8
    case H.Denied{}: 9
    case H.Stale{}: 10
    case H.BadPayload{}: 11
    case H.BadTree{}: 12

def trained(r: R.StepResult) -> Transition:
  match r:
    case R.Advanced{+s,_}: Settled{s,"ok",recent_trace(R.session(s))}
    case R.StepCut{s,why}: Settled{s,"cut",[cut_code(why)]}

def transition(training: Bool,s: R.RSIState,b: U32) -> Transition:
  match training:
    case True{}: trained(R.step(s,b))
    case False{}: Settled{R.context_only(s,b),"ok",[]}

def reveal_ok(w: Worker,ok: Bool,+b: U32,f: File,q: Quote,next: File -> Worker -> IO(Unit)) -> IO(Unit):
  Worker{s,+train,+seq,+sink,trace} = w
  match ok:
    case False{}: do IO<Unit>:
      File.close(f)
      fail_step(seq,"integrity")
    case True{}: publish_settled(transition(train,s,b),b,f,train,seq,sink,trace,q,next)

def reveal_num(n: +Maybe<Nat>,line: String,start: String,f: File,+w: Worker,q: Quote,next: File -> Worker -> IO(Unit)) -> IO(Unit):
  match n:
    case Some{+b}: reveal_ok(w,Nat.is_lt(b,256n) && String.eq(line,start ++ Nat.show(b) ++ "\"}\n"),U32.from_nat(b),f,q,next)
    case None{}: do IO<Unit>:
      File.close(f)
      worker_error(w,"integrity")

def reveal(req: File & String,+w: Worker,q: Quote,next: File -> Worker -> IO(Unit)) -> IO(Unit):
  (f,+line) = req
  Worker{_,_,+seq,_,_} = w
  +start = prefix("reveal",seq) ++ ",\"byte\":\""
  +n = String.length(start)
  str = String.take(String.drop(line,n),Nat.sub(String.length(line),Nat.add(n,3n)))
  reveal_num(Nat.read(str),line,start,f,w,q,next)

def hash_final(h: Hash) -> S.Bytes:
  Hash{k,rev,hi,lo,s} = h
  S.output(S.finish(List.reverse(&2,U32,rev),Nat.sub(63n,k),hi,lo,s))

def worker_open(+w: Worker,opened: Bool,closed: Bool,file: File,next: File -> Worker -> IO(Unit)) -> IO(Unit):
  Worker{+s,_,+seq,_,trace} = w
  match opened closed:
    case True{} _: do IO<Unit>:
      +q : Quote = wire_quote(R.predict_next(s),capital_json(R.funds(R.live(s))))
      IO.print(forecast_line(q,seq))
      line : File & String <- request_line(file)
      reveal(line,w,q,next)
    case False{} True{}: do IO<Unit>:
      File.close(file)
      IO.print(prefix("closed",seq) ++ ",\"state_sha256\":" ++ json_hex(W.state_digest(s)) ++ ",\"trace_sha256\":" ++ json_hex(hash_final(trace)) ++ "}")
    case _ _: do IO<Unit>:
      File.close(file)
      fail_step(seq,"integrity")

def worker_request(req: File & String,+w: Worker,next: File -> Worker -> IO(Unit)) -> IO(Unit):
  (file,+line) = req
  Worker{+s,_,+seq,_,trace} = w
  worker_open(w,String.eq(line,prefix("open",seq) ++ "}\n"),String.eq(line,prefix("close",seq) ++ "}\n"),file,next)

def worker_loop(fuel: Nat,f: File,w: Worker) -> IO(Unit):
  match fuel:
    case 0n: do IO<Unit>:
      File.close(f)
      worker_error(w,"resource")
    case 1n+k: do IO<Unit>:
      req : File & String <- request_line(f)
      worker_request(req,w,(file => next => worker_loop(k,file,next)))

def hash_start() -> Hash:
  Hash{63n,[],0,0,S.initial()}

def stop_worker(-A: Type,seq: Nat,reason: String) -> IO(A):
  do IO<A>:
    fail_step(seq,reason)
    IO.die(A,2,"")

def worker_file(r: Result<&1,&1,U32 & String,File>,why: String) -> IO(File):
  match r:
    case Done{f}: IO.pure(File,f)
    case Fail{_}: stop_worker(File,0n,why)

def worker_read(p: String,why: String) -> IO(S.Bytes):
  do IO<S.Bytes>:
    result : Result<&1,&1,U32 & String,File> <- File.open(p,"r")
    f : File <- worker_file(result,why)
    chunk_read(U32.to_nat(1048576),f,[])

def worker_state(r: L.Reply(R.RSIState)) -> IO(R.RSIState):
  match r:
    case Done{s}: IO.pure(R.RSIState,s)
    case Fail{_}: stop_worker(R.RSIState,0n,"integrity")

def worker_snapshot(s: R.RSIState,name: String) -> IO(R.RSIState):
  match name:
    case "live": IO.pure(R.RSIState,s)
    case id: worker_state(selected_stage(R.sealed_prefix(s),id))

def intervene(s: R.RSIState,i: Intervention) -> R.RSIState:
  match i:
    case Unmodified{}: s
    case ApplyHQ{mode}: R.intervene(s,mode)

def bench_mode(m: +Maybe<Intervention>,ok: Bool,train: Bool,checkpoint: String,snapshot_name: String,+sink: String) -> IO(Unit):
  match m ok:
    case Some{mode} True{}: do IO<Unit>:
      raw : S.Bytes <- worker_read(checkpoint,"integrity")
      live : R.RSIState <- worker_state(W.import_bytes(raw))
      s : R.RSIState <- worker_snapshot(live,snapshot_name)
      created : Result<&1,&1,U32 & String,File> <- File.open(sink,"x")
      trace : File <- worker_file(created,"resource")
      File.close(trace)
      input : Result<&1,&1,U32 & String,File> <- File.open("/dev/stdin","r")
      f : File <- worker_file(input,"resource")
      worker_loop(U32.to_nat(4294967295),f,Worker{intervene(s,mode),train,0n,sink,hash_start()})
    case _ _: fail_step(0n,"manifest")

def mode_setting(s: String) -> +Maybe<Intervention>:
  match s:
    case "": Some{Unmodified{}}
    case "FreezeRoutingHQ": Some{ApplyHQ{R.FreezeRoutingHQ{}}}
    case "FreezeBindingHQ": Some{ApplyHQ{R.FreezeBindingHQ{}}}
    case "ZeroHQ": Some{ApplyHQ{R.ZeroHQ{}}}
    case _: None{}

def known_setting(+key: String) -> Bool:
  match key:
    case "v": True{}
    case "capability": True{}
    case "checkpoint": True{}
    case "snapshot": True{}
    case "trace": True{}
    case "intervention": True{}
    case _: False{}

def has_setting(xs: +List<Setting>,+key: String) -> Bool:
  match xs:
    case Nil{}: False{}
    case Con{Setting{k,_},t}: String.eq(k,key) || has_setting(t,key)

def manifest_shape(xs: +List<Setting>) -> Bool:
  match xs:
    case Nil{}: True{}
    case Con{Setting{+k,+v},+t}: ((known_setting(k) && Bool.not(has_setting(t,k))) && Bool.not(String.is_empty(v))) && manifest_shape(t)

def bench_settings(fields: +Maybe<+List<Setting>>) -> IO(Unit):
  match fields:
    case None{}: fail_step(0n,"manifest")
    case Some{+xs}:
      +cap = field_value(xs,"capability")
      +snap = field_value(xs,"snapshot")
      +train = String.eq(cap,"train")
      ok = ((manifest_shape(xs) && has_setting(xs,"checkpoint")) && (has_setting(xs,"trace") && has_setting(xs,"snapshot"))) && String.eq(field_value(xs,"v"),"near-rsi-step/1") && ((train && String.eq(snap,"live")) || String.eq(cap,"eval"))
      bench_mode(mode_setting(field_value(xs,"intervention")),ok,train,field_value(xs,"checkpoint"),snap,field_value(xs,"trace"))

# The runner writes a small object containing only string-valued fields.
def settings(+parts: +List<String>,expected: String) -> +Maybe<+List<Setting>>:
  match parts:
    case ["}"]: Some{[]}
    case Con{sep,Con{key,Con{":",Con{v,rest}}}}:
      D.branch(+Maybe<+List<Setting>>,String.eq(sep,expected),u =>
        Maybe.map(&2,+List<Setting>,+List<Setting>,xs => Setting{key,v} <> xs,settings(rest,",")),u => None{})
    case _: None{}

def retain_char(ok: Bool,c: Char,t: String) -> String:
  match ok:
    case True{}: SCon{c,t}
    case False{}: t

def strip_space(s: String,+inside: Bool) -> String:
  match s:
    case SNil{}: ""
    case SCon{'"',t}: SCon{'"',strip_space(t,Bool.not(inside))}
    case SCon{+c,t}: retain_char(inside || Bool.not(Char.is_space(c)),c,strip_space(t,inside))

def utf_width(ascii: Bool,two: Bool,three: Bool,four: Bool,+b: U32,more: Decoder -> String) -> String:
  match ascii two three four:
    case True{} _ _ _: SCon{Char.from_u32(b),more(UTFStart{})}
    case _ True{} _ _: more(UTFPending{U32.and(b,31),1n,128,191})
    case _ _ True{} _: more(UTFPending{U32.and(b,15),2n,Bool.pick(U32,U32.is_eq(b,224),160,128),Bool.pick(U32,U32.is_eq(b,237),159,191)})
    case _ _ _ True{}: more(UTFPending{U32.and(b,7),3n,Bool.pick(U32,U32.is_eq(b,240),144,128),Bool.pick(U32,U32.is_eq(b,244),143,191)})
    case _ _ _ _: SCon{Char.from_u32(65533),more(UTFStart{})}

def utf_lead(+b: U32,more: Decoder -> String) -> String:
  utf_width(U32.is_lt(b,128),U32.is_ge(b,194) && U32.is_le(b,223),U32.is_ge(b,224) && U32.is_le(b,239),U32.is_ge(b,240) && U32.is_le(b,244),b,more)

def utf_cont(ok: Bool,n: Nat,v: U32,b: U32,more: Decoder -> String) -> String:
  match ok n:
    case False{} _: SCon{Char.from_u32(65533),utf_lead(b,more)}
    case True{} 1n: SCon{Char.from_u32(v),more(UTFStart{})}
    case True{} 1n+k: more(UTFPending{v,k,128,191})
    case True{} 0n: SCon{Char.from_u32(65533),more(UTFStart{})}

def utf_feed(state: Decoder,+b: U32,more: Decoder -> String) -> String:
  match state:
    case UTFStart{}: utf_lead(b,more)
    case UTFPending{v,n,lo,hi}: utf_cont(U32.is_ge(b,lo) && U32.is_le(b,hi),n,U32.or(U32.shln(v,6n),U32.and(b,63)),b,more)

def decoded(xs: S.Bytes,d: Decoder) -> String:
  match xs d:
    case Nil{} UTFStart{}: ""
    case Nil{} _: SCon{Char.from_u32(65533),""}
    case Con{b,t} old: utf_feed(old,b,state => decoded(t,state))

def bench(p: String) -> IO(Unit):
  do IO<Unit>:
    raw : S.Bytes <- worker_read(p,"manifest")
    bench_settings(settings(String.split(strip_space(decoded(raw,UTFStart{}),False{}),'"'),"{"))

def stdout_bytes(xs: S.Bytes) -> IO(Unit):
  IO.print(decoded(xs,UTFStart{}))

def say(r: W.Dialogue,state: R.RSIState,head: S.Bytes,exists: Bool) -> IO(Loaded):
  match r:
    case W.Spoke{xs,after}: do IO<Loaded>:
      stdout_bytes(xs)
      return Loaded{after,head,exists}
    case _: do IO<Loaded>:
      IO.print("⊥ generation")
      return Loaded{state,head,exists}

def dialogue_teach(old: Loaded,r: R.TeachResult,+p: String) -> IO(Loaded):
  Loaded{+s,+head,+exists} = old
  match r:
    case R.TeachCut{_,_}: do IO<Loaded>:
      IO.print("⊥ " ++ S.digest_to_hex(W.state_digest(s)))
      return Loaded{s,head,exists}
    case R.Taught{+after,_,source_hash}: do IO<Loaded>:
      frame : S.Bytes <- checked(S.Bytes,payload(after,head,False{}))
      append_commit(p,frame,commit_anchor(head,R.live(after),R.sealed_prefix(after),False{}),exists,",\"source_sha256\":" ++ json_hex(source_hash))

def dialogue_line(teach: Bool,+state: R.RSIState,+prior: S.Bytes,+exists: Bool,p: String,line: String) -> IO(Loaded):
  match teach:
    case True{}: dialogue_teach(Loaded{state,prior,exists},W.teach_turn(operational(exists,state),W.text_bytes(String.trim_start(String.drop(line,6n)))),p)
    case False{}: say(W.dialogue_reply(state,line),state,prior,exists)

def dialogue(s: Loaded,+p: String,+line: String) -> IO(Loaded):
  Loaded{+state,prior,+exists} = s
  dialogue_line(String.starts_with(line,"Teach:"),state,prior,exists,p,line)

def unline(+s: String) -> String:
  D.branch(String,String.ends_with(s,"\n"),u => String.take(s,Nat.sub(String.length(s),1n)),u => s)

def chat_line(r: File & Result<&1,&1,U32 & String,String>,s: Loaded,p: String,next: File -> Loaded -> IO(Unit)) -> IO(Unit):
  match r:
    case (f,Fail{(code,msg)}): do IO<Unit>:
      File.close(f)
      IO.die(Unit,code,msg)
    case (f,Done{""}): File.close(f)
    case (f,Done{line}): do IO<Unit>:
      after : Loaded <- dialogue(s,p,unline(line))
      next(f,after)

def chat_lines(left: Nat,f: File,s: Loaded,+p: String) -> IO(Unit):
  match left:
    case 0n: File.close(f)
    case 1n+k: do IO<Unit>:
      r : File & Result<&1,&1,U32 & String,String> <- File.read_line(f,65537)
      chat_line(r,s,p,(file => loaded => chat_lines(k,file,loaded,p)))

def chat(+p: String) -> IO(Unit):
  do IO<Unit>:
    s : Loaded <- load(p,False{})
    f : File <- IO.try(File,File.open("/dev/stdin","r"))
    chat_lines(U32.to_nat(4294967295),f,s,p)

def decimal_value(m: +Maybe<Nat>) -> IO(Nat):
  match m:
    case Some{n}: IO.pure(Nat,n)
    case None{}: IO.die(Nat,2,"expected an unsigned decimal")

def decimal(+s: String) -> IO(Nat):
  decimal_value(Nat.read(s))

def commit_edit(edit: R.TurnResult,head: S.Bytes,p: String) -> IO(Unit):
  match edit:
    case R.Bottom{old}: do IO<Unit>:
      IO.print("⊥ " ++ S.digest_to_hex(W.state_digest(old)))
      IO.exit(1)
    case R.Applied{after,_}: do IO<Unit>:
      receipt : Loaded <- persist(p,operational(True{},after),head,True{},False{})
      return Unit{}

def apply_view(+s: R.RSIState,view: P.Cone,patch: S.Bytes,head: S.Bytes,p: String) -> IO(Unit):
  commit_edit(W.apply_patch(s,view,patch),head,p)

def interactive_value(answer: File & String,s: R.RSIState,v: P.Cone,h: P.HoleOffer,head: S.Bytes,p: String) -> IO(Unit):
  (f,text) = answer
  do IO<Unit>:
    File.close(f)
    commit_edit(W.submit_literal(s,v,h,unline(text)),head,p)

def read_literal(offer: +Maybe<P.HoleOffer>,f: File,s: R.RSIState,v: P.Cone,head: S.Bytes,p: String) -> IO(Unit):
  match offer:
    case None{}: do IO<Unit>:
      File.close(f)
      commit_edit(R.Bottom{s},head,p)
    case Some{h}: do IO<Unit>:
      value : File & String <- request_line(f)
      interactive_value(value,s,v,h,head,p)

def read_offer(xs: +List<P.HoleOffer>,+name: String) -> +Maybe<P.HoleOffer>:
  match xs:
    case Nil{}: None{}
    case Con{+h,t}: D.branch(+Maybe<P.HoleOffer>,String.eq(P.hole_text(h),name),u => Some{h},u => read_offer(t,name))

def offers_of(view: P.Cone) -> +List<P.HoleOffer>:
  P.Cone{_,P.EditState{_,offers,_}} = view
  offers

def interactive_offer(answer: File & String,s: R.RSIState,+v: P.Cone,head: S.Bytes,p: String) -> IO(Unit):
  (f,name) = answer
  read_literal(read_offer(offers_of(v),unline(name)),f,s,v,head,p)

def edit_prompt(s: R.RSIState,+view: P.Cone,head: S.Bytes,p: String) -> IO(Unit):
  do IO<Unit>:
    IO.write(W.view_text(view))
    f : File <- IO.try(File,File.open("/dev/stdin","r"))
    offer : File & String <- request_line(f)
    interactive_offer(offer,s,view,head,p)

def cone_edit(interactive: Bool,file: String,v: P.Cone,s: R.RSIState,head: S.Bytes,p: String) -> IO(Unit):
  match interactive:
    case True{}: edit_prompt(s,v,head,p)
    case False{}: do IO<Unit>:
      bytes : S.Bytes <- read_bytes(file)
      apply_view(s,v,bytes,head,p)

def print_cone(content: String,s: R.RSIState) -> IO(Unit):
  match content:
    case "": do IO<Unit>:
      IO.print("⊥ " ++ S.digest_to_hex(W.state_digest(s)))
      IO.exit(1)
    case text: IO.write(text)

def cone_patch(patch: +Maybe<String>,v: P.Cone,s: R.RSIState,head: S.Bytes,p: String) -> IO(Unit):
  match patch:
    case None{}: print_cone(W.view_text(v),s)
    case Some{+file}: cone_edit(String.eq(file,"--interactive"),file,v,s,head,p)

def cone_action(l: Loaded,+budget: Nat,+addr: Nat,patch: +Maybe<String>,p: String) -> IO(Unit):
  Loaded{+s,head,_} = l
  cone_patch(patch,W.decompile_view(s,budget,addr),s,head,p)

def decompile(+addr: String,+p: String,budget: String,patch: +Maybe<String>) -> IO(Unit):
  do IO<Unit>:
    a : Nat <- decimal(Bool.pick(String,String.eq(addr,"root"),"0",addr))
    b : Nat <- decimal(budget)
    l : Loaded <- load(p,False{})
    cone_action(l,b,a,patch,p)

def nat_mag(fuel: Nat,+n: Nat) -> H.Mag:
  match fuel:
    case 0n: H.End{}
    case 1n+k: D.branch(H.Mag,Nat.is_eq(n,0n),u => H.End{},u =>
      H.bit(Nat.is_eq(Nat.mod(n,2n),1n),nat_mag(k,Nat.div(n,2n))))

def as_mag(n: Nat) -> H.Mag:
  nat_mag(48n,n)

def mag_value(m: H.Mag) -> Nat:
  match m:
    case H.End{}: 0n
    case H.Bit{b,t}: Nat.add(U32.to_nat(Bool.to_u32(b)),Nat.mul(2n,mag_value(t)))

def rounded(qr: H.Mag & H.Mag,d: H.Mag) -> Nat:
  (+q,+r) = qr
  +cmp = H.mag_cmp(H.mag_plus(r,r),d)
  +n = mag_value(q)
  Nat.add(n,U32.to_nat(Bool.to_u32(Cmp.is_gt(cmp) || (Cmp.is_eq(cmp) && Nat.is_eq(Nat.mod(n,2n),1n)))))

def six(+n: Nat) -> String:
  +frac = Nat.show(Nat.mod(n,U32.to_nat(1000000)))
  Nat.show(Nat.div(n,U32.to_nat(1000000))) ++ "." ++ String.repeat("0",Nat.sub(6n,String.length(frac))) ++ frac

def ceil_q(r: H.Mag & H.Mag) -> Nat:
  match r:
    case (q,H.End{}): mag_value(q)
    case (q,_): 1n+mag_value(q)

def bpb_fields(bounds: Bounds,n: Nat) -> String:
  Bounds{+l,+h} = bounds
  +scale = as_mag(U32.to_nat(1000000))
  +d = H.mag_mul(as_mag(n),as_mag(Nat.mul(16n,U32.to_nat(1073741824))))
  +lo = H.mag_mul(l,scale)
  +hi = H.mag_mul(h,scale)
  +dd = H.mag_plus(d,d)
  mid = rounded(H.mag_divmod(H.mag_plus(lo,hi),dd),dd)
  "\"bpb\":" ++ String.quote(six(mid)) ++ ",\"lo\":" ++ String.quote(six(mag_value(H.quotient(lo,d)))) ++ ",\"hi\":" ++ String.quote(six(ceil_q(H.mag_divmod(hi,d))))

def add_bounds(a: Bounds,b: Bounds) -> Bounds:
  Bounds{x,y} = a
  Bounds{l,h} = b
  Bounds{H.mag_plus(x,l),H.mag_plus(y,h)}

def shift_mag(n: Nat,m: H.Mag) -> H.Mag:
  match n m:
    case 0n x: x
    case _ H.End{}: H.End{}
    case 1n+k H.Bit{_,t}: shift_mag(k,t)

# For y in [1,2), each squaring emits one binary digit of log2(y).
# Flooring the Q38 square loses < 2^-38 in y, hence < 2 * 2^-38
# in its logarithm. The preceding binary weights sum to less than one.
# After 34 digits the remaining fraction is < 2^-34. Two Q34 ulps
# therefore enclose both the tail and all directed rounding errors.
def log_digits(left: Nat,+y: Nat,acc: Nat) -> Nat:
  match left:
    case 0n: acc
    case 1n+k:
      +mag = as_mag(y)
      +square = mag_value(shift_mag(38n,H.mag_mul(mag,mag)))
      +high = Nat.is_ge(square,Nat.mul(512n,U32.to_nat(1073741824)))
      log_digits(k,Bool.pick(Nat,high,Nat.div(square,2n),square),Nat.add(Nat.mul(2n,acc),U32.to_nat(Bool.to_u32(high))))

def normalized(+c: Nat,+unit: Nat,+bits: Nat) -> Bounds:
  +whole = Nat.mul(bits,Nat.mul(16n,U32.to_nat(1073741824)))
  D.branch(Bounds,Nat.is_eq(c,unit),u => Bounds{as_mag(whole),as_mag(whole)},u =>
    +y = mag_value(H.quotient(H.mag_mul(as_mag(c),as_mag(Nat.mul(256n,U32.to_nat(1073741824)))),as_mag(unit)))
    +upper = Nat.sub(whole,log_digits(34n,y,0n))
    Bounds{as_mag(Nat.sub(upper,2n)),as_mag(upper)})

def normalize_count(left: Nat,+c: Nat,+unit: Nat,+bits: Nat) -> Bounds:
  match left:
    case 0n: normalized(c,unit,bits)
    case 1n+k: D.branch(Bounds,Nat.is_lt(c,Nat.mul(2n,unit)),u => normalized(c,unit,bits),u => normalize_count(k,c,Nat.mul(2n,unit),Nat.sub(bits,1n)))

def sum_cost(cs: S.Bytes,b: Bounds) -> Bounds:
  match cs:
    case Nil{}: b
    case Con{x,t}: sum_cost(t,add_bounds(b,normalize_count(16n,U32.to_nat(x),1n,16n)))

def print_eval(e: Eval) -> IO(Unit):
  match e:
    case Eval{_,0n,_,_,_,_}: IO.die(Unit,2,"evaluation requires a scored byte")
    case Eval{s,1n+k,rev,trace,counts,quotes}:
      +n = Nat.add(1n,k)
      +fs = List.reverse(&2,U32,rev)
      IO.print("{" ++ bpb_fields(sum_cost(fs,Bounds{H.End{},H.End{}}),n) ++ ",\"scored_bytes\":" ++ String.quote(Nat.show(n)) ++ ",\"frequencies\":" ++ list_json(fs,False{}) ++ ",\"state_sha256\":" ++ json_hex(W.state_digest(s)) ++ ",\"counts_sha256\":" ++ json_hex(hash_final(counts)) ++ ",\"quotes_sha256\":" ++ json_hex(hash_final(quotes)) ++ ",\"trace_sha256\":" ++ json_hex(hash_final(trace)) ++ "}")

def eval_next(+q: Quote,+tr: Transition,+n: Nat,+b: U32,rev: S.Bytes,trace: Hash,counts_hash: Hash,quotes_hash: Hash,next: Eval -> Eval) -> Eval:
  Quote{_,_,_,h,ch,f,_} = q
  Settled{+s,_,_} = tr
  row = S.ascii(trace_line(n,b,q,tr,json_hex(W.state_digest(s))) ++ "\n")
  next(Eval{s,1n+n,E.count_at(f,b) <> rev,hash_update(row,trace),hash_update(ch,counts_hash),hash_update(h,quotes_hash)})

def eval_bytes(xs: S.Bytes,e: Eval) -> Eval:
  match xs e:
    case Nil{} done: done
    case Con{+b,t} Eval{+s,+n,rev,trace,counts_hash,quotes_hash}:
      +q = wire_quote(R.predict_next(s),capital_json(R.funds(R.live(s))))
      +tr = transition(False{},s,b)
      eval_next(q,tr,n,b,rev,trace,counts_hash,quotes_hash,x => eval_bytes(t,x))

def evaluate(input: String,p: String,name: String) -> IO(Unit):
  do IO<Unit>:
    l : Loaded <- load(p,False{})
    s : R.RSIState <- snapshot(l,name)
    xs : S.Bytes <- read_bytes(input)
    print_eval(eval_bytes(xs,Eval{R.reset_session_experts(s),0n,[],hash_start(),hash_start(),hash_start()}))

def flag_value(flags: +List<Flag>,+text: String) -> Argument:
  match flags:
    case Nil{}: Atom{text}
    case Con{Flag{name,v},t}: D.branch(Argument,String.eq(name,text),u => v,u => flag_value(t,text))

def flag_table() -> +List<Flag>:
  [Flag{"--checkpoint",CheckpointArg{}},
   Flag{"--budget",BudgetArg{}},
   Flag{"--out",OutArg{}},
   Flag{"--snapshot",SnapshotArg{}},
   Flag{"--apply-hole",ApplyArg{}},
   Flag{"--interactive",InteractiveArg{}},
   Flag{"--pin",PinArg{}},
   Flag{"--expected-generation",ExpectedArg{}},
   Flag{"--idempotency-key",KeyArg{}}]

def arguments(xs: List<String>) -> +List<Argument>:
  match xs:
    case Nil{}: []
    case Con{s,t}: flag_value(flag_table(),s) <> arguments(t)

def train_args(args: +List<Argument>) -> IO(Unit):
  match args:
    case [Atom{inp},CheckpointArg{},Atom{p}]: train(inp,p)
    case _: IO.die(Unit,2,usage())

def verify_args(args: +List<Argument>) -> IO(Unit):
  match args:
    case [Atom{p}]: verify(p,None{})
    case [Atom{p},PinArg{},Atom{pin}]: verify(p,Some{pin})
    case _: IO.die(Unit,2,usage())

def edit_args(a: String,p: String,b: String,args: +List<Argument>) -> IO(Unit):
  match args:
    case []: decompile(a,p,b,None{})
    case [InteractiveArg{}]: decompile(a,p,b,Some{"--interactive"})
    case [ApplyArg{},Atom{f}]: decompile(a,p,b,Some{f})
    case _: IO.die(Unit,2,usage())

def cone_args(a: String,p: String,args: +List<Argument>) -> IO(Unit):
  match args:
    case Con{BudgetArg{},Con{Atom{b},rest}}: edit_args(a,p,b,rest)
    case rest: edit_args(a,p,"64",rest)

def find_command(+cmd: String,options: +List<Option>) -> Command:
  match options:
    case Nil{}: Unknown{}
    case Con{Option{name,tag},t}: D.branch(Command,String.eq(name,cmd),u => tag,u => find_command(cmd,t))

def parse_command(cmd: String) -> Command:
  find_command(cmd,[Option{"--help",CmdHelp{}},
    Option{"--bench",CmdBench{}},
    Option{"--train",CmdTrain{}},
    Option{"--teach",CmdTeach{}},
    Option{"--verify-checkpoint",CmdVerifyCheckpoint{}},
    Option{"--eval",CmdEval{}},
    Option{"--seal",CmdSeal{}},
    Option{"--chat",CmdChat{}},
    Option{"--decompile",CmdDecompile{}},
    Option{"--audio",CmdAudio{}},
    Option{"--render",CmdRender{}}])

def req_path(opts: RequestOptions,p: String) -> +Maybe<String>:
  RequestOptions{_,key} = opts
  Maybe.map(&2,String,String,k => p ++ ".request." ++ S.digest_to_hex(S.sha256(W.text_bytes(k))),key)

def request_input(seal: Bool,path: String) -> IO(S.Bytes):
  match seal:
    case True{}: IO.pure(S.Bytes,[])
    case False{}: read_bytes(path)

def read_intent(r: Result<&1,&1,U32 & String,File>) -> IO(+Maybe<S.Bytes>):
  match r:
    case Fail{(2,_)}: IO.pure(+Maybe<S.Bytes>,None{})
    case Fail{(code,msg)}: IO.die(+Maybe<S.Bytes>,code,msg)
    case Done{f}: do IO<+Maybe<S.Bytes>>:
      b : S.Bytes <- chunk_read(1n+1n,f,[])
      return Some{b}

def existing_intent(path: +Maybe<String>) -> IO(+Maybe<S.Bytes>):
  match path:
    case None{}: IO.pure(+Maybe<S.Bytes>,None{})
    case Some{p}: do IO<+Maybe<S.Bytes>>:
      r : Result<&1,&1,U32 & String,File> <- File.open(p,"r")
      read_intent(r)

def options_wire(expected: +Maybe<Nat>,key: +Maybe<String>) -> S.Bytes:
  match expected key:
    case None{} None{}: [0,0]
    case Some{g} None{}: 1 <> L.put_nat(g,[0])
    case None{} Some{k}: 0 <> 1 <> W.text_bytes(k)
    case Some{g} Some{k}: 1 <> L.put_nat(g,1 <> W.text_bytes(k))

def guard_fields(opts: RequestOptions) -> S.Bytes:
  RequestOptions{expected,key} = opts
  options_wire(expected,key)

def expected_ok(opts: RequestOptions,g: Nat) -> Bool:
  match opts:
    case RequestOptions{None{},_}: True{}
    case RequestOptions{Some{n},_}: Nat.is_eq(n,g)

def changed_state(seal: Bool,s: R.RSIState,data: S.Bytes) -> IO(R.RSIState):
  match seal:
    case True{}: IO.pure(R.RSIState,W.seal_turn(s))
    case False{}: teach_result(W.teach_turn(s,data))

def reserve_request(path: +Maybe<String>,stamp: S.Bytes,old: +Maybe<S.Bytes>) -> IO(Unit):
  match path old:
    case None{} None{}: IO.pure(Unit,Unit{})
    case Some{p} None{}: write_bytes(p,"x",stamp)
    case Some{_} Some{b}: require_request(S.digest_eq(stamp,b))
    case _ _: IO.die(Unit,2,"request key conflict")

def find_head(part: L.Parsed<S.Bytes>,target: S.Bytes,found: Unit -> L.Reply(W.CheckpointImage),more: Unit -> L.Reply(W.CheckpointImage)) -> L.Reply(W.CheckpointImage):
  match part:
    case L.Invalid{}: Fail{L.Malformed{}}
    case L.Field{frame,_}: D.branch(L.Reply(W.CheckpointImage),S.digest_eq(W.head_bytes(frame),target),found,more)

def find_slot(part: L.Parsed<S.Bytes>,target: S.Bytes,found: Unit -> L.Reply(W.CheckpointImage),more: S.Bytes -> L.Reply(W.CheckpointImage)) -> L.Reply(W.CheckpointImage):
  match part:
    case L.Invalid{}: Fail{L.ShortFrame{}}
    case L.Field{slot,t}: find_head(W.frame_extent(slot),target,found,u => more(t))

def find_publication(left: Nat,+wire: S.Bytes,slots: S.Bytes,+offset: Nat,+target: S.Bytes) -> L.Reply(W.CheckpointImage):
  match left:
    case 0n: Fail{L.WrongHead{}}
    case 1n+k: find_slot(W.split_bytes(W.slot_width(),slots,[]),target,
      u => W.read_image(List.take(&2,U32,wire,Nat.add(offset,W.slot_width()))),
      t => find_publication(k,wire,t,Nat.add(offset,W.slot_width()),target))

def lookup_suffix(+wire: S.Bytes,suffix: L.Parsed<S.Bytes>,target: S.Bytes) -> L.Reply(W.CheckpointImage):
  match suffix:
    case L.Invalid{}: Fail{L.Malformed{}}
    case L.Field{_,+slots}:
      +n = W.length_bytes(slots,0n)
      find_publication(Nat.div(n,W.slot_width()),wire,slots,Nat.sub(W.length_bytes(wire,0n),n),target)

def lookup_publication(+wire: S.Bytes,target: S.Bytes) -> L.Reply(W.CheckpointImage):
  match wire:
    case Con{78,_}: lookup_suffix(wire,L.Field{[],wire},target)
    case _: lookup_suffix(wire,W.compact_end(wire),target)

def ack_publication(im: W.CheckpointImage,extra: String) -> IO(Unit):
  W.CheckpointImage{s,h} = im
  do IO<Unit>:
    receipt : Loaded <- acknowledge_head(True{},s,h,True{},extra)
    return Unit{}

def replay_request(p: String,+target: S.Bytes,extra: String) -> IO(Unit):
  do IO<Unit>:
    +wire : S.Bytes <- read_bytes(p)
    current : W.CheckpointImage <- checked(W.CheckpointImage,W.read_image(wire))
    im : W.CheckpointImage <- checked(W.CheckpointImage,lookup_publication(wire,target))
    ack_publication(im,extra)

def resolve_request(replayed: +Maybe<S.Bytes>,+seal: Bool,opts: RequestOptions,data: S.Bytes,+p: String,+s: R.RSIState,+head: S.Bytes,+exists: Bool,path: +Maybe<String>,old: +Maybe<S.Bytes>,id: S.Bytes,extra: String) -> IO(Unit):
  match replayed:
    case Some{target}: replay_request(p,target,extra)
    case None{}: do IO<Unit>:
      +live : R.RSIState = operational(exists,s)
      require_request(expected_ok(opts,commit_generation(R.live(live))))
      +after : R.RSIState <- changed_state(seal,live,data)
      +frame : S.Bytes <- checked(S.Bytes,payload(after,head,seal))
      reserve_request(path,S.cat(id,S.cat(head,W.head_bytes(frame))),old)
      receipt : Loaded <- append_commit(p,frame,commit_anchor(head,R.live(after),R.sealed_prefix(after),seal),exists,extra)
      return Unit{}

def recorded_target(old: +Maybe<S.Bytes>,+id: S.Bytes,head: S.Bytes) -> +Maybe<S.Bytes>:
  match old:
    case None{}: None{}
    case Some{+stamp}:
      +same_request = Nat.is_eq(L.size(stamp),96n) && S.digest_eq(List.take(&2,U32,stamp,32n),id)
      parent = List.take(&2,U32,List.drop(&2,U32,stamp,32n),32n)
      D.branch(+Maybe<S.Bytes>,same_request && Bool.not(S.digest_eq(parent,head)),u => Some{W.head_bytes(stamp)},u => None{})

def commit_request(+seal: Bool,+opts: RequestOptions,+data: S.Bytes,+p: String,loaded: Loaded,path: +Maybe<String>,+old: +Maybe<S.Bytes>) -> IO(Unit):
  Loaded{+s,+head,+exists} = loaded
  +source = S.sha256_domain("NEARRSI1.teach",data)
  +extra = Bool.pick(String,seal,"",",\"source_sha256\":" ++ json_hex(source))
  +id = S.sha256_domain("NEARRSI1.request",Bool.to_u32(seal) <> S.cat(source,guard_fields(opts)))
  resolve_request(recorded_target(old,id,head),seal,opts,data,p,s,head,exists,path,old,id,extra)

def guarded(+seal: Bool,inp: String,+p: String,+opts: RequestOptions) -> IO(Unit):
  +path = req_path(opts,p)
  do IO<Unit>:
    data : S.Bytes <- request_input(seal,inp)
    loaded : Loaded <- writer_load(p,Bool.not(seal))
    memo : +Maybe<S.Bytes> <- existing_intent(path)
    commit_request(seal,opts,data,p,loaded,path,memo)

def guarded_args(seal: Bool,inp: String,p: String,args: +List<Argument>) -> IO(Unit):
  match args:
    case []: guarded(seal,inp,p,RequestOptions{None{},None{}})
    case [ExpectedArg{},Atom{n}]: do IO<Unit>:
      g : Nat <- decimal(n)
      guarded(seal,inp,p,RequestOptions{Some{g},None{}})
    case [KeyArg{},Atom{k}]: guarded(seal,inp,p,RequestOptions{None{},Some{k}})
    case [ExpectedArg{},Atom{n},KeyArg{},Atom{k}]: do IO<Unit>:
      g : Nat <- decimal(n)
      guarded(seal,inp,p,RequestOptions{Some{g},Some{k}})
    case [KeyArg{},Atom{k},ExpectedArg{},Atom{n}]: do IO<Unit>:
      g : Nat <- decimal(n)
      guarded(seal,inp,p,RequestOptions{Some{g},Some{k}})
    case _: IO.die(Unit,2,usage())

def command(cmd: Command,args: +List<Argument>) -> IO(Unit):
  match cmd:
    case CmdHelp{}:
      match args:
        case []: IO.print(usage())
        case _: IO.die(Unit,2,usage())
    case CmdBench{}:
      match args:
        case [Atom{p}]: bench(p)
        case _: IO.die(Unit,2,usage())
    case CmdTrain{}: train_args(args)
    case CmdTeach{}:
      match args:
        case Con{Atom{inp},Con{CheckpointArg{},Con{Atom{p},t}}}: guarded_args(False{},inp,p,t)
        case _: IO.die(Unit,2,usage())
    case CmdVerifyCheckpoint{}: verify_args(args)
    case CmdEval{}:
      match args:
        case [Atom{inp},CheckpointArg{},Atom{p},SnapshotArg{},Atom{n}]: evaluate(inp,p,n)
        case _: IO.die(Unit,2,usage())
    case CmdSeal{}:
      match args:
        case Con{CheckpointArg{},Con{Atom{p},t}}: guarded_args(True{},"",p,t)
        case _: IO.die(Unit,2,usage())
    case CmdChat{}:
      match args:
        case [CheckpointArg{},Atom{p}]: chat(p)
        case _: IO.die(Unit,2,usage())
    case CmdDecompile{}:
      match args:
        case Con{Atom{a},Con{CheckpointArg{},Con{Atom{p},t}}}: cone_args(a,p,t)
        case _: IO.die(Unit,2,usage())
    case CmdAudio{}:
      match args:
        case [Atom{inp},OutArg{},Atom{out}]: media("--audio",inp,out)
        case _: IO.die(Unit,2,usage())
    case CmdRender{}:
      match args:
        case [Atom{inp},OutArg{},Atom{out}]: media("--render",inp,out)
        case _: IO.die(Unit,2,usage())
    case _: IO.die(Unit,2,usage())

def native_view(+b: S.Bytes) -> S.Bytes & Image:
  (b,W.image_of(Result.default(&2,&2,P.MediaCut,+List<P.Stroke>,W.field(b),[])))

def native_events(events: List<Event>,b: S.Bytes) -> IO(Maybe<S.Bytes>):
  match events:
    case Nil{}: IO.pure(Maybe<S.Bytes>,Some{b})
    case Con{Close{},_}: IO.pure(Maybe<S.Bytes>,None{})
    case Con{e,t}: native_events(t,W.pointer_preview(e,b))

def native_loop(fuel: Nat,w: Window,s: S.Bytes) -> IO(Unit):
  match fuel:
    case 0n: Window.close(w)
    case 1n+k: App.step(S.Bytes,App{xs => native_view(xs),events => state => native_events(events,state)},w,s,(win => state => native_loop(k,win,state)))

def native_app() -> IO(Unit):
  do IO<Unit>:
    window : Window <- IO.try(Window,Window.open("Near RSI",64,64))
    native_loop(U32.to_nat(4294967295),window,W.preview_knots())

def run(args: List<String>) -> IO(Unit):
  match args:
    case Con{cmd,t}: command(parse_command(cmd),arguments(t))
    case Nil{}: native_app()

def argv(args: List<String>) -> IO(Unit):
  match args:
    case Con{_,rest}: run(rest)
    case _: IO.die(Unit,2,usage())

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    argv(args)
