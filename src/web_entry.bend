import Base
import ./rsi.bend as R
import ./ledger.bend as L
import ./sha256.bend as S
import ./hyperplane.bend as P
import ./hq.bend as H
import ./dag.bend as D

type CheckpointImage is Data:
  CheckpointImage{state: R.RSIState,head: S.Bytes}

type Dialogue is Data:
  Spoke{bytes: S.Bytes,state: R.RSIState}
  Learned{state: R.RSIState}
  Denied{reason: H.Cut}

def init_session(seed: U32) -> R.RSIState:
  R.init_rsi(seed)

def state_digest(+s: R.RSIState) -> S.Bytes:
  R.digest(R.live(s),R.session(s))

def decompile_view(s: R.RSIState,budget: Nat,address: Nat) -> P.Cone:
  R.decompile_cone(s,budget,address)

def view_text(view: P.Cone) -> String:
  P.cone_text(view)

def chat_turn(s: R.RSIState,+prompt: S.Bytes,+limit: Nat,seed: U32) -> R.GenResult:
  R.generate(Nat.add(L.size(prompt),limit),s,prompt,limit,seed)

# The foreground budget accommodates every installed protected value plus
# framing bytes. The learner decides when the selected role is complete.
def slot_budget(slot: Maybe<&2,H.Slot>,+best: Nat) -> Nat:
  match slot:
    case Some{H.Resident{_,_,length,_,_}}: Nat.max(best,U32.to_nat(length))
    case _: best

def reply_budget(remaining: Nat,+bank: H.HQBank,+index: U32,+best: Nat) -> Nat:
  match remaining:
    case 0n: Nat.add(best,64n)
    case 1n+n:
      reply_budget(n,bank,U32.inc(index),slot_budget(H.slot_at(H.path_bits(6n,index),bank),best))

def teach_turn(s: R.RSIState,payload: S.Bytes) -> R.TeachResult:
  R.teach(s,payload)

def seal_turn(s: R.RSIState) -> R.RSIState:
  R.seal_state(R.seal_stage(s))

def export_bytes(s: R.RSIState) -> L.Reply(S.Bytes):
  R.export_checked(s)

def head_bytes(+wire: S.Bytes) -> S.Bytes:
  List.drop(&2,U32,wire,Nat.sub(L.size(wire),32n))

def slot_width() -> Nat:
  U32.to_nat(262144)

def length_bytes(xs: S.Bytes,n: Nat) -> Nat:
  match xs:
    case Nil{}: n
    case Con{_,t}: length_bytes(t,1n+n)

def split_prefix(xs: S.Bytes,+left: U32,+rev: S.Bytes) -> L.Parsed<S.Bytes>:
  match xs:
    case Nil{}: D.branch(L.Parsed<S.Bytes>,U32.is_zero(left),u => L.Field{List.reverse(&2,U32,rev),[]},u => L.Invalid{})
    case Con{+b,+t}: D.branch(L.Parsed<S.Bytes>,U32.is_zero(left),u => L.Field{List.reverse(&2,U32,rev),b <> t},u => split_prefix(t,U32.sub(left,1),b <> rev))

def split_bytes(n: Nat,xs: S.Bytes,rev: S.Bytes) -> L.Parsed<S.Bytes>:
  split_prefix(xs,U32.from_nat(n),rev)

def frame_header(h: L.Parsed<L.Header>,wire: S.Bytes) -> L.Parsed<S.Bytes>:
  match h:
    case L.Field{L.Header{_,_,_,_,n,_,_,_},_}: split_bytes(Nat.add(118n,U32.to_nat(n)),wire,[])
    case _: L.Invalid{}

def frame_extent(+wire: S.Bytes) -> L.Parsed<S.Bytes>:
  frame_header(L.read_header()(wire),wire)

def only_zeros(xs: S.Bytes) -> Bool:
  match xs:
    case Nil{}: True{}
    case Con{0,t}: only_zeros(t)
    case _: False{}

def unpad_slot(frame: L.Parsed<S.Bytes>) -> L.Reply(S.Bytes):
  match frame:
    case L.Field{b,padding}: D.branch(L.Reply(S.Bytes),only_zeros(padding),u => Done{b},u => Fail{L.Malformed{}})
    case _: Fail{L.BadLength{}}

def slot_trailer(+padded: S.Bytes,fields: L.Parsed<S.Bytes>) -> L.Reply(S.Bytes):
  match fields:
    case L.Field{h,[165]}: D.branch(L.Reply(S.Bytes),S.digest_eq(L.wire_hash(padded),h),u => unpad_slot(frame_extent(padded)),u => Fail{L.DigestMismatch{}})
    case _: Fail{L.Malformed{}}

def unpack_slot(parts: L.Parsed<S.Bytes>) -> L.Reply(S.Bytes):
  match parts:
    case L.Field{pad,trailer}: slot_trailer(pad,split_bytes(32n,trailer,[]))
    case _: Fail{L.ShortFrame{}}

def scan_record(+rec: L.Record,+head: S.Bytes,tail: S.Bytes,prefix: +List<L.SealedStage>,next: S.Bytes -> L.Anchor -> +List<L.SealedStage> -> L.Reply(CheckpointImage)) -> L.Reply(CheckpointImage):
  match rec:
    case L.Record{i,g,_,l,L.Current{p,m,e}}:
      match tail:
        case Nil{}: do Result<&2,&2,L.JournalFault,CheckpointImage>:
          s : R.RSIState <- R.restore_book(L.Ledger{prefix,L.LiveStage{U32.to_nat(i),U32.to_nat(g),p,l,m,e}})
          return CheckpointImage{s,head}
        case _: next(tail,L.advance(rec,head),prefix)
    case L.Record{i,g,_,l,L.Frozen{p,d,m,c}}:
      next(tail,L.advance(rec,head),L.SealedStage{U32.to_nat(i),U32.to_nat(g),p,l,d,m,c} <> prefix)

def scan_one(slot: L.Parsed<S.Bytes>,anchor: L.Anchor,prefix: +List<L.SealedStage>,next: S.Bytes -> L.Anchor -> +List<L.SealedStage> -> L.Reply(CheckpointImage)) -> L.Reply(CheckpointImage):
  match slot:
    case L.Invalid{}: Fail{L.ShortFrame{}}
    case L.Field{physical,tail}: do Result<&2,&2,L.JournalFault,CheckpointImage>:
      +frame : S.Bytes <- unpack_slot(split_bytes(Nat.sub(slot_width(),33n),physical,[]))
      rec : L.Record <- L.verify_checkpoint(anchor,frame)
      scan_record(rec,head_bytes(frame),tail,prefix,next)

def scan_frames(fuel: Nat,wire: S.Bytes,anchor: L.Anchor,prefix: +List<L.SealedStage>) -> L.Reply(CheckpointImage):
  match fuel:
    case 0n: Fail{L.ShortFrame{}}
    case 1n+k: scan_one(split_bytes(slot_width(),wire,[]),anchor,prefix,(tail => a => p => scan_frames(k,tail,a,p)))

def compact_tail(s: R.RSIState,stage: L.LiveStage,h: S.Bytes,+tail: S.Bytes) -> L.Reply(CheckpointImage):
  L.LiveStage{i,g,p,law_id,_,_} = stage
  scan_frames(Nat.div(length_bytes(tail,0n),slot_width()),tail,L.Anchor{h,p,law_id,i,1n+g},R.sealed_prefix(s))

def anchored_tail(+s: R.RSIState,+h: S.Bytes,+tail: S.Bytes) -> L.Reply(CheckpointImage):
  match tail:
    case Nil{}: Done{CheckpointImage{s,h}}
    case _:
      compact_tail(s,R.live(s),h,tail)

def after_extent(part: L.Parsed<S.Bytes>,next: S.Bytes -> L.Parsed<S.Bytes>) -> L.Parsed<S.Bytes>:
  match part:
    case L.Invalid{}: L.Invalid{}
    case L.Field{_,rest}: next(rest)

def extents_end(left: Nat,tail: S.Bytes) -> L.Parsed<S.Bytes>:
  match left:
    case 0n: L.Field{[],tail}
    case 1n+k: after_extent(L.read_extent()(tail),t => extents_end(k,t))

def extent_count(n: L.Parsed<Nat>,extra: Nat) -> L.Parsed<S.Bytes>:
  match n:
    case L.Field{count,t}: extents_end(Nat.add(count,extra),t)
    case _: L.Invalid{}

def compact_end(+wire: S.Bytes) -> L.Parsed<S.Bytes>:
  match wire:
    case Con{3,t}: extent_count(L.read_nat()(t),0n)
    case _: extent_count(L.read_nat()(wire),1n)

def compact_image(+wire: S.Bytes,parts: L.Parsed<S.Bytes>) -> L.Reply(CheckpointImage):
  match parts:
    case L.Invalid{}: Fail{L.BadLength{}}
    case L.Field{_,+tail}:
      +base = List.take(&2,U32,wire,Nat.sub(length_bytes(wire,0n),length_bytes(tail,0n)))
      do Result<&2,&2,L.JournalFault,CheckpointImage>:
        s : R.RSIState <- R.import_checkpoint(None{},base)
        anchored_tail(s,head_bytes(base),tail)

def read_image(+wire: S.Bytes) -> L.Reply(CheckpointImage):
  match wire:
    case Con{78,_}: scan_frames(Nat.div(length_bytes(wire,0n),slot_width()),wire,L.genesis(L.profile_law()),[])
    case _: compact_image(wire,compact_end(wire))

def image_state(image: CheckpointImage) -> R.RSIState:
  CheckpointImage{s,_} = image
  s

def import_bytes(wire: S.Bytes) -> L.Reply(R.RSIState):
  do Result<&2,&2,L.JournalFault,R.RSIState>:
    image : CheckpointImage <- read_image(wire)
    return image_state(image)

def screen() -> Result<&2,&2,P.MediaCut,P.Chart>:
  P.make_chart(P.Plane{H.HQ{H.rat_zero(),H.rat_zero(),H.rat_zero(),H.rat_one()},H.rat_zero()},H.hq_zero(),H.rat_one())

def event_at(chart: Result<&2,&2,P.MediaCut,P.Chart>,event: Event,s: P.EditState,cap: P.Capture,hole: P.HoleOffer) -> P.Interaction:
  match chart:
    case Done{c}: P.pull(event,s,cap,hole,c,H.rat_zero())
    case Fail{_}: P.Answer{P.Bottom{s}}

def step_event(event: Event,s: P.EditState,cap: P.Capture,hole: P.HoleOffer) -> P.Interaction:
  event_at(screen(),event,s,cap,hole)

def edit_result(t: P.Turn,s: R.RSIState) -> R.TurnResult:
  match t:
    case P.Applied{_,req}: R.apply_edit_hole(s,req)
    case _: R.Bottom{s}

def apply_patch(+s: R.RSIState,view: P.Cone,wire: S.Bytes) -> R.TurnResult:
  edit_result(P.replay_bytes(P.view_state(view),wire),s)

# The display input is a sequence of unsigned Q6.2 (time,x,y,z) knots.
def point(t: U32,x: U32,y: U32,z: U32) -> H.HQ:
  H.HQ{P.fraction(False{},t,4),P.fraction(False{},x,4),P.fraction(False{},y,4),P.fraction(False{},z,4)}

def strokes(xs: S.Bytes,prior: +Maybe<H.HQ>,+c: P.Chart) -> Result<&2,&2,P.MediaCut,+List<P.Stroke>>:
  match xs:
    case Nil{}: Done{[]}
    case Con{t,Con{x,Con{y,Con{z,tail}}}}:
      +q = point(t,x,y,z)
      a = Maybe.default(&2,H.HQ,prior,q)
      P.sweep_tail(P.clipped_stroke(c,P.scalar(q),a,q,P.number(1),64,6475187),strokes(tail,Some{q},c))
    case _: Fail{P.BadLength{}}

def field(xs: S.Bytes) -> Result<&2,&2,P.MediaCut,+List<P.Stroke>>:
  do Result<&2,&2,P.MediaCut,+List<P.Stroke>>:
    c : P.Chart <- screen()
    strokes(xs,None{},c)

def image_of(lines: +List<P.Stroke>) -> Image:
  P.render_field(6n,lines,790552)

def rgba_pixels(left: Nat,+img: Image,+i: U32,rev: S.Bytes) -> S.Bytes:
  match left:
    case 0n: List.reverse(&2,U32,rev)
    case 1n+k:
      +c = P.sample_image(6n,img,U32.mod(i,64),U32.div(i,64))
      rgba_pixels(k,img,U32.inc(i),255 <> P.byte(c,0n) <> P.byte(c,8n) <> P.byte(c,16n) <> rev)

def render_rgba(xs: S.Bytes) -> Result<&2,&2,P.MediaCut,S.Bytes>:
  do Result<&2,&2,P.MediaCut,S.Bytes>:
    lines : +List<P.Stroke> <- field(xs)
    return rgba_pixels(4096n,image_of(lines),0,[])

def append_block(b: P.AudioChunk,next: P.SynthState -> Result<&2,&2,P.MediaCut,+List<P.PCM16>>) -> Result<&2,&2,P.MediaCut,+List<P.PCM16>>:
  P.AudioChunk{mono,_,state} = b
  do Result<&2,&2,P.MediaCut,+List<P.PCM16>>:
    tail : +List<P.PCM16> <- next(state)
    return List.append(&2,P.PCM16,mono,tail)

# Audio control records are four octets: Q7.8 amplitude, pitch in
# 16 Hz units, excitation and low-pass mix. Each record spans 20 ms.
def audio_blocks(xs: S.Bytes,prior: +Maybe<P.Knot>,state: P.SynthState) -> Result<&2,&2,P.MediaCut,+List<P.PCM16>>:
  match xs:
    case Nil{}: Done{[]}
    case Con{a,Con{p,Con{n,Con{f,rest}}}}:
      +k = {P.Knot{H.HQ{P.number(U32.mul(a,128)),H.rat_zero(),H.rat_zero(),H.rat_zero()},U32.mul(p,16),n,f} : P.Knot}
      do Result<&2,&2,P.MediaCut,+List<P.PCM16>>:
        b : P.AudioChunk <- P.synth_block(Maybe.default(&2,P.Knot,prior,k),k,state)
        append_block(b,next => audio_blocks(rest,Some{k},next))
    case _: Fail{P.BadLength{}}

def samples(xs: S.Bytes) -> Result<&2,&2,P.MediaCut,+List<P.PCM16>>:
  audio_blocks(xs,None{},P.SynthState{0,1,P.silence()})

def synth_pcm(xs: S.Bytes) -> Result<&2,&2,P.MediaCut,S.Bytes>:
  do Result<&2,&2,P.MediaCut,S.Bytes>:
    mono : +List<P.PCM16> <- samples(xs)
    return P.pcm_bytes(mono)

# Preview assets are ordinary port inputs, separate from learner state.

def preview_knots() -> S.Bytes:
  [0,8,188,40, 24,42,112,80, 48,76,156,120, 72,110,44,160, 96,142,100,200, 120,178,20,240, 144,212,72,200, 168,248,36,160]

def preview_audio() -> S.Bytes:
  [60,12,8,110, 120,16,8,110, 190,20,16,100, 150,24,12,90, 95,20,10,110, 50,16,6,122, 0,12,0,130]

def screen_coord(n: F32) -> U32:
  U32.from_nat(F32.to_nat(F32.clamp(F32.mul(n,4.0),0.0,255.0)))

def pointer_preview(e: Event,knots: S.Bytes) -> S.Bytes:
  match e:
    case Press{_,_,x,y,t,0,True{}}: S.cat(List.take(&2,U32,knots,252n),[U32.and(t,255),screen_coord(x),screen_coord(y),0])
    case _: knots

def literal_number(t: D.Ty,n: +Maybe<Nat>) -> +Maybe<D.Value>:
  match t n:
    case D.TNat{} Some{x}: Some{D.VNat{D.operand(x)}}
    case D.TByte{} Some{+x}: D.branch(+Maybe<D.Value>,Nat.is_lt(x,256n),u => Some{D.VByte{P.low_word(8n,U32.from_nat(x))}},u => None{})
    case _ _: None{}

def literal(t: D.Ty,text: String) -> +Maybe<D.Value>:
  match t:
    case D.Vec{n,D.TByte{}}: P.utf8(n,text)
    case D.TBool{}:
      match text:
        case "true": Some{D.VBool{True{}}}
        case "false": Some{D.VBool{False{}}}
        case _: None{}
    case D.TUnit{}:
      match text:
        case "unit": Some{D.VUnit{}}
        case _: None{}
    case other: literal_number(other,Nat.read(text))

def submitted_literal(v: +Maybe<D.Value>,+s: R.RSIState,view: P.EditState,h: P.HoleOffer,k: P.InputKind) -> R.TurnResult:
  match v:
    case None{}: R.Bottom{s}
    case Some{x}: edit_result(P.turn(view,P.Edit{h,k,x}),s)

def submit_literal(+s: R.RSIState,view: P.Cone,+h: P.HoleOffer,text: String) -> R.TurnResult:
  P.HoleOffer{_,_,_,_,k,t,_} = h
  submitted_literal(literal(t,text),s,P.view_state(view),h,k)

def publish_event(result: P.Turn,s: R.RSIState) -> R.TurnResult:
  edit_result(result,s)

def advance_dialogue(bytes: S.Bytes,+s: R.RSIState,+consume: Bool) -> R.RSIState:
  match bytes:
    case Nil{}: s
    case Con{b,t}: advance_dialogue(t,R.context_after(consume,R.live(s),R.session(s),b),consume)

def generation(r: R.GenResult,+before: R.RSIState,prompt: S.Bytes) -> Dialogue:
  match r:
    case R.GenResult{+b,_,None{}}:
      +after = advance_dialogue(b,advance_dialogue(prompt,before,False{}),True{})
      Spoke{b,R.RSIState{L.Ledger{R.sealed_prefix(before),R.live(after)},R.session(after)}}
    case R.GenResult{_,_,Some{cut}}: Denied{cut}

def lesson(r: R.TeachResult) -> Dialogue:
  match r:
    case R.Taught{s,_,_}: Learned{s}
    case R.TeachCut{_,c}: Denied{c}

def text_bytes(+s: String) -> S.Bytes:
  Maybe.default(&2,S.Bytes,Maybe.bind(&2,D.Value,S.Bytes,P.utf8(String.length(s),s),v => R.unvec(v,Some{[]})),[])

def reopen_held(+s: R.RSIState,r: R.Role) -> R.RSIState:
  match r:
    case R.Held{cap}: Result.default(&2,&2,H.Cut,R.RSIState,R.open_role(s,cap),s)
    case _: s

def chat_state(+s: R.RSIState,xs: S.Bytes) -> R.RSIState:
  match xs:
    case Nil{}: reopen_held(s,R.explicit_role(R.session(s)))
    case _: s

def dialogue_reply(+s: R.RSIState,prompt: String) -> Dialogue:
  +xs = text_bytes(prompt)
  +ready = chat_state(s,xs)
  generation(chat_turn(ready,xs,reply_budget(8n,R.bank(R.live(ready)),0,192n),1),ready,xs)

def text_contact(authorized: Bool,+s: R.RSIState,+text: String) -> Dialogue:
  match authorized:
    case True{}: lesson(teach_turn(s,text_bytes(text)))
    case False{}: D.branch(Dialogue,String.starts_with(text,"Teach:"),
      u => lesson(teach_turn(s,text_bytes(String.trim_start(String.drop(text,6n))))),
      u => dialogue_reply(s,text))

def dialogue_event(e: Event,s: R.RSIState,authorized: Bool) -> Dialogue:
  match e:
    case Text{t}: text_contact(authorized,s,t)
    case _: Denied{H.Denied{}}

def text_turn(s: R.RSIState,text: String,authorized: Bool) -> Dialogue:
  dialogue_event(Text{text},s,authorized)
