import Base
import ./mdl.bend as M
import ./sha256.bend as S
import ./ledger.bend as L
import ./dag.bend as D
import ./hq.bend as H
import ./economy.bend as E
import ./router.bend as R
import ./dag_proof.bend as DP

def output_size(h: S.State) -> {L.size(S.output(h)) == 32n : Nat}:
  match h:
    case S.State{U32{a},U32{b},U32{c},U32{d},U32{e},U32{f},U32{g},U32{k}}: {==}

def digest_size(b: S.Bytes) -> {L.size(S.sha256(b)) == 32n : Nat}:
  output_size(S.absorb(b,63n,[],0,0,S.initial()))

def domain_separator(tag: String,b: S.Bytes) -> {S.sha256_domain(tag,b) == S.sha256(List.append(&2,U32,S.ascii(tag),0 <> b)) : S.Bytes}:
  {==}

def observe_prefix(book: L.Ledger,s: L.LiveStage) -> {L.sealed_prefix(L.observe_live(book,s)) == L.sealed_prefix(book) : +List<L.SealedStage>}:
  match book:
    case L.Ledger{p,live}: {==}

def teach_prefix(book: L.Ledger,s: L.LiveStage) -> {L.sealed_prefix(L.teach_live(book,s)) == L.sealed_prefix(book) : +List<L.SealedStage>}:
  observe_prefix(book,s)

def transition_prefix(e: L.LiveStep,book: L.Ledger) -> {L.sealed_prefix(L.transition(e,book)) == L.sealed_prefix(book) : +List<L.SealedStage>}:
  match e:
    case L.Observe{s}: observe_prefix(book,s)
    case L.Teach{s}: teach_prefix(book,s)
    case L.Failed{c}: {==}

def fold_prefix(events: +List<L.LiveStep>,
    +book: L.Ledger) -> {L.sealed_prefix(L.fold_live(events,book)) == L.sealed_prefix(book) : +List<L.SealedStage>}:
  match events:
    case Nil{}: {==}
    case Con{+e,+t}:
      Equal.trans(+List<L.SealedStage>,L.sealed_prefix(L.fold_live(t,L.transition(e,book))),L.sealed_prefix(L.transition(e,book)),
          L.sealed_prefix(book),fold_prefix(t,L.transition(e,book)),transition_prefix(e,book))

def seal_extension(book: L.Ledger,
    s: L.LiveStage) -> {L.sealed_prefix(L.seal(book,s)) == L.freeze(L.live_stage(book),
    L.retire(L.live_stage(book))) <> L.sealed_prefix(book) : +List<L.SealedStage>}:
  match book:
    case L.Ledger{p,live}: {==}

def seal_successor(book: L.Ledger,s: L.LiveStage) -> {L.stage_id(L.live_stage(L.seal(book,s))) == 1n+L.stage_id(L.live_stage(book)) : Nat}:
  match book s:
    case L.Ledger{p,L.LiveStage{i,g,h,l,m,e}} L.LiveStage{j,k,x,y,n,c}: {==}

def common_sym(a: Nat,b: Nat) -> {L.common(a,b) == L.common(b,a) : +Maybe<Nat>}:
  match a b:
    case 0n 0n: {==}
    case 1n+p 0n: {==}
    case 0n 1n+q: {==}
    case 1n+p 1n+q: Equal.cong(+Maybe<Nat>,+Maybe<Nat>,L.bump,L.common(p,q),L.common(q,p),common_sym(p,q))

def reconcile_sym(v: +Maybe<Nat>,i: Nat,fa: Unit -> L.Join,fb: Unit -> L.Join,
    e: {fa(Unit{}) == fb(Unit{}) : L.Join}) -> {L.reconcile_cell(v,i,fa) == L.reconcile_cell(v,i,fb) : L.Join}:
  match v:
    case None{}: {==}
    case Some{x}: Equal.cong(L.Join,L.Join,L.prepend_write(x),fa(Unit{}),fb(Unit{}),e)

def join_sym(a: L.Writes,b: L.Writes,+i: Nat) -> {L.join_writes(a,b,i) == L.join_writes(b,a,i) : L.Join}:
  match a b:
    case L.EndWrites{} L.EndWrites{}: {==}
    case L.EndWrites{} L.Pass{t}: {==}
    case L.EndWrites{} L.Assign{n,t}: {==}
    case L.Pass{t} L.EndWrites{}: {==}
    case L.Assign{n,t} L.EndWrites{}: {==}
    case L.Pass{x} L.Pass{y}: Equal.cong(L.Join,L.Join,L.prepend_pass,L.join_writes(x,y,1n+i),L.join_writes(y,x,1n+i),join_sym(x,y,1n+i))
    case L.Assign{n,x} L.Pass{y}: Equal.cong(L.Join,L.Join,L.prepend_write(n),L.join_writes(x,y,1n+i),L.join_writes(y,x,1n+i),join_sym(x,y,1n+i))
    case L.Pass{x} L.Assign{n,y}: Equal.cong(L.Join,L.Join,L.prepend_write(n),L.join_writes(x,y,1n+i),L.join_writes(y,x,1n+i),join_sym(x,y,1n+i))
    case L.Assign{+n,+x} L.Assign{+m,+y}:
      %common_sym(n,m) : {L.reconcile_cell(L.common(n,m),i,u => L.join_writes(x,y,1n+i)) == L.reconcile_cell(_,i,u => L.join_writes(y,x,1n+i)) : L.Join}
      reconcile_sym(L.common(n,m),i,u => L.join_writes(x,y,1n+i),u => L.join_writes(y,x,1n+i),join_sym(x,y,1n+i))

def and_swap(a: Bool,b: Bool) -> {Bool.and(a,b) == Bool.and(b,a) : Bool}:
  match a b:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def flip_cmp(c: Cmp) -> Cmp:
  match c:
    case LT{}: GT{}
    case EQ{}: EQ{}
    case GT{}: LT{}

def compare_bit(a: Bool,b: Bool,c: Cmp) -> {flip_cmp(Word.cmp.fin(a,b,c)) == Word.cmp.fin(b,a,flip_cmp(c)) : Cmp}:
  match a b c:
    case False{} False{} LT{}: {==}
    case False{} False{} EQ{}: {==}
    case False{} False{} GT{}: {==}
    case False{} True{} LT{}: {==}
    case False{} True{} EQ{}: {==}
    case False{} True{} GT{}: {==}
    case True{} False{} LT{}: {==}
    case True{} False{} EQ{}: {==}
    case True{} False{} GT{}: {==}
    case True{} True{} LT{}: {==}
    case True{} True{} EQ{}: {==}
    case True{} True{} GT{}: {==}

def word_flip(+n: Nat,a: Word(n),b: Word(n)) -> {flip_cmp(Word.cmp(n,a,b)) == Word.cmp(n,b,a) : Cmp}:
  match n:
    case 0n: {==}
    case 1n+p:
      match a b:
        case WCon{x,+t} WCon{y,+u}:
          %word_flip(p,t,u) : {flip_cmp(Word.cmp.fin(x,y,Word.cmp(p,t,u))) == Word.cmp.fin(y,x,_) : Cmp}
          compare_bit(x,y,Word.cmp(p,t,u))

def eq_flip(c: Cmp) -> {Cmp.is_eq(c) == Cmp.is_eq(flip_cmp(c)) : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def byte_swap(a: U32,b: U32) -> {U32.is_eq(a,b) == U32.is_eq(b,a) : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      %word_flip(32n,x,y) : {Cmp.is_eq(Word.cmp(32n,x,y)) == Cmp.is_eq(_) : Bool}
      eq_flip(Word.cmp(32n,x,y))

def bytes_swap(a: S.Bytes,b: S.Bytes) -> {S.digest_eq(a,b) == S.digest_eq(b,a) : Bool}:
  match a b:
    case Nil{} Nil{}: {==}
    case Nil{} Con{y,u}: {==}
    case Con{x,t} Nil{}: {==}
    case Con{+x,+t} Con{+y,+u}:
      %bytes_swap(t,u) : {S.digest_eq(x <> t,y <> u) == Bool.and(U32.is_eq(y,x),_) : Bool}
      %byte_swap(x,y) : {S.digest_eq(x <> t,y <> u) == Bool.and(_,S.digest_eq(t,u)) : Bool}
      {==}

def checked_sym(p: Bool,l: Bool,a: L.Writes,b: L.Writes) -> {L.join_checked(p,l,a,b) == L.join_checked(p,l,b,a) : L.Join}:
  match p l:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}: join_sym(a,b,0n)

def merge_sym(+p: S.Bytes,a: L.Replica,b: L.Replica) -> {L.merge(p,a,b) == L.merge(p,b,a) : L.Join}:
  match a b:
    case L.Replica{+x,+l,+ws} L.Replica{+y,+k,+ts}:
      %and_swap(S.digest_eq(p,x),
          S.digest_eq(p,y)) : {L.merge(p,L.Replica{x,l,ws},L.Replica{y,k,ts}) == L.join_checked(L.digest_ok(p) && _,
          (L.digest_ok(k) && L.digest_ok(l)) && S.digest_eq(k,l),ts,ws) : L.Join}
      %and_swap(L.digest_ok(l),L.digest_ok(k)) : {L.merge(p,L.Replica{x,l,ws},
          L.Replica{y,k,ts}) == L.join_checked(L.digest_ok(p) && (S.digest_eq(p,x) && S.digest_eq(p,y)),_ && S.digest_eq(k,l),ts,ws) : L.Join}
      %bytes_swap(l,k) : {L.merge(p,L.Replica{x,l,ws},
          L.Replica{y,k,ts}) == L.join_checked(L.digest_ok(p) && (S.digest_eq(p,x) && S.digest_eq(p,y)),(L.digest_ok(l) && L.digest_ok(k)) && _,
          ts,ws) : L.Join}
      checked_sym(L.digest_ok(p) && (S.digest_eq(p,x) && S.digest_eq(p,y)),(L.digest_ok(l) && L.digest_ok(k)) && S.digest_eq(l,k),ws,ts)

def holds(b: Bool) -> Data:
  match b:
    case False{}: Empty
    case True{}: Unit

def left_holds(a: Bool,b: Bool,h: holds(Bool.and(a,b))) -> holds(a):
  match a:
    case False{}: h
    case True{}: Unit{}

def right_holds(a: Bool,b: Bool,h: holds(Bool.and(a,b))) -> holds(b):
  match a:
    case False{}: Empty.absurd(holds(b),h)
    case True{}: h

def cmp_tail(a: Bool,b: Bool,c: Cmp,h: holds(Cmp.is_eq(Word.cmp.fin(a,b,c)))) -> holds(Cmp.is_eq(c)):
  match c:
    case EQ{}: Unit{}
    case LT{}: h
    case GT{}: h

def cmp_head(a: Bool,b: Bool,c: Cmp,h: holds(Cmp.is_eq(Word.cmp.fin(a,b,c)))) -> {a == b : Bool}:
  match a b c:
    case False{} False{} LT{}: {==}
    case False{} False{} EQ{}: {==}
    case False{} False{} GT{}: {==}
    case False{} True{} LT{}: Empty.absurd({False{} == True{} : Bool},h)
    case False{} True{} EQ{}: Empty.absurd({False{} == True{} : Bool},h)
    case False{} True{} GT{}: Empty.absurd({False{} == True{} : Bool},h)
    case True{} False{} LT{}: Empty.absurd({True{} == False{} : Bool},h)
    case True{} False{} EQ{}: Empty.absurd({True{} == False{} : Bool},h)
    case True{} False{} GT{}: Empty.absurd({True{} == False{} : Bool},h)
    case True{} True{} LT{}: {==}
    case True{} True{} EQ{}: {==}
    case True{} True{} GT{}: {==}

def word_identity(+n: Nat,a: Word(n),b: Word(n),+h: holds(Cmp.is_eq(Word.cmp(n,a,b)))) -> {a == b : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}: {==}
    case 1n+p:
      match a b:
        case WCon{+x,+t} WCon{+y,+u}:
          %cmp_head(x,y,Word.cmp(p,t,u),h) : {WCon{x,t} == WCon{_,u} : Word(1n+p)}
          Equal.cong(Word(p),Word(1n+p),v => WCon{x,v},t,u,word_identity(p,t,u,cmp_tail(x,y,Word.cmp(p,t,u),h)))

def byte_identity(a: U32,b: U32,h: holds(U32.is_eq(a,b))) -> {a == b : U32}:
  match a b:
    case U32{+x} U32{+y}: Equal.cong(Word(32n),U32,v => U32{v},x,y,word_identity(32n,x,y,h))

def bytes_identity(a: S.Bytes,b: S.Bytes,+h: holds(S.digest_eq(a,b))) -> {a == b : S.Bytes}:
  match a b:
    case Nil{} Nil{}: {==}
    case Nil{} Con{y,u}: Empty.absurd({Nil{} == y <> u : S.Bytes},h)
    case Con{x,t} Nil{}: Empty.absurd({x <> t == Nil{} : S.Bytes},h)
    case Con{+x,+t} Con{+y,+u}:
      %byte_identity(x,y,left_holds(U32.is_eq(x,y),S.digest_eq(t,u),h)) : {x <> t == _ <> u : S.Bytes}
      Equal.cong(S.Bytes,S.Bytes,v => x <> v,t,u,bytes_identity(t,u,right_holds(U32.is_eq(x,y),S.digest_eq(t,u),h)))

def reproduced(b: S.Bytes,v: L.Reply(L.Record)) -> Type:
  match v:
    case Fail{_}: Unit
    case Done{r}: {b == L.encode_record(r) : S.Bytes}

def at_true(+b: Bool,e: {b == True{} : Bool}) -> holds(b):
  %Equal.sym(Bool,b,True{},e) : holds(_)
  Unit{}

def reproduced_if(ok: Bool,+b: S.Bytes,+r: L.Record,e: {S.digest_eq(b,L.encode_record(r)) == ok : Bool}) -> reproduced(b,L.accepted(ok,L.Malformed{},r)):
  match ok:
    case False{}: Unit{}
    case True{}: bytes_identity(b,L.encode_record(r),at_true(S.digest_eq(b,L.encode_record(r)),e))

def reproduced_frame(+b: S.Bytes,v: L.Reply(L.Record)) -> reproduced(b,L.canonical_frame(b,v)):
  match v:
    case Fail{_}: Unit{}
    case Done{+r}: reproduced_if(S.digest_eq(b,L.encode_record(r)),b,r,{==})

# Every canonical record admitted from arbitrary wire bytes reconstructs
# exactly when serialized. The input wire is independent of the encoder.
def admitted_bytes(+wire: S.Bytes,r: L.Record,e: {L.decode_record(wire) == Done{r} : L.Reply(L.Record)}) -> {wire == L.encode_record(r) : S.Bytes}:
  %e : reproduced(wire,_)
  reproduced_frame(wire,L.check_octets(L.octets_ok(wire),wire))

def codec_roundtrip(+wire: S.Bytes,+r: L.Record,
    +e: {L.decode_record(wire) == Done{r} : L.Reply(L.Record)}) -> {L.decode_record(L.encode_record(r)) == Done{r} : L.Reply(L.Record)}:
  %admitted_bytes(wire,r,e) : {L.decode_record(_) == Done{r} : L.Reply(L.Record)}
  e

# The bit position runs from the low end of the Base Word. Bounds exclude
# a no-op outside the word. Frame contexts quantify over every octet offset.
def toggle(n: Nat,pos: Nat,w: Word(n)) -> Word(n):
  match n:
    case 0n: WNil{}
    case 1n+p:
      match pos w:
        case 0n WCon{b,t}: WCon{Bool.not(b),t}
        case 1n+i WCon{b,t}: WCon{b,toggle(p,i,t)}

def flip_octet(pos: Nat,v: U32) -> U32:
  U32{w} = v
  U32{toggle(32n,pos,w)}

def xor_left(a: Bool,b: Bool) -> {Bool.xor(Bool.not(a),b) == Bool.not(Bool.xor(a,b)) : Bool}:
  match a b:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def xor_right(a: Bool,b: Bool) -> {Bool.xor(a,Bool.not(b)) == Bool.not(Bool.xor(a,b)) : Bool}:
  match a b:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def toggle_parity(+n: Nat,pos: Nat,w: Word(n),ok: holds(Nat.is_lt(pos,n))) -> {L.word_parity(n,toggle(n,pos,w)) == Bool.not(L.word_parity(n,w)) : Bool}:
  match n:
    case 0n:
      match pos:
        case 0n: Empty.absurd({False{} == True{} : Bool},ok)
        case 1n+p: Empty.absurd({False{} == True{} : Bool},ok)
    case 1n+p:
      match pos w:
        case 0n WCon{b,t}: xor_left(b,L.word_parity(p,t))
        case 1n+i WCon{+b,+t}:
          %Equal.sym(Bool,L.word_parity(p,toggle(p,i,t)),Bool.not(L.word_parity(p,t)),
              toggle_parity(p,i,t,ok)) : {Bool.xor(b,_) == Bool.not(Bool.xor(b,L.word_parity(p,t))) : Bool}
          xor_right(b,L.word_parity(p,t))

def flip_parity(+pos: Nat,v: U32,ok: holds(Nat.is_lt(pos,32n))) -> {L.byte_parity(flip_octet(pos,v)) == Bool.not(L.byte_parity(v)) : Bool}:
  match v:
    case U32{w}: toggle_parity(32n,pos,w,ok)

def context_parity(pre: S.Bytes,+x: U32,+tail: S.Bytes,+pos: Nat,
    +ok: holds(Nat.is_lt(pos,32n))) -> {L.parity(S.cat(pre,flip_octet(pos,x) <> tail)) == Bool.not(L.parity(S.cat(pre,x <> tail))) : Bool}:
  match pre:
    case Nil{}:
      %Equal.sym(Bool,L.byte_parity(flip_octet(pos,x)),Bool.not(L.byte_parity(x)),
          flip_parity(pos,x,ok)) : {Bool.xor(_,L.parity(tail)) == Bool.not(Bool.xor(L.byte_parity(x),L.parity(tail))) : Bool}
      xor_left(L.byte_parity(x),L.parity(tail))
    case Con{+h,+p}:
      %Equal.sym(Bool,L.parity(S.cat(p,flip_octet(pos,x) <> tail)),Bool.not(L.parity(S.cat(p,x <> tail))),
          context_parity(p,x,tail,pos,ok)) : {Bool.xor(L.byte_parity(h),_) == Bool.not(L.parity(S.cat(h <> p,x <> tail))) : Bool}
      xor_right(L.byte_parity(h),L.parity(S.cat(p,x <> tail)))

def xor_assoc(a: Bool,b: Bool,c: Bool) -> {Bool.xor(a,Bool.xor(b,c)) == Bool.xor(Bool.xor(a,b),c) : Bool}:
  match a b c:
    case False{} False{} False{}: {==}
    case False{} False{} True{}: {==}
    case False{} True{} False{}: {==}
    case False{} True{} True{}: {==}
    case True{} False{} False{}: {==}
    case True{} False{} True{}: {==}
    case True{} True{} False{}: {==}
    case True{} True{} True{}: {==}

def parity_cat(a: S.Bytes,+b: S.Bytes) -> {L.parity(S.cat(a,b)) == Bool.xor(L.parity(a),L.parity(b)) : Bool}:
  match a:
    case Nil{}: {==}
    case Con{+x,+t}:
      %Equal.sym(Bool,L.parity(S.cat(t,b)),Bool.xor(L.parity(t),L.parity(b)),
          parity_cat(t,b)) : {Bool.xor(L.byte_parity(x),_) == Bool.xor(L.parity(x <> t),L.parity(b)) : Bool}
      xor_assoc(L.byte_parity(x),L.parity(t),L.parity(b))

def check_digit(b: Bool) -> {Bool.xor(b,L.parity([Bool.to_u32(b)])) == False{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def protected_even(+b: S.Bytes) -> {L.parity(L.protect(b)) == False{} : Bool}:
  Equal.trans(Bool,L.parity(L.protect(b)),Bool.xor(L.parity(b),L.parity([Bool.to_u32(L.parity(b))])),False{},
      parity_cat(b,[Bool.to_u32(L.parity(b))]),check_digit(L.parity(b)))

def unsigned_even(r: L.Record) -> {L.parity(L.unsigned(r)) == False{} : Bool}:
  match r:
    case L.Record{i,g,p,l,+b}: protected_even(L.header(i,g,U32.from_nat(1n+L.size(L.body_bytes(b))),p,l,L.kind(b),L.body_bytes(b)))

def add_zero(n: Nat) -> {Nat.add(n,0n) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+p: Equal.cong(Nat,Nat,x => 1n+x,Nat.add(p,0n),p,add_zero(p))

def add_right(n: Nat,m: Nat) -> {Nat.add(n,1n+m) == 1n+Nat.add(n,m) : Nat}:
  match n:
    case 0n: {==}
    case 1n+p: Equal.cong(Nat,Nat,x => 1n+x,Nat.add(p,1n+m),1n+Nat.add(p,m),add_right(p,m))

def length_cat(a: S.Bytes,+b: S.Bytes) -> {L.size(S.cat(a,b)) == Nat.add(L.size(b),L.size(a)) : Nat}:
  match a:
    case Nil{}: Equal.sym(Nat,Nat.add(L.size(b),0n),L.size(b),add_zero(L.size(b)))
    case Con{x,+t}:
      %Equal.sym(Nat,Nat.add(L.size(b),1n+L.size(t)),1n+Nat.add(L.size(b),L.size(t)),add_right(L.size(b),L.size(t))) : {1n+L.size(S.cat(t,b)) == _ : Nat}
      Equal.cong(Nat,Nat,n => 1n+n,L.size(S.cat(t,b)),Nat.add(L.size(b),L.size(t)),length_cat(t,b))

def sub_self(n: Nat,m: Nat) -> {Nat.sub(Nat.add(n,m),n) == m : Nat}:
  match n:
    case 0n:
      match m:
        case 0n: {==}
        case 1n+t: {==}
    case 1n+p: sub_self(p,m)

def split_cat(a: S.Bytes,+b: S.Bytes) -> {L.split_count(L.size(a),S.cat(a,b)) == L.Field{a,b} : L.Parsed<S.Bytes>}:
  match a:
    case Nil{}: {==}
    case Con{+x,+t}: Equal.cong(L.Parsed<S.Bytes>,L.Parsed<S.Bytes>,L.prefix_octet(x),L.split_count(L.size(t),S.cat(t,b)),L.Field{t,b},split_cat(t,b))

def split_trailer(+p: S.Bytes,+d: S.Bytes,
    len: {L.size(d) == 32n : Nat}) -> {L.take_bytes(Nat.sub(L.size(S.cat(p,d)),32n))(S.cat(p,d)) == L.Field{p,d} : L.Parsed<S.Bytes>}:
  %len : {L.split_count(Nat.sub(L.size(S.cat(p,d)),_),S.cat(p,d)) == L.Field{p,d} : L.Parsed<S.Bytes>}
  %Equal.sym(Nat,L.size(S.cat(p,d)),Nat.add(L.size(d),L.size(p)),
      length_cat(p,d)) : {L.split_count(Nat.sub(_,L.size(d)),S.cat(p,d)) == L.Field{p,d} : L.Parsed<S.Bytes>}
  %Equal.sym(Nat,Nat.sub(Nat.add(L.size(d),L.size(p)),L.size(d)),L.size(p),
      sub_self(L.size(d),L.size(p))) : {L.split_count(_,S.cat(p,d)) == L.Field{p,d} : L.Parsed<S.Bytes>}
  split_cat(p,d)

def denied(v: L.Reply(L.Record)) -> Bool:
  match v:
    case Done{_}: False{}
    case Fail{_}: True{}

def failed_octets(ok: Bool,a: L.Anchor,+b: S.Bytes,
    e: {L.check_trailer(L.take_bytes(Nat.sub(L.size(b),32n))(b)) == Fail{L.DigestMismatch{}} : L.Reply(L.Record)}) -> {denied(L.check_anchor(a,
    L.canonical_frame(b,L.check_octets(ok,b)))) == True{} : Bool}:
  match ok:
    case False{}:
      match a:
        case L.Anchor{_,_,_,_,_}: {==}
    case True{}:
      match a:
        case L.Anchor{h,s,l,i,g}:
          %Equal.sym(L.Reply(L.Record),L.check_trailer(L.take_bytes(Nat.sub(L.size(b),32n))(b)),Fail{L.DigestMismatch{}},
              e) : {denied(L.check_anchor(L.Anchor{h,s,l,i,g},L.canonical_frame(b,_))) == True{} : Bool}
          {==}

def trailer_failure(+p: S.Bytes,+d: S.Bytes,len: {L.size(d) == 32n : Nat},
    bad: {Bool.not(L.parity(p)) && S.digest_eq(L.record_hash(p),
    d) == False{} : Bool}) -> {L.check_trailer(L.take_bytes(Nat.sub(L.size(S.cat(p,d)),32n))(S.cat(p,
    d))) == Fail{L.DigestMismatch{}} : L.Reply(L.Record)}:
  %Equal.sym(L.Parsed<S.Bytes>,L.take_bytes(Nat.sub(L.size(S.cat(p,d)),32n))(S.cat(p,d)),L.Field{p,d},
      split_trailer(p,d,len)) : {L.check_trailer(_) == Fail{L.DigestMismatch{}} : L.Reply(L.Record)}
  %Equal.sym(Bool,Bool.not(L.parity(p)) && S.digest_eq(L.record_hash(p),d),False{},
      bad) : {L.authenticated(_,p) == Fail{L.DigestMismatch{}} : L.Reply(L.Record)}
  {==}

def preflight_denial(preflight: L.Reply(Unit),next: Unit -> L.Reply(L.Record),bad: {denied(next(Unit{})) == True{} : Bool}) ->
    {denied(L.ordered_decode(preflight,next)) == True{} : Bool}:
  match preflight:
    case Fail{_}: {==}
    case Done{_}: bad

def reject_parts(+a: L.Anchor,+p: S.Bytes,+d: S.Bytes,len: {L.size(d) == 32n : Nat},
    bad: {Bool.not(L.parity(p)) && S.digest_eq(L.record_hash(p),d) == False{} : Bool}) -> {denied(L.verify_checkpoint(a,S.cat(p,d))) == True{} : Bool}:
  preflight_denial(L.ancestry(False{},a,L.read_header()(S.cat(p,d))),u => L.check_anchor(a,L.decode_record(S.cat(p,d))),
    failed_octets(L.octets_ok(S.cat(p,d)),a,S.cat(p,d),trailer_failure(p,d,len,bad)))

def odd_reject(+p: S.Bytes,+d: S.Bytes,
    odd: {L.parity(p) == True{} : Bool}) -> {Bool.not(L.parity(p)) && S.digest_eq(L.record_hash(p),d) == False{} : Bool}:
  %Equal.sym(Bool,L.parity(p),True{},odd) : {Bool.not(_) && S.digest_eq(L.record_hash(p),d) == False{} : Bool}
  {==}

def hash_size(b: S.Bytes) -> {L.size(L.record_hash(b)) == 32n : Nat}:
  digest_size(S.cat(S.ascii("NEARRSI1.record"),0 <> b))

def zero_bound(i: Nat,ok: holds(Nat.is_lt(i,0n))) -> holds(Nat.is_lt(i,24n)):
  match i:
    case 0n: Empty.absurd(holds(Nat.is_lt(0n,24n)),ok)
    case 1n+t: Empty.absurd(holds(Nat.is_lt(1n+t,24n)),ok)

def widen(i: Nat,n: Nat,ok: holds(Nat.is_lt(i,n))) -> holds(Nat.is_lt(i,Nat.add(n,24n))):
  match i n:
    case _ 0n: zero_bound(i,ok)
    case 0n 1n+k: Unit{}
    case 1n+p 1n+k: widen(p,k,ok)

def valid_bit(pos: Nat,ok: holds(Nat.is_lt(pos,8n))) -> holds(Nat.is_lt(pos,32n)):
  widen(pos,8n,ok)

def packet_flip(a: L.Anchor,+r: L.Record,+pre: S.Bytes,+x: U32,+t: S.Bytes,+pos: Nat,ok: holds(Nat.is_lt(pos,8n)),
    at: {S.cat(pre,x <> t) == L.unsigned(r) : S.Bytes}) -> {denied(L.verify_checkpoint(a,
    S.cat(S.cat(pre,flip_octet(pos,x) <> t),L.record_hash(L.unsigned(r))))) == True{} : Bool}:
  +p = S.cat(pre,flip_octet(pos,x) <> t)
  +d = L.record_hash(L.unsigned(r))
  even = Equal.trans(Bool,L.parity(S.cat(pre,x <> t)),L.parity(L.unsigned(r)),False{},
      Equal.cong(S.Bytes,Bool,L.parity,S.cat(pre,x <> t),L.unsigned(r),at),unsigned_even(r))
  odd = Equal.trans(Bool,L.parity(p),Bool.not(L.parity(S.cat(pre,x <> t))),True{},context_parity(pre,x,t,pos,valid_bit(pos,ok)),
      Equal.cong(Bool,Bool,Bool.not,L.parity(S.cat(pre,x <> t)),False{},even))
  reject_parts(a,p,d,hash_size(L.unsigned(r)),odd_reject(p,d,odd))

def bool_clash(b: Bool,e: {b == Bool.not(b) : Bool}) -> Empty:
  match b:
    case False{}: at_true(False{},e)
    case True{}: at_true(False{},Equal.sym(Bool,True{},False{},e))

def different_parity(+a: S.Bytes,+b: S.Bytes,diff: {L.parity(b) == Bool.not(L.parity(a)) : Bool},eq: holds(S.digest_eq(a,b))) -> Empty:
  both = Equal.cong(S.Bytes,Bool,L.parity,a,b,bytes_identity(a,b,eq))
  bool_clash(L.parity(a),Equal.trans(Bool,L.parity(a),L.parity(b),Bool.not(L.parity(a)),both,diff))

def infer_false(b: Bool,no: holds(b) -> Empty) -> {b == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: Empty.absurd({True{} == False{} : Bool},no(Unit{}))

def and_false(b: Bool) -> {Bool.and(b,False{}) == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: {==}

def length_replace(pre: S.Bytes,x: U32,y: U32,+t: S.Bytes) -> {L.size(S.cat(pre,x <> t)) == L.size(S.cat(pre,y <> t)) : Nat}:
  match pre:
    case Nil{}: {==}
    case Con{_,+p}: Equal.cong(Nat,Nat,n => 1n+n,L.size(S.cat(p,x <> t)),L.size(S.cat(p,y <> t)),length_replace(p,x,y,t))

def digest_flip(a: L.Anchor,+r: L.Record,+pre: S.Bytes,+x: U32,+t: S.Bytes,+pos: Nat,ok: holds(Nat.is_lt(pos,8n)),
    +at: {S.cat(pre,x <> t) == L.record_hash(L.unsigned(r)) : S.Bytes}) -> {denied(L.verify_checkpoint(a,
    S.cat(L.unsigned(r),S.cat(pre,flip_octet(pos,x) <> t)))) == True{} : Bool}:
  +p = L.unsigned(r)
  +d = S.cat(pre,flip_octet(pos,x) <> t)
  +old = S.cat(pre,x <> t)
  diff = context_parity(pre,x,t,pos,valid_bit(pos,ok))
  clash = infer_false(S.digest_eq(old,d),h => different_parity(old,d,diff,h))
  checked = Equal.trans(Bool,S.digest_eq(L.record_hash(p),d),S.digest_eq(old,d),False{},
      Equal.cong(S.Bytes,Bool,b => S.digest_eq(b,d),L.record_hash(p),old,Equal.sym(S.Bytes,old,L.record_hash(p),at)),clash)
  length = Equal.trans(Nat,L.size(d),L.size(old),32n,length_replace(pre,flip_octet(pos,x),x,t),
      Equal.trans(Nat,L.size(old),L.size(L.record_hash(p)),32n,Equal.cong(S.Bytes,Nat,L.size,old,L.record_hash(p),at),hash_size(p)))
  reject_parts(a,p,d,length,Equal.trans(Bool,Bool.not(L.parity(p)) && S.digest_eq(L.record_hash(p),d),Bool.not(L.parity(p)) && False{},False{},
      Equal.cong(Bool,Bool,Bool.and(Bool.not(L.parity(p))),S.digest_eq(L.record_hash(p),d),False{},checked),and_false(Bool.not(L.parity(p)))))

def common_self(n: Nat) -> {L.common(n,n) == Some{n} : +Maybe<Nat>}:
  match n:
    case 0n: {==}
    case 1n+p: Equal.cong(+Maybe<Nat>,+Maybe<Nat>,L.bump,L.common(p,p),Some{p},common_self(p))

def common_clash(n: Nat,m: Nat,no: {n != m : Nat}) -> {L.common(n,m) == None{} : +Maybe<Nat>}:
  match n m:
    case 0n 0n: Empty.absurd({Some{0n} == None{} : +Maybe<Nat>},no({==}))
    case 0n 1n+q: {==}
    case 1n+p 0n: {==}
    case 1n+p 1n+q: Equal.cong(+Maybe<Nat>,+Maybe<Nat>,L.bump,L.common(p,q),None{},common_clash(p,q,e => no(Equal.cong(Nat,Nat,x => 1n+x,p,q,e))))

# A witness names a contested address and accounts for every smaller cell.
def first_clash(k: Nat,a: L.Writes,b: L.Writes) -> Type:
  match k a b:
    case 0n L.Assign{x,_} L.Assign{y,_}: {x != y : Nat}
    case 1n+p L.Assign{x,t} L.Assign{y,u}: {x == y : Nat} & first_clash(p,t,u)
    case 1n+p L.Pass{t} L.Assign{y,u}: first_clash(p,t,u)
    case 1n+p L.Assign{x,t} L.Pass{u}: first_clash(p,t,u)
    case 1n+p L.Pass{t} L.Pass{u}: first_clash(p,t,u)
    case _ _ _: Empty

def common_equal(+n: Nat,m: Nat,e: {n == m : Nat}) -> {L.common(n,m) == Some{n} : +Maybe<Nat>}:
  %e : {L.common(n,_) == Some{n} : +Maybe<Nat>}
  common_self(n)

def clash_offset(+k: Nat,a: L.Writes,b: L.Writes,+i: Nat,w: first_clash(k,a,b)) -> {L.join_writes(a,b,i) == L.OffsetCut{Nat.add(k,i)} : L.Join}:
  match k a b:
    case 0n L.Assign{+x,+t} L.Assign{+y,+u}:
      %Equal.sym(+Maybe<Nat>,L.common(x,y),None{},
          common_clash(x,y,w)) : {L.reconcile_cell(_,i,z => L.join_writes(t,u,1n+i)) == L.OffsetCut{i} : L.Join}
      {==}
    case 1n+p L.Pass{+t} L.Pass{+u}:
      %Equal.sym(L.Join,L.join_writes(t,u,1n+i),L.OffsetCut{Nat.add(p,1n+i)},
          clash_offset(p,t,u,1n+i,w)) : {L.prepend_pass(_) == L.OffsetCut{1n+Nat.add(p,i)} : L.Join}
      Equal.cong(Nat,L.Join,n => L.OffsetCut{n},Nat.add(p,1n+i),1n+Nat.add(p,i),add_right(p,i))
    case 1n+p L.Pass{+t} L.Assign{+y,+u}:
      %Equal.sym(L.Join,L.join_writes(t,u,1n+i),L.OffsetCut{Nat.add(p,1n+i)},
          clash_offset(p,t,u,1n+i,w)) : {L.prepend_write(y,_) == L.OffsetCut{1n+Nat.add(p,i)} : L.Join}
      Equal.cong(Nat,L.Join,n => L.OffsetCut{n},Nat.add(p,1n+i),1n+Nat.add(p,i),add_right(p,i))
    case 1n+p L.Assign{+x,+t} L.Pass{+u}:
      %Equal.sym(L.Join,L.join_writes(t,u,1n+i),L.OffsetCut{Nat.add(p,1n+i)},
          clash_offset(p,t,u,1n+i,w)) : {L.prepend_write(x,_) == L.OffsetCut{1n+Nat.add(p,i)} : L.Join}
      Equal.cong(Nat,L.Join,n => L.OffsetCut{n},Nat.add(p,1n+i),1n+Nat.add(p,i),add_right(p,i))
    case 1n+p L.Assign{+x,+t} L.Assign{+y,+u}:
      Tuple{eq,tail} = w
      %Equal.sym(+Maybe<Nat>,L.common(x,y),Some{x},
          common_equal(x,y,eq)) : {L.reconcile_cell(_,i,z => L.join_writes(t,u,1n+i)) == L.OffsetCut{1n+Nat.add(p,i)} : L.Join}
      %Equal.sym(L.Join,L.join_writes(t,u,1n+i),L.OffsetCut{Nat.add(p,1n+i)},
          clash_offset(p,t,u,1n+i,tail)) : {L.prepend_write(x,_) == L.OffsetCut{1n+Nat.add(p,i)} : L.Join}
      Equal.cong(Nat,L.Join,n => L.OffsetCut{n},Nat.add(p,1n+i),1n+Nat.add(p,i),add_right(p,i))
    case 0n L.EndWrites{} L.EndWrites{}: Empty.absurd({L.join_writes(L.EndWrites{},L.EndWrites{},i) == L.OffsetCut{Nat.add(0n,i)} : L.Join},w)
    case 0n L.EndWrites{} L.Pass{u}: Empty.absurd({L.join_writes(L.EndWrites{},L.Pass{u},i) == L.OffsetCut{Nat.add(0n,i)} : L.Join},w)
    case 0n L.EndWrites{} L.Assign{y,u}: Empty.absurd({L.join_writes(L.EndWrites{},L.Assign{y,u},i) == L.OffsetCut{Nat.add(0n,i)} : L.Join},w)
    case 0n L.Pass{t} L.EndWrites{}: Empty.absurd({L.join_writes(L.Pass{t},L.EndWrites{},i) == L.OffsetCut{Nat.add(0n,i)} : L.Join},w)
    case 0n L.Pass{t} L.Pass{u}: Empty.absurd({L.join_writes(L.Pass{t},L.Pass{u},i) == L.OffsetCut{Nat.add(0n,i)} : L.Join},w)
    case 0n L.Pass{t} L.Assign{y,u}: Empty.absurd({L.join_writes(L.Pass{t},L.Assign{y,u},i) == L.OffsetCut{Nat.add(0n,i)} : L.Join},w)
    case 0n L.Assign{x,t} L.EndWrites{}: Empty.absurd({L.join_writes(L.Assign{x,t},L.EndWrites{},i) == L.OffsetCut{Nat.add(0n,i)} : L.Join},w)
    case 0n L.Assign{x,t} L.Pass{u}: Empty.absurd({L.join_writes(L.Assign{x,t},L.Pass{u},i) == L.OffsetCut{Nat.add(0n,i)} : L.Join},w)
    case 1n+p L.EndWrites{} L.EndWrites{}: Empty.absurd({L.join_writes(L.EndWrites{},L.EndWrites{},i) == L.OffsetCut{Nat.add(1n+p,i)} : L.Join},w)
    case 1n+p L.EndWrites{} L.Pass{u}: Empty.absurd({L.join_writes(L.EndWrites{},L.Pass{u},i) == L.OffsetCut{Nat.add(1n+p,i)} : L.Join},w)
    case 1n+p L.EndWrites{} L.Assign{y,u}: Empty.absurd({L.join_writes(L.EndWrites{},L.Assign{y,u},i) == L.OffsetCut{Nat.add(1n+p,i)} : L.Join},w)
    case 1n+p L.Pass{t} L.EndWrites{}: Empty.absurd({L.join_writes(L.Pass{t},L.EndWrites{},i) == L.OffsetCut{Nat.add(1n+p,i)} : L.Join},w)
    case 1n+p L.Assign{x,t} L.EndWrites{}: Empty.absurd({L.join_writes(L.Assign{x,t},L.EndWrites{},i) == L.OffsetCut{Nat.add(1n+p,i)} : L.Join},w)

# Left inverses of the body fields, with independent shape and width bounds.
def consume(-A: Data,-B: Data,-k: A -> L.Read(B),-before: L.Parsed<A>,-x: A,-rest: S.Bytes,-y: B,-tail: S.Bytes,
            field: {before == L.Field{x,rest} : L.Parsed<A>},after: {k(x)(rest) == L.Field{y,tail} : L.Parsed<B>})
    -> {L.Read.next(A,B,before,k) == L.Field{y,tail} : L.Parsed<B>}:
  Equal.trans(L.Parsed<B>,L.Read.next(A,B,before,k),k(x)(rest),L.Field{y,tail},
      Equal.cong(L.Parsed<A>,L.Parsed<B>,v => L.Read.next(A,B,v,k),before,L.Field{x,rest},field),after)

def u32_field(v: U32,t: S.Bytes) -> {L.read_u32(S.be32(v,t)) == L.Field{v,t} : L.Parsed<U32>}:
  match v:
    case U32{WCon{x0,WCon{x1,WCon{x2,
        WCon{x3,WCon{x4,WCon{x5,WCon{x6,
        WCon{x7,WCon{x8,WCon{x9,WCon{x10,
        WCon{x11,WCon{x12,WCon{x13,WCon{x14,
        WCon{x15,WCon{x16,WCon{x17,WCon{x18,
        WCon{x19,WCon{x20,WCon{x21,WCon{x22,
        WCon{x23,WCon{x24,WCon{x25,WCon{x26,WCon{x27,WCon{x28,WCon{x29,WCon{x30,WCon{x31,WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}: {==}

def bool_field(v: Bool,t: S.Bytes) -> {L.read_bool(L.put_bool(v,t)) == L.Field{v,t} : L.Parsed<Bool>}:
  match v:
    case False{}: {==}
    case True{}: {==}

def octet_field(v: Word(8n),t: S.Bytes) -> {L.read_octet(L.put_octet(v,t)) == L.Field{v,t} : L.Parsed<Word(8n)>}:
  match v:
    case WCon{x0,WCon{x1,WCon{x2,WCon{x3,WCon{x4,WCon{x5,WCon{x6,WCon{x7,WNil{}}}}}}}}}: {==}

def digits_field(v: D.UInt,+t: S.Bytes) -> {L.read_digits(L.put_digits(v,t)) == L.Field{v,t} : L.Parsed<D.UInt>}:
  match v:
    case D.End{}: {==}
    case D.LowZero{+p}:
      consume(D.UInt,D.UInt,x => L.Read.pure(D.UInt,D.LowZero{x}),L.read_digits(L.put_digits(p,t)),p,t,D.LowZero{p},t,digits_field(p,t),{==})
    case D.LowOne{+p}:
      consume(D.UInt,D.UInt,x => L.Read.pure(D.UInt,D.LowOne{x}),L.read_digits(L.put_digits(p,t)),p,t,D.LowOne{p},t,digits_field(p,t),{==})

def nat_field(+n: Nat,+t: S.Bytes) -> {L.read_nat()(L.put_nat(n,t)) == L.Field{n,t} : L.Parsed<Nat>}:
  %DP.operand_value(n) : {L.read_nat()(L.put_nat(n,t)) == L.Field{_,t} : L.Parsed<Nat>}
  consume(D.UInt,Nat,x => L.Read.pure(Nat,D.uint_nat(x)),L.read_digits(L.put_digits(D.operand(n),t)),D.operand(n),t,D.uint_nat(D.operand(n)),t,
      digits_field(D.operand(n),t),{==})

def list_shape(~A: Data,~shape: Nat -> A -> Type,+depth: Nat,fuel: Nat,xs: +List<A>) -> Type:
  match fuel xs:
    case 0n _: Empty
    case 1n+p Nil{}: Unit
    case 1n+p Con{x,t}: shape(depth,x) & list_shape(~A,~shape,depth,p,t)

def list_fields(~A: Data,~shape: Nat -> A -> Type,~put: A -> S.Bytes -> S.Bytes,~read: Nat -> L.Read(A),
                ~field: @d:Nat -> @x:A -> @t:S.Bytes -> shape(d,x) -> {read(d)(put(x,t)) == L.Field{x,t} : L.Parsed<A>},
                +depth: Nat,+fuel: Nat,xs: +List<A>,+t: S.Bytes,ok: list_shape(~A,~shape,depth,fuel,xs))
    -> {L.read_list(~A,~read,fuel,depth)(L.put_list(~A,~put,xs,t)) == L.Field{xs,t} : L.Parsed<+List<A>>}:
  match fuel xs:
    case 0n ys: Empty.absurd({L.read_list(~A,~read,0n,depth)(L.put_list(~A,~put,ys,t)) == L.Field{ys,t} : L.Parsed<+List<A>>},ok)
    case 1n+p Nil{}: {==}
    case 1n+p Con{+x,+r}:
      Tuple{item,rest} = ok
      +suffix = L.put_list(~A,~put,r,t)
      consume(A,+List<A>,h => L.Read.bind(+List<A>,+List<A>,b => L.read_list(~A,~read,p,depth)(b),xs => L.Read.pure(+List<A>,h <> xs)),
        read(depth)(put(x,suffix)),x,suffix,x <> r,t,field(depth,x,suffix,item),
        consume(+List<A>,+List<A>,xs => L.Read.pure(+List<A>,x <> xs),L.read_list(~A,~read,p,depth)(suffix),r,t,x <> r,t,
            list_fields(~A,~shape,~put,~read,~field,depth,p,r,t,rest),{==}))

def aligned(bits: D.Bits) -> Type:
  match bits:
    case Nil{}: Unit
    case Con{x0,Con{x1,Con{x2,Con{x3,Con{x4,Con{x5,Con{x6,Con{x7,t}}}}}}}}: aligned(t)
    case _: Empty

def unpack_octets(b: D.Bits,ok: aligned(b)) -> {D.octet_bits(D.octets(b)) == b : D.Bits}:
  match b:
    case Nil{}: {==}
    case Con{x0,Con{x1,Con{x2,Con{x3,Con{x4,Con{x5,Con{x6,Con{x7,+t}}}}}}}}: Equal.cong(D.Bits,D.Bits,
        r => Con{x0,Con{x1,Con{x2,Con{x3,Con{x4,Con{x5,Con{x6,Con{x7,r}}}}}}}},D.octet_bits(D.octets(t)),t,unpack_octets(t,ok))
    case Con{x0,Nil{}}: Empty.absurd({D.octet_bits(D.octets(Con{x0,Nil{}})) == Con{x0,Nil{}} : D.Bits},ok)
    case Con{x0,Con{x1,Nil{}}}: Empty.absurd({D.octet_bits(D.octets(Con{x0,Con{x1,Nil{}}})) == Con{x0,Con{x1,Nil{}}} : D.Bits},ok)
    case Con{x0,Con{x1,Con{x2,Nil{}}}}: Empty.absurd({D.octet_bits(D.octets(Con{x0,Con{x1,Con{x2,Nil{}}}})) == Con{x0,
        Con{x1,Con{x2,Nil{}}}} : D.Bits},ok)
    case Con{x0,Con{x1,Con{x2,Con{x3,Nil{}}}}}: Empty.absurd({D.octet_bits(D.octets(Con{x0,Con{x1,Con{x2,Con{x3,Nil{}}}}})) == Con{x0,
        Con{x1,Con{x2,Con{x3,Nil{}}}}} : D.Bits},ok)
    case Con{x0,Con{x1,Con{x2,Con{x3,
        Con{x4,Nil{}}}}}}: Empty.absurd({D.octet_bits(D.octets(Con{x0,Con{x1,Con{x2,Con{x3,Con{x4,Nil{}}}}}})) == Con{x0,
        Con{x1,Con{x2,Con{x3,Con{x4,Nil{}}}}}} : D.Bits},ok)
    case Con{x0,Con{x1,Con{x2,Con{x3,
        Con{x4,Con{x5,Nil{}}}}}}}: Empty.absurd({D.octet_bits(D.octets(Con{x0,Con{x1,Con{x2,Con{x3,Con{x4,Con{x5,Nil{}}}}}}})) == Con{x0,
        Con{x1,Con{x2,Con{x3,Con{x4,Con{x5,Nil{}}}}}}} : D.Bits},ok)
    case Con{x0,Con{x1,Con{x2,Con{x3,
        Con{x4,Con{x5,Con{x6,Nil{}}}}}}}}: Empty.absurd({D.octet_bits(D.octets(Con{x0,
        Con{x1,Con{x2,Con{x3,Con{x4,Con{x5,Con{x6,Nil{}}}}}}}})) == Con{x0,Con{x1,Con{x2,Con{x3,Con{x4,Con{x5,Con{x6,Nil{}}}}}}}} : D.Bits},ok)

def octet_shape(d: Nat,v: Word(8n)) -> Type:
  Unit

def dag_shape(+f: Nat,+g: D.DAG) -> Type:
  DP.graph_bounds(1n+D.bit_len(DP.root(g)),g) &
    ({D.fits_width(D.operand(D.bit_len(DP.root(g))),24n) == True{} : Bool} &
    ({D.canonicalize(g) == Done{g} : DP.graph_result} &
    (aligned(D.print_bits(g)) & list_shape(~Word(8n),~octet_shape,f,f,D.print_bytes(g)))))

def dag_field(+f: Nat,+g: D.DAG,+t: S.Bytes,ok: dag_shape(f,g)) -> {L.read_dag(f)(L.put_dag(g,t)) == L.Field{g,t} : L.Parsed<D.DAG>}:
  Tuple{bounds,Tuple{width,Tuple{canon,Tuple{aligned_bits,bytes}}}} = ok
  +bits = D.print_bits(g)
  +raw = D.print_bytes(g)
  get_graph = Equal.trans(DP.graph_result,D.parse_bytes(raw),D.parse_bits(bits),Done{g},
      Equal.cong(D.Bits,DP.graph_result,x => D.parse_bits(x),D.octet_bits(raw),bits,unpack_octets(bits,aligned_bits)),
      DP.parse_bits_roundtrip(g,bounds,width,canon))
  consume(D.Bytes(),D.DAG,b => L.graph_result(D.parse_bytes(b)),L.read_list(~Word(8n),~(d => L.read_octet),f,f)(L.put_dag(g,t)),raw,t,g,t,
    list_fields(~Word(8n),~octet_shape,~L.put_octet,~(d => L.read_octet),~(d => w => t => u => octet_field(w,t)),f,f,raw,t,bytes),
    Equal.cong(DP.graph_result,L.Parsed<D.DAG>,v => L.graph_result(v)(t),D.parse_bytes(raw),Done{g},get_graph))

def mag_shape(+fuel: Nat,v: H.Mag) -> Type:
  match fuel v:
    case 0n _: Empty
    case 1n+f H.End{}: Unit
    case 1n+f H.Bit{+x0,+x1}: mag_shape(f,x1)

def mag_field(+fuel: Nat,v: H.Mag,+tail: S.Bytes,ok: mag_shape(fuel,v)) -> {L.read_mag(fuel)(L.put_mag(v,tail)) == L.Field{v,tail} : L.Parsed<H.Mag>}:
  match fuel v:
    case 0n value: Empty.absurd({L.read_mag(0n)(L.put_mag(value,tail)) == L.Field{value,tail} : L.Parsed<H.Mag>},ok)
    case 1n+f H.End{}:
      {==}
    case 1n+f H.Bit{+x0,+x1}:
      +rest1 = L.put_mag(x1,tail)
      step1 = consume(H.Mag,H.Mag,x1 => L.Read.pure(H.Mag,H.Bit{x0,x1}),L.read_mag(f)(rest1),x1,tail,H.Bit{x0,x1},tail,
        mag_field(f,x1,tail,ok),{==})
      consume(Bool,H.Mag,x0 => L.Read.bind(H.Mag,H.Mag,L.read_mag(f),x1 => L.Read.pure(H.Mag,H.Bit{x0,x1})),L.read_bool(L.put_bool(x0,rest1)),
          x0,rest1,H.Bit{x0,x1},tail,
        bool_field(x0,rest1),step1)

def rat_shape(+fuel: Nat,v: H.Rat) -> Type:
  match v:
    case H.Frac{+x0,+x1,+x2}: (mag_shape(fuel,x1) & (mag_shape(fuel,x2) & {H.valid_rat(H.rat_admit(H.Frac{x0,x1,x2})) == True{} : Bool}))
    case H.Invalid{_}: Empty

def rat_field(+fuel: Nat,v: H.Rat,+tail: S.Bytes,ok: rat_shape(fuel,v)) -> {L.read_rat(fuel)(L.put_rat(v,tail)) == L.Field{v,tail} : L.Parsed<H.Rat>}:
  match v:
    case H.Frac{+x0,+x1,+x2}:
      Tuple{h1,Tuple{h2,valid}} = ok
      +rest2 = L.put_mag(x2,tail)
      +rest1 = L.put_mag(x1,rest2)
      step2 = consume(H.Mag,H.Rat,
          x2 => L.Read.bind(H.Rat,H.Rat,L.Read.pure(H.Rat,H.Frac{x0,x1,x2}),+q => L.guard(H.Rat,H.valid_rat(H.rat_admit(q)),q)),
          L.read_mag(fuel)(rest2),x2,tail,H.Frac{x0,x1,x2},tail,
        mag_field(fuel,x2,tail,h2),
            Equal.cong(Bool,L.Parsed<H.Rat>,b => L.guard(H.Rat,b,H.Frac{x0,x1,x2})(tail),H.valid_rat(H.rat_admit(H.Frac{x0,x1,x2})),True{},valid))
      step1 = consume(H.Mag,H.Rat,
          x1 => L.Read.bind(H.Mag,H.Rat,L.read_mag(fuel),
          x2 => L.Read.bind(H.Rat,H.Rat,L.Read.pure(H.Rat,H.Frac{x0,x1,x2}),+q => L.guard(H.Rat,H.valid_rat(H.rat_admit(q)),q))),
          L.read_mag(fuel)(rest1),x1,rest2,H.Frac{x0,x1,x2},tail,
        mag_field(fuel,x1,rest2,h1),step2)
      consume(Bool,H.Rat,x0 => L.Read.bind(H.Mag,H.Rat,L.read_mag(fuel),
          x1 => L.Read.bind(H.Mag,H.Rat,L.read_mag(fuel),
          x2 => L.Read.bind(H.Rat,H.Rat,L.Read.pure(H.Rat,H.Frac{x0,x1,x2}),+q => L.guard(H.Rat,H.valid_rat(H.rat_admit(q)),q)))),
          L.read_bool(L.put_bool(x0,rest1)),x0,rest1,H.Frac{x0,x1,x2},tail,
        bool_field(x0,rest1),step1)
    case H.Invalid{e}: Empty.absurd({L.read_rat(fuel)(L.put_rat(H.Invalid{e},tail)) == L.Field{H.Invalid{e},tail} : L.Parsed<H.Rat>},ok)

def hq_shape(+fuel: Nat,v: H.HQ) -> Type:
  match v:
    case H.HQ{+x0,+x1,+x2,+x3}: (rat_shape(fuel,x0) & (rat_shape(fuel,x1) & (rat_shape(fuel,x2) & rat_shape(fuel,x3))))

def hq_field(+fuel: Nat,v: H.HQ,+tail: S.Bytes,ok: hq_shape(fuel,v)) -> {L.read_hq(fuel)(L.put_hq(v,tail)) == L.Field{v,tail} : L.Parsed<H.HQ>}:
  match v:
    case H.HQ{+x0,+x1,+x2,+x3}:
      Tuple{h0,Tuple{h1,Tuple{h2,h3}}} = ok
      +rest3 = L.put_rat(x3,tail)
      +rest2 = L.put_rat(x2,rest3)
      +rest1 = L.put_rat(x1,rest2)
      step3 = consume(H.Rat,H.HQ,x3 => L.Read.pure(H.HQ,H.HQ{x0,x1,x2,x3}),L.read_rat(fuel)(rest3),x3,tail,H.HQ{x0,x1,x2,x3},tail,
        rat_field(fuel,x3,tail,h3),{==})
      step2 = consume(H.Rat,H.HQ,x2 => L.Read.bind(H.Rat,H.HQ,L.read_rat(fuel),x3 => L.Read.pure(H.HQ,H.HQ{x0,x1,x2,x3})),
          L.read_rat(fuel)(rest2),x2,rest3,H.HQ{x0,x1,x2,x3},tail,
        rat_field(fuel,x2,rest3,h2),step3)
      step1 = consume(H.Rat,H.HQ,
          x1 => L.Read.bind(H.Rat,H.HQ,L.read_rat(fuel),
          x2 => L.Read.bind(H.Rat,H.HQ,L.read_rat(fuel),x3 => L.Read.pure(H.HQ,H.HQ{x0,x1,x2,x3}))),L.read_rat(fuel)(rest1),x1,rest2,
          H.HQ{x0,x1,x2,x3},tail,
        rat_field(fuel,x1,rest2,h1),step2)
      consume(H.Rat,H.HQ,x0 => L.Read.bind(H.Rat,H.HQ,L.read_rat(fuel),
          x1 => L.Read.bind(H.Rat,H.HQ,L.read_rat(fuel),
          x2 => L.Read.bind(H.Rat,H.HQ,L.read_rat(fuel),x3 => L.Read.pure(H.HQ,H.HQ{x0,x1,x2,x3})))),L.read_rat(fuel)(L.put_rat(x0,rest1)),x0,
          rest1,H.HQ{x0,x1,x2,x3},tail,
        rat_field(fuel,x0,rest1,h0),step1)

def ambient_shape(+fuel: Nat,v: H.Ambient) -> Type:
  match v:
    case H.Rates{+x0,+x1,+x2,+x3}: (hq_shape(fuel,x0) & (hq_shape(fuel,x1) & (hq_shape(fuel,x2) & hq_shape(fuel,x3))))

def ambient_field(+fuel: Nat,v: H.Ambient,+tail: S.Bytes,
    ok: ambient_shape(fuel,v)) -> {L.read_ambient(fuel)(L.put_ambient(v,tail)) == L.Field{v,tail} : L.Parsed<H.Ambient>}:
  match v:
    case H.Rates{+x0,+x1,+x2,+x3}:
      Tuple{h0,Tuple{h1,Tuple{h2,h3}}} = ok
      +rest3 = L.put_hq(x3,tail)
      +rest2 = L.put_hq(x2,rest3)
      +rest1 = L.put_hq(x1,rest2)
      step3 = consume(H.HQ,H.Ambient,x3 => L.Read.pure(H.Ambient,H.Rates{x0,x1,x2,x3}),L.read_hq(fuel)(rest3),x3,tail,H.Rates{x0,x1,x2,x3},tail,
        hq_field(fuel,x3,tail,h3),{==})
      step2 = consume(H.HQ,H.Ambient,x2 => L.Read.bind(H.HQ,H.Ambient,L.read_hq(fuel),x3 => L.Read.pure(H.Ambient,H.Rates{x0,x1,x2,x3})),
          L.read_hq(fuel)(rest2),x2,rest3,H.Rates{x0,x1,x2,x3},tail,
        hq_field(fuel,x2,rest3,h2),step3)
      step1 = consume(H.HQ,H.Ambient,
          x1 => L.Read.bind(H.HQ,H.Ambient,L.read_hq(fuel),
          x2 => L.Read.bind(H.HQ,H.Ambient,L.read_hq(fuel),x3 => L.Read.pure(H.Ambient,H.Rates{x0,x1,x2,x3}))),L.read_hq(fuel)(rest1),x1,rest2,
          H.Rates{x0,x1,x2,x3},tail,
        hq_field(fuel,x1,rest2,h1),step2)
      consume(H.HQ,H.Ambient,x0 => L.Read.bind(H.HQ,H.Ambient,L.read_hq(fuel),
          x1 => L.Read.bind(H.HQ,H.Ambient,L.read_hq(fuel),
          x2 => L.Read.bind(H.HQ,H.Ambient,L.read_hq(fuel),x3 => L.Read.pure(H.Ambient,H.Rates{x0,x1,x2,x3})))),
          L.read_hq(fuel)(L.put_hq(x0,rest1)),x0,rest1,H.Rates{x0,x1,x2,x3},tail,
        hq_field(fuel,x0,rest1,h0),step1)

def lanes_shape(+fuel: Nat,v: H.Lanes) -> Type:
  match fuel v:
    case 0n _: Empty
    case 1n+f H.NoLanes{}: Unit
    case 1n+f H.DataLane{+x0,+x1}: (hq_shape(f,x0) & lanes_shape(f,x1))

def lanes_field(+fuel: Nat,v: H.Lanes,+tail: S.Bytes,
    ok: lanes_shape(fuel,v)) -> {L.read_lanes(fuel)(L.put_lanes(v,tail)) == L.Field{v,tail} : L.Parsed<H.Lanes>}:
  match fuel v:
    case 0n value: Empty.absurd({L.read_lanes(0n)(L.put_lanes(value,tail)) == L.Field{value,tail} : L.Parsed<H.Lanes>},ok)
    case 1n+f H.NoLanes{}:
      {==}
    case 1n+f H.DataLane{+x0,+x1}:
      Tuple{h0,h1} = ok
      +rest1 = L.put_lanes(x1,tail)
      step1 = consume(H.Lanes,H.Lanes,x1 => L.Read.pure(H.Lanes,H.DataLane{x0,x1}),L.read_lanes(f)(rest1),x1,tail,H.DataLane{x0,x1},tail,
        lanes_field(f,x1,tail,h1),{==})
      consume(H.HQ,H.Lanes,x0 => L.Read.bind(H.Lanes,H.Lanes,L.read_lanes(f),x1 => L.Read.pure(H.Lanes,H.DataLane{x0,x1})),
          L.read_hq(f)(L.put_hq(x0,rest1)),x0,rest1,H.DataLane{x0,x1},tail,
        hq_field(f,x0,rest1,h0),step1)

def slot_shape(+fuel: Nat,v: H.Slot) -> Type:
  match v:
    case H.Vacant{+x0}: Unit
    case H.Resident{+x0,+x1,+x2,+x3,+x4}: (hq_shape(fuel,x3) & lanes_shape(fuel,x4))

def slot_field(+fuel: Nat,v: H.Slot,+tail: S.Bytes,
    ok: slot_shape(fuel,v)) -> {L.read_slot(fuel)(L.put_slot(v,tail)) == L.Field{v,tail} : L.Parsed<H.Slot>}:
  match v:
    case H.Vacant{+x0}:
      consume(U32,H.Slot,x0 => L.Read.pure(H.Slot,H.Vacant{x0}),L.read_u32(S.be32(x0,tail)),x0,tail,H.Vacant{x0},tail,
        u32_field(x0,tail),{==})
    case H.Resident{+x0,+x1,+x2,+x3,+x4}:
      Tuple{h3,h4} = ok
      +rest4 = L.put_lanes(x4,tail)
      +rest3 = L.put_hq(x3,rest4)
      +rest2 = S.be32(x2,rest3)
      +rest1 = S.be32(x1,rest2)
      step4 = consume(H.Lanes,H.Slot,x4 => L.Read.pure(H.Slot,H.Resident{x0,x1,x2,x3,x4}),L.read_lanes(fuel)(rest4),x4,tail,
          H.Resident{x0,x1,x2,x3,x4},tail,
        lanes_field(fuel,x4,tail,h4),{==})
      step3 = consume(H.HQ,H.Slot,x3 => L.Read.bind(H.Lanes,H.Slot,L.read_lanes(fuel),x4 => L.Read.pure(H.Slot,H.Resident{x0,x1,x2,x3,x4})),
          L.read_hq(fuel)(rest3),x3,rest4,H.Resident{x0,x1,x2,x3,x4},tail,
        hq_field(fuel,x3,rest4,h3),step4)
      step2 = consume(U32,H.Slot,
          x2 => L.Read.bind(H.HQ,H.Slot,L.read_hq(fuel),
          x3 => L.Read.bind(H.Lanes,H.Slot,L.read_lanes(fuel),x4 => L.Read.pure(H.Slot,H.Resident{x0,x1,x2,x3,x4}))),L.read_u32(rest2),x2,rest3,
          H.Resident{x0,x1,x2,x3,x4},tail,
        u32_field(x2,rest3),step3)
      step1 = consume(U32,H.Slot,
          x1 => L.Read.bind(U32,H.Slot,L.read_u32,
          x2 => L.Read.bind(H.HQ,H.Slot,L.read_hq(fuel),
          x3 => L.Read.bind(H.Lanes,H.Slot,L.read_lanes(fuel),x4 => L.Read.pure(H.Slot,H.Resident{x0,x1,x2,x3,x4})))),L.read_u32(rest1),x1,
          rest2,H.Resident{x0,x1,x2,x3,x4},tail,
        u32_field(x1,rest2),step2)
      consume(U32,H.Slot,x0 => L.Read.bind(U32,H.Slot,L.read_u32,
          x1 => L.Read.bind(U32,H.Slot,L.read_u32,
          x2 => L.Read.bind(H.HQ,H.Slot,L.read_hq(fuel),
          x3 => L.Read.bind(H.Lanes,H.Slot,L.read_lanes(fuel),x4 => L.Read.pure(H.Slot,H.Resident{x0,x1,x2,x3,x4}))))),
          L.read_u32(S.be32(x0,rest1)),x0,rest1,H.Resident{x0,x1,x2,x3,x4},tail,
        u32_field(x0,rest1),step1)

def roles_shape(+fuel: Nat,v: H.Pool<H.Ambient>) -> Type:
  match fuel v:
    case 0n _: Empty
    case 1n+f H.Unused{}: Unit
    case 1n+f H.Tip{+x0}: ambient_shape(f,x0)
    case 1n+f H.Branch{+x0,+x1}: (roles_shape(f,x0) & roles_shape(f,x1))

def roles_field(+fuel: Nat,v: H.Pool<H.Ambient>,+tail: S.Bytes,
    ok: roles_shape(fuel,v)) -> {L.read_roles(fuel)(L.put_roles(v,tail)) == L.Field{v,tail} : L.Parsed<H.Pool<H.Ambient>>}:
  match fuel v:
    case 0n value: Empty.absurd({L.read_roles(0n)(L.put_roles(value,tail)) == L.Field{value,tail} : L.Parsed<H.Pool<H.Ambient>>},ok)
    case 1n+f H.Unused{}:
      {==}
    case 1n+f H.Tip{+x0}:
      consume(H.Ambient,H.Pool<H.Ambient>,x0 => L.Read.pure(H.Pool<H.Ambient>,H.Tip{x0}),L.read_ambient(f)(L.put_ambient(x0,tail)),x0,tail,
          H.Tip{x0},tail,
        ambient_field(f,x0,tail,ok),{==})
    case 1n+f H.Branch{+x0,+x1}:
      Tuple{h0,h1} = ok
      +rest1 = L.put_roles(x1,tail)
      step1 = consume(H.Pool<H.Ambient>,H.Pool<H.Ambient>,x1 => L.Read.pure(H.Pool<H.Ambient>,H.Branch{x0,x1}),L.read_roles(f)(rest1),x1,tail,
          H.Branch{x0,x1},tail,
        roles_field(f,x1,tail,h1),{==})
      consume(H.Pool<H.Ambient>,H.Pool<H.Ambient>,
          x0 => L.Read.bind(H.Pool<H.Ambient>,H.Pool<H.Ambient>,L.read_roles(f),x1 => L.Read.pure(H.Pool<H.Ambient>,H.Branch{x0,x1})),
          L.read_roles(f)(L.put_roles(x0,rest1)),x0,rest1,H.Branch{x0,x1},tail,
        roles_field(f,x0,rest1,h0),step1)

def slots_shape(+fuel: Nat,v: H.Pool<H.Slot>) -> Type:
  match fuel v:
    case 0n _: Empty
    case 1n+f H.Unused{}: Unit
    case 1n+f H.Tip{+x0}: slot_shape(f,x0)
    case 1n+f H.Branch{+x0,+x1}: (slots_shape(f,x0) & slots_shape(f,x1))

def slots_field(+fuel: Nat,v: H.Pool<H.Slot>,+tail: S.Bytes,
    ok: slots_shape(fuel,v)) -> {L.read_slots(fuel)(L.put_slots(v,tail)) == L.Field{v,tail} : L.Parsed<H.Pool<H.Slot>>}:
  match fuel v:
    case 0n value: Empty.absurd({L.read_slots(0n)(L.put_slots(value,tail)) == L.Field{value,tail} : L.Parsed<H.Pool<H.Slot>>},ok)
    case 1n+f H.Unused{}:
      {==}
    case 1n+f H.Tip{+x0}:
      consume(H.Slot,H.Pool<H.Slot>,x0 => L.Read.pure(H.Pool<H.Slot>,H.Tip{x0}),L.read_slot(f)(L.put_slot(x0,tail)),x0,tail,H.Tip{x0},tail,
        slot_field(f,x0,tail,ok),{==})
    case 1n+f H.Branch{+x0,+x1}:
      Tuple{h0,h1} = ok
      +rest1 = L.put_slots(x1,tail)
      step1 = consume(H.Pool<H.Slot>,H.Pool<H.Slot>,x1 => L.Read.pure(H.Pool<H.Slot>,H.Branch{x0,x1}),L.read_slots(f)(rest1),x1,tail,
          H.Branch{x0,x1},tail,
        slots_field(f,x1,tail,h1),{==})
      consume(H.Pool<H.Slot>,H.Pool<H.Slot>,
          x0 => L.Read.bind(H.Pool<H.Slot>,H.Pool<H.Slot>,L.read_slots(f),x1 => L.Read.pure(H.Pool<H.Slot>,H.Branch{x0,x1})),
          L.read_slots(f)(L.put_slots(x0,rest1)),x0,rest1,H.Branch{x0,x1},tail,
        slots_field(f,x0,rest1,h0),step1)

def group_shape(+fuel: Nat,v: H.FeatureGroup) -> Type:
  match v:
    case H.PredictionEnergy{}: Unit
    case H.ResidualEnergy{}: Unit
    case H.SurpriseDot{}: Unit
    case H.PredictionBinding{}: Unit
    case H.ResidualBinding{}: Unit
    case H.BindingEnergy{}: Unit

def group_field(+fuel: Nat,v: H.FeatureGroup,+tail: S.Bytes,
    ok: group_shape(fuel,v)) -> {L.read_group(fuel)(L.put_group(v,tail)) == L.Field{v,tail} : L.Parsed<H.FeatureGroup>}:
  match v:
    case H.PredictionEnergy{}:
      {==}
    case H.ResidualEnergy{}:
      {==}
    case H.SurpriseDot{}:
      {==}
    case H.PredictionBinding{}:
      {==}
    case H.ResidualBinding{}:
      {==}
    case H.BindingEnergy{}:
      {==}

def ports_shape(+fuel: Nat,v: H.Ports) -> Type:
  match v:
    case H.NoPorts{}: Unit
    case H.OnePort{+x0}: Unit
    case H.TwoPorts{+x0,+x1}: Unit
    case H.ThreePorts{+x0,+x1,+x2}: Unit
    case H.FourPorts{+x0,+x1,+x2,+x3}: Unit

def ports_field(+fuel: Nat,v: H.Ports,+tail: S.Bytes,
    ok: ports_shape(fuel,v)) -> {L.read_ports(fuel)(L.put_ports(v,tail)) == L.Field{v,tail} : L.Parsed<H.Ports>}:
  match v:
    case H.NoPorts{}:
      {==}
    case H.OnePort{+x0}:
      consume(U32,H.Ports,x0 => L.Read.pure(H.Ports,H.OnePort{x0}),L.read_u32(S.be32(x0,tail)),x0,tail,H.OnePort{x0},tail,
        u32_field(x0,tail),{==})
    case H.TwoPorts{+x0,+x1}:
      +rest1 = S.be32(x1,tail)
      step1 = consume(U32,H.Ports,x1 => L.Read.pure(H.Ports,H.TwoPorts{x0,x1}),L.read_u32(rest1),x1,tail,H.TwoPorts{x0,x1},tail,
        u32_field(x1,tail),{==})
      consume(U32,H.Ports,x0 => L.Read.bind(U32,H.Ports,L.read_u32,x1 => L.Read.pure(H.Ports,H.TwoPorts{x0,x1})),L.read_u32(S.be32(x0,rest1)),
          x0,rest1,H.TwoPorts{x0,x1},tail,
        u32_field(x0,rest1),step1)
    case H.ThreePorts{+x0,+x1,+x2}:
      +rest2 = S.be32(x2,tail)
      +rest1 = S.be32(x1,rest2)
      step2 = consume(U32,H.Ports,x2 => L.Read.pure(H.Ports,H.ThreePorts{x0,x1,x2}),L.read_u32(rest2),x2,tail,H.ThreePorts{x0,x1,x2},tail,
        u32_field(x2,tail),{==})
      step1 = consume(U32,H.Ports,x1 => L.Read.bind(U32,H.Ports,L.read_u32,x2 => L.Read.pure(H.Ports,H.ThreePorts{x0,x1,x2})),L.read_u32(rest1),
          x1,rest2,H.ThreePorts{x0,x1,x2},tail,
        u32_field(x1,rest2),step2)
      consume(U32,H.Ports,x0 => L.Read.bind(U32,H.Ports,L.read_u32,
          x1 => L.Read.bind(U32,H.Ports,L.read_u32,x2 => L.Read.pure(H.Ports,H.ThreePorts{x0,x1,x2}))),L.read_u32(S.be32(x0,rest1)),x0,rest1,
          H.ThreePorts{x0,x1,x2},tail,
        u32_field(x0,rest1),step1)
    case H.FourPorts{+x0,+x1,+x2,+x3}:
      +rest3 = S.be32(x3,tail)
      +rest2 = S.be32(x2,rest3)
      +rest1 = S.be32(x1,rest2)
      step3 = consume(U32,H.Ports,x3 => L.Read.pure(H.Ports,H.FourPorts{x0,x1,x2,x3}),L.read_u32(rest3),x3,tail,H.FourPorts{x0,x1,x2,x3},tail,
        u32_field(x3,tail),{==})
      step2 = consume(U32,H.Ports,x2 => L.Read.bind(U32,H.Ports,L.read_u32,x3 => L.Read.pure(H.Ports,H.FourPorts{x0,x1,x2,x3})),
          L.read_u32(rest2),x2,rest3,H.FourPorts{x0,x1,x2,x3},tail,
        u32_field(x2,rest3),step3)
      step1 = consume(U32,H.Ports,
          x1 => L.Read.bind(U32,H.Ports,L.read_u32,
          x2 => L.Read.bind(U32,H.Ports,L.read_u32,x3 => L.Read.pure(H.Ports,H.FourPorts{x0,x1,x2,x3}))),L.read_u32(rest1),x1,rest2,
          H.FourPorts{x0,x1,x2,x3},tail,
        u32_field(x1,rest2),step2)
      consume(U32,H.Ports,x0 => L.Read.bind(U32,H.Ports,L.read_u32,
          x1 => L.Read.bind(U32,H.Ports,L.read_u32,
          x2 => L.Read.bind(U32,H.Ports,L.read_u32,x3 => L.Read.pure(H.Ports,H.FourPorts{x0,x1,x2,x3})))),L.read_u32(S.be32(x0,rest1)),x0,rest1,
          H.FourPorts{x0,x1,x2,x3},tail,
        u32_field(x0,rest1),step1)

def tree_shape(+fuel: Nat,v: H.RouteTree) -> Type:
  match fuel v:
    case 0n _: Empty
    case 1n+f H.Leaf{+x0}: ports_shape(f,x0)
    case 1n+f H.Test{+x0,+x1,+x2,+x3,+x4}: (group_shape(f,x0) & (hq_shape(f,x1) & (rat_shape(f,x2) & (tree_shape(f,x3) & tree_shape(f,x4)))))

def tree_field(+fuel: Nat,v: H.RouteTree,+tail: S.Bytes,
    ok: tree_shape(fuel,v)) -> {L.read_tree(fuel)(L.put_tree(v,tail)) == L.Field{v,tail} : L.Parsed<H.RouteTree>}:
  match fuel v:
    case 0n value: Empty.absurd({L.read_tree(0n)(L.put_tree(value,tail)) == L.Field{value,tail} : L.Parsed<H.RouteTree>},ok)
    case 1n+f H.Leaf{+x0}:
      consume(H.Ports,H.RouteTree,x0 => L.Read.pure(H.RouteTree,H.Leaf{x0}),L.read_ports(f)(L.put_ports(x0,tail)),x0,tail,H.Leaf{x0},tail,
        ports_field(f,x0,tail,ok),{==})
    case 1n+f H.Test{+x0,+x1,+x2,+x3,+x4}:
      Tuple{h0,Tuple{h1,Tuple{h2,Tuple{h3,h4}}}} = ok
      +rest4 = L.put_tree(x4,tail)
      +rest3 = L.put_tree(x3,rest4)
      +rest2 = L.put_rat(x2,rest3)
      +rest1 = L.put_hq(x1,rest2)
      step4 = consume(H.RouteTree,H.RouteTree,x4 => L.Read.pure(H.RouteTree,H.Test{x0,x1,x2,x3,x4}),L.read_tree(f)(rest4),x4,tail,
          H.Test{x0,x1,x2,x3,x4},tail,
        tree_field(f,x4,tail,h4),{==})
      step3 = consume(H.RouteTree,H.RouteTree,
          x3 => L.Read.bind(H.RouteTree,H.RouteTree,L.read_tree(f),x4 => L.Read.pure(H.RouteTree,H.Test{x0,x1,x2,x3,x4})),L.read_tree(f)(rest3),
          x3,rest4,H.Test{x0,x1,x2,x3,x4},tail,
        tree_field(f,x3,rest4,h3),step4)
      step2 = consume(H.Rat,H.RouteTree,
          x2 => L.Read.bind(H.RouteTree,H.RouteTree,L.read_tree(f),
          x3 => L.Read.bind(H.RouteTree,H.RouteTree,L.read_tree(f),x4 => L.Read.pure(H.RouteTree,H.Test{x0,x1,x2,x3,x4}))),L.read_rat(f)(rest2),
          x2,rest3,H.Test{x0,x1,x2,x3,x4},tail,
        rat_field(f,x2,rest3,h2),step3)
      step1 = consume(H.HQ,H.RouteTree,
          x1 => L.Read.bind(H.Rat,H.RouteTree,L.read_rat(f),
          x2 => L.Read.bind(H.RouteTree,H.RouteTree,L.read_tree(f),
          x3 => L.Read.bind(H.RouteTree,H.RouteTree,L.read_tree(f),x4 => L.Read.pure(H.RouteTree,H.Test{x0,x1,x2,x3,x4})))),L.read_hq(f)(rest1),
          x1,rest2,H.Test{x0,x1,x2,x3,x4},tail,
        hq_field(f,x1,rest2,h1),step2)
      consume(H.FeatureGroup,H.RouteTree,
          x0 => L.Read.bind(H.HQ,H.RouteTree,L.read_hq(f),
          x1 => L.Read.bind(H.Rat,H.RouteTree,L.read_rat(f),
          x2 => L.Read.bind(H.RouteTree,H.RouteTree,L.read_tree(f),
          x3 => L.Read.bind(H.RouteTree,H.RouteTree,L.read_tree(f),x4 => L.Read.pure(H.RouteTree,H.Test{x0,x1,x2,x3,x4}))))),
          L.read_group(f)(L.put_group(x0,rest1)),x0,rest1,H.Test{x0,x1,x2,x3,x4},tail,
        group_field(f,x0,rest1,h0),step1)

def bank_shape(+fuel: Nat,v: H.HQBank) -> Type:
  match v:
    case H.Bank{+x0,+x1,+x2}: (roles_shape(fuel,x0) & (slots_shape(fuel,x1) & tree_shape(fuel,x2)))

def bank_field(+fuel: Nat,v: H.HQBank,+tail: S.Bytes,
    ok: bank_shape(fuel,v)) -> {L.read_bank(fuel)(L.put_bank(v,tail)) == L.Field{v,tail} : L.Parsed<H.HQBank>}:
  match v:
    case H.Bank{+x0,+x1,+x2}:
      Tuple{h0,Tuple{h1,h2}} = ok
      +rest2 = L.put_tree(x2,tail)
      +rest1 = L.put_slots(x1,rest2)
      step2 = consume(H.RouteTree,H.HQBank,x2 => L.Read.pure(H.HQBank,H.Bank{x0,x1,x2}),L.read_tree(fuel)(rest2),x2,tail,H.Bank{x0,x1,x2},tail,
        tree_field(fuel,x2,tail,h2),{==})
      step1 = consume(H.Pool<H.Slot>,H.HQBank,
          x1 => L.Read.bind(H.RouteTree,H.HQBank,L.read_tree(fuel),x2 => L.Read.pure(H.HQBank,H.Bank{x0,x1,x2})),L.read_slots(fuel)(rest1),x1,
          rest2,H.Bank{x0,x1,x2},tail,
        slots_field(fuel,x1,rest2,h1),step2)
      consume(H.Pool<H.Ambient>,H.HQBank,
          x0 => L.Read.bind(H.Pool<H.Slot>,H.HQBank,L.read_slots(fuel),
          x1 => L.Read.bind(H.RouteTree,H.HQBank,L.read_tree(fuel),x2 => L.Read.pure(H.HQBank,H.Bank{x0,x1,x2}))),
          L.read_roles(fuel)(L.put_roles(x0,rest1)),x0,rest1,H.Bank{x0,x1,x2},tail,
        roles_field(fuel,x0,rest1,h0),step1)

def supplier_shape(+fuel: Nat,v: R.Supplier) -> Type:
  match v:
    case R.Supplier{+x0,+x1,+x2}: Unit

def supplier_field(+fuel: Nat,v: R.Supplier,+tail: S.Bytes,
    ok: supplier_shape(fuel,v)) -> {L.read_supplier(fuel)(L.put_supplier(v,tail)) == L.Field{v,tail} : L.Parsed<R.Supplier>}:
  match v:
    case R.Supplier{+x0,+x1,+x2}:
      +rest2 = L.put_bool(x2,tail)
      +rest1 = L.put_nat(x1,rest2)
      step2 = consume(Bool,R.Supplier,x2 => L.Read.pure(R.Supplier,R.Supplier{x0,x1,x2}),L.read_bool(rest2),x2,tail,R.Supplier{x0,x1,x2},tail,
        bool_field(x2,tail),{==})
      step1 = consume(Nat,R.Supplier,x1 => L.Read.bind(Bool,R.Supplier,L.read_bool,x2 => L.Read.pure(R.Supplier,R.Supplier{x0,x1,x2})),
          L.read_nat()(rest1),x1,rest2,R.Supplier{x0,x1,x2},tail,
        nat_field(x1,rest2),step2)
      consume(Nat,R.Supplier,x0 => L.Read.bind(Nat,R.Supplier,L.read_nat(),
          x1 => L.Read.bind(Bool,R.Supplier,L.read_bool,x2 => L.Read.pure(R.Supplier,R.Supplier{x0,x1,x2}))),L.read_nat()(L.put_nat(x0,rest1)),
          x0,rest1,R.Supplier{x0,x1,x2},tail,
        nat_field(x0,rest1),step1)

def shape_shape(+fuel: Nat,v: R.ShapeClass) -> Type:
  match v:
    case R.ShapeClass{+x0,+x1,+x2}: Unit

def shape_field(+fuel: Nat,v: R.ShapeClass,+tail: S.Bytes,
    ok: shape_shape(fuel,v)) -> {L.read_shape(fuel)(L.put_shape(v,tail)) == L.Field{v,tail} : L.Parsed<R.ShapeClass>}:
  match v:
    case R.ShapeClass{+x0,+x1,+x2}:
      +rest2 = S.be32(x2,tail)
      +rest1 = S.be32(x1,rest2)
      step2 = consume(U32,R.ShapeClass,x2 => L.Read.pure(R.ShapeClass,R.ShapeClass{x0,x1,x2}),L.read_u32(rest2),x2,tail,R.ShapeClass{x0,x1,x2},tail,
        u32_field(x2,tail),{==})
      step1 = consume(U32,R.ShapeClass,x1 => L.Read.bind(U32,R.ShapeClass,L.read_u32,x2 => L.Read.pure(R.ShapeClass,R.ShapeClass{x0,x1,x2})),
          L.read_u32(rest1),x1,rest2,R.ShapeClass{x0,x1,x2},tail,
        u32_field(x1,rest2),step2)
      consume(U32,R.ShapeClass,x0 => L.Read.bind(U32,R.ShapeClass,L.read_u32,
          x1 => L.Read.bind(U32,R.ShapeClass,L.read_u32,x2 => L.Read.pure(R.ShapeClass,R.ShapeClass{x0,x1,x2}))),L.read_u32(S.be32(x0,rest1)),
          x0,rest1,R.ShapeClass{x0,x1,x2},tail,
        u32_field(x0,rest1),step1)

def market_shape(+fuel: Nat,v: R.DeviceMarket) -> Type:
  match v:
    case R.DeviceMarket{+x0,+x1,+x2}: (shape_shape(fuel,x0) & (supplier_shape(fuel,x1) & supplier_shape(fuel,x2)))

def market_field(+fuel: Nat,v: R.DeviceMarket,+tail: S.Bytes,
    ok: market_shape(fuel,v)) -> {L.read_market(fuel)(L.put_market(v,tail)) == L.Field{v,tail} : L.Parsed<R.DeviceMarket>}:
  match v:
    case R.DeviceMarket{+x0,+x1,+x2}:
      Tuple{h0,Tuple{h1,h2}} = ok
      +rest2 = L.put_supplier(x2,tail)
      +rest1 = L.put_supplier(x1,rest2)
      step2 = consume(R.Supplier,R.DeviceMarket,x2 => L.Read.pure(R.DeviceMarket,R.DeviceMarket{x0,x1,x2}),L.read_supplier(fuel)(rest2),x2,tail,
          R.DeviceMarket{x0,x1,x2},tail,
        supplier_field(fuel,x2,tail,h2),{==})
      step1 = consume(R.Supplier,R.DeviceMarket,
          x1 => L.Read.bind(R.Supplier,R.DeviceMarket,L.read_supplier(fuel),x2 => L.Read.pure(R.DeviceMarket,R.DeviceMarket{x0,x1,x2})),
          L.read_supplier(fuel)(rest1),x1,rest2,R.DeviceMarket{x0,x1,x2},tail,
        supplier_field(fuel,x1,rest2,h1),step2)
      consume(R.ShapeClass,R.DeviceMarket,
          x0 => L.Read.bind(R.Supplier,R.DeviceMarket,L.read_supplier(fuel),
          x1 => L.Read.bind(R.Supplier,R.DeviceMarket,L.read_supplier(fuel),x2 => L.Read.pure(R.DeviceMarket,R.DeviceMarket{x0,x1,x2}))),
          L.read_shape(fuel)(L.put_shape(x0,rest1)),x0,rest1,R.DeviceMarket{x0,x1,x2},tail,
        shape_field(fuel,x0,rest1,h0),step1)

def account_shape(+fuel: Nat,v: E.Account) -> Type:
  match v:
    case E.Account{+x0,+x1}: Unit

def account_field(+fuel: Nat,v: E.Account,+tail: S.Bytes,
    ok: account_shape(fuel,v)) -> {L.read_account(fuel)(L.put_account(v,tail)) == L.Field{v,tail} : L.Parsed<E.Account>}:
  match v:
    case E.Account{+x0,+x1}:
      +rest1 = L.put_nat(x1,tail)
      step1 = consume(Nat,E.Account,x1 => L.Read.pure(E.Account,E.Account{x0,x1}),L.read_nat()(rest1),x1,tail,E.Account{x0,x1},tail,
        nat_field(x1,tail),{==})
      consume(U32,E.Account,x0 => L.Read.bind(Nat,E.Account,L.read_nat(),x1 => L.Read.pure(E.Account,E.Account{x0,x1})),
          L.read_u32(S.be32(x0,rest1)),x0,rest1,E.Account{x0,x1},tail,
        u32_field(x0,rest1),step1)

def vote_tree_shape(+fuel: Nat,v: E.VoteTree) -> Type:
  match fuel v:
    case 0n _: Empty
    case 1n+f E.Vacant{}: Unit
    case 1n+f E.Votes{+x0,+x1,+x2}: (vote_tree_shape(f,x1) & vote_tree_shape(f,x2))

def vote_tree_field(+fuel: Nat,v: E.VoteTree,+tail: S.Bytes,
    ok: vote_tree_shape(fuel,v)) -> {L.read_vote_tree(fuel)(L.put_vote_tree(v,tail)) == L.Field{v,tail} : L.Parsed<E.VoteTree>}:
  match fuel v:
    case 0n value: Empty.absurd({L.read_vote_tree(0n)(L.put_vote_tree(value,tail)) == L.Field{value,tail} : L.Parsed<E.VoteTree>},ok)
    case 1n+f E.Vacant{}:
      {==}
    case 1n+f E.Votes{+x0,+x1,+x2}:
      Tuple{h1,h2} = ok
      +rest2 = L.put_vote_tree(x2,tail)
      +rest1 = L.put_vote_tree(x1,rest2)
      step2 = consume(E.VoteTree,E.VoteTree,x2 => L.Read.pure(E.VoteTree,E.Votes{x0,x1,x2}),L.read_vote_tree(f)(rest2),x2,tail,E.Votes{x0,x1,x2},tail,
        vote_tree_field(f,x2,tail,h2),{==})
      step1 = consume(E.VoteTree,E.VoteTree,
          x1 => L.Read.bind(E.VoteTree,E.VoteTree,L.read_vote_tree(f),x2 => L.Read.pure(E.VoteTree,E.Votes{x0,x1,x2})),
          L.read_vote_tree(f)(rest1),x1,rest2,E.Votes{x0,x1,x2},tail,
        vote_tree_field(f,x1,rest2,h1),step2)
      consume(U32,E.VoteTree,x0 => L.Read.bind(E.VoteTree,E.VoteTree,L.read_vote_tree(f),
          x1 => L.Read.bind(E.VoteTree,E.VoteTree,L.read_vote_tree(f),x2 => L.Read.pure(E.VoteTree,E.Votes{x0,x1,x2}))),
          L.read_u32(S.be32(x0,rest1)),x0,rest1,E.Votes{x0,x1,x2},tail,
        u32_field(x0,rest1),step1)

def forecast_shape(+fuel: Nat,v: E.Forecast) -> Type:
  match v:
    case E.Uniform{}: Unit
    case E.Sparse{+x0,+x1}: vote_tree_shape(fuel,x1)
    case E.Exact{+x0,+x1}: vote_tree_shape(fuel,x1)

def forecast_field(+fuel: Nat,v: E.Forecast,+tail: S.Bytes,
    ok: forecast_shape(fuel,v)) -> {L.read_forecast(fuel)(L.put_forecast(v,tail)) == L.Field{v,tail} : L.Parsed<E.Forecast>}:
  match v:
    case E.Uniform{}:
      {==}
    case E.Sparse{+x0,+x1}:
      +rest1 = L.put_vote_tree(x1,tail)
      step1 = consume(E.VoteTree,E.Forecast,x1 => L.Read.pure(E.Forecast,E.Sparse{x0,x1}),L.read_vote_tree(fuel)(rest1),x1,tail,E.Sparse{x0,x1},tail,
        vote_tree_field(fuel,x1,tail,ok),{==})
      consume(U32,E.Forecast,x0 => L.Read.bind(E.VoteTree,E.Forecast,L.read_vote_tree(fuel),x1 => L.Read.pure(E.Forecast,E.Sparse{x0,x1})),
          L.read_u32(S.be32(x0,rest1)),x0,rest1,E.Sparse{x0,x1},tail,
        u32_field(x0,rest1),step1)
    case E.Exact{+x0,+x1}:
      +rest1 = L.put_vote_tree(x1,tail)
      step1 = consume(E.VoteTree,E.Forecast,x1 => L.Read.pure(E.Forecast,E.Exact{x0,x1}),L.read_vote_tree(fuel)(rest1),x1,tail,E.Exact{x0,x1},tail,
        vote_tree_field(fuel,x1,tail,ok),{==})
      consume(U32,E.Forecast,x0 => L.Read.bind(E.VoteTree,E.Forecast,L.read_vote_tree(fuel),x1 => L.Read.pure(E.Forecast,E.Exact{x0,x1})),
          L.read_u32(S.be32(x0,rest1)),x0,rest1,E.Exact{x0,x1},tail,
        u32_field(x0,rest1),step1)

def claim_shape(+fuel: Nat,v: +Maybe<U32>) -> Type:
  match v:
    case None{}: Unit
    case Some{+x0}: Unit

def claim_field(+fuel: Nat,v: +Maybe<U32>,+tail: S.Bytes,
    ok: claim_shape(fuel,v)) -> {L.read_claim(fuel)(L.put_claim(v,tail)) == L.Field{v,tail} : L.Parsed<+Maybe<U32>>}:
  match v:
    case None{}:
      {==}
    case Some{+x0}:
      consume(U32,+Maybe<U32>,x0 => L.Read.pure(+Maybe<U32>,Some{x0}),L.read_u32(S.be32(x0,tail)),x0,tail,Some{x0},tail,
        u32_field(x0,tail),{==})

def score_shape(+fuel: Nat,v: E.Score) -> Type:
  match v:
    case E.Nonnegative{+x0}: Unit
    case E.Negative{+x0}: Unit

def score_field(+fuel: Nat,v: E.Score,+tail: S.Bytes,
    ok: score_shape(fuel,v)) -> {L.read_score(fuel)(L.put_score(v,tail)) == L.Field{v,tail} : L.Parsed<E.Score>}:
  match v:
    case E.Nonnegative{+x0}:
      consume(Nat,E.Score,x0 => L.Read.pure(E.Score,E.Nonnegative{x0}),L.read_nat()(L.put_nat(x0,tail)),x0,tail,E.Nonnegative{x0},tail,
        nat_field(x0,tail),{==})
    case E.Negative{+x0}:
      consume(Nat,E.Score,x0 => L.Read.pure(E.Score,E.Negative{x0}),L.read_nat()(L.put_nat(x0,tail)),x0,tail,E.Negative{x0},tail,
        nat_field(x0,tail),{==})

def offer_shape(+fuel: Nat,v: E.Offer) -> Type:
  match v:
    case E.Offer{+x0,+x1,+x2,+x3,+x4,+x5,+x6}: (forecast_shape(fuel,x1) & (claim_shape(fuel,x3) & score_shape(fuel,x6)))

def offer_field(+fuel: Nat,v: E.Offer,+tail: S.Bytes,
    ok: offer_shape(fuel,v)) -> {L.read_offer(fuel)(L.put_offer(v,tail)) == L.Field{v,tail} : L.Parsed<E.Offer>}:
  match v:
    case E.Offer{+x0,+x1,+x2,+x3,+x4,+x5,+x6}:
      Tuple{h1,Tuple{h3,h6}} = ok
      +rest6 = L.put_score(x6,tail)
      +rest5 = L.put_nat(x5,rest6)
      +rest4 = L.put_nat(x4,rest5)
      +rest3 = L.put_claim(x3,rest4)
      +rest2 = L.put_nat(x2,rest3)
      +rest1 = L.put_forecast(x1,rest2)
      step6 = consume(E.Score,E.Offer,x6 => L.Read.pure(E.Offer,E.Offer{x0,x1,x2,x3,x4,x5,x6}),L.read_score(fuel)(rest6),x6,tail,
          E.Offer{x0,x1,x2,x3,x4,x5,x6},tail,
        score_field(fuel,x6,tail,h6),{==})
      step5 = consume(Nat,E.Offer,
          x5 => L.Read.bind(E.Score,E.Offer,L.read_score(fuel),x6 => L.Read.pure(E.Offer,E.Offer{x0,x1,x2,x3,x4,x5,x6})),L.read_nat()(rest5),x5,
          rest6,E.Offer{x0,x1,x2,x3,x4,x5,x6},tail,
        nat_field(x5,rest6),step6)
      step4 = consume(Nat,E.Offer,
          x4 => L.Read.bind(Nat,E.Offer,L.read_nat(),
          x5 => L.Read.bind(E.Score,E.Offer,L.read_score(fuel),x6 => L.Read.pure(E.Offer,E.Offer{x0,x1,x2,x3,x4,x5,x6}))),L.read_nat()(rest4),
          x4,rest5,E.Offer{x0,x1,x2,x3,x4,x5,x6},tail,
        nat_field(x4,rest5),step5)
      step3 = consume(+Maybe<U32>,E.Offer,
          x3 => L.Read.bind(Nat,E.Offer,L.read_nat(),
          x4 => L.Read.bind(Nat,E.Offer,L.read_nat(),
          x5 => L.Read.bind(E.Score,E.Offer,L.read_score(fuel),x6 => L.Read.pure(E.Offer,E.Offer{x0,x1,x2,x3,x4,x5,x6})))),
          L.read_claim(fuel)(rest3),x3,rest4,E.Offer{x0,x1,x2,x3,x4,x5,x6},tail,
        claim_field(fuel,x3,rest4,h3),step4)
      step2 = consume(Nat,E.Offer,
          x2 => L.Read.bind(+Maybe<U32>,E.Offer,L.read_claim(fuel),
          x3 => L.Read.bind(Nat,E.Offer,L.read_nat(),
          x4 => L.Read.bind(Nat,E.Offer,L.read_nat(),
          x5 => L.Read.bind(E.Score,E.Offer,L.read_score(fuel),x6 => L.Read.pure(E.Offer,E.Offer{x0,x1,x2,x3,x4,x5,x6}))))),L.read_nat()(rest2),
          x2,rest3,E.Offer{x0,x1,x2,x3,x4,x5,x6},tail,
        nat_field(x2,rest3),step3)
      step1 = consume(E.Forecast,E.Offer,
          x1 => L.Read.bind(Nat,E.Offer,L.read_nat(),
          x2 => L.Read.bind(+Maybe<U32>,E.Offer,L.read_claim(fuel),
          x3 => L.Read.bind(Nat,E.Offer,L.read_nat(),
          x4 => L.Read.bind(Nat,E.Offer,L.read_nat(),
          x5 => L.Read.bind(E.Score,E.Offer,L.read_score(fuel),x6 => L.Read.pure(E.Offer,E.Offer{x0,x1,x2,x3,x4,x5,x6})))))),
          L.read_forecast(fuel)(rest1),x1,rest2,E.Offer{x0,x1,x2,x3,x4,x5,x6},tail,
        forecast_field(fuel,x1,rest2,h1),step2)
      consume(U32,E.Offer,x0 => L.Read.bind(E.Forecast,E.Offer,L.read_forecast(fuel),
          x1 => L.Read.bind(Nat,E.Offer,L.read_nat(),
          x2 => L.Read.bind(+Maybe<U32>,E.Offer,L.read_claim(fuel),
          x3 => L.Read.bind(Nat,E.Offer,L.read_nat(),
          x4 => L.Read.bind(Nat,E.Offer,L.read_nat(),
          x5 => L.Read.bind(E.Score,E.Offer,L.read_score(fuel),x6 => L.Read.pure(E.Offer,E.Offer{x0,x1,x2,x3,x4,x5,x6}))))))),
          L.read_u32(S.be32(x0,rest1)),x0,rest1,E.Offer{x0,x1,x2,x3,x4,x5,x6},tail,
        u32_field(x0,rest1),step1)

def pending_shape(+fuel: Nat,v: E.Pending) -> Type:
  match v:
    case E.Idle{}: Unit
    case E.Reserved{+x0,+x1}: offer_shape(fuel,x1)

def pending_field(+fuel: Nat,v: E.Pending,+tail: S.Bytes,
    ok: pending_shape(fuel,v)) -> {L.read_pending(fuel)(L.put_pending(v,tail)) == L.Field{v,tail} : L.Parsed<E.Pending>}:
  match v:
    case E.Idle{}:
      {==}
    case E.Reserved{+x0,+x1}:
      +rest1 = L.put_offer(x1,tail)
      step1 = consume(E.Offer,E.Pending,x1 => L.Read.pure(E.Pending,E.Reserved{x0,x1}),L.read_offer(fuel)(rest1),x1,tail,E.Reserved{x0,x1},tail,
        offer_field(fuel,x1,tail,ok),{==})
      consume(U32,E.Pending,x0 => L.Read.bind(E.Offer,E.Pending,L.read_offer(fuel),x1 => L.Read.pure(E.Pending,E.Reserved{x0,x1})),
          L.read_u32(S.be32(x0,rest1)),x0,rest1,E.Reserved{x0,x1},tail,
        u32_field(x0,rest1),step1)

def receipt_shape(+fuel: Nat,v: E.Receipt) -> Type:
  match v:
    case E.MarketReady{}: Unit
    case E.Abstain{}: Unit
    case E.Busy{}: Unit
    case E.InsufficientStake{}: Unit
    case E.TicketExhausted{}: Unit
    case E.Committed{+x0}: Unit
    case E.Hit{+x0}: Unit
    case E.ChuMinus{+x0}: Unit
    case E.CutSettled{}: Unit
    case E.Endowed{}: Unit
    case E.CapacityCut{}: Unit
    case E.Retired{}: Unit

def receipt_field(+fuel: Nat,v: E.Receipt,+tail: S.Bytes,
    ok: receipt_shape(fuel,v)) -> {L.read_receipt(fuel)(L.put_receipt(v,tail)) == L.Field{v,tail} : L.Parsed<E.Receipt>}:
  match v:
    case E.MarketReady{}:
      {==}
    case E.Abstain{}:
      {==}
    case E.Busy{}:
      {==}
    case E.InsufficientStake{}:
      {==}
    case E.TicketExhausted{}:
      {==}
    case E.Committed{+x0}:
      consume(U32,E.Receipt,x0 => L.Read.pure(E.Receipt,E.Committed{x0}),L.read_u32(S.be32(x0,tail)),x0,tail,E.Committed{x0},tail,
        u32_field(x0,tail),{==})
    case E.Hit{+x0}:
      consume(U32,E.Receipt,x0 => L.Read.pure(E.Receipt,E.Hit{x0}),L.read_u32(S.be32(x0,tail)),x0,tail,E.Hit{x0},tail,
        u32_field(x0,tail),{==})
    case E.ChuMinus{+x0}:
      consume(U32,E.Receipt,x0 => L.Read.pure(E.Receipt,E.ChuMinus{x0}),L.read_u32(S.be32(x0,tail)),x0,tail,E.ChuMinus{x0},tail,
        u32_field(x0,tail),{==})
    case E.CutSettled{}:
      {==}
    case E.Endowed{}:
      {==}
    case E.CapacityCut{}:
      {==}
    case E.Retired{}:
      {==}

def economy_shape(+fuel: Nat,v: E.EconomyState) -> Type:
  match v:
    case E.EconomyState{+x0,+x1,+x2,+x3,+x4,+x5,
        +x6}: (list_shape(~E.Account,~(d => y => account_shape(d,y)),fuel,fuel,x3) & (pending_shape(fuel,x5) & receipt_shape(fuel,x6)))

def economy_field(+fuel: Nat,v: E.EconomyState,+tail: S.Bytes,
    ok: economy_shape(fuel,v)) -> {L.read_economy(fuel)(L.put_economy(v,tail)) == L.Field{v,tail} : L.Parsed<E.EconomyState>}:
  match v:
    case E.EconomyState{+x0,+x1,+x2,+x3,+x4,+x5,+x6}:
      Tuple{h3,Tuple{h5,h6}} = ok
      +rest6 = L.put_receipt(x6,tail)
      +rest5 = L.put_pending(x5,rest6)
      +rest4 = S.be32(x4,rest5)
      +rest3 = L.put_list(~E.Account,~L.put_account,x3,rest4)
      +rest2 = L.put_nat(x2,rest3)
      +rest1 = L.put_nat(x1,rest2)
      step6 = consume(E.Receipt,E.EconomyState,x6 => L.Read.pure(E.EconomyState,E.EconomyState{x0,x1,x2,x3,x4,x5,x6}),
          L.read_receipt(fuel)(rest6),x6,tail,E.EconomyState{x0,x1,x2,x3,x4,x5,x6},tail,
        receipt_field(fuel,x6,tail,h6),{==})
      step5 = consume(E.Pending,E.EconomyState,
          x5 => L.Read.bind(E.Receipt,E.EconomyState,L.read_receipt(fuel),
          x6 => L.Read.pure(E.EconomyState,E.EconomyState{x0,x1,x2,x3,x4,x5,x6})),L.read_pending(fuel)(rest5),x5,rest6,
          E.EconomyState{x0,x1,x2,x3,x4,x5,x6},tail,
        pending_field(fuel,x5,rest6,h5),step6)
      step4 = consume(U32,E.EconomyState,
          x4 => L.Read.bind(E.Pending,E.EconomyState,L.read_pending(fuel),
          x5 => L.Read.bind(E.Receipt,E.EconomyState,L.read_receipt(fuel),
          x6 => L.Read.pure(E.EconomyState,E.EconomyState{x0,x1,x2,x3,x4,x5,x6}))),L.read_u32(rest4),x4,rest5,E.EconomyState{x0,x1,x2,x3,x4,x5,x6},tail,
        u32_field(x4,rest5),step5)
      step3 = consume(+List<E.Account>,E.EconomyState,
          x3 => L.Read.bind(U32,E.EconomyState,L.read_u32,
          x4 => L.Read.bind(E.Pending,E.EconomyState,L.read_pending(fuel),
          x5 => L.Read.bind(E.Receipt,E.EconomyState,L.read_receipt(fuel),
          x6 => L.Read.pure(E.EconomyState,E.EconomyState{x0,x1,x2,x3,x4,x5,x6})))),
          L.read_list(~E.Account,~(d => L.read_account(d)),fuel,fuel)(rest3),x3,rest4,E.EconomyState{x0,x1,x2,x3,x4,x5,x6},tail,
        list_fields(~E.Account,~(d => y => account_shape(d,y)),~L.put_account,~(d => L.read_account(d)),
            ~(d => y => z => bound => account_field(d,y,z,bound)),fuel,fuel,x3,rest4,h3),step4)
      step2 = consume(Nat,E.EconomyState,
          x2 => L.Read.bind(+List<E.Account>,E.EconomyState,L.read_list(~E.Account,~(d => L.read_account(d)),fuel,fuel),
          x3 => L.Read.bind(U32,E.EconomyState,L.read_u32,
          x4 => L.Read.bind(E.Pending,E.EconomyState,L.read_pending(fuel),
          x5 => L.Read.bind(E.Receipt,E.EconomyState,L.read_receipt(fuel),
          x6 => L.Read.pure(E.EconomyState,E.EconomyState{x0,x1,x2,x3,x4,x5,x6}))))),L.read_nat()(rest2),x2,rest3,
          E.EconomyState{x0,x1,x2,x3,x4,x5,x6},tail,
        nat_field(x2,rest3),step3)
      step1 = consume(Nat,E.EconomyState,
          x1 => L.Read.bind(Nat,E.EconomyState,L.read_nat(),
          x2 => L.Read.bind(+List<E.Account>,E.EconomyState,L.read_list(~E.Account,~(d => L.read_account(d)),fuel,fuel),
          x3 => L.Read.bind(U32,E.EconomyState,L.read_u32,
          x4 => L.Read.bind(E.Pending,E.EconomyState,L.read_pending(fuel),
          x5 => L.Read.bind(E.Receipt,E.EconomyState,L.read_receipt(fuel),
          x6 => L.Read.pure(E.EconomyState,E.EconomyState{x0,x1,x2,x3,x4,x5,x6})))))),L.read_nat()(rest1),x1,rest2,
          E.EconomyState{x0,x1,x2,x3,x4,x5,x6},tail,
        nat_field(x1,rest2),step2)
      consume(Nat,E.EconomyState,
          x0 => L.Read.bind(Nat,E.EconomyState,L.read_nat(),
          x1 => L.Read.bind(Nat,E.EconomyState,L.read_nat(),
          x2 => L.Read.bind(+List<E.Account>,E.EconomyState,L.read_list(~E.Account,~(d => L.read_account(d)),fuel,fuel),
          x3 => L.Read.bind(U32,E.EconomyState,L.read_u32,
          x4 => L.Read.bind(E.Pending,E.EconomyState,L.read_pending(fuel),
          x5 => L.Read.bind(E.Receipt,E.EconomyState,L.read_receipt(fuel),
          x6 => L.Read.pure(E.EconomyState,E.EconomyState{x0,x1,x2,x3,x4,x5,x6}))))))),L.read_nat()(L.put_nat(x0,rest1)),x0,rest1,
          E.EconomyState{x0,x1,x2,x3,x4,x5,x6},tail,
        nat_field(x0,rest1),step1)

def specialist_shape(+fuel: Nat,v: L.Specialist) -> Type:
  match v:
    case L.Specialist{+x0,+x1,+x2}: Unit

def specialist_field(+fuel: Nat,v: L.Specialist,+tail: S.Bytes,
    ok: specialist_shape(fuel,v)) -> {L.read_specialist(fuel)(L.put_specialist(v,tail)) == L.Field{v,tail} : L.Parsed<L.Specialist>}:
  match v:
    case L.Specialist{+x0,+x1,+x2}:
      +rest2 = L.put_nat(x2,tail)
      +rest1 = L.put_nat(x1,rest2)
      step2 = consume(Nat,L.Specialist,x2 => L.Read.pure(L.Specialist,L.Specialist{x0,x1,x2}),L.read_nat()(rest2),x2,tail,L.Specialist{x0,x1,x2},tail,
        nat_field(x2,tail),{==})
      step1 = consume(Nat,L.Specialist,x1 => L.Read.bind(Nat,L.Specialist,L.read_nat(),x2 => L.Read.pure(L.Specialist,L.Specialist{x0,x1,x2})),
          L.read_nat()(rest1),x1,rest2,L.Specialist{x0,x1,x2},tail,
        nat_field(x1,rest2),step2)
      consume(U32,L.Specialist,x0 => L.Read.bind(Nat,L.Specialist,L.read_nat(),
          x1 => L.Read.bind(Nat,L.Specialist,L.read_nat(),x2 => L.Read.pure(L.Specialist,L.Specialist{x0,x1,x2}))),L.read_u32(S.be32(x0,rest1)),
          x0,rest1,L.Specialist{x0,x1,x2},tail,
        u32_field(x0,rest1),step1)

def candidate_shape(+fuel: Nat,v: L.Candidate) -> Type:
  match v:
    case L.Candidate{+x0,+x1,+x2,+x3,+x4}: Unit

def candidate_field(+fuel: Nat,v: L.Candidate,+tail: S.Bytes,
    ok: candidate_shape(fuel,v)) -> {L.read_candidate(fuel)(L.put_candidate(v,tail)) == L.Field{v,tail} : L.Parsed<L.Candidate>}:
  match v:
    case L.Candidate{+x0,+x1,+x2,+x3,+x4}:
      +rest4 = L.put_nat(x4,tail)
      +rest3 = L.put_nat(x3,rest4)
      +rest2 = L.put_nat(x2,rest3)
      +rest1 = S.be32(x1,rest2)
      step4 = consume(Nat,L.Candidate,x4 => L.Read.pure(L.Candidate,L.Candidate{x0,x1,x2,x3,x4}),L.read_nat()(rest4),x4,tail,
          L.Candidate{x0,x1,x2,x3,x4},tail,
        nat_field(x4,tail),{==})
      step3 = consume(Nat,L.Candidate,
          x3 => L.Read.bind(Nat,L.Candidate,L.read_nat(),x4 => L.Read.pure(L.Candidate,L.Candidate{x0,x1,x2,x3,x4})),L.read_nat()(rest3),x3,
          rest4,L.Candidate{x0,x1,x2,x3,x4},tail,
        nat_field(x3,rest4),step4)
      step2 = consume(Nat,L.Candidate,
          x2 => L.Read.bind(Nat,L.Candidate,L.read_nat(),
          x3 => L.Read.bind(Nat,L.Candidate,L.read_nat(),x4 => L.Read.pure(L.Candidate,L.Candidate{x0,x1,x2,x3,x4}))),L.read_nat()(rest2),x2,
          rest3,L.Candidate{x0,x1,x2,x3,x4},tail,
        nat_field(x2,rest3),step3)
      step1 = consume(U32,L.Candidate,
          x1 => L.Read.bind(Nat,L.Candidate,L.read_nat(),
          x2 => L.Read.bind(Nat,L.Candidate,L.read_nat(),
          x3 => L.Read.bind(Nat,L.Candidate,L.read_nat(),x4 => L.Read.pure(L.Candidate,L.Candidate{x0,x1,x2,x3,x4})))),L.read_u32(rest1),x1,
          rest2,L.Candidate{x0,x1,x2,x3,x4},tail,
        u32_field(x1,rest2),step2)
      consume(Nat,L.Candidate,x0 => L.Read.bind(U32,L.Candidate,L.read_u32,
          x1 => L.Read.bind(Nat,L.Candidate,L.read_nat(),
          x2 => L.Read.bind(Nat,L.Candidate,L.read_nat(),
          x3 => L.Read.bind(Nat,L.Candidate,L.read_nat(),x4 => L.Read.pure(L.Candidate,L.Candidate{x0,x1,x2,x3,x4}))))),
          L.read_nat()(L.put_nat(x0,rest1)),x0,rest1,L.Candidate{x0,x1,x2,x3,x4},tail,
        nat_field(x0,rest1),step1)

def components_shape(+fuel: Nat,v: L.Components) -> Type:
  match v:
    case L.Components{+x0,+x1,+x2,+x3,+x4,+x5,+x6,+x7,+x8,
        +x9}: (bank_shape(fuel,x0) & (list_shape(~D.DAG,~(d => y => dag_shape(d,y)),fuel,fuel,
        x1) & (list_shape(~L.Specialist,~(d => y => specialist_shape(d,y)),fuel,fuel,
        x2) & (list_shape(~L.Candidate,~(d => y => candidate_shape(d,y)),fuel,fuel,x3) & market_shape(fuel,x4)))))

def components_field(+fuel: Nat,v: L.Components,+tail: S.Bytes,
    ok: components_shape(fuel,v)) -> {L.read_components(fuel)(L.put_components(v,tail)) == L.Field{v,tail} : L.Parsed<L.Components>}:
  match v:
    case L.Components{+x0,+x1,+x2,+x3,+x4,+x5,+x6,+x7,+x8,+x9}:
      Tuple{h0,Tuple{h1,Tuple{h2,Tuple{h3,h4}}}} = ok
      +rest9 = L.put_nat(x9,tail)
      +rest8 = S.be32(x8,rest9)
      +rest7 = S.be32(x7,rest8)
      +rest6 = S.be32(x6,rest7)
      +rest5 = S.be32(x5,rest6)
      +rest4 = L.put_market(x4,rest5)
      +rest3 = L.put_list(~L.Candidate,~L.put_candidate,x3,rest4)
      +rest2 = L.put_list(~L.Specialist,~L.put_specialist,x2,rest3)
      +rest1 = L.put_list(~D.DAG,~L.put_dag,x1,rest2)
      step9 = consume(Nat,L.Components,x9 => L.Read.pure(L.Components,L.Components{x0,x1,x2,x3,x4,x5,x6,x7,x8,x9}),L.read_nat()(rest9),x9,tail,
          L.Components{x0,x1,x2,x3,x4,x5,x6,x7,x8,x9},tail,
        nat_field(x9,tail),{==})
      step8 = consume(U32,L.Components,x8 => L.Read.bind(Nat,L.Components,L.read_nat(),x9 => L.Read.pure(L.Components,L.Components{x0,x1,x2,x3,x4,x5,x6,x7,x8,x9})),
          L.read_u32(rest8),x8,rest9,L.Components{x0,x1,x2,x3,x4,x5,x6,x7,x8,x9},tail,
        u32_field(x8,rest9),step9)
      step7 = consume(U32,L.Components,
          x7 => L.Read.bind(U32,L.Components,L.read_u32,
          x8 => L.Read.bind(Nat,L.Components,L.read_nat(),x9 => L.Read.pure(L.Components,L.Components{x0,x1,x2,x3,x4,x5,x6,x7,x8,x9}))),L.read_u32(rest7),x7,
          rest8,L.Components{x0,x1,x2,x3,x4,x5,x6,x7,x8,x9},tail,
        u32_field(x7,rest8),step8)
      step6 = consume(U32,L.Components,
          x6 => L.Read.bind(U32,L.Components,L.read_u32,
          x7 => L.Read.bind(U32,L.Components,L.read_u32,
          x8 => L.Read.bind(Nat,L.Components,L.read_nat(),x9 => L.Read.pure(L.Components,L.Components{x0,x1,x2,x3,x4,x5,x6,x7,x8,x9})))),L.read_u32(rest6),x6,
          rest7,L.Components{x0,x1,x2,x3,x4,x5,x6,x7,x8,x9},tail,
        u32_field(x6,rest7),step7)
      step5 = consume(U32,L.Components,
          x5 => L.Read.bind(U32,L.Components,L.read_u32,
          x6 => L.Read.bind(U32,L.Components,L.read_u32,
          x7 => L.Read.bind(U32,L.Components,L.read_u32,
          x8 => L.Read.bind(Nat,L.Components,L.read_nat(),x9 => L.Read.pure(L.Components,L.Components{x0,x1,x2,x3,x4,x5,x6,x7,x8,x9}))))),L.read_u32(rest5),x5,
          rest6,L.Components{x0,x1,x2,x3,x4,x5,x6,x7,x8,x9},tail,
        u32_field(x5,rest6),step6)
      step4 = consume(R.DeviceMarket,L.Components,
          x4 => L.Read.bind(U32,L.Components,L.read_u32,
          x5 => L.Read.bind(U32,L.Components,L.read_u32,
          x6 => L.Read.bind(U32,L.Components,L.read_u32,
          x7 => L.Read.bind(U32,L.Components,L.read_u32,
          x8 => L.Read.bind(Nat,L.Components,L.read_nat(),x9 => L.Read.pure(L.Components,L.Components{x0,x1,x2,x3,x4,x5,x6,x7,x8,x9})))))),
          L.read_market(fuel)(rest4),x4,rest5,L.Components{x0,x1,x2,x3,x4,x5,x6,x7,x8,x9},tail,
        market_field(fuel,x4,rest5,h4),step5)
      step3 = consume(+List<L.Candidate>,L.Components,
          x3 => L.Read.bind(R.DeviceMarket,L.Components,L.read_market(fuel),
          x4 => L.Read.bind(U32,L.Components,L.read_u32,
          x5 => L.Read.bind(U32,L.Components,L.read_u32,
          x6 => L.Read.bind(U32,L.Components,L.read_u32,
          x7 => L.Read.bind(U32,L.Components,L.read_u32,
          x8 => L.Read.bind(Nat,L.Components,L.read_nat(),x9 => L.Read.pure(L.Components,L.Components{x0,x1,x2,x3,x4,x5,x6,x7,x8,x9}))))))),
          L.read_list(~L.Candidate,~(d => L.read_candidate(d)),fuel,fuel)(rest3),x3,rest4,L.Components{x0,x1,x2,x3,x4,x5,x6,x7,x8,x9},tail,
        list_fields(~L.Candidate,~(d => y => candidate_shape(d,y)),~L.put_candidate,~(d => L.read_candidate(d)),
            ~(d => y => z => bound => candidate_field(d,y,z,bound)),fuel,fuel,x3,rest4,h3),step4)
      step2 = consume(+List<L.Specialist>,L.Components,
          x2 => L.Read.bind(+List<L.Candidate>,L.Components,L.read_list(~L.Candidate,~(d => L.read_candidate(d)),fuel,fuel),
          x3 => L.Read.bind(R.DeviceMarket,L.Components,L.read_market(fuel),
          x4 => L.Read.bind(U32,L.Components,L.read_u32,
          x5 => L.Read.bind(U32,L.Components,L.read_u32,
          x6 => L.Read.bind(U32,L.Components,L.read_u32,
          x7 => L.Read.bind(U32,L.Components,L.read_u32,
          x8 => L.Read.bind(Nat,L.Components,L.read_nat(),x9 => L.Read.pure(L.Components,L.Components{x0,x1,x2,x3,x4,x5,x6,x7,x8,x9})))))))),
          L.read_list(~L.Specialist,~(d => L.read_specialist(d)),fuel,fuel)(rest2),x2,rest3,L.Components{x0,x1,x2,x3,x4,x5,x6,x7,x8,x9},tail,
        list_fields(~L.Specialist,~(d => y => specialist_shape(d,y)),~L.put_specialist,~(d => L.read_specialist(d)),
            ~(d => y => z => bound => specialist_field(d,y,z,bound)),fuel,fuel,x2,rest3,h2),step3)
      step1 = consume(+List<D.DAG>,L.Components,
          x1 => L.Read.bind(+List<L.Specialist>,L.Components,L.read_list(~L.Specialist,~(d => L.read_specialist(d)),fuel,fuel),
          x2 => L.Read.bind(+List<L.Candidate>,L.Components,L.read_list(~L.Candidate,~(d => L.read_candidate(d)),fuel,fuel),
          x3 => L.Read.bind(R.DeviceMarket,L.Components,L.read_market(fuel),
          x4 => L.Read.bind(U32,L.Components,L.read_u32,
          x5 => L.Read.bind(U32,L.Components,L.read_u32,
          x6 => L.Read.bind(U32,L.Components,L.read_u32,
          x7 => L.Read.bind(U32,L.Components,L.read_u32,
          x8 => L.Read.bind(Nat,L.Components,L.read_nat(),x9 => L.Read.pure(L.Components,L.Components{x0,x1,x2,x3,x4,x5,x6,x7,x8,x9}))))))))),
          L.read_list(~D.DAG,~(d => L.read_dag(d)),fuel,fuel)(rest1),x1,rest2,L.Components{x0,x1,x2,x3,x4,x5,x6,x7,x8,x9},tail,
        list_fields(~D.DAG,~(d => y => dag_shape(d,y)),~L.put_dag,~(d => L.read_dag(d)),~(d => y => z => bound => dag_field(d,y,z,bound)),fuel,
            fuel,x1,rest2,h1),step2)
      consume(H.HQBank,L.Components,x0 => L.Read.bind(+List<D.DAG>,L.Components,L.read_list(~D.DAG,~(d => L.read_dag(d)),fuel,fuel),
          x1 => L.Read.bind(+List<L.Specialist>,L.Components,L.read_list(~L.Specialist,~(d => L.read_specialist(d)),fuel,fuel),
          x2 => L.Read.bind(+List<L.Candidate>,L.Components,L.read_list(~L.Candidate,~(d => L.read_candidate(d)),fuel,fuel),
          x3 => L.Read.bind(R.DeviceMarket,L.Components,L.read_market(fuel),
          x4 => L.Read.bind(U32,L.Components,L.read_u32,
          x5 => L.Read.bind(U32,L.Components,L.read_u32,
          x6 => L.Read.bind(U32,L.Components,L.read_u32,
          x7 => L.Read.bind(U32,L.Components,L.read_u32,
          x8 => L.Read.bind(Nat,L.Components,L.read_nat(),x9 => L.Read.pure(L.Components,L.Components{x0,x1,x2,x3,x4,x5,x6,x7,x8,x9})))))))))),
          L.read_bank(fuel)(L.put_bank(x0,rest1)),x0,rest1,L.Components{x0,x1,x2,x3,x4,x5,x6,x7,x8,x9},tail,
        bank_field(fuel,x0,rest1,h0),step1)

def signed_shape(+fuel: Nat,v: D.Signed) -> Type:
  match v:
    case D.Zed{}: Unit
    case D.Neg{+x0}: Unit
    case D.Pos{+x0}: Unit

def signed_field(+fuel: Nat,v: D.Signed,+tail: S.Bytes,ok: signed_shape(fuel,v)) -> {L.read_signed(fuel)(L.put_signed(v,tail)) == L.Field{v,tail} : L.Parsed<D.Signed>}:
  match v:
    case D.Zed{}:
      {==}
    case D.Neg{+x0}:
      consume(D.UInt,D.Signed,x0 => L.Read.pure(D.Signed,D.Neg{x0}),
        L.read_digits(L.put_digits(x0,tail)),x0,tail,D.Neg{x0},tail,digits_field(x0,tail),{==})
    case D.Pos{+x0}:
      consume(D.UInt,D.Signed,x0 => L.Read.pure(D.Signed,D.Pos{x0}),
        L.read_digits(L.put_digits(x0,tail)),x0,tail,D.Pos{x0},tail,digits_field(x0,tail),{==})

def fraction_shape(+fuel: Nat,v: D.Rational) -> Type:
  match v:
    case D.Fraction{+x0,+x1}: signed_shape(fuel,x0)

def fraction_field(+fuel: Nat,v: D.Rational,+tail: S.Bytes,ok: fraction_shape(fuel,v)) -> {L.read_fraction(fuel)(L.put_fraction(v,tail)) == L.Field{v,tail} : L.Parsed<D.Rational>}:
  match v:
    case D.Fraction{+x0,+x1}:
      +rest1 = L.put_digits(x1,tail)
      step1 = consume(D.UInt,D.Rational,x1 => L.Read.pure(D.Rational,D.Fraction{x0,x1}),
        L.read_digits(rest1),x1,tail,D.Fraction{x0,x1},tail,digits_field(x1,tail),{==})
      consume(D.Signed,D.Rational,x0 => L.Read.bind(D.UInt,D.Rational,L.read_digits,x1 => L.Read.pure(D.Rational,D.Fraction{x0,x1})),
        L.read_signed(fuel)(L.put_signed(x0,rest1)),x0,rest1,D.Fraction{x0,x1},tail,signed_field(fuel,x0,rest1,ok),step1)

def domain_type_shape(+fuel: Nat,v: D.Ty) -> Type:
  match fuel v:
    case 0n _: Empty
    case 1n++f D.TUnit{}: Unit
    case 1n++f D.TBool{}: Unit
    case 1n++f D.TByte{}: Unit
    case 1n++f D.THQ{}: Unit
    case 1n++f D.Prod{+x0,+x1}: (domain_type_shape(f,x0) & domain_type_shape(f,x1))
    case 1n+f _: Empty

def domain_type_field(+fuel: Nat,v: D.Ty,+tail: S.Bytes,ok: domain_type_shape(fuel,v)) -> {L.read_domain_type(fuel)(L.put_domain_type(v,tail)) == L.Field{v,tail} : L.Parsed<D.Ty>}:
  match fuel v:
    case 0n x: Empty.absurd({L.read_domain_type(0n)(L.put_domain_type(x,tail)) == L.Field{x,tail} : L.Parsed<D.Ty>},ok)
    case 1n++f D.TUnit{}:
      {==}
    case 1n++f D.TBool{}:
      {==}
    case 1n++f D.TByte{}:
      {==}
    case 1n++f D.THQ{}:
      {==}
    case 1n++f D.Prod{+x0,+x1}:
      Tuple{h0,h1} = ok
      +rest1 = L.put_domain_type(x1,tail)
      step1 = consume(D.Ty,D.Ty,x1 => L.Read.pure(D.Ty,D.Prod{x0,x1}),
        L.read_domain_type(f)(rest1),x1,tail,D.Prod{x0,x1},tail,domain_type_field(f,x1,tail,h1),{==})
      consume(D.Ty,D.Ty,x0 => L.Read.bind(D.Ty,D.Ty,L.read_domain_type(f),x1 => L.Read.pure(D.Ty,D.Prod{x0,x1})),
        L.read_domain_type(f)(L.put_domain_type(x0,rest1)),x0,rest1,D.Prod{x0,x1},tail,domain_type_field(f,x0,rest1,h0),step1)
    case 1n+f D.TNat{}: Empty.absurd({L.read_domain_type(1n+f)(L.put_domain_type(D.TNat{},tail)) == L.Field{D.TNat{},tail} : L.Parsed<D.Ty>},ok)
    case 1n+f D.TInt{}: Empty.absurd({L.read_domain_type(1n+f)(L.put_domain_type(D.TInt{},tail)) == L.Field{D.TInt{},tail} : L.Parsed<D.Ty>},ok)
    case 1n+f D.TRat{}: Empty.absurd({L.read_domain_type(1n+f)(L.put_domain_type(D.TRat{},tail)) == L.Field{D.TRat{},tail} : L.Parsed<D.Ty>},ok)
    case 1n+f D.Sum{x0,x1}: Empty.absurd({L.read_domain_type(1n+f)(L.put_domain_type(D.Sum{x0,x1},tail)) == L.Field{D.Sum{x0,x1},tail} : L.Parsed<D.Ty>},ok)
    case 1n+f D.Vec{x0,x1}: Empty.absurd({L.read_domain_type(1n+f)(L.put_domain_type(D.Vec{x0,x1},tail)) == L.Field{D.Vec{x0,x1},tail} : L.Parsed<D.Ty>},ok)
    case 1n+f D.Fun{x0,x1}: Empty.absurd({L.read_domain_type(1n+f)(L.put_domain_type(D.Fun{x0,x1},tail)) == L.Field{D.Fun{x0,x1},tail} : L.Parsed<D.Ty>},ok)
    case 1n+f D.Port{x0}: Empty.absurd({L.read_domain_type(1n+f)(L.put_domain_type(D.Port{x0},tail)) == L.Field{D.Port{x0},tail} : L.Parsed<D.Ty>},ok)

def ground_value_shape(+fuel: Nat,v: D.Value) -> Type:
  match fuel v:
    case 0n _: Empty
    case 1n++f D.VUnit{}: Unit
    case 1n++f D.VBool{+x0}: Unit
    case 1n++f D.VByte{+x0}: Unit
    case 1n++f D.VHQ{+x0,+x1,+x2,+x3}: (fraction_shape(f,x0) & (fraction_shape(f,x1) & (fraction_shape(f,x2) & fraction_shape(f,x3))))
    case 1n++f D.VPair{+x0,+x1}: (ground_value_shape(f,x0) & ground_value_shape(f,x1))
    case 1n+f _: Empty

def ground_value_field(+fuel: Nat,v: D.Value,+tail: S.Bytes,ok: ground_value_shape(fuel,v)) -> {L.read_ground_value(fuel)(L.put_ground_value(v,tail)) == L.Field{v,tail} : L.Parsed<D.Value>}:
  match fuel v:
    case 0n x: Empty.absurd({L.read_ground_value(0n)(L.put_ground_value(x,tail)) == L.Field{x,tail} : L.Parsed<D.Value>},ok)
    case 1n++f D.VUnit{}:
      {==}
    case 1n++f D.VBool{+x0}:
      consume(Bool,D.Value,x0 => L.Read.pure(D.Value,D.VBool{x0}),
        L.read_bool(L.put_bool(x0,tail)),x0,tail,D.VBool{x0},tail,bool_field(x0,tail),{==})
    case 1n++f D.VByte{+x0}:
      consume(Word(8n),D.Value,x0 => L.Read.pure(D.Value,D.VByte{x0}),
        L.read_octet(L.put_octet(x0,tail)),x0,tail,D.VByte{x0},tail,octet_field(x0,tail),{==})
    case 1n++f D.VHQ{+x0,+x1,+x2,+x3}:
      Tuple{h0,Tuple{h1,Tuple{h2,h3}}} = ok
      +rest3 = L.put_fraction(x3,tail)
      +rest2 = L.put_fraction(x2,rest3)
      +rest1 = L.put_fraction(x1,rest2)
      step3 = consume(D.Rational,D.Value,x3 => L.Read.pure(D.Value,D.VHQ{x0,x1,x2,x3}),
        L.read_fraction(f)(rest3),x3,tail,D.VHQ{x0,x1,x2,x3},tail,fraction_field(f,x3,tail,h3),{==})
      step2 = consume(D.Rational,D.Value,x2 => L.Read.bind(D.Rational,D.Value,L.read_fraction(f),x3 => L.Read.pure(D.Value,D.VHQ{x0,x1,x2,x3})),
        L.read_fraction(f)(rest2),x2,rest3,D.VHQ{x0,x1,x2,x3},tail,fraction_field(f,x2,rest3,h2),step3)
      step1 = consume(D.Rational,D.Value,x1 => L.Read.bind(D.Rational,D.Value,L.read_fraction(f),x2 => L.Read.bind(D.Rational,D.Value,L.read_fraction(f),x3 => L.Read.pure(D.Value,D.VHQ{x0,x1,x2,x3}))),
        L.read_fraction(f)(rest1),x1,rest2,D.VHQ{x0,x1,x2,x3},tail,fraction_field(f,x1,rest2,h1),step2)
      consume(D.Rational,D.Value,x0 => L.Read.bind(D.Rational,D.Value,L.read_fraction(f),x1 => L.Read.bind(D.Rational,D.Value,L.read_fraction(f),x2 => L.Read.bind(D.Rational,D.Value,L.read_fraction(f),x3 => L.Read.pure(D.Value,D.VHQ{x0,x1,x2,x3})))),
        L.read_fraction(f)(L.put_fraction(x0,rest1)),x0,rest1,D.VHQ{x0,x1,x2,x3},tail,fraction_field(f,x0,rest1,h0),step1)
    case 1n++f D.VPair{+x0,+x1}:
      Tuple{h0,h1} = ok
      +rest1 = L.put_ground_value(x1,tail)
      step1 = consume(D.Value,D.Value,x1 => L.Read.pure(D.Value,D.VPair{x0,x1}),
        L.read_ground_value(f)(rest1),x1,tail,D.VPair{x0,x1},tail,ground_value_field(f,x1,tail,h1),{==})
      consume(D.Value,D.Value,x0 => L.Read.bind(D.Value,D.Value,L.read_ground_value(f),x1 => L.Read.pure(D.Value,D.VPair{x0,x1})),
        L.read_ground_value(f)(L.put_ground_value(x0,rest1)),x0,rest1,D.VPair{x0,x1},tail,ground_value_field(f,x0,rest1,h0),step1)
    case 1n+f D.VNat{x0}: Empty.absurd({L.read_ground_value(1n+f)(L.put_ground_value(D.VNat{x0},tail)) == L.Field{D.VNat{x0},tail} : L.Parsed<D.Value>},ok)
    case 1n+f D.VInt{x0}: Empty.absurd({L.read_ground_value(1n+f)(L.put_ground_value(D.VInt{x0},tail)) == L.Field{D.VInt{x0},tail} : L.Parsed<D.Value>},ok)
    case 1n+f D.VRat{x0}: Empty.absurd({L.read_ground_value(1n+f)(L.put_ground_value(D.VRat{x0},tail)) == L.Field{D.VRat{x0},tail} : L.Parsed<D.Value>},ok)
    case 1n+f D.VLeft{x0}: Empty.absurd({L.read_ground_value(1n+f)(L.put_ground_value(D.VLeft{x0},tail)) == L.Field{D.VLeft{x0},tail} : L.Parsed<D.Value>},ok)
    case 1n+f D.VRight{x0}: Empty.absurd({L.read_ground_value(1n+f)(L.put_ground_value(D.VRight{x0},tail)) == L.Field{D.VRight{x0},tail} : L.Parsed<D.Value>},ok)
    case 1n+f D.VNil{}: Empty.absurd({L.read_ground_value(1n+f)(L.put_ground_value(D.VNil{},tail)) == L.Field{D.VNil{},tail} : L.Parsed<D.Value>},ok)
    case 1n+f D.VCons{x0,x1}: Empty.absurd({L.read_ground_value(1n+f)(L.put_ground_value(D.VCons{x0,x1},tail)) == L.Field{D.VCons{x0,x1},tail} : L.Parsed<D.Value>},ok)
    case 1n+f D.VClosure{x0,x1,x2,x3,x4}: Empty.absurd({L.read_ground_value(1n+f)(L.put_ground_value(D.VClosure{x0,x1,x2,x3,x4},tail)) == L.Field{D.VClosure{x0,x1,x2,x3,x4},tail} : L.Parsed<D.Value>},ok)

def role_value_shape(+fuel: Nat,v: M.Roles) -> Type:
  match fuel v:
    case 0n _: Empty
    case 1n++f M.BoundByte{+x0,+x1}: (hq_shape(f,x0) & hq_shape(f,x1))
    case 1n++f M.Fields{+x0,+x1}: (role_value_shape(f,x0) & role_value_shape(f,x1))
    case 1n++f M.Datum{+x0}: ground_value_shape(f,x0)

def role_value_field(+fuel: Nat,v: M.Roles,+tail: S.Bytes,ok: role_value_shape(fuel,v)) -> {L.read_role_value(fuel)(L.put_role_value(v,tail)) == L.Field{v,tail} : L.Parsed<M.Roles>}:
  match fuel v:
    case 0n x: Empty.absurd({L.read_role_value(0n)(L.put_role_value(x,tail)) == L.Field{x,tail} : L.Parsed<M.Roles>},ok)
    case 1n++f M.BoundByte{+x0,+x1}:
      Tuple{h0,h1} = ok
      +rest1 = L.put_hq(x1,tail)
      step1 = consume(H.HQ,M.Roles,x1 => L.Read.pure(M.Roles,M.BoundByte{x0,x1}),
        L.read_hq(f)(rest1),x1,tail,M.BoundByte{x0,x1},tail,hq_field(f,x1,tail,h1),{==})
      consume(H.HQ,M.Roles,x0 => L.Read.bind(H.HQ,M.Roles,L.read_hq(f),x1 => L.Read.pure(M.Roles,M.BoundByte{x0,x1})),
        L.read_hq(f)(L.put_hq(x0,rest1)),x0,rest1,M.BoundByte{x0,x1},tail,hq_field(f,x0,rest1,h0),step1)
    case 1n++f M.Fields{+x0,+x1}:
      Tuple{h0,h1} = ok
      +rest1 = L.put_role_value(x1,tail)
      step1 = consume(M.Roles,M.Roles,x1 => L.Read.pure(M.Roles,M.Fields{x0,x1}),
        L.read_role_value(f)(rest1),x1,tail,M.Fields{x0,x1},tail,role_value_field(f,x1,tail,h1),{==})
      consume(M.Roles,M.Roles,x0 => L.Read.bind(M.Roles,M.Roles,L.read_role_value(f),x1 => L.Read.pure(M.Roles,M.Fields{x0,x1})),
        L.read_role_value(f)(L.put_role_value(x0,rest1)),x0,rest1,M.Fields{x0,x1},tail,role_value_field(f,x0,rest1,h0),step1)
    case 1n++f M.Datum{+x0}:
      consume(D.Value,M.Roles,x0 => L.Read.pure(M.Roles,M.Datum{x0}),
        L.read_ground_value(f)(L.put_ground_value(x0,tail)),x0,tail,M.Datum{x0},tail,ground_value_field(f,x0,tail,ok),{==})

def reduction_shape(+fuel: Nat,v: M.Demonstration) -> Type:
  match v:
    case M.Reduction{+x0,+x1}: (ground_value_shape(fuel,x0) & ground_value_shape(fuel,x1))

def reduction_field(+fuel: Nat,v: M.Demonstration,+tail: S.Bytes,ok: reduction_shape(fuel,v)) -> {L.read_reduction(fuel)(L.put_reduction(v,tail)) == L.Field{v,tail} : L.Parsed<M.Demonstration>}:
  match v:
    case M.Reduction{+x0,+x1}:
      Tuple{h0,h1} = ok
      +rest1 = L.put_ground_value(x1,tail)
      step1 = consume(D.Value,M.Demonstration,x1 => L.Read.pure(M.Demonstration,M.Reduction{x0,x1}),
        L.read_ground_value(fuel)(rest1),x1,tail,M.Reduction{x0,x1},tail,ground_value_field(fuel,x1,tail,h1),{==})
      consume(D.Value,M.Demonstration,x0 => L.Read.bind(D.Value,M.Demonstration,L.read_ground_value(fuel),x1 => L.Read.pure(M.Demonstration,M.Reduction{x0,x1})),
        L.read_ground_value(fuel)(L.put_ground_value(x0,rest1)),x0,rest1,M.Reduction{x0,x1},tail,ground_value_field(fuel,x0,rest1,h0),step1)

def contract_shape(+fuel: Nat,v: M.Contract) -> Type:
  match fuel v:
    case 0n _: Empty
    case 1n++f M.Contract{+x0,+x1,+x2}: (domain_type_shape(f,x0) & (domain_type_shape(f,x1) & list_shape(~D.Value,~(d => y => ground_value_shape(d,y)),f,f,x2)))
    case 1n++f M.Demonstrated{+x0,+x1,+x2}: (domain_type_shape(f,x0) & (domain_type_shape(f,x1) & list_shape(~M.Demonstration,~(d => y => reduction_shape(d,y)),f,f,x2)))
    case 1n++f M.Conditioned{+x0,+x1}: (group_shape(f,x0) & contract_shape(f,x1))

def contract_field(+fuel: Nat,v: M.Contract,+tail: S.Bytes,ok: contract_shape(fuel,v)) -> {L.read_contract(fuel)(L.put_contract(v,tail)) == L.Field{v,tail} : L.Parsed<M.Contract>}:
  match fuel v:
    case 0n x: Empty.absurd({L.read_contract(0n)(L.put_contract(x,tail)) == L.Field{x,tail} : L.Parsed<M.Contract>},ok)
    case 1n++f M.Contract{+x0,+x1,+x2}:
      Tuple{h0,Tuple{h1,h2}} = ok
      +rest2 = L.put_list(~D.Value,~L.put_ground_value,x2,tail)
      +rest1 = L.put_domain_type(x1,rest2)
      step2 = consume(+List<D.Value>,M.Contract,x2 => L.Read.pure(M.Contract,M.Contract{x0,x1,x2}),
        L.read_list(~D.Value,~(d => L.read_ground_value(d)),f,f)(rest2),x2,tail,M.Contract{x0,x1,x2},tail,list_fields(~D.Value,~(d => y => ground_value_shape(d,y)),~L.put_ground_value,~(d => L.read_ground_value(d)),~(d => y => z => bound => ground_value_field(d,y,z,bound)),f,f,x2,tail,h2),{==})
      step1 = consume(D.Ty,M.Contract,x1 => L.Read.bind(+List<D.Value>,M.Contract,L.read_list(~D.Value,~(d => L.read_ground_value(d)),f,f),x2 => L.Read.pure(M.Contract,M.Contract{x0,x1,x2})),
        L.read_domain_type(f)(rest1),x1,rest2,M.Contract{x0,x1,x2},tail,domain_type_field(f,x1,rest2,h1),step2)
      consume(D.Ty,M.Contract,x0 => L.Read.bind(D.Ty,M.Contract,L.read_domain_type(f),x1 => L.Read.bind(+List<D.Value>,M.Contract,L.read_list(~D.Value,~(d => L.read_ground_value(d)),f,f),x2 => L.Read.pure(M.Contract,M.Contract{x0,x1,x2}))),
        L.read_domain_type(f)(L.put_domain_type(x0,rest1)),x0,rest1,M.Contract{x0,x1,x2},tail,domain_type_field(f,x0,rest1,h0),step1)
    case 1n++f M.Demonstrated{+x0,+x1,+x2}:
      Tuple{h0,Tuple{h1,h2}} = ok
      +rest2 = L.put_list(~M.Demonstration,~L.put_reduction,x2,tail)
      +rest1 = L.put_domain_type(x1,rest2)
      step2 = consume(+List<M.Demonstration>,M.Contract,x2 => L.Read.pure(M.Contract,M.Demonstrated{x0,x1,x2}),
        L.read_list(~M.Demonstration,~(d => L.read_reduction(d)),f,f)(rest2),x2,tail,M.Demonstrated{x0,x1,x2},tail,list_fields(~M.Demonstration,~(d => y => reduction_shape(d,y)),~L.put_reduction,~(d => L.read_reduction(d)),~(d => y => z => bound => reduction_field(d,y,z,bound)),f,f,x2,tail,h2),{==})
      step1 = consume(D.Ty,M.Contract,x1 => L.Read.bind(+List<M.Demonstration>,M.Contract,L.read_list(~M.Demonstration,~(d => L.read_reduction(d)),f,f),x2 => L.Read.pure(M.Contract,M.Demonstrated{x0,x1,x2})),
        L.read_domain_type(f)(rest1),x1,rest2,M.Demonstrated{x0,x1,x2},tail,domain_type_field(f,x1,rest2,h1),step2)
      consume(D.Ty,M.Contract,x0 => L.Read.bind(D.Ty,M.Contract,L.read_domain_type(f),x1 => L.Read.bind(+List<M.Demonstration>,M.Contract,L.read_list(~M.Demonstration,~(d => L.read_reduction(d)),f,f),x2 => L.Read.pure(M.Contract,M.Demonstrated{x0,x1,x2}))),
        L.read_domain_type(f)(L.put_domain_type(x0,rest1)),x0,rest1,M.Demonstrated{x0,x1,x2},tail,domain_type_field(f,x0,rest1,h0),step1)
    case 1n++f M.Conditioned{+x0,+x1}:
      Tuple{h0,h1} = ok
      +rest1 = L.put_contract(x1,tail)
      step1 = consume(M.Contract,M.Contract,x1 => L.Read.pure(M.Contract,M.Conditioned{x0,x1}),
        L.read_contract(f)(rest1),x1,tail,M.Conditioned{x0,x1},tail,contract_field(f,x1,tail,h1),{==})
      consume(H.FeatureGroup,M.Contract,x0 => L.Read.bind(M.Contract,M.Contract,L.read_contract(f),x1 => L.Read.pure(M.Contract,M.Conditioned{x0,x1})),
        L.read_group(f)(L.put_group(x0,rest1)),x0,rest1,M.Conditioned{x0,x1},tail,group_field(f,x0,rest1,h0),step1)

def mdl_market_shape(+fuel: Nat,v: M.Market) -> Type:
  match v:
    case M.Market{+x0,+x1,+x2,+x3,+x4}: (contract_shape(fuel,x2) & (dag_shape(fuel,x3) & economy_shape(fuel,x4)))

def mdl_market_field(+fuel: Nat,v: M.Market,+tail: S.Bytes,ok: mdl_market_shape(fuel,v)) -> {L.read_mdl_market(fuel)(L.put_mdl_market(v,tail)) == L.Field{v,tail} : L.Parsed<M.Market>}:
  match v:
    case M.Market{+x0,+x1,+x2,+x3,+x4}:
      Tuple{h2,Tuple{h3,h4}} = ok
      +rest4 = L.put_economy(x4,tail)
      +rest3 = L.put_dag(x3,rest4)
      +rest2 = L.put_contract(x2,rest3)
      +rest1 = S.be32(x1,rest2)
      step4 = consume(E.EconomyState,M.Market,x4 => L.Read.pure(M.Market,M.Market{x0,x1,x2,x3,x4}),
        L.read_economy(fuel)(rest4),x4,tail,M.Market{x0,x1,x2,x3,x4},tail,economy_field(fuel,x4,tail,h4),{==})
      step3 = consume(D.DAG,M.Market,x3 => L.Read.bind(E.EconomyState,M.Market,L.read_economy(fuel),x4 => L.Read.pure(M.Market,M.Market{x0,x1,x2,x3,x4})),
        L.read_dag(fuel)(rest3),x3,rest4,M.Market{x0,x1,x2,x3,x4},tail,dag_field(fuel,x3,rest4,h3),step4)
      step2 = consume(M.Contract,M.Market,x2 => L.Read.bind(D.DAG,M.Market,L.read_dag(fuel),x3 => L.Read.bind(E.EconomyState,M.Market,L.read_economy(fuel),x4 => L.Read.pure(M.Market,M.Market{x0,x1,x2,x3,x4}))),
        L.read_contract(fuel)(rest2),x2,rest3,M.Market{x0,x1,x2,x3,x4},tail,contract_field(fuel,x2,rest3,h2),step3)
      step1 = consume(U32,M.Market,x1 => L.Read.bind(M.Contract,M.Market,L.read_contract(fuel),x2 => L.Read.bind(D.DAG,M.Market,L.read_dag(fuel),x3 => L.Read.bind(E.EconomyState,M.Market,L.read_economy(fuel),x4 => L.Read.pure(M.Market,M.Market{x0,x1,x2,x3,x4})))),
        L.read_u32(rest1),x1,rest2,M.Market{x0,x1,x2,x3,x4},tail,u32_field(x1,rest2),step2)
      consume(U32,M.Market,x0 => L.Read.bind(U32,M.Market,L.read_u32,x1 => L.Read.bind(M.Contract,M.Market,L.read_contract(fuel),x2 => L.Read.bind(D.DAG,M.Market,L.read_dag(fuel),x3 => L.Read.bind(E.EconomyState,M.Market,L.read_economy(fuel),x4 => L.Read.pure(M.Market,M.Market{x0,x1,x2,x3,x4}))))),
        L.read_u32(S.be32(x0,rest1)),x0,rest1,M.Market{x0,x1,x2,x3,x4},tail,u32_field(x0,rest1),step1)

def alphabet_shape(+fuel: Nat,v: M.Alphabet) -> Type:
  match v:
    case M.Fresh{}: Unit
    case M.First{+x0}: Unit
    case M.Ordered{+x0,+x1}: Unit

def alphabet_field(+fuel: Nat,v: M.Alphabet,+tail: S.Bytes,ok: alphabet_shape(fuel,v)) -> {L.read_alphabet(fuel)(L.put_alphabet(v,tail)) == L.Field{v,tail} : L.Parsed<M.Alphabet>}:
  match v:
    case M.Fresh{}:
      {==}
    case M.First{+x0}:
      consume(U32,M.Alphabet,x0 => L.Read.pure(M.Alphabet,M.First{x0}),
        L.read_u32(S.be32(x0,tail)),x0,tail,M.First{x0},tail,u32_field(x0,tail),{==})
    case M.Ordered{+x0,+x1}:
      +rest1 = S.be32(x1,tail)
      step1 = consume(U32,M.Alphabet,x1 => L.Read.pure(M.Alphabet,M.Ordered{x0,x1}),
        L.read_u32(rest1),x1,tail,M.Ordered{x0,x1},tail,u32_field(x1,tail),{==})
      consume(U32,M.Alphabet,x0 => L.Read.bind(U32,M.Alphabet,L.read_u32,x1 => L.Read.pure(M.Alphabet,M.Ordered{x0,x1})),
        L.read_u32(S.be32(x0,rest1)),x0,rest1,M.Ordered{x0,x1},tail,u32_field(x0,rest1),step1)

def phase_shape(+fuel: Nat,v: M.Phase) -> Type:
  match v:
    case M.Capture{}: Unit
    case M.Respond{+x0,+x1,+x2}: (role_value_shape(fuel,x0) & (list_shape(~U32,~(d => y => Unit),fuel,fuel,x1) & list_shape(~U32,~(d => y => Unit),fuel,fuel,x2)))

def phase_field(+fuel: Nat,v: M.Phase,+tail: S.Bytes,ok: phase_shape(fuel,v)) -> {L.read_phase(fuel)(L.put_phase(v,tail)) == L.Field{v,tail} : L.Parsed<M.Phase>}:
  match v:
    case M.Capture{}:
      {==}
    case M.Respond{+x0,+x1,+x2}:
      Tuple{h0,Tuple{h1,h2}} = ok
      +rest2 = L.put_list(~U32,~S.be32,x2,tail)
      +rest1 = L.put_list(~U32,~S.be32,x1,rest2)
      step2 = consume(+List<U32>,M.Phase,x2 => L.Read.pure(M.Phase,M.Respond{x0,x1,x2}),
        L.read_list(~U32,~(d => L.read_u32),fuel,fuel)(rest2),x2,tail,M.Respond{x0,x1,x2},tail,list_fields(~U32,~(d => y => Unit),~S.be32,~(d => L.read_u32),~(d => y => z => bound => u32_field(y,z)),fuel,fuel,x2,tail,h2),{==})
      step1 = consume(+List<U32>,M.Phase,x1 => L.Read.bind(+List<U32>,M.Phase,L.read_list(~U32,~(d => L.read_u32),fuel,fuel),x2 => L.Read.pure(M.Phase,M.Respond{x0,x1,x2})),
        L.read_list(~U32,~(d => L.read_u32),fuel,fuel)(rest1),x1,rest2,M.Respond{x0,x1,x2},tail,list_fields(~U32,~(d => y => Unit),~S.be32,~(d => L.read_u32),~(d => y => z => bound => u32_field(y,z)),fuel,fuel,x1,rest2,h1),step2)
      consume(M.Roles,M.Phase,x0 => L.Read.bind(+List<U32>,M.Phase,L.read_list(~U32,~(d => L.read_u32),fuel,fuel),x1 => L.Read.bind(+List<U32>,M.Phase,L.read_list(~U32,~(d => L.read_u32),fuel,fuel),x2 => L.Read.pure(M.Phase,M.Respond{x0,x1,x2}))),
        L.read_role_value(fuel)(L.put_role_value(x0,rest1)),x0,rest1,M.Respond{x0,x1,x2},tail,role_value_field(fuel,x0,rest1,h0),step1)

def gamma_phase_shape(+fuel: Nat,v: M.GammaPhase) -> Type:
  match v:
    case M.Prefix{+x0}: Unit
    case M.Suffix{+x0}: Unit

def gamma_phase_field(+fuel: Nat,v: M.GammaPhase,+tail: S.Bytes,ok: gamma_phase_shape(fuel,v)) -> {L.read_gamma_phase(fuel)(L.put_gamma_phase(v,tail)) == L.Field{v,tail} : L.Parsed<M.GammaPhase>}:
  match v:
    case M.Prefix{+x0}:
      consume(Nat,M.GammaPhase,x0 => L.Read.pure(M.GammaPhase,M.Prefix{x0}),
        L.read_nat()(L.put_nat(x0,tail)),x0,tail,M.Prefix{x0},tail,nat_field(x0,tail),{==})
    case M.Suffix{+x0}:
      consume(Nat,M.GammaPhase,x0 => L.Read.pure(M.GammaPhase,M.Suffix{x0}),
        L.read_nat()(L.put_nat(x0,tail)),x0,tail,M.Suffix{x0},tail,nat_field(x0,tail),{==})

def parser_shape(+fuel: Nat,v: M.Parser) -> Type:
  match v:
    case M.StartFrame{}: Unit
    case M.Reading{+x0,+x1,+x2}: (list_shape(~D.Ty,~(d => y => domain_type_shape(d,y)),fuel,fuel,x0) & gamma_phase_shape(fuel,x2))

def parser_field(+fuel: Nat,v: M.Parser,+tail: S.Bytes,ok: parser_shape(fuel,v)) -> {L.read_parser(fuel)(L.put_parser(v,tail)) == L.Field{v,tail} : L.Parsed<M.Parser>}:
  match v:
    case M.StartFrame{}:
      {==}
    case M.Reading{+x0,+x1,+x2}:
      Tuple{h0,h2} = ok
      +rest2 = L.put_gamma_phase(x2,tail)
      +rest1 = L.put_nat(x1,rest2)
      step2 = consume(M.GammaPhase,M.Parser,x2 => L.Read.pure(M.Parser,M.Reading{x0,x1,x2}),
        L.read_gamma_phase(fuel)(rest2),x2,tail,M.Reading{x0,x1,x2},tail,gamma_phase_field(fuel,x2,tail,h2),{==})
      step1 = consume(Nat,M.Parser,x1 => L.Read.bind(M.GammaPhase,M.Parser,L.read_gamma_phase(fuel),x2 => L.Read.pure(M.Parser,M.Reading{x0,x1,x2})),
        L.read_nat()(rest1),x1,rest2,M.Reading{x0,x1,x2},tail,nat_field(x1,rest2),step2)
      consume(+List<D.Ty>,M.Parser,x0 => L.Read.bind(Nat,M.Parser,L.read_nat(),x1 => L.Read.bind(M.GammaPhase,M.Parser,L.read_gamma_phase(fuel),x2 => L.Read.pure(M.Parser,M.Reading{x0,x1,x2}))),
        L.read_list(~D.Ty,~(d => L.read_domain_type(d)),fuel,fuel)(L.put_list(~D.Ty,~L.put_domain_type,x0,rest1)),x0,rest1,M.Reading{x0,x1,x2},tail,list_fields(~D.Ty,~(d => y => domain_type_shape(d,y)),~L.put_domain_type,~(d => L.read_domain_type(d)),~(d => y => z => bound => domain_type_field(d,y,z,bound)),fuel,fuel,x0,rest1,h0),step1)

def frame_shape(+fuel: Nat,v: M.Frame) -> Type:
  match v:
    case M.Frame{+x0,+x1,+x2,+x3}: (phase_shape(fuel,x0) & (list_shape(~U32,~(d => y => Unit),fuel,fuel,x1) & parser_shape(fuel,x3)))

def frame_field(+fuel: Nat,v: M.Frame,+tail: S.Bytes,ok: frame_shape(fuel,v)) -> {L.read_frame(fuel)(L.put_frame(v,tail)) == L.Field{v,tail} : L.Parsed<M.Frame>}:
  match v:
    case M.Frame{+x0,+x1,+x2,+x3}:
      Tuple{h0,Tuple{h1,h3}} = ok
      +rest3 = L.put_parser(x3,tail)
      +rest2 = L.put_nat(x2,rest3)
      +rest1 = L.put_list(~U32,~S.be32,x1,rest2)
      step3 = consume(M.Parser,M.Frame,x3 => L.Read.pure(M.Frame,M.Frame{x0,x1,x2,x3}),
        L.read_parser(fuel)(rest3),x3,tail,M.Frame{x0,x1,x2,x3},tail,parser_field(fuel,x3,tail,h3),{==})
      step2 = consume(Nat,M.Frame,x2 => L.Read.bind(M.Parser,M.Frame,L.read_parser(fuel),x3 => L.Read.pure(M.Frame,M.Frame{x0,x1,x2,x3})),
        L.read_nat()(rest2),x2,rest3,M.Frame{x0,x1,x2,x3},tail,nat_field(x2,rest3),step3)
      step1 = consume(+List<U32>,M.Frame,x1 => L.Read.bind(Nat,M.Frame,L.read_nat(),x2 => L.Read.bind(M.Parser,M.Frame,L.read_parser(fuel),x3 => L.Read.pure(M.Frame,M.Frame{x0,x1,x2,x3}))),
        L.read_list(~U32,~(d => L.read_u32),fuel,fuel)(rest1),x1,rest2,M.Frame{x0,x1,x2,x3},tail,list_fields(~U32,~(d => y => Unit),~S.be32,~(d => L.read_u32),~(d => y => z => bound => u32_field(y,z)),fuel,fuel,x1,rest2,h1),step2)
      consume(M.Phase,M.Frame,x0 => L.Read.bind(+List<U32>,M.Frame,L.read_list(~U32,~(d => L.read_u32),fuel,fuel),x1 => L.Read.bind(Nat,M.Frame,L.read_nat(),x2 => L.Read.bind(M.Parser,M.Frame,L.read_parser(fuel),x3 => L.Read.pure(M.Frame,M.Frame{x0,x1,x2,x3})))),
        L.read_phase(fuel)(L.put_phase(x0,rest1)),x0,rest1,M.Frame{x0,x1,x2,x3},tail,phase_field(fuel,x0,rest1,h0),step1)

def episode_shape(+fuel: Nat,v: M.Episode) -> Type:
  match v:
    case M.Episode{+x0,+x1,+x2,+x3,+x4}: (domain_type_shape(fuel,x0) & (domain_type_shape(fuel,x1) & (ground_value_shape(fuel,x2) & (ground_value_shape(fuel,x3) & hq_shape(fuel,x4)))))

def episode_field(+fuel: Nat,v: M.Episode,+tail: S.Bytes,ok: episode_shape(fuel,v)) -> {L.read_episode(fuel)(L.put_episode(v,tail)) == L.Field{v,tail} : L.Parsed<M.Episode>}:
  match v:
    case M.Episode{+x0,+x1,+x2,+x3,+x4}:
      Tuple{h0,Tuple{h1,Tuple{h2,Tuple{h3,h4}}}} = ok
      +rest4 = L.put_hq(x4,tail)
      +rest3 = L.put_ground_value(x3,rest4)
      +rest2 = L.put_ground_value(x2,rest3)
      +rest1 = L.put_domain_type(x1,rest2)
      step4 = consume(H.HQ,M.Episode,x4 => L.Read.pure(M.Episode,M.Episode{x0,x1,x2,x3,x4}),
        L.read_hq(fuel)(rest4),x4,tail,M.Episode{x0,x1,x2,x3,x4},tail,hq_field(fuel,x4,tail,h4),{==})
      step3 = consume(D.Value,M.Episode,x3 => L.Read.bind(H.HQ,M.Episode,L.read_hq(fuel),x4 => L.Read.pure(M.Episode,M.Episode{x0,x1,x2,x3,x4})),
        L.read_ground_value(fuel)(rest3),x3,rest4,M.Episode{x0,x1,x2,x3,x4},tail,ground_value_field(fuel,x3,rest4,h3),step4)
      step2 = consume(D.Value,M.Episode,x2 => L.Read.bind(D.Value,M.Episode,L.read_ground_value(fuel),x3 => L.Read.bind(H.HQ,M.Episode,L.read_hq(fuel),x4 => L.Read.pure(M.Episode,M.Episode{x0,x1,x2,x3,x4}))),
        L.read_ground_value(fuel)(rest2),x2,rest3,M.Episode{x0,x1,x2,x3,x4},tail,ground_value_field(fuel,x2,rest3,h2),step3)
      step1 = consume(D.Ty,M.Episode,x1 => L.Read.bind(D.Value,M.Episode,L.read_ground_value(fuel),x2 => L.Read.bind(D.Value,M.Episode,L.read_ground_value(fuel),x3 => L.Read.bind(H.HQ,M.Episode,L.read_hq(fuel),x4 => L.Read.pure(M.Episode,M.Episode{x0,x1,x2,x3,x4})))),
        L.read_domain_type(fuel)(rest1),x1,rest2,M.Episode{x0,x1,x2,x3,x4},tail,domain_type_field(fuel,x1,rest2,h1),step2)
      consume(D.Ty,M.Episode,x0 => L.Read.bind(D.Ty,M.Episode,L.read_domain_type(fuel),x1 => L.Read.bind(D.Value,M.Episode,L.read_ground_value(fuel),x2 => L.Read.bind(D.Value,M.Episode,L.read_ground_value(fuel),x3 => L.Read.bind(H.HQ,M.Episode,L.read_hq(fuel),x4 => L.Read.pure(M.Episode,M.Episode{x0,x1,x2,x3,x4}))))),
        L.read_domain_type(fuel)(L.put_domain_type(x0,rest1)),x0,rest1,M.Episode{x0,x1,x2,x3,x4},tail,domain_type_field(fuel,x0,rest1,h0),step1)

def optional_episode_shape(+fuel: Nat,v: +Maybe<M.Episode>) -> Type:
  match v:
    case None{}: Unit
    case Some{+x0}: episode_shape(fuel,x0)

def optional_episode_field(+fuel: Nat,v: +Maybe<M.Episode>,+tail: S.Bytes,ok: optional_episode_shape(fuel,v)) -> {L.read_optional_episode(fuel)(L.put_optional_episode(v,tail)) == L.Field{v,tail} : L.Parsed<+Maybe<M.Episode>>}:
  match v:
    case None{}:
      {==}
    case Some{+x0}:
      consume(M.Episode,+Maybe<M.Episode>,x0 => L.Read.pure(+Maybe<M.Episode>,Some{x0}),
        L.read_episode(fuel)(L.put_episode(x0,tail)),x0,tail,Some{x0},tail,episode_field(fuel,x0,tail,ok),{==})

def optional_dag_shape(+fuel: Nat,v: +Maybe<D.DAG>) -> Type:
  match v:
    case None{}: Unit
    case Some{+x0}: dag_shape(fuel,x0)

def optional_dag_field(+fuel: Nat,v: +Maybe<D.DAG>,+tail: S.Bytes,ok: optional_dag_shape(fuel,v)) -> {L.read_optional_dag(fuel)(L.put_optional_dag(v,tail)) == L.Field{v,tail} : L.Parsed<+Maybe<D.DAG>>}:
  match v:
    case None{}:
      {==}
    case Some{+x0}:
      consume(D.DAG,+Maybe<D.DAG>,x0 => L.Read.pure(+Maybe<D.DAG>,Some{x0}),
        L.read_dag(fuel)(L.put_dag(x0,tail)),x0,tail,Some{x0},tail,dag_field(fuel,x0,tail,ok),{==})

def epoch_shape(+fuel: Nat,v: M.Epoch) -> Type:
  match v:
    case M.Epoch{+x0,+x1,+x2}: Unit

def epoch_field(+fuel: Nat,v: M.Epoch,+tail: S.Bytes,ok: epoch_shape(fuel,v)) -> {L.read_epoch(fuel)(L.put_epoch(v,tail)) == L.Field{v,tail} : L.Parsed<M.Epoch>}:
  match v:
    case M.Epoch{+x0,+x1,+x2}:
      +rest2 = L.put_nat(x2,tail)
      +rest1 = L.put_nat(x1,rest2)
      step2 = consume(Nat,M.Epoch,x2 => L.Read.pure(M.Epoch,M.Epoch{x0,x1,x2}),
        L.read_nat()(rest2),x2,tail,M.Epoch{x0,x1,x2},tail,nat_field(x2,tail),{==})
      step1 = consume(Nat,M.Epoch,x1 => L.Read.bind(Nat,M.Epoch,L.read_nat(),x2 => L.Read.pure(M.Epoch,M.Epoch{x0,x1,x2})),
        L.read_nat()(rest1),x1,rest2,M.Epoch{x0,x1,x2},tail,nat_field(x1,rest2),step2)
      consume(Nat,M.Epoch,x0 => L.Read.bind(Nat,M.Epoch,L.read_nat(),x1 => L.Read.bind(Nat,M.Epoch,L.read_nat(),x2 => L.Read.pure(M.Epoch,M.Epoch{x0,x1,x2}))),
        L.read_nat()(L.put_nat(x0,rest1)),x0,rest1,M.Epoch{x0,x1,x2},tail,nat_field(x0,rest1),step1)

def search_shape(+fuel: Nat,v: M.Search) -> Type:
  match v:
    case M.Search{+x0,+x1,+x2,+x3,+x4}: (optional_episode_shape(fuel,x0) & (optional_episode_shape(fuel,x1) & (optional_dag_shape(fuel,x3) & epoch_shape(fuel,x4))))

def search_field(+fuel: Nat,v: M.Search,+tail: S.Bytes,ok: search_shape(fuel,v)) -> {L.read_search(fuel)(L.put_search(v,tail)) == L.Field{v,tail} : L.Parsed<M.Search>}:
  match v:
    case M.Search{+x0,+x1,+x2,+x3,+x4}:
      Tuple{h0,Tuple{h1,Tuple{h3,h4}}} = ok
      +rest4 = L.put_epoch(x4,tail)
      +rest3 = L.put_optional_dag(x3,rest4)
      +rest2 = S.be32(x2,rest3)
      +rest1 = L.put_optional_episode(x1,rest2)
      step4 = consume(M.Epoch,M.Search,x4 => L.Read.pure(M.Search,M.Search{x0,x1,x2,x3,x4}),
        L.read_epoch(fuel)(rest4),x4,tail,M.Search{x0,x1,x2,x3,x4},tail,epoch_field(fuel,x4,tail,h4),{==})
      step3 = consume(+Maybe<D.DAG>,M.Search,x3 => L.Read.bind(M.Epoch,M.Search,L.read_epoch(fuel),x4 => L.Read.pure(M.Search,M.Search{x0,x1,x2,x3,x4})),
        L.read_optional_dag(fuel)(rest3),x3,rest4,M.Search{x0,x1,x2,x3,x4},tail,optional_dag_field(fuel,x3,rest4,h3),step4)
      step2 = consume(U32,M.Search,x2 => L.Read.bind(+Maybe<D.DAG>,M.Search,L.read_optional_dag(fuel),x3 => L.Read.bind(M.Epoch,M.Search,L.read_epoch(fuel),x4 => L.Read.pure(M.Search,M.Search{x0,x1,x2,x3,x4}))),
        L.read_u32(rest2),x2,rest3,M.Search{x0,x1,x2,x3,x4},tail,u32_field(x2,rest3),step3)
      step1 = consume(+Maybe<M.Episode>,M.Search,x1 => L.Read.bind(U32,M.Search,L.read_u32,x2 => L.Read.bind(+Maybe<D.DAG>,M.Search,L.read_optional_dag(fuel),x3 => L.Read.bind(M.Epoch,M.Search,L.read_epoch(fuel),x4 => L.Read.pure(M.Search,M.Search{x0,x1,x2,x3,x4})))),
        L.read_optional_episode(fuel)(rest1),x1,rest2,M.Search{x0,x1,x2,x3,x4},tail,optional_episode_field(fuel,x1,rest2,h1),step2)
      consume(+Maybe<M.Episode>,M.Search,x0 => L.Read.bind(+Maybe<M.Episode>,M.Search,L.read_optional_episode(fuel),x1 => L.Read.bind(U32,M.Search,L.read_u32,x2 => L.Read.bind(+Maybe<D.DAG>,M.Search,L.read_optional_dag(fuel),x3 => L.Read.bind(M.Epoch,M.Search,L.read_epoch(fuel),x4 => L.Read.pure(M.Search,M.Search{x0,x1,x2,x3,x4}))))),
        L.read_optional_episode(fuel)(L.put_optional_episode(x0,rest1)),x0,rest1,M.Search{x0,x1,x2,x3,x4},tail,optional_episode_field(fuel,x0,rest1,h0),step1)

def terms_shape(+fuel: Nat,v: M.Frozen) -> Type:
  match v:
    case M.Frozen{+x0,+x1,+x2,+x3,+x4}: (contract_shape(fuel,x2) & (dag_shape(fuel,x3) & dag_shape(fuel,x4)))

def terms_field(+fuel: Nat,v: M.Frozen,+tail: S.Bytes,ok: terms_shape(fuel,v)) -> {L.read_terms(fuel)(L.put_terms(v,tail)) == L.Field{v,tail} : L.Parsed<M.Frozen>}:
  match v:
    case M.Frozen{+x0,+x1,+x2,+x3,+x4}:
      Tuple{h2,Tuple{h3,h4}} = ok
      +rest4 = L.put_dag(x4,tail)
      +rest3 = L.put_dag(x3,rest4)
      +rest2 = L.put_contract(x2,rest3)
      +rest1 = S.be32(x1,rest2)
      step4 = consume(D.DAG,M.Frozen,x4 => L.Read.pure(M.Frozen,M.Frozen{x0,x1,x2,x3,x4}),
        L.read_dag(fuel)(rest4),x4,tail,M.Frozen{x0,x1,x2,x3,x4},tail,dag_field(fuel,x4,tail,h4),{==})
      step3 = consume(D.DAG,M.Frozen,x3 => L.Read.bind(D.DAG,M.Frozen,L.read_dag(fuel),x4 => L.Read.pure(M.Frozen,M.Frozen{x0,x1,x2,x3,x4})),
        L.read_dag(fuel)(rest3),x3,rest4,M.Frozen{x0,x1,x2,x3,x4},tail,dag_field(fuel,x3,rest4,h3),step4)
      step2 = consume(M.Contract,M.Frozen,x2 => L.Read.bind(D.DAG,M.Frozen,L.read_dag(fuel),x3 => L.Read.bind(D.DAG,M.Frozen,L.read_dag(fuel),x4 => L.Read.pure(M.Frozen,M.Frozen{x0,x1,x2,x3,x4}))),
        L.read_contract(fuel)(rest2),x2,rest3,M.Frozen{x0,x1,x2,x3,x4},tail,contract_field(fuel,x2,rest3,h2),step3)
      step1 = consume(U32,M.Frozen,x1 => L.Read.bind(M.Contract,M.Frozen,L.read_contract(fuel),x2 => L.Read.bind(D.DAG,M.Frozen,L.read_dag(fuel),x3 => L.Read.bind(D.DAG,M.Frozen,L.read_dag(fuel),x4 => L.Read.pure(M.Frozen,M.Frozen{x0,x1,x2,x3,x4})))),
        L.read_u32(rest1),x1,rest2,M.Frozen{x0,x1,x2,x3,x4},tail,u32_field(x1,rest2),step2)
      consume(U32,M.Frozen,x0 => L.Read.bind(U32,M.Frozen,L.read_u32,x1 => L.Read.bind(M.Contract,M.Frozen,L.read_contract(fuel),x2 => L.Read.bind(D.DAG,M.Frozen,L.read_dag(fuel),x3 => L.Read.bind(D.DAG,M.Frozen,L.read_dag(fuel),x4 => L.Read.pure(M.Frozen,M.Frozen{x0,x1,x2,x3,x4}))))),
        L.read_u32(S.be32(x0,rest1)),x0,rest1,M.Frozen{x0,x1,x2,x3,x4},tail,u32_field(x0,rest1),step1)

def trial_commit_shape(+fuel: Nat,v: M.TrialCommit) -> Type:
  match v:
    case M.TrialCommit{+x0,+x1,+x2,+x3,+x4,+x5,+x6}: (terms_shape(fuel,x0) & (alphabet_shape(fuel,x1) & list_shape(~U32,~(d => y => Unit),fuel,fuel,x4)))

def trial_commit_field(+fuel: Nat,v: M.TrialCommit,+tail: S.Bytes,ok: trial_commit_shape(fuel,v)) -> {L.read_trial_commit(fuel)(L.put_trial_commit(v,tail)) == L.Field{v,tail} : L.Parsed<M.TrialCommit>}:
  match v:
    case M.TrialCommit{+x0,+x1,+x2,+x3,+x4,+x5,+x6}:
      Tuple{h0,Tuple{h1,h4}} = ok
      +rest6 = L.put_nat(x6,tail)
      +rest5 = S.be32(x5,rest6)
      +rest4 = L.put_list(~U32,~S.be32,x4,rest5)
      +rest3 = L.put_nat(x3,rest4)
      +rest2 = S.be32(x2,rest3)
      +rest1 = L.put_alphabet(x1,rest2)
      step6 = consume(Nat,M.TrialCommit,x6 => L.Read.pure(M.TrialCommit,M.TrialCommit{x0,x1,x2,x3,x4,x5,x6}),
        L.read_nat()(rest6),x6,tail,M.TrialCommit{x0,x1,x2,x3,x4,x5,x6},tail,nat_field(x6,tail),{==})
      step5 = consume(U32,M.TrialCommit,x5 => L.Read.bind(Nat,M.TrialCommit,L.read_nat(),x6 => L.Read.pure(M.TrialCommit,M.TrialCommit{x0,x1,x2,x3,x4,x5,x6})),
        L.read_u32(rest5),x5,rest6,M.TrialCommit{x0,x1,x2,x3,x4,x5,x6},tail,u32_field(x5,rest6),step6)
      step4 = consume(+List<U32>,M.TrialCommit,x4 => L.Read.bind(U32,M.TrialCommit,L.read_u32,x5 => L.Read.bind(Nat,M.TrialCommit,L.read_nat(),x6 => L.Read.pure(M.TrialCommit,M.TrialCommit{x0,x1,x2,x3,x4,x5,x6}))),
        L.read_list(~U32,~(d => L.read_u32),fuel,fuel)(rest4),x4,rest5,M.TrialCommit{x0,x1,x2,x3,x4,x5,x6},tail,list_fields(~U32,~(d => y => Unit),~S.be32,~(d => L.read_u32),~(d => y => z => bound => u32_field(y,z)),fuel,fuel,x4,rest5,h4),step5)
      step3 = consume(Nat,M.TrialCommit,x3 => L.Read.bind(+List<U32>,M.TrialCommit,L.read_list(~U32,~(d => L.read_u32),fuel,fuel),x4 => L.Read.bind(U32,M.TrialCommit,L.read_u32,x5 => L.Read.bind(Nat,M.TrialCommit,L.read_nat(),x6 => L.Read.pure(M.TrialCommit,M.TrialCommit{x0,x1,x2,x3,x4,x5,x6})))),
        L.read_nat()(rest3),x3,rest4,M.TrialCommit{x0,x1,x2,x3,x4,x5,x6},tail,nat_field(x3,rest4),step4)
      step2 = consume(U32,M.TrialCommit,x2 => L.Read.bind(Nat,M.TrialCommit,L.read_nat(),x3 => L.Read.bind(+List<U32>,M.TrialCommit,L.read_list(~U32,~(d => L.read_u32),fuel,fuel),x4 => L.Read.bind(U32,M.TrialCommit,L.read_u32,x5 => L.Read.bind(Nat,M.TrialCommit,L.read_nat(),x6 => L.Read.pure(M.TrialCommit,M.TrialCommit{x0,x1,x2,x3,x4,x5,x6}))))),
        L.read_u32(rest2),x2,rest3,M.TrialCommit{x0,x1,x2,x3,x4,x5,x6},tail,u32_field(x2,rest3),step3)
      step1 = consume(M.Alphabet,M.TrialCommit,x1 => L.Read.bind(U32,M.TrialCommit,L.read_u32,x2 => L.Read.bind(Nat,M.TrialCommit,L.read_nat(),x3 => L.Read.bind(+List<U32>,M.TrialCommit,L.read_list(~U32,~(d => L.read_u32),fuel,fuel),x4 => L.Read.bind(U32,M.TrialCommit,L.read_u32,x5 => L.Read.bind(Nat,M.TrialCommit,L.read_nat(),x6 => L.Read.pure(M.TrialCommit,M.TrialCommit{x0,x1,x2,x3,x4,x5,x6})))))),
        L.read_alphabet(fuel)(rest1),x1,rest2,M.TrialCommit{x0,x1,x2,x3,x4,x5,x6},tail,alphabet_field(fuel,x1,rest2,h1),step2)
      consume(M.Frozen,M.TrialCommit,x0 => L.Read.bind(M.Alphabet,M.TrialCommit,L.read_alphabet(fuel),x1 => L.Read.bind(U32,M.TrialCommit,L.read_u32,x2 => L.Read.bind(Nat,M.TrialCommit,L.read_nat(),x3 => L.Read.bind(+List<U32>,M.TrialCommit,L.read_list(~U32,~(d => L.read_u32),fuel,fuel),x4 => L.Read.bind(U32,M.TrialCommit,L.read_u32,x5 => L.Read.bind(Nat,M.TrialCommit,L.read_nat(),x6 => L.Read.pure(M.TrialCommit,M.TrialCommit{x0,x1,x2,x3,x4,x5,x6}))))))),
        L.read_terms(fuel)(L.put_terms(x0,rest1)),x0,rest1,M.TrialCommit{x0,x1,x2,x3,x4,x5,x6},tail,terms_field(fuel,x0,rest1,h0),step1)

def loss_shape(+fuel: Nat,v: M.Loss) -> Type:
  match v:
    case M.Loss{+x0,+x1,+x2}: Unit

def loss_field(+fuel: Nat,v: M.Loss,+tail: S.Bytes,ok: loss_shape(fuel,v)) -> {L.read_loss(fuel)(L.put_loss(v,tail)) == L.Field{v,tail} : L.Parsed<M.Loss>}:
  match v:
    case M.Loss{+x0,+x1,+x2}:
      +rest2 = L.put_nat(x2,tail)
      +rest1 = L.put_nat(x1,rest2)
      step2 = consume(Nat,M.Loss,x2 => L.Read.pure(M.Loss,M.Loss{x0,x1,x2}),
        L.read_nat()(rest2),x2,tail,M.Loss{x0,x1,x2},tail,nat_field(x2,tail),{==})
      step1 = consume(Nat,M.Loss,x1 => L.Read.bind(Nat,M.Loss,L.read_nat(),x2 => L.Read.pure(M.Loss,M.Loss{x0,x1,x2})),
        L.read_nat()(rest1),x1,rest2,M.Loss{x0,x1,x2},tail,nat_field(x1,rest2),step2)
      consume(Nat,M.Loss,x0 => L.Read.bind(Nat,M.Loss,L.read_nat(),x1 => L.Read.bind(Nat,M.Loss,L.read_nat(),x2 => L.Read.pure(M.Loss,M.Loss{x0,x1,x2}))),
        L.read_nat()(L.put_nat(x0,rest1)),x0,rest1,M.Loss{x0,x1,x2},tail,nat_field(x0,rest1),step1)

def validation_shape(+fuel: Nat,v: M.Validation) -> Type:
  match v:
    case M.Validation{+x0,+x1,+x2}: (trial_commit_shape(fuel,x0) & (frame_shape(fuel,x1) & loss_shape(fuel,x2)))

def validation_field(+fuel: Nat,v: M.Validation,+tail: S.Bytes,ok: validation_shape(fuel,v)) -> {L.read_validation(fuel)(L.put_validation(v,tail)) == L.Field{v,tail} : L.Parsed<M.Validation>}:
  match v:
    case M.Validation{+x0,+x1,+x2}:
      Tuple{h0,Tuple{h1,h2}} = ok
      +rest2 = L.put_loss(x2,tail)
      +rest1 = L.put_frame(x1,rest2)
      step2 = consume(M.Loss,M.Validation,x2 => L.Read.pure(M.Validation,M.Validation{x0,x1,x2}),
        L.read_loss(fuel)(rest2),x2,tail,M.Validation{x0,x1,x2},tail,loss_field(fuel,x2,tail,h2),{==})
      step1 = consume(M.Frame,M.Validation,x1 => L.Read.bind(M.Loss,M.Validation,L.read_loss(fuel),x2 => L.Read.pure(M.Validation,M.Validation{x0,x1,x2})),
        L.read_frame(fuel)(rest1),x1,rest2,M.Validation{x0,x1,x2},tail,frame_field(fuel,x1,rest2,h1),step2)
      consume(M.TrialCommit,M.Validation,x0 => L.Read.bind(M.Frame,M.Validation,L.read_frame(fuel),x1 => L.Read.bind(M.Loss,M.Validation,L.read_loss(fuel),x2 => L.Read.pure(M.Validation,M.Validation{x0,x1,x2}))),
        L.read_trial_commit(fuel)(L.put_trial_commit(x0,rest1)),x0,rest1,M.Validation{x0,x1,x2},tail,trial_commit_field(fuel,x0,rest1,h0),step1)

def mdl_pending_shape(+fuel: Nat,v: M.Pending) -> Type:
  match v:
    case M.Vacant{}: Unit
    case M.Aligning{+x0,+x1,+x2}: dag_shape(fuel,x1)
    case M.Validating{+x0,+x1}: validation_shape(fuel,x1)

def mdl_pending_field(+fuel: Nat,v: M.Pending,+tail: S.Bytes,ok: mdl_pending_shape(fuel,v)) -> {L.read_mdl_pending(fuel)(L.put_mdl_pending(v,tail)) == L.Field{v,tail} : L.Parsed<M.Pending>}:
  match v:
    case M.Vacant{}:
      {==}
    case M.Aligning{+x0,+x1,+x2}:
      +rest2 = S.be32(x2,tail)
      +rest1 = L.put_dag(x1,rest2)
      step2 = consume(U32,M.Pending,x2 => L.Read.pure(M.Pending,M.Aligning{x0,x1,x2}),
        L.read_u32(rest2),x2,tail,M.Aligning{x0,x1,x2},tail,u32_field(x2,tail),{==})
      step1 = consume(D.DAG,M.Pending,x1 => L.Read.bind(U32,M.Pending,L.read_u32,x2 => L.Read.pure(M.Pending,M.Aligning{x0,x1,x2})),
        L.read_dag(fuel)(rest1),x1,rest2,M.Aligning{x0,x1,x2},tail,dag_field(fuel,x1,rest2,ok),step2)
      consume(Nat,M.Pending,x0 => L.Read.bind(D.DAG,M.Pending,L.read_dag(fuel),x1 => L.Read.bind(U32,M.Pending,L.read_u32,x2 => L.Read.pure(M.Pending,M.Aligning{x0,x1,x2}))),
        L.read_nat()(L.put_nat(x0,rest1)),x0,rest1,M.Aligning{x0,x1,x2},tail,nat_field(x0,rest1),step1)
    case M.Validating{+x0,+x1}:
      +rest1 = L.put_validation(x1,tail)
      step1 = consume(M.Validation,M.Pending,x1 => L.Read.pure(M.Pending,M.Validating{x0,x1}),
        L.read_validation(fuel)(rest1),x1,tail,M.Validating{x0,x1},tail,validation_field(fuel,x1,tail,ok),{==})
      consume(Nat,M.Pending,x0 => L.Read.bind(M.Validation,M.Pending,L.read_validation(fuel),x1 => L.Read.pure(M.Pending,M.Validating{x0,x1})),
        L.read_nat()(L.put_nat(x0,rest1)),x0,rest1,M.Validating{x0,x1},tail,nat_field(x0,rest1),step1)

def bill_shape(+fuel: Nat,v: M.Record) -> Type:
  match v:
    case M.Record{+x0,+x1,+x2,+x3,+x4}: (mag_shape(fuel,x1) & mag_shape(fuel,x3))

def bill_field(+fuel: Nat,v: M.Record,+tail: S.Bytes,ok: bill_shape(fuel,v)) -> {L.read_bill(fuel)(L.put_bill(v,tail)) == L.Field{v,tail} : L.Parsed<M.Record>}:
  match v:
    case M.Record{+x0,+x1,+x2,+x3,+x4}:
      Tuple{h1,h3} = ok
      +rest4 = L.put_nat(x4,tail)
      +rest3 = L.put_mag(x3,rest4)
      +rest2 = L.put_nat(x2,rest3)
      +rest1 = L.put_mag(x1,rest2)
      step4 = consume(Nat,M.Record,x4 => L.Read.pure(M.Record,M.Record{x0,x1,x2,x3,x4}),
        L.read_nat()(rest4),x4,tail,M.Record{x0,x1,x2,x3,x4},tail,nat_field(x4,tail),{==})
      step3 = consume(H.Mag,M.Record,x3 => L.Read.bind(Nat,M.Record,L.read_nat(),x4 => L.Read.pure(M.Record,M.Record{x0,x1,x2,x3,x4})),
        L.read_mag(fuel)(rest3),x3,rest4,M.Record{x0,x1,x2,x3,x4},tail,mag_field(fuel,x3,rest4,h3),step4)
      step2 = consume(Nat,M.Record,x2 => L.Read.bind(H.Mag,M.Record,L.read_mag(fuel),x3 => L.Read.bind(Nat,M.Record,L.read_nat(),x4 => L.Read.pure(M.Record,M.Record{x0,x1,x2,x3,x4}))),
        L.read_nat()(rest2),x2,rest3,M.Record{x0,x1,x2,x3,x4},tail,nat_field(x2,rest3),step3)
      step1 = consume(H.Mag,M.Record,x1 => L.Read.bind(Nat,M.Record,L.read_nat(),x2 => L.Read.bind(H.Mag,M.Record,L.read_mag(fuel),x3 => L.Read.bind(Nat,M.Record,L.read_nat(),x4 => L.Read.pure(M.Record,M.Record{x0,x1,x2,x3,x4})))),
        L.read_mag(fuel)(rest1),x1,rest2,M.Record{x0,x1,x2,x3,x4},tail,mag_field(fuel,x1,rest2,h1),step2)
      consume(Nat,M.Record,x0 => L.Read.bind(H.Mag,M.Record,L.read_mag(fuel),x1 => L.Read.bind(Nat,M.Record,L.read_nat(),x2 => L.Read.bind(H.Mag,M.Record,L.read_mag(fuel),x3 => L.Read.bind(Nat,M.Record,L.read_nat(),x4 => L.Read.pure(M.Record,M.Record{x0,x1,x2,x3,x4}))))),
        L.read_nat()(L.put_nat(x0,rest1)),x0,rest1,M.Record{x0,x1,x2,x3,x4},tail,nat_field(x0,rest1),step1)

def certificate_shape(+fuel: Nat,v: M.CertReceipt) -> Type:
  match v:
    case M.CertReceipt{+x0,+x1,+x2,+x3,+x4,+x5,+x6}: (contract_shape(fuel,x2) & (bill_shape(fuel,x3) & loss_shape(fuel,x4)))

def certificate_field(+fuel: Nat,v: M.CertReceipt,+tail: S.Bytes,ok: certificate_shape(fuel,v)) -> {L.read_certificate(fuel)(L.put_certificate(v,tail)) == L.Field{v,tail} : L.Parsed<M.CertReceipt>}:
  match v:
    case M.CertReceipt{+x0,+x1,+x2,+x3,+x4,+x5,+x6}:
      Tuple{h2,Tuple{h3,h4}} = ok
      +rest6 = L.put_nat(x6,tail)
      +rest5 = S.be32(x5,rest6)
      +rest4 = L.put_loss(x4,rest5)
      +rest3 = L.put_bill(x3,rest4)
      +rest2 = L.put_contract(x2,rest3)
      +rest1 = S.be32(x1,rest2)
      step6 = consume(Nat,M.CertReceipt,x6 => L.Read.pure(M.CertReceipt,M.CertReceipt{x0,x1,x2,x3,x4,x5,x6}),
        L.read_nat()(rest6),x6,tail,M.CertReceipt{x0,x1,x2,x3,x4,x5,x6},tail,nat_field(x6,tail),{==})
      step5 = consume(U32,M.CertReceipt,x5 => L.Read.bind(Nat,M.CertReceipt,L.read_nat(),x6 => L.Read.pure(M.CertReceipt,M.CertReceipt{x0,x1,x2,x3,x4,x5,x6})),
        L.read_u32(rest5),x5,rest6,M.CertReceipt{x0,x1,x2,x3,x4,x5,x6},tail,u32_field(x5,rest6),step6)
      step4 = consume(M.Loss,M.CertReceipt,x4 => L.Read.bind(U32,M.CertReceipt,L.read_u32,x5 => L.Read.bind(Nat,M.CertReceipt,L.read_nat(),x6 => L.Read.pure(M.CertReceipt,M.CertReceipt{x0,x1,x2,x3,x4,x5,x6}))),
        L.read_loss(fuel)(rest4),x4,rest5,M.CertReceipt{x0,x1,x2,x3,x4,x5,x6},tail,loss_field(fuel,x4,rest5,h4),step5)
      step3 = consume(M.Record,M.CertReceipt,x3 => L.Read.bind(M.Loss,M.CertReceipt,L.read_loss(fuel),x4 => L.Read.bind(U32,M.CertReceipt,L.read_u32,x5 => L.Read.bind(Nat,M.CertReceipt,L.read_nat(),x6 => L.Read.pure(M.CertReceipt,M.CertReceipt{x0,x1,x2,x3,x4,x5,x6})))),
        L.read_bill(fuel)(rest3),x3,rest4,M.CertReceipt{x0,x1,x2,x3,x4,x5,x6},tail,bill_field(fuel,x3,rest4,h3),step4)
      step2 = consume(M.Contract,M.CertReceipt,x2 => L.Read.bind(M.Record,M.CertReceipt,L.read_bill(fuel),x3 => L.Read.bind(M.Loss,M.CertReceipt,L.read_loss(fuel),x4 => L.Read.bind(U32,M.CertReceipt,L.read_u32,x5 => L.Read.bind(Nat,M.CertReceipt,L.read_nat(),x6 => L.Read.pure(M.CertReceipt,M.CertReceipt{x0,x1,x2,x3,x4,x5,x6}))))),
        L.read_contract(fuel)(rest2),x2,rest3,M.CertReceipt{x0,x1,x2,x3,x4,x5,x6},tail,contract_field(fuel,x2,rest3,h2),step3)
      step1 = consume(U32,M.CertReceipt,x1 => L.Read.bind(M.Contract,M.CertReceipt,L.read_contract(fuel),x2 => L.Read.bind(M.Record,M.CertReceipt,L.read_bill(fuel),x3 => L.Read.bind(M.Loss,M.CertReceipt,L.read_loss(fuel),x4 => L.Read.bind(U32,M.CertReceipt,L.read_u32,x5 => L.Read.bind(Nat,M.CertReceipt,L.read_nat(),x6 => L.Read.pure(M.CertReceipt,M.CertReceipt{x0,x1,x2,x3,x4,x5,x6})))))),
        L.read_u32(rest1),x1,rest2,M.CertReceipt{x0,x1,x2,x3,x4,x5,x6},tail,u32_field(x1,rest2),step2)
      consume(U32,M.CertReceipt,x0 => L.Read.bind(U32,M.CertReceipt,L.read_u32,x1 => L.Read.bind(M.Contract,M.CertReceipt,L.read_contract(fuel),x2 => L.Read.bind(M.Record,M.CertReceipt,L.read_bill(fuel),x3 => L.Read.bind(M.Loss,M.CertReceipt,L.read_loss(fuel),x4 => L.Read.bind(U32,M.CertReceipt,L.read_u32,x5 => L.Read.bind(Nat,M.CertReceipt,L.read_nat(),x6 => L.Read.pure(M.CertReceipt,M.CertReceipt{x0,x1,x2,x3,x4,x5,x6}))))))),
        L.read_u32(S.be32(x0,rest1)),x0,rest1,M.CertReceipt{x0,x1,x2,x3,x4,x5,x6},tail,u32_field(x0,rest1),step1)

def reason_shape(+fuel: Nat,v: M.RejectReason) -> Type:
  match v:
    case M.BadShape{}: Unit
    case M.BadContract{}: Unit
    case M.BadTyping{}: Unit
    case M.Disagreement{}: Unit
    case M.NoReuse{}: Unit
    case M.Inflation{}: Unit
    case M.PredictiveLoss{}: Unit
    case M.UniformThreshold{}: Unit
    case M.DebitDenied{}: Unit
    case M.StaleOffer{}: Unit
    case M.TraceMismatch{}: Unit

def reason_field(+fuel: Nat,v: M.RejectReason,+tail: S.Bytes,ok: reason_shape(fuel,v)) -> {L.read_reason(fuel)(L.put_reason(v,tail)) == L.Field{v,tail} : L.Parsed<M.RejectReason>}:
  match v:
    case M.BadShape{}:
      {==}
    case M.BadContract{}:
      {==}
    case M.BadTyping{}:
      {==}
    case M.Disagreement{}:
      {==}
    case M.NoReuse{}:
      {==}
    case M.Inflation{}:
      {==}
    case M.PredictiveLoss{}:
      {==}
    case M.UniformThreshold{}:
      {==}
    case M.DebitDenied{}:
      {==}
    case M.StaleOffer{}:
      {==}
    case M.TraceMismatch{}:
      {==}

def outcome_shape(+fuel: Nat,v: M.Admission) -> Type:
  match v:
    case M.Admitted{+x0,+x1}: (mdl_market_shape(fuel,x0) & certificate_shape(fuel,x1))
    case M.Rejected{+x0,+x1}: (mdl_market_shape(fuel,x0) & reason_shape(fuel,x1))

def outcome_field(+fuel: Nat,v: M.Admission,+tail: S.Bytes,ok: outcome_shape(fuel,v)) -> {L.read_outcome(fuel)(L.put_outcome(v,tail)) == L.Field{v,tail} : L.Parsed<M.Admission>}:
  match v:
    case M.Admitted{+x0,+x1}:
      Tuple{h0,h1} = ok
      +rest1 = L.put_certificate(x1,tail)
      step1 = consume(M.CertReceipt,M.Admission,x1 => L.Read.pure(M.Admission,M.Admitted{x0,x1}),
        L.read_certificate(fuel)(rest1),x1,tail,M.Admitted{x0,x1},tail,certificate_field(fuel,x1,tail,h1),{==})
      consume(M.Market,M.Admission,x0 => L.Read.bind(M.CertReceipt,M.Admission,L.read_certificate(fuel),x1 => L.Read.pure(M.Admission,M.Admitted{x0,x1})),
        L.read_mdl_market(fuel)(L.put_mdl_market(x0,rest1)),x0,rest1,M.Admitted{x0,x1},tail,mdl_market_field(fuel,x0,rest1,h0),step1)
    case M.Rejected{+x0,+x1}:
      Tuple{h0,h1} = ok
      +rest1 = L.put_reason(x1,tail)
      step1 = consume(M.RejectReason,M.Admission,x1 => L.Read.pure(M.Admission,M.Rejected{x0,x1}),
        L.read_reason(fuel)(rest1),x1,tail,M.Rejected{x0,x1},tail,reason_field(fuel,x1,tail,h1),{==})
      consume(M.Market,M.Admission,x0 => L.Read.bind(M.RejectReason,M.Admission,L.read_reason(fuel),x1 => L.Read.pure(M.Admission,M.Rejected{x0,x1})),
        L.read_mdl_market(fuel)(L.put_mdl_market(x0,rest1)),x0,rest1,M.Rejected{x0,x1},tail,mdl_market_field(fuel,x0,rest1,h0),step1)

def optional_outcome_shape(+fuel: Nat,v: +Maybe<M.Admission>) -> Type:
  match v:
    case None{}: Unit
    case Some{+x0}: outcome_shape(fuel,x0)

def optional_outcome_field(+fuel: Nat,v: +Maybe<M.Admission>,+tail: S.Bytes,ok: optional_outcome_shape(fuel,v)) -> {L.read_optional_outcome(fuel)(L.put_optional_outcome(v,tail)) == L.Field{v,tail} : L.Parsed<+Maybe<M.Admission>>}:
  match v:
    case None{}:
      {==}
    case Some{+x0}:
      consume(M.Admission,+Maybe<M.Admission>,x0 => L.Read.pure(+Maybe<M.Admission>,Some{x0}),
        L.read_outcome(fuel)(L.put_outcome(x0,tail)),x0,tail,Some{x0},tail,outcome_field(fuel,x0,tail,ok),{==})

def learner_shape(+fuel: Nat,v: M.Learner) -> Type:
  match v:
    case M.Learner{+x0,+x1,+x2,+x3,+x4,+x5,+x6,+x7,+x8}: (mdl_market_shape(fuel,x0) & (alphabet_shape(fuel,x2) & (frame_shape(fuel,x3) & (search_shape(fuel,x4) & (mdl_pending_shape(fuel,x5) & optional_outcome_shape(fuel,x6))))))

def learner_field(+fuel: Nat,v: M.Learner,+tail: S.Bytes,ok: learner_shape(fuel,v)) -> {L.read_learner(fuel)(L.put_learner(v,tail)) == L.Field{v,tail} : L.Parsed<M.Learner>}:
  match v:
    case M.Learner{+x0,+x1,+x2,+x3,+x4,+x5,+x6,+x7,+x8}:
      Tuple{h0,Tuple{h2,Tuple{h3,Tuple{h4,Tuple{h5,h6}}}}} = ok
      +rest8 = L.put_nat(x8,tail)
      +rest7 = S.be32(x7,rest8)
      +rest6 = L.put_optional_outcome(x6,rest7)
      +rest5 = L.put_mdl_pending(x5,rest6)
      +rest4 = L.put_search(x4,rest5)
      +rest3 = L.put_frame(x3,rest4)
      +rest2 = L.put_alphabet(x2,rest3)
      +rest1 = S.be32(x1,rest2)
      step8 = consume(Nat,M.Learner,x8 => L.Read.pure(M.Learner,M.Learner{x0,x1,x2,x3,x4,x5,x6,x7,x8}),
        L.read_nat()(rest8),x8,tail,M.Learner{x0,x1,x2,x3,x4,x5,x6,x7,x8},tail,nat_field(x8,tail),{==})
      step7 = consume(U32,M.Learner,x7 => L.Read.bind(Nat,M.Learner,L.read_nat(),x8 => L.Read.pure(M.Learner,M.Learner{x0,x1,x2,x3,x4,x5,x6,x7,x8})),
        L.read_u32(rest7),x7,rest8,M.Learner{x0,x1,x2,x3,x4,x5,x6,x7,x8},tail,u32_field(x7,rest8),step8)
      step6 = consume(+Maybe<M.Admission>,M.Learner,x6 => L.Read.bind(U32,M.Learner,L.read_u32,x7 => L.Read.bind(Nat,M.Learner,L.read_nat(),x8 => L.Read.pure(M.Learner,M.Learner{x0,x1,x2,x3,x4,x5,x6,x7,x8}))),
        L.read_optional_outcome(fuel)(rest6),x6,rest7,M.Learner{x0,x1,x2,x3,x4,x5,x6,x7,x8},tail,optional_outcome_field(fuel,x6,rest7,h6),step7)
      step5 = consume(M.Pending,M.Learner,x5 => L.Read.bind(+Maybe<M.Admission>,M.Learner,L.read_optional_outcome(fuel),x6 => L.Read.bind(U32,M.Learner,L.read_u32,x7 => L.Read.bind(Nat,M.Learner,L.read_nat(),x8 => L.Read.pure(M.Learner,M.Learner{x0,x1,x2,x3,x4,x5,x6,x7,x8})))),
        L.read_mdl_pending(fuel)(rest5),x5,rest6,M.Learner{x0,x1,x2,x3,x4,x5,x6,x7,x8},tail,mdl_pending_field(fuel,x5,rest6,h5),step6)
      step4 = consume(M.Search,M.Learner,x4 => L.Read.bind(M.Pending,M.Learner,L.read_mdl_pending(fuel),x5 => L.Read.bind(+Maybe<M.Admission>,M.Learner,L.read_optional_outcome(fuel),x6 => L.Read.bind(U32,M.Learner,L.read_u32,x7 => L.Read.bind(Nat,M.Learner,L.read_nat(),x8 => L.Read.pure(M.Learner,M.Learner{x0,x1,x2,x3,x4,x5,x6,x7,x8}))))),
        L.read_search(fuel)(rest4),x4,rest5,M.Learner{x0,x1,x2,x3,x4,x5,x6,x7,x8},tail,search_field(fuel,x4,rest5,h4),step5)
      step3 = consume(M.Frame,M.Learner,x3 => L.Read.bind(M.Search,M.Learner,L.read_search(fuel),x4 => L.Read.bind(M.Pending,M.Learner,L.read_mdl_pending(fuel),x5 => L.Read.bind(+Maybe<M.Admission>,M.Learner,L.read_optional_outcome(fuel),x6 => L.Read.bind(U32,M.Learner,L.read_u32,x7 => L.Read.bind(Nat,M.Learner,L.read_nat(),x8 => L.Read.pure(M.Learner,M.Learner{x0,x1,x2,x3,x4,x5,x6,x7,x8})))))),
        L.read_frame(fuel)(rest3),x3,rest4,M.Learner{x0,x1,x2,x3,x4,x5,x6,x7,x8},tail,frame_field(fuel,x3,rest4,h3),step4)
      step2 = consume(M.Alphabet,M.Learner,x2 => L.Read.bind(M.Frame,M.Learner,L.read_frame(fuel),x3 => L.Read.bind(M.Search,M.Learner,L.read_search(fuel),x4 => L.Read.bind(M.Pending,M.Learner,L.read_mdl_pending(fuel),x5 => L.Read.bind(+Maybe<M.Admission>,M.Learner,L.read_optional_outcome(fuel),x6 => L.Read.bind(U32,M.Learner,L.read_u32,x7 => L.Read.bind(Nat,M.Learner,L.read_nat(),x8 => L.Read.pure(M.Learner,M.Learner{x0,x1,x2,x3,x4,x5,x6,x7,x8}))))))),
        L.read_alphabet(fuel)(rest2),x2,rest3,M.Learner{x0,x1,x2,x3,x4,x5,x6,x7,x8},tail,alphabet_field(fuel,x2,rest3,h2),step3)
      step1 = consume(U32,M.Learner,x1 => L.Read.bind(M.Alphabet,M.Learner,L.read_alphabet(fuel),x2 => L.Read.bind(M.Frame,M.Learner,L.read_frame(fuel),x3 => L.Read.bind(M.Search,M.Learner,L.read_search(fuel),x4 => L.Read.bind(M.Pending,M.Learner,L.read_mdl_pending(fuel),x5 => L.Read.bind(+Maybe<M.Admission>,M.Learner,L.read_optional_outcome(fuel),x6 => L.Read.bind(U32,M.Learner,L.read_u32,x7 => L.Read.bind(Nat,M.Learner,L.read_nat(),x8 => L.Read.pure(M.Learner,M.Learner{x0,x1,x2,x3,x4,x5,x6,x7,x8})))))))),
        L.read_u32(rest1),x1,rest2,M.Learner{x0,x1,x2,x3,x4,x5,x6,x7,x8},tail,u32_field(x1,rest2),step2)
      consume(M.Market,M.Learner,x0 => L.Read.bind(U32,M.Learner,L.read_u32,x1 => L.Read.bind(M.Alphabet,M.Learner,L.read_alphabet(fuel),x2 => L.Read.bind(M.Frame,M.Learner,L.read_frame(fuel),x3 => L.Read.bind(M.Search,M.Learner,L.read_search(fuel),x4 => L.Read.bind(M.Pending,M.Learner,L.read_mdl_pending(fuel),x5 => L.Read.bind(+Maybe<M.Admission>,M.Learner,L.read_optional_outcome(fuel),x6 => L.Read.bind(U32,M.Learner,L.read_u32,x7 => L.Read.bind(Nat,M.Learner,L.read_nat(),x8 => L.Read.pure(M.Learner,M.Learner{x0,x1,x2,x3,x4,x5,x6,x7,x8}))))))))),
        L.read_mdl_market(fuel)(L.put_mdl_market(x0,rest1)),x0,rest1,M.Learner{x0,x1,x2,x3,x4,x5,x6,x7,x8},tail,mdl_market_field(fuel,x0,rest1,h0),step1)

def model_shape(+fuel: Nat,v: L.Model) -> Type:
  match v:
    case L.Model{+x0,+x1,L.Direct{+x2}}: (components_shape(fuel,x0) & learner_shape(fuel,x2))

    case L.Model{_,_,L.UninhabitedImage{_,_}}: Empty

def model_field(+fuel: Nat,v: L.Model,+tail: S.Bytes,ok: model_shape(fuel,v)) -> {L.read_model(fuel)(L.put_model(v,tail)) == L.Field{v,tail} : L.Parsed<L.Model>}:
  match v:
    case L.Model{+x0,+x1,L.Direct{+x2}}:
      Tuple{h0,h2} = ok
      +rest2 = L.put_learner(x2,tail)
      +rest1 = L.put_nat(x1,rest2)
      step2 = consume(M.Learner,L.Model,x2 => L.Read.pure(L.Model,L.model(x0,x1,x2)),
        L.read_learner(fuel)(rest2),x2,tail,L.model(x0,x1,x2),tail,learner_field(fuel,x2,tail,h2),{==})
      step1 = consume(Nat,L.Model,x1 => L.Read.bind(M.Learner,L.Model,L.read_learner(fuel),x2 => L.Read.pure(L.Model,L.model(x0,x1,x2))),
        L.read_nat()(rest1),x1,rest2,L.model(x0,x1,x2),tail,nat_field(x1,rest2),step2)
      consume(L.Components,L.Model,x0 => L.Read.bind(Nat,L.Model,L.read_nat(),x1 => L.Read.bind(M.Learner,L.Model,L.read_learner(fuel),x2 => L.Read.pure(L.Model,L.model(x0,x1,x2)))),
        L.read_components(fuel)(L.put_components(x0,rest1)),x0,rest1,L.model(x0,x1,x2),tail,components_field(fuel,x0,rest1,h0),step1)
    case L.Model{_,_,L.UninhabitedImage{_,empty}}:
      Empty.absurd({L.read_model(fuel)(L.put_model(v,tail)) == L.Field{v,tail} : L.Parsed<L.Model>},empty)

def history_shape(+fuel: Nat,v: L.HistoricalCapital) -> Type:
  L.HistoricalCapital{_,_,_,a,_,_,p,r} = v
  list_shape(~E.Account,~(d => y => account_shape(d,y)),fuel,fuel,a) & (pending_shape(fuel,p) & receipt_shape(fuel,r))

def history_field(+fuel: Nat,v: L.HistoricalCapital,+tail: S.Bytes,
    ok: history_shape(fuel,v)) -> {L.read_history(fuel)(L.put_history(v,tail)) == L.Field{v,tail} : L.Parsed<L.HistoricalCapital>}:
  L.HistoricalCapital{+initial,+treasury,+escrow,+accounts,+retired,+ticket,+pending,+receipt} = v
  Tuple{ab,Tuple{ps,rs}} = ok
  +rest7 = L.put_receipt(receipt,tail)
  step7 = consume(E.Receipt,L.HistoricalCapital,
      receipt => L.Read.pure(L.HistoricalCapital,L.HistoricalCapital{initial,treasury,escrow,accounts,retired,ticket,pending,receipt}),
      L.read_receipt(fuel)(rest7),receipt,tail,L.HistoricalCapital{initial,treasury,escrow,accounts,retired,ticket,pending,receipt},tail,
    receipt_field(fuel,receipt,tail,rs),{==})
  +rest6 = L.put_pending(pending,rest7)
  step6 = consume(E.Pending,L.HistoricalCapital,
      pending => L.Read.bind(E.Receipt,L.HistoricalCapital,L.read_receipt(fuel),
      receipt => L.Read.pure(L.HistoricalCapital,L.HistoricalCapital{initial,treasury,escrow,accounts,retired,ticket,pending,receipt})),
      L.read_pending(fuel)(rest6),pending,rest7,L.HistoricalCapital{initial,treasury,escrow,accounts,retired,ticket,pending,receipt},tail,
    pending_field(fuel,pending,rest7,ps),step7)
  +rest5 = S.be32(ticket,rest6)
  step5 = consume(U32,L.HistoricalCapital,
      ticket => L.Read.bind(E.Pending,L.HistoricalCapital,L.read_pending(fuel),
      pending => L.Read.bind(E.Receipt,L.HistoricalCapital,L.read_receipt(fuel),
      receipt => L.Read.pure(L.HistoricalCapital,L.HistoricalCapital{initial,treasury,escrow,accounts,retired,ticket,pending,receipt}))),
      L.read_u32(rest5),ticket,rest6,L.HistoricalCapital{initial,treasury,escrow,accounts,retired,ticket,pending,receipt},tail,
    u32_field(ticket,rest6),step6)
  +rest4 = L.put_nat(retired,rest5)
  step4 = consume(Nat,L.HistoricalCapital,
      retired => L.Read.bind(U32,L.HistoricalCapital,L.read_u32,
      ticket => L.Read.bind(E.Pending,L.HistoricalCapital,L.read_pending(fuel),
      pending => L.Read.bind(E.Receipt,L.HistoricalCapital,L.read_receipt(fuel),
      receipt => L.Read.pure(L.HistoricalCapital,L.HistoricalCapital{initial,treasury,escrow,accounts,retired,ticket,pending,receipt})))),
      L.read_nat()(rest4),retired,rest5,L.HistoricalCapital{initial,treasury,escrow,accounts,retired,ticket,pending,receipt},tail,
    nat_field(retired,rest5),step5)
  +rest3 = L.put_list(~E.Account,~L.put_account,accounts,rest4)
  step3 = consume(+List<E.Account>,L.HistoricalCapital,
      accounts => L.Read.bind(Nat,L.HistoricalCapital,L.read_nat(),
      retired => L.Read.bind(U32,L.HistoricalCapital,L.read_u32,
      ticket => L.Read.bind(E.Pending,L.HistoricalCapital,L.read_pending(fuel),
      pending => L.Read.bind(E.Receipt,L.HistoricalCapital,L.read_receipt(fuel),
      receipt => L.Read.pure(L.HistoricalCapital,L.HistoricalCapital{initial,treasury,escrow,accounts,retired,ticket,pending,receipt}))))),
      L.read_list(~E.Account,~(d => L.read_account(d)),fuel,fuel)(rest3),accounts,rest4,
      L.HistoricalCapital{initial,treasury,escrow,accounts,retired,ticket,pending,receipt},tail,
    list_fields(~E.Account,~(d => y => account_shape(d,y)),~L.put_account,~(d => L.read_account(d)),
        ~(d => y => z => h => account_field(d,y,z,h)),fuel,fuel,accounts,rest4,ab),step4)
  +rest2 = L.put_nat(escrow,rest3)
  step2 = consume(Nat,L.HistoricalCapital,
      escrow => L.Read.bind(+List<E.Account>,L.HistoricalCapital,L.read_list(~E.Account,~(d => L.read_account(d)),fuel,fuel),
      accounts => L.Read.bind(Nat,L.HistoricalCapital,L.read_nat(),
      retired => L.Read.bind(U32,L.HistoricalCapital,L.read_u32,
      ticket => L.Read.bind(E.Pending,L.HistoricalCapital,L.read_pending(fuel),
      pending => L.Read.bind(E.Receipt,L.HistoricalCapital,L.read_receipt(fuel),
      receipt => L.Read.pure(L.HistoricalCapital,L.HistoricalCapital{initial,treasury,escrow,accounts,retired,ticket,pending,receipt})))))),
      L.read_nat()(rest2),escrow,rest3,L.HistoricalCapital{initial,treasury,escrow,accounts,retired,ticket,pending,receipt},tail,
    nat_field(escrow,rest3),step3)
  +rest1 = L.put_nat(treasury,rest2)
  step1 = consume(Nat,L.HistoricalCapital,
      treasury => L.Read.bind(Nat,L.HistoricalCapital,L.read_nat(),
      escrow => L.Read.bind(+List<E.Account>,L.HistoricalCapital,L.read_list(~E.Account,~(d => L.read_account(d)),fuel,fuel),
      accounts => L.Read.bind(Nat,L.HistoricalCapital,L.read_nat(),
      retired => L.Read.bind(U32,L.HistoricalCapital,L.read_u32,
      ticket => L.Read.bind(E.Pending,L.HistoricalCapital,L.read_pending(fuel),
      pending => L.Read.bind(E.Receipt,L.HistoricalCapital,L.read_receipt(fuel),
      receipt => L.Read.pure(L.HistoricalCapital,L.HistoricalCapital{initial,treasury,escrow,accounts,retired,ticket,pending,receipt}))))))),
      L.read_nat()(rest1),treasury,rest2,L.HistoricalCapital{initial,treasury,escrow,accounts,retired,ticket,pending,receipt},tail,
    nat_field(treasury,rest2),step2)
  consume(Nat,L.HistoricalCapital,
      initial => L.Read.bind(Nat,L.HistoricalCapital,L.read_nat(),
      treasury => L.Read.bind(Nat,L.HistoricalCapital,L.read_nat(),
      escrow => L.Read.bind(+List<E.Account>,L.HistoricalCapital,L.read_list(~E.Account,~(d => L.read_account(d)),fuel,fuel),
      accounts => L.Read.bind(Nat,L.HistoricalCapital,L.read_nat(),
      retired => L.Read.bind(U32,L.HistoricalCapital,L.read_u32,
      ticket => L.Read.bind(E.Pending,L.HistoricalCapital,L.read_pending(fuel),
      pending => L.Read.bind(E.Receipt,L.HistoricalCapital,L.read_receipt(fuel),
      receipt => L.Read.pure(L.HistoricalCapital,L.HistoricalCapital{initial,treasury,escrow,accounts,retired,ticket,pending,receipt})))))))),
      L.read_nat()(L.put_nat(initial,rest1)),initial,rest1,L.HistoricalCapital{initial,treasury,escrow,accounts,retired,ticket,pending,receipt},tail,
    nat_field(initial,rest1),step1)

def bytes_refl(b: S.Bytes) -> {S.digest_eq(b,b) == True{} : Bool}:
  match b:
    case Nil{}: {==}
    case Con{U32{+w},+t}:
      %Equal.sym(Cmp,Word.cmp(32n,w,w),EQ{},DP.word_cmp_reflexive(32n,w)) : {Cmp.is_eq(_) && S.digest_eq(t,t) == True{} : Bool}
      bytes_refl(t)

def nat_refl(n: Nat) -> {Nat.is_eq(n,n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+p: nat_refl(p)

def append_assoc(a: S.Bytes,+b: S.Bytes,+c: S.Bytes) -> {S.cat(S.cat(a,b),c) == S.cat(a,S.cat(b,c)) : S.Bytes}:
  match a:
    case Nil{}: {==}
    case Con{h,+t}: Equal.cong(S.Bytes,S.Bytes,r => h <> r,S.cat(S.cat(t,b),c),S.cat(t,S.cat(b,c)),append_assoc(t,b,c))

def header_suffix(i: U32,g: U32,n: U32,+p: S.Bytes,+l: S.Bytes,+k: U32,+b: S.Bytes,
    +t: S.Bytes) -> {S.cat(L.header(i,g,n,p,l,k,b),t) == L.header(i,g,n,p,l,k,S.cat(b,t)) : S.Bytes}:
  match i g n:
    case U32{x} U32{y} U32{z}:
      tail_eq = Equal.trans(S.Bytes,S.cat(S.cat(p,S.cat(l,k <> b)),t),S.cat(p,S.cat(S.cat(l,k <> b),t)),S.cat(p,S.cat(l,k <> S.cat(b,t))),
          append_assoc(p,S.cat(l,k <> b),t),
          Equal.cong(S.Bytes,S.Bytes,r => S.cat(p,r),S.cat(S.cat(l,k <> b),t),S.cat(l,k <> S.cat(b,t)),append_assoc(l,k <> b,t)))
      Equal.cong(S.Bytes,S.Bytes,r => S.cat(L.magic(),2 <> S.be32(U32{x},S.be32(U32{y},S.be32(U32{z},r)))),S.cat(S.cat(p,S.cat(l,k <> b)),t),
          S.cat(p,S.cat(l,k <> S.cat(b,t))),tail_eq)

def fixed_digest(+p: S.Bytes,+t: S.Bytes,len: {L.size(p) == 32n : Nat}) -> {L.take_bytes(32n)(S.cat(p,t)) == L.Field{p,t} : L.Parsed<S.Bytes>}:
  %len : {L.split_count(_,S.cat(p,t)) == L.Field{p,t} : L.Parsed<S.Bytes>}
  split_cat(p,t)

def header_field(+i: U32,+g: U32,+n: U32,+p: S.Bytes,+l: S.Bytes,+k: U32,+tail: S.Bytes,plen: {L.size(p) == 32n : Nat},llen: {L.size(l) == 32n : Nat})
    -> {L.read_header()(L.header(i,g,n,p,l,k,tail)) == L.Field{L.Header{L.magic(),2n,i,g,n,p,l,U32.to_nat(k)},tail} : L.Parsed<L.Header>}:
  step5 = consume(Nat,L.Header,h => L.Read.pure(L.Header,L.Header{L.magic(),2n,i,g,n,p,l,h}),L.read_tag(k <> tail),U32.to_nat(k),tail,
      L.Header{L.magic(),2n,i,g,n,p,l,U32.to_nat(k)},tail,
    {==},{==})
  step4 = consume(S.Bytes,L.Header,e => L.Read.bind(Nat,L.Header,L.read_tag,h => L.Read.pure(L.Header,L.Header{L.magic(),2n,i,g,n,p,e,h})),
      L.take_bytes(32n)(S.cat(l,k <> tail)),l,k <> tail,L.Header{L.magic(),2n,i,g,n,p,l,U32.to_nat(k)},tail,
    fixed_digest(l,k <> tail,llen),step5)
  step3 = consume(S.Bytes,L.Header,
      d => L.Read.bind(S.Bytes,L.Header,L.take_bytes(32n),
      e => L.Read.bind(Nat,L.Header,L.read_tag,h => L.Read.pure(L.Header,L.Header{L.magic(),2n,i,g,n,d,e,h}))),
      L.take_bytes(32n)(S.cat(p,S.cat(l,k <> tail))),p,S.cat(l,k <> tail),L.Header{L.magic(),2n,i,g,n,p,l,U32.to_nat(k)},tail,
    fixed_digest(p,S.cat(l,k <> tail),plen),step4)
  step2 = consume(U32,L.Header,c => L.Read.bind(S.Bytes,L.Header,L.take_bytes(32n),
      d => L.Read.bind(S.Bytes,L.Header,L.take_bytes(32n),
      e => L.Read.bind(Nat,L.Header,L.read_tag,h => L.Read.pure(L.Header,L.Header{L.magic(),2n,i,g,c,d,e,h})))),
      L.read_u32(S.be32(n,S.cat(p,S.cat(l,k <> tail)))),n,S.cat(p,S.cat(l,k <> tail)),L.Header{L.magic(),2n,i,g,n,p,l,U32.to_nat(k)},tail,
    u32_field(n,S.cat(p,S.cat(l,k <> tail))),step3)
  step1 = consume(U32,L.Header,b => L.Read.bind(U32,L.Header,L.read_u32,
      c => L.Read.bind(S.Bytes,L.Header,L.take_bytes(32n),
      d => L.Read.bind(S.Bytes,L.Header,L.take_bytes(32n),
      e => L.Read.bind(Nat,L.Header,L.read_tag,h => L.Read.pure(L.Header,L.Header{L.magic(),2n,i,b,c,d,e,h}))))),
      L.read_u32(S.be32(g,S.be32(n,S.cat(p,S.cat(l,k <> tail))))),g,S.be32(n,S.cat(p,S.cat(l,k <> tail))),
      L.Header{L.magic(),2n,i,g,n,p,l,U32.to_nat(k)},tail,
    u32_field(g,S.be32(n,S.cat(p,S.cat(l,k <> tail)))),step2)
  consume(U32,L.Header,a => L.Read.bind(U32,L.Header,L.read_u32,
      b => L.Read.bind(U32,L.Header,L.read_u32,
      c => L.Read.bind(S.Bytes,L.Header,L.take_bytes(32n),
      d => L.Read.bind(S.Bytes,L.Header,L.take_bytes(32n),
      e => L.Read.bind(Nat,L.Header,L.read_tag,h => L.Read.pure(L.Header,L.Header{L.magic(),2n,a,b,c,d,e,h})))))),
      L.read_u32(S.be32(i,S.be32(g,S.be32(n,S.cat(p,S.cat(l,k <> tail)))))),i,S.be32(g,S.be32(n,S.cat(p,S.cat(l,k <> tail)))),
      L.Header{L.magic(),2n,i,g,n,p,l,U32.to_nat(k)},tail,
    u32_field(i,S.be32(g,S.be32(n,S.cat(p,S.cat(l,k <> tail))))),step1)

def payload_shape(+f: Nat,b: L.Payload) -> Type:
  match b:
    case L.Current{p,m,e}: {L.size(p) == 32n : Nat} & (model_shape(f,m) & economy_shape(f,e))
    case L.Frozen{p,d,m,c}: {L.size(p) == 32n : Nat} & ({L.size(d) == 32n : Nat} & (model_shape(f,m) & history_shape(f,c)))

def payload_fields(+f: Nat,b: L.Payload,
    ok: payload_shape(f,b)) -> {L.read_body(U32.to_nat(L.kind(b)),f)(L.body_bytes(b)) == L.Field{b,[]} : L.Parsed<L.Payload>}:
  match b:
    case L.Current{+p,+m,+e}:
      Tuple{plen,Tuple{ms,es}} = ok
      +end = L.put_economy(e,[])
      +raw = L.put_model(m,end)
      s2 = consume(E.EconomyState,L.Payload,v => L.Read.pure(L.Payload,L.Current{p,m,v}),L.read_economy(f)(end),e,[],L.Current{p,m,e},[],
          economy_field(f,e,[],es),{==})
      s1 = consume(L.Model,L.Payload,v => L.Read.bind(E.EconomyState,L.Payload,L.read_economy(f),x => L.Read.pure(L.Payload,L.Current{p,v,x})),
          L.read_model(f)(raw),m,end,L.Current{p,m,e},[],model_field(f,m,end,ms),s2)
      consume(S.Bytes,L.Payload,
          q => L.Read.bind(L.Model,L.Payload,L.read_model(f),
          v => L.Read.bind(E.EconomyState,L.Payload,L.read_economy(f),x => L.Read.pure(L.Payload,L.Current{q,v,x}))),
          L.take_bytes(32n)(S.cat(p,raw)),p,raw,L.Current{p,m,e},[],fixed_digest(p,raw,plen),s1)
    case L.Frozen{+p,+d,+m,+c}:
      Tuple{plen,Tuple{dlen,Tuple{ms,cs}}} = ok
      +end = L.put_history(c,[])
      +raw = L.put_model(m,end)
      s2 = consume(L.HistoricalCapital,L.Payload,v => L.guard(L.Payload,Nat.is_eq(0n,0n),L.Frozen{p,d,m,v}),L.read_history(f)(end),c,[],
          L.Frozen{p,d,m,c},[],history_field(f,c,[],cs),{==})
      s1 = consume(L.Model,L.Payload,
          v => L.Read.bind(L.HistoricalCapital,L.Payload,L.read_history(f),x => L.guard(L.Payload,Nat.is_eq(0n,0n),L.Frozen{p,d,v,x})),
          L.read_model(f)(raw),m,end,L.Frozen{p,d,m,c},[],model_field(f,m,end,ms),s2)
      s0 = consume(S.Bytes,L.Payload,
          y => L.Read.bind(Nat,L.Payload,L.read_tag,
          n => L.Read.bind(L.Model,L.Payload,L.read_model(f),
          v => L.Read.bind(L.HistoricalCapital,L.Payload,L.read_history(f),x => L.guard(L.Payload,Nat.is_eq(n,0n),L.Frozen{p,y,v,x})))),
          L.take_bytes(32n)(S.cat(d,0 <> raw)),d,0 <> raw,L.Frozen{p,d,m,c},[],fixed_digest(d,0 <> raw,dlen),s1)
      consume(S.Bytes,L.Payload,
          q => L.Read.bind(S.Bytes,L.Payload,L.take_bytes(32n),
          y => L.Read.bind(Nat,L.Payload,L.read_tag,
          n => L.Read.bind(L.Model,L.Payload,L.read_model(f),
          v => L.Read.bind(L.HistoricalCapital,L.Payload,L.read_history(f),x => L.guard(L.Payload,Nat.is_eq(n,0n),L.Frozen{q,y,v,x}))))),
          L.take_bytes(32n)(S.cat(p,S.cat(d,0 <> raw))),p,S.cat(d,0 <> raw),L.Frozen{p,d,m,c},[],fixed_digest(p,S.cat(d,0 <> raw),plen),s0)

def appropriate(i: U32,g: U32,l: S.Bytes,b: L.Payload) -> Type:
  match b:
    case L.Current{_,m,e}: {(L.model_state_ok(i,l,m,e) && L.model_ok(m)) && L.capital_valid(e) == True{} : Bool}
    case L.Frozen{p,d,m,c}: {((L.model_state_ok(i,l,m,L.historical_economy(c)) && L.model_ok(m)) && L.history_valid(c)) && S.digest_eq(d,
        L.stage_commit(U32.to_nat(i),U32.to_nat(g),p,l,m,c)) == True{} : Bool}

def valid_record(+i: U32,+g: U32,+p: S.Bytes,+l: S.Bytes,b: L.Payload,
    ok: appropriate(i,g,l,b)) -> {L.validate_body(i,g,p,l,b) == Done{L.Record{i,g,p,l,b}} : L.Reply(L.Record)}:
  match b:
    case L.Current{+q,+m,+e}:
      %Equal.sym(Bool,(L.model_state_ok(i,l,m,e) && L.model_ok(m)) && L.capital_valid(e),True{},
          ok) : {L.accepted(_,L.Malformed{},L.Record{i,g,p,l,L.Current{q,m,e}}) == Done{L.Record{i,g,p,l,L.Current{q,m,e}}} : L.Reply(L.Record)}
      {==}
    case L.Frozen{+q,+d,+m,+c}:
      %Equal.sym(Bool,((L.model_state_ok(i,l,m,L.historical_economy(c)) && L.model_ok(m)) && L.history_valid(c)) && S.digest_eq(d,L.stage_commit(U32.to_nat(i),U32.to_nat(g),q,l,m,c)),True{},
          ok) : {L.accepted(_,L.BadStageCommitment{},
          L.Record{i,g,p,l,L.Frozen{q,d,m,c}}) == Done{L.Record{i,g,p,l,L.Frozen{q,d,m,c}}} : L.Reply(L.Record)}
      {==}

def take_before_check(raw: S.Bytes,+digit: U32) -> {List.take(&2,U32,S.cat(raw,[digit]),L.size(raw)) == raw : S.Bytes}:
  match raw:
    case Nil{}: {==}
    case Con{h,+t}: Equal.cong(S.Bytes,S.Bytes,x => h <> x,List.take(&2,U32,S.cat(t,[digit]),L.size(t)),t,take_before_check(t,digit))

def check_length(+raw: S.Bytes,digit: U32) -> {L.size(S.cat(raw,[digit])) == 1n+L.size(raw) : Nat}:
  length_cat(raw,[digit])

def strip_check(+raw: S.Bytes,+digit: U32) -> {List.take(&2,U32,S.cat(raw,[digit]),Nat.sub(L.size(S.cat(raw,[digit])),1n)) == raw : S.Bytes}:
  %Equal.sym(Nat,L.size(S.cat(raw,[digit])),1n+L.size(raw),
      check_length(raw,digit)) : {List.take(&2,U32,S.cat(raw,[digit]),Nat.sub(_,1n)) == raw : S.Bytes}
  %Equal.sym(Nat,Nat.sub(L.size(raw),0n),L.size(raw),sub_self(0n,L.size(raw))) : {List.take(&2,U32,S.cat(raw,[digit]),_) == raw : S.Bytes}
  take_before_check(raw,digit)

def slice_body(+i: U32,+g: U32,+p: S.Bytes,+l: S.Bytes,+b: L.Payload,+digit: U32,shape: payload_shape(2n+L.size(L.body_bytes(b)),b),
    valid: appropriate(i,g,l,b))
    -> {L.with_length(True{},i,g,p,l,U32.to_nat(L.kind(b)),S.cat(L.body_bytes(b),[digit])) == Done{L.Record{i,g,p,l,b}} : L.Reply(L.Record)}:
  +raw = L.body_bytes(b)
  +wire = S.cat(raw,[digit])
  +tag = U32.to_nat(L.kind(b))
  +r = {L.Record{i,g,p,l,b} : L.Record}
  %Equal.sym(Nat,L.size(wire),1n+L.size(raw),
      check_length(raw,digit)) : {L.unpack(i,g,p,l,
      L.read_body(tag,1n+_)(List.take(&2,U32,wire,Nat.sub(L.size(wire),1n)))) == Done{r} : L.Reply(L.Record)}
  %Equal.sym(S.Bytes,List.take(&2,U32,wire,Nat.sub(L.size(wire),1n)),raw,
      strip_check(raw,digit)) : {L.unpack(i,g,p,l,L.read_body(tag,2n+L.size(raw))(_)) == Done{r} : L.Reply(L.Record)}
  %Equal.sym(L.Parsed<L.Payload>,L.read_body(tag,2n+L.size(raw))(raw),L.Field{b,[]},
      payload_fields(2n+L.size(raw),b,shape)) : {L.unpack(i,g,p,l,_) == Done{r} : L.Reply(L.Record)}
  valid_record(i,g,p,l,b,valid)

def correct_size(+raw: S.Bytes,+digit: U32,+n: U32,
    fit: {U32.to_nat(n) == 1n+L.size(raw) : Nat}) -> {Nat.is_eq(L.size(S.cat(raw,[digit])),U32.to_nat(n)) == True{} : Bool}:
  %Equal.sym(Nat,L.size(S.cat(raw,[digit])),1n+L.size(raw),check_length(raw,digit)) : {Nat.is_eq(_,U32.to_nat(n)) == True{} : Bool}
  %Equal.sym(Nat,U32.to_nat(n),1n+L.size(raw),fit) : {Nat.is_eq(1n+L.size(raw),_) == True{} : Bool}
  nat_refl(1n+L.size(raw))

def parsed_record(+i: U32,+g: U32,+p: S.Bytes,+l: S.Bytes,+b: L.Payload,plen: {L.size(p) == 32n : Nat},llen: {L.size(l) == 32n : Nat},
                  fit: {U32.to_nat(U32.from_nat(1n+L.size(L.body_bytes(b)))) == 1n+L.size(L.body_bytes(b)) : Nat},
                  shape: payload_shape(2n+L.size(L.body_bytes(b)),b),valid: appropriate(i,g,l,b))
    -> {L.interpret(L.read_header()(L.unsigned(L.Record{i,g,p,l,b}))) == Done{L.Record{i,g,p,l,b}} : L.Reply(L.Record)}:
  +r = {L.Record{i,g,p,l,b} : L.Record}
  +raw = L.body_bytes(b)
  +k = L.kind(b)
  +n = U32.from_nat(1n+L.size(raw))
  +first = L.header(i,g,n,p,l,k,raw)
  +digit = Bool.to_u32(L.parity(first))
  +body = S.cat(raw,[digit])
  +packet = L.header(i,g,n,p,l,k,body)
  +h = {L.Header{L.magic(),2n,i,g,n,p,l,U32.to_nat(k)} : L.Header}
  %Equal.sym(S.Bytes,S.cat(first,[digit]),packet,
      header_suffix(i,g,n,p,l,k,raw,[digit])) : {L.interpret(L.read_header()(_)) == Done{r} : L.Reply(L.Record)}
  %Equal.sym(L.Parsed<L.Header>,L.read_header()(packet),L.Field{h,body},
      header_field(i,g,n,p,l,k,body,plen,llen)) : {L.interpret(_) == Done{r} : L.Reply(L.Record)}
  %Equal.sym(Bool,S.digest_eq(L.magic(),L.magic()),True{},
      bytes_refl(L.magic())) : {L.dispatch_header(_,2n,i,g,n,p,l,U32.to_nat(k),body) == Done{r} : L.Reply(L.Record)}
  %Equal.sym(Bool,Nat.is_eq(L.size(body),U32.to_nat(n)),True{},
      correct_size(raw,digit,n,fit)) : {L.with_length(_,i,g,p,l,U32.to_nat(k),body) == Done{r} : L.Reply(L.Record)}
  slice_body(i,g,p,l,b,digit,shape,valid)

# These are data admissibility conditions, independent of checkpoint decoding.
# They express exact header widths, valid octets, typed bounded DAGs and
# rationals, capital conservation and the derived commitment of a frozen stage.
def canonical(+r: L.Record) -> Type:
  L.Record{i,g,p,l,+b} = r
  {L.size(p) == 32n : Nat} & ({L.size(l) == 32n : Nat} &
  ({U32.to_nat(U32.from_nat(1n+L.size(L.body_bytes(b)))) == 1n+L.size(L.body_bytes(b)) : Nat} &
  (payload_shape(2n+L.size(L.body_bytes(b)),b) &
  (appropriate(i,g,l,b) & {L.octets_ok(L.encode_record(r)) == True{} : Bool}))))

def authenticated_record(+r: L.Record,parsed: {L.interpret(L.read_header()(L.unsigned(r))) == Done{r} : L.Reply(L.Record)},
    octets: {L.octets_ok(L.encode_record(r)) == True{} : Bool}) -> {L.check_octets(L.octets_ok(L.encode_record(r)),
    L.encode_record(r)) == Done{r} : L.Reply(L.Record)}:
  +packet = L.unsigned(r)
  +d = L.record_hash(packet)
  +whole = L.encode_record(r)
  %Equal.sym(Bool,L.octets_ok(whole),True{},octets) : {L.check_octets(_,whole) == Done{r} : L.Reply(L.Record)}
  %Equal.sym(L.Parsed<S.Bytes>,L.take_bytes(Nat.sub(L.size(whole),32n))(whole),L.Field{packet,d},
      split_trailer(packet,d,hash_size(packet))) : {L.check_trailer(_) == Done{r} : L.Reply(L.Record)}
  %Equal.sym(Bool,L.parity(packet),False{},unsigned_even(r)) : {L.authenticated(Bool.not(_) && S.digest_eq(d,d),packet) == Done{r} : L.Reply(L.Record)}
  %Equal.sym(Bool,S.digest_eq(d,d),True{},bytes_refl(d)) : {L.authenticated(_,packet) == Done{r} : L.Reply(L.Record)}
  parsed

def canonical_roundtrip(+r: L.Record,bounds: canonical(r)) -> {L.decode_record(L.encode_record(r)) == Done{r} : L.Reply(L.Record)}:
  match r:
    case L.Record{+i,+g,+p,+l,+b}:
      Tuple{plen,Tuple{llen,Tuple{fit,Tuple{shape,Tuple{valid,octets}}}}} = bounds
      +record = {L.Record{i,g,p,l,b} : L.Record}
      +wire = L.encode_record(record)
      parsed = parsed_record(i,g,p,l,b,plen,llen,fit,shape,valid)
      %Equal.sym(L.Reply(L.Record),L.check_octets(L.octets_ok(wire),wire),Done{record},
          authenticated_record(record,parsed,octets)) : {L.canonical_frame(wire,_) == Done{record} : L.Reply(L.Record)}
      %Equal.sym(Bool,S.digest_eq(wire,wire),True{},bytes_refl(wire)) : {L.accepted(_,L.Malformed{},record) == Done{record} : L.Reply(L.Record)}
      {==}

def live_parent(s: L.LiveStage) -> S.Bytes:
  L.LiveStage{_,_,p,_,_,_} = s
  p

def frozen_digest(s: L.SealedStage) -> S.Bytes:
  L.SealedStage{_,_,_,_,d,_,_} = s
  d

def seal_link(book: L.Ledger,next: L.LiveStage) -> {live_parent(L.live_stage(L.seal(book,next))) == frozen_digest(L.freeze(L.live_stage(book),
    L.retire(L.live_stage(book)))) : S.Bytes}:
  match book next:
    case L.Ledger{p,L.LiveStage{i,g,h,l,m,e}} L.LiveStage{j,k,x,y,n,c}: {==}

def spend_escrow(s: L.LiveStage) -> Nat:
  L.LiveStage{_,_,_,_,_,E.EconomyState{_,_,esc,_,_,_,_}} = s
  esc

def seal_escrow(book: L.Ledger,next: L.LiveStage) -> {spend_escrow(L.live_stage(L.seal(book,next))) == 0n : Nat}:
  match book next:
    case L.Ledger{p,L.LiveStage{i,g,h,l,m,E.EconomyState{init,t,e,a,ticket,pend,r}}} L.LiveStage{j,k,x,y,n,c}: {==}

def retained(prefix: +List<L.SealedStage>,result: L.MergeResult) -> Type:
  match result:
    case L.Merged{b}: {L.sealed_prefix(b) == prefix : +List<L.SealedStage>}
    case _: Unit

def published_prefix(+book: L.Ledger,s: L.LiveStage,r: L.Reply(L.Record)) -> retained(L.sealed_prefix(book),L.publish_fields(book,s,r)):
  match s r:
    case L.LiveStage{i,g,_,l,_,_} Done{L.Record{_,_,_,_,L.Current{p,m,e}}}: observe_prefix(book,L.LiveStage{i,g,p,l,m,e})
    case L.LiveStage{_,_,_,_,_,_} Fail{_}: Unit{}
    case L.LiveStage{_,_,_,_,_,_} Done{L.Record{_,_,_,_,L.Frozen{_,_,_,_}}}: Unit{}

def restored_prefix(+book: L.Ledger,+s: L.LiveStage,j: L.FieldJoin) -> retained(L.sealed_prefix(book),L.restore_fields(book,s,j)):
  match s j:
    case L.LiveStage{i,g,p,l,_,_} L.Combined{raw}:
      +b = S.cat(p,raw)
      published_prefix(book,s,L.unpack(U32.from_nat(i),U32.from_nat(g),L.zero_digest(),l,L.read_body(0n,1n+L.size(b))(b)))
    case L.LiveStage{_,_,_,_,_,_} L.FieldClash{_}: Unit{}
    case L.LiveStage{_,_,_,_,_,_} L.FieldShapeCut{}: Unit{}

def joined_prefix(p: Bool,l: Bool,+book: L.Ledger,+s: L.LiveStage,a: L.LiveStage,b: L.LiveStage) ->
    retained(L.sealed_prefix(book),L.join_live(p,l,book,s,a,b)):
  match p l:
    case True{} True{}: restored_prefix(book,s,L.merge_fields(L.stage_fields(s),L.stage_fields(a),L.stage_fields(b)))
    case False{} _: Unit{}
    case True{} False{}: Unit{}

def merge_prefix(+book: L.Ledger,a: L.LiveReplica,b: L.LiveReplica) -> retained(L.sealed_prefix(book),L.merge_live(book,a,b)):
  match a b:
    case L.LiveReplica{p,l,x} L.LiveReplica{q,k,y}:
      +s = L.live_stage(book)
      +h = L.fork_id(s)
      +v = L.live_law(s)
      joined_prefix(S.digest_eq(h,p) && S.digest_eq(h,q),S.digest_eq(v,l) && S.digest_eq(v,k),book,s,x,y)

def pick_swap(a: Bool,b: Bool,agree: Bool,+z: S.Bytes,+x: S.Bytes,+y: S.Bytes,h: {S.digest_eq(x,y) == agree : Bool}) ->
    {L.pick_field(a,b,agree,z,x,y) == L.pick_field(b,a,agree,z,y,x) : +Maybe<S.Bytes>}:
  match a b agree:
    case True{} True{} _: {==}
    case True{} False{} _: {==}
    case False{} True{} _: {==}
    case False{} False{} False{}: {==}
    case False{} False{} True{}:
      Equal.cong(S.Bytes,+Maybe<S.Bytes>,v => Some{v},x,y,bytes_identity(x,y,at_true(S.digest_eq(x,y),h)))

def select_swap(+z: S.Bytes,+x: S.Bytes,+y: S.Bytes) -> {L.select_field(z,x,y) == L.select_field(z,y,x) : +Maybe<S.Bytes>}:
  %bytes_swap(x,y) : {L.select_field(z,x,y) == L.pick_field(S.digest_eq(z,y),S.digest_eq(z,x),_,z,y,x) : +Maybe<S.Bytes>}
  pick_swap(S.digest_eq(z,x),S.digest_eq(z,y),S.digest_eq(x,y),z,x,y,{==})

def joined_swap(v: +Maybe<S.Bytes>,a: L.FieldAddress,x: Unit -> L.FieldJoin,y: Unit -> L.FieldJoin,h: {x(Unit{}) == y(Unit{}) : L.FieldJoin}) ->
    {L.joined_field(v,a,x) == L.joined_field(v,a,y) : L.FieldJoin}:
  match v:
    case None{}: {==}
    case Some{b}: Equal.cong(L.FieldJoin,L.FieldJoin,L.prepend_field(b),x(Unit{}),y(Unit{}),h)

def fields_swap(z: +List<L.FieldImage>,x: +List<L.FieldImage>,y: +List<L.FieldImage>) ->
    {L.merge_fields(z,x,y) == L.merge_fields(z,y,x) : L.FieldJoin}:
  match z x y:
    case Nil{} Nil{} Nil{}: {==}
    case Nil{} Nil{} Con{L.FieldImage{_,_},_}: {==}
    case Nil{} Con{L.FieldImage{_,_},_} Nil{}: {==}
    case Nil{} Con{L.FieldImage{_,_},_} Con{L.FieldImage{_,_},_}: {==}
    case Con{L.FieldImage{_,_},_} Nil{} Nil{}: {==}
    case Con{L.FieldImage{_,_},_} Nil{} Con{L.FieldImage{_,_},_}: {==}
    case Con{L.FieldImage{_,_},_} Con{L.FieldImage{_,_},_} Nil{}: {==}
    case Con{L.FieldImage{+a,+base},+rest} Con{L.FieldImage{_,+left},+xs} Con{L.FieldImage{_,+right},+ys}:
      %select_swap(base,left,right) : {L.joined_field(L.select_field(base,left,right),a,u => L.merge_fields(rest,xs,ys)) ==
        L.joined_field(_,a,u => L.merge_fields(rest,ys,xs)) : L.FieldJoin}
      joined_swap(L.select_field(base,left,right),a,u => L.merge_fields(rest,xs,ys),u => L.merge_fields(rest,ys,xs),fields_swap(rest,xs,ys))

def join_live_swap(p: Bool,l: Bool,+book: L.Ledger,+s: L.LiveStage,+a: L.LiveStage,+b: L.LiveStage) ->
    {L.join_live(p,l,book,s,a,b) == L.join_live(p,l,book,s,b,a) : L.MergeResult}:
  match p l:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}:
      Equal.cong(L.FieldJoin,L.MergeResult,L.restore_fields(book,s),L.merge_fields(L.stage_fields(s),L.stage_fields(a),L.stage_fields(b)),
        L.merge_fields(L.stage_fields(s),L.stage_fields(b),L.stage_fields(a)),fields_swap(L.stage_fields(s),L.stage_fields(a),L.stage_fields(b)))

def merge_live_commutes(+book: L.Ledger,a: L.LiveReplica,b: L.LiveReplica) ->
    {L.merge_live(book,a,b) == L.merge_live(book,b,a) : L.MergeResult}:
  match a b:
    case L.LiveReplica{+p,+l,+x} L.LiveReplica{+q,+k,+y}:
      +s = L.live_stage(book)
      +h = L.fork_id(s)
      +v = L.live_law(s)
      %and_swap(S.digest_eq(h,p),S.digest_eq(h,q)) : {L.merge_live(book,L.LiveReplica{p,l,x},L.LiveReplica{q,k,y}) ==
        L.join_live(_,S.digest_eq(v,k) && S.digest_eq(v,l),book,s,y,x) : L.MergeResult}
      %and_swap(S.digest_eq(v,l),S.digest_eq(v,k)) : {L.merge_live(book,L.LiveReplica{p,l,x},L.LiveReplica{q,k,y}) ==
        L.join_live(S.digest_eq(h,p) && S.digest_eq(h,q),_,book,s,y,x) : L.MergeResult}
      join_live_swap(S.digest_eq(h,p) && S.digest_eq(h,q),S.digest_eq(v,l) && S.digest_eq(v,k),book,s,x,y)

# Positional witness over the canonical typed address order. Earlier
# positions have at least one unchanged writer or two identical writes.
def disjoint_or_equal(+z: S.Bytes,+x: S.Bytes,+y: S.Bytes) -> Bool:
  S.digest_eq(z,x) || (S.digest_eq(z,y) || S.digest_eq(x,y))

def first_contest(n: Nat,a: L.FieldAddress,z: +List<L.FieldImage>,x: +List<L.FieldImage>,y: +List<L.FieldImage>) -> Type:
  match n z x y:
    case 0n Con{L.FieldImage{addr,+v},_} Con{L.FieldImage{_,+w},_} Con{L.FieldImage{_,+k},_}:
      {addr == a : L.FieldAddress} & {disjoint_or_equal(v,w,k) == False{} : Bool}
    case 1n+t Con{L.FieldImage{_,+v},zs} Con{L.FieldImage{_,+w},xs} Con{L.FieldImage{_,+k},ys}:
      {disjoint_or_equal(v,w,k) == True{} : Bool} & first_contest(t,a,zs,xs,ys)
    case _ _ _ _: Empty

def no_common(l: Bool,r: Bool,e: Bool,z: S.Bytes,x: S.Bytes,y: S.Bytes,h: {l || (r || e) == False{} : Bool}) ->
    {L.pick_field(l,r,e,z,x,y) == None{} : +Maybe<S.Bytes>}:
  match l r e:
    case False{} False{} False{}: {==}
    case True{} _ _: Empty.absurd({L.pick_field(True{},r,e,z,x,y) == None{} : +Maybe<S.Bytes>},at_true(False{},Equal.sym(Bool,True{},False{},h)))
    case False{} True{} _: Empty.absurd({L.pick_field(False{},True{},e,z,x,y) == None{} : +Maybe<S.Bytes>},at_true(False{},Equal.sym(Bool,True{},False{},h)))
    case False{} False{} True{}: Empty.absurd({L.pick_field(False{},False{},True{},z,x,y) == None{} : +Maybe<S.Bytes>},at_true(False{},Equal.sym(Bool,True{},False{},h)))

def pass_contest(l: Bool,r: Bool,e: Bool,z: S.Bytes,x: S.Bytes,y: S.Bytes,here: L.FieldAddress,a: L.FieldAddress,
    next: Unit -> L.FieldJoin,h: {l || (r || e) == True{} : Bool},ih: {next(Unit{}) == L.FieldClash{a} : L.FieldJoin}) ->
    {L.joined_field(L.pick_field(l,r,e,z,x,y),here,next) == L.FieldClash{a} : L.FieldJoin}:
  match l r e:
    case True{} True{} _: Equal.cong(L.FieldJoin,L.FieldJoin,L.prepend_field(z),next(Unit{}),L.FieldClash{a},ih)
    case True{} False{} _: Equal.cong(L.FieldJoin,L.FieldJoin,L.prepend_field(y),next(Unit{}),L.FieldClash{a},ih)
    case False{} True{} _: Equal.cong(L.FieldJoin,L.FieldJoin,L.prepend_field(x),next(Unit{}),L.FieldClash{a},ih)
    case False{} False{} True{}: Equal.cong(L.FieldJoin,L.FieldJoin,L.prepend_field(x),next(Unit{}),L.FieldClash{a},ih)
    case False{} False{} False{}: Empty.absurd({L.FieldClash{here} == L.FieldClash{a} : L.FieldJoin},at_true(False{},h))

def lowest_fields(n: Nat,+a: L.FieldAddress,z: +List<L.FieldImage>,x: +List<L.FieldImage>,y: +List<L.FieldImage>,h: first_contest(n,a,z,x,y)) ->
    {L.merge_fields(z,x,y) == L.FieldClash{a} : L.FieldJoin}:
  match n z x y:
    case 0n Con{L.FieldImage{+addr,+v},+zs} Con{L.FieldImage{_,+w},+xs} Con{L.FieldImage{_,+k},+ys}:
      Tuple{address,bad} = h
      %Equal.sym(+Maybe<S.Bytes>,L.select_field(v,w,k),None{},no_common(S.digest_eq(v,w),S.digest_eq(v,k),S.digest_eq(w,k),v,w,k,bad)) :
        {L.joined_field(_,addr,u => L.merge_fields(zs,xs,ys)) == L.FieldClash{a} : L.FieldJoin}
      Equal.cong(L.FieldAddress,L.FieldJoin,b => L.FieldClash{b},addr,a,address)
    case 1n+t Con{L.FieldImage{addr,+v},+zs} Con{L.FieldImage{_,+w},+xs} Con{L.FieldImage{_,+k},+ys}:
      Tuple{ok,rest} = h
      pass_contest(S.digest_eq(v,w),S.digest_eq(v,k),S.digest_eq(w,k),v,w,k,addr,a,u => L.merge_fields(zs,xs,ys),ok,lowest_fields(t,a,zs,xs,ys,rest))
    case 0n Nil{} _ _: Empty.absurd({L.merge_fields(z,x,y) == L.FieldClash{a} : L.FieldJoin},h)
    case 0n Con{L.FieldImage{_,_},_} Nil{} _: Empty.absurd({L.merge_fields(z,x,y) == L.FieldClash{a} : L.FieldJoin},h)
    case 0n Con{L.FieldImage{_,_},_} Con{L.FieldImage{_,_},_} Nil{}: Empty.absurd({L.merge_fields(z,x,y) == L.FieldClash{a} : L.FieldJoin},h)
    case 1n+t Nil{} _ _: Empty.absurd({L.merge_fields(z,x,y) == L.FieldClash{a} : L.FieldJoin},h)
    case 1n+t Con{L.FieldImage{_,_},_} Nil{} _: Empty.absurd({L.merge_fields(z,x,y) == L.FieldClash{a} : L.FieldJoin},h)
    case 1n+t Con{L.FieldImage{_,_},_} Con{L.FieldImage{_,_},_} Nil{}: Empty.absurd({L.merge_fields(z,x,y) == L.FieldClash{a} : L.FieldJoin},h)

def clash_result(book: L.Ledger,s: L.LiveStage,a: L.FieldAddress) -> {L.restore_fields(book,s,L.FieldClash{a}) == L.ConflictCut{a} : L.MergeResult}:
  match s:
    case L.LiveStage{_,_,_,_,_,_}: {==}

def merge_live_lowest(+book: L.Ledger,+p: S.Bytes,+q: S.Bytes,+l: S.Bytes,+k: S.Bytes,+x: L.LiveStage,+y: L.LiveStage,n: Nat,+address: L.FieldAddress,
    parents: {S.digest_eq(L.fork_id(L.live_stage(book)),p) && S.digest_eq(L.fork_id(L.live_stage(book)),q) == True{} : Bool},
    laws: {S.digest_eq(L.live_law(L.live_stage(book)),l) && S.digest_eq(L.live_law(L.live_stage(book)),k) == True{} : Bool},
    clash: first_contest(n,address,L.stage_fields(L.live_stage(book)),L.stage_fields(x),L.stage_fields(y))) ->
    {L.merge_live(book,L.LiveReplica{p,l,x},L.LiveReplica{q,k,y}) == L.ConflictCut{address} : L.MergeResult}:
  +s = L.live_stage(book)
  +par = S.digest_eq(L.fork_id(s),p) && S.digest_eq(L.fork_id(s),q)
  +law_ok = S.digest_eq(L.live_law(s),l) && S.digest_eq(L.live_law(s),k)
  %Equal.sym(Bool,par,True{},parents) : {L.join_live(_,law_ok,book,s,x,y) == L.ConflictCut{address} : L.MergeResult}
  %Equal.sym(Bool,law_ok,True{},laws) : {L.join_live(True{},_,book,s,x,y) == L.ConflictCut{address} : L.MergeResult}
  %Equal.sym(L.FieldJoin,L.merge_fields(L.stage_fields(s),L.stage_fields(x),L.stage_fields(y)),L.FieldClash{address},
      lowest_fields(n,address,L.stage_fields(s),L.stage_fields(x),L.stage_fields(y),clash)) : {L.restore_fields(book,s,_) == L.ConflictCut{address} : L.MergeResult}
  clash_result(book,s,address)

def encoded_header(r: L.Record) -> L.Header:
  L.Record{i,g,p,l,+b} = r
  L.Header{L.magic(),2n,i,g,U32.from_nat(1n+L.size(L.body_bytes(b))),p,l,U32.to_nat(L.kind(b))}

def encoded_suffix(+r: L.Record) -> S.Bytes:
  L.Record{i,g,p,l,+b} = r
  +raw = L.body_bytes(b)
  h = L.header(i,g,U32.from_nat(1n+L.size(raw)),p,l,L.kind(b),raw)
  S.cat(raw,Bool.to_u32(L.parity(h)) <> L.record_hash(L.unsigned(r)))

def digest_widths(r: L.Record) -> Type:
  L.Record{_,_,p,l,_} = r
  {L.size(p) == 32n : Nat} & {L.size(l) == 32n : Nat}

def frame_header(+r: L.Record,bounds: digest_widths(r)) ->
    {L.read_header()(L.encode_record(r)) == L.Field{encoded_header(r),encoded_suffix(r)} : L.Parsed<L.Header>}:
  match r:
    case L.Record{+i,+g,+p,+l,+b}:
      Tuple{plen,llen} = bounds
      +raw = L.body_bytes(b)
      +n = U32.from_nat(1n+L.size(raw))
      +tag = L.kind(b)
      +h = L.header(i,g,n,p,l,tag,raw)
      +digit = Bool.to_u32(L.parity(h))
      +d = L.record_hash(L.unsigned(r))
      %Equal.sym(S.Bytes,S.cat(S.cat(h,[digit]),d),S.cat(h,digit <> d),append_assoc(h,[digit],d)) :
         {L.read_header()(_) == L.Field{encoded_header(r),encoded_suffix(r)} : L.Parsed<L.Header>}
      %Equal.sym(S.Bytes,S.cat(h,digit <> d),L.header(i,g,n,p,l,tag,S.cat(raw,digit <> d)),
        header_suffix(i,g,n,p,l,tag,raw,digit <> d)) : {L.read_header()(_) == L.Field{encoded_header(r),encoded_suffix(r)} : L.Parsed<L.Header>}
      header_field(i,g,n,p,l,tag,S.cat(raw,digit <> d),plen,llen)

def extends_anchor(a: L.Anchor,r: L.Record) -> Type:
  match a r:
    case L.Anchor{h,s,l,i,g} L.Record{ri,rg,p,rl,b}:
      ({S.digest_eq(p,h) == True{} : Bool} & {S.digest_eq(rl,l) == True{} : Bool}) &
      (({Nat.is_eq(i,U32.to_nat(ri)) == True{} : Bool} & {Nat.is_le(g,U32.to_nat(rg)) == True{} : Bool}) &
        {S.digest_eq(s,L.parent(b)) == True{} : Bool})

def header_links(a: L.Anchor,r: L.Record) -> Type:
  match a r:
    case L.Anchor{h,_,l,i,g} L.Record{ri,rg,p,rl,_}:
      ({S.digest_eq(p,h) == True{} : Bool} & {S.digest_eq(rl,l) == True{} : Bool}) &
        ({Nat.is_eq(i,U32.to_nat(ri)) == True{} : Bool} & {Nat.is_le(g,U32.to_nat(rg)) == True{} : Bool})

def parent_link(a: L.Anchor,r: L.Record) -> Type:
  match a r:
    case L.Anchor{_,s,_,_,_} L.Record{_,_,_,_,b}: {S.digest_eq(s,L.parent(b)) == True{} : Bool}

def ancestor_header(a: L.Anchor,r: L.Record,+tail: S.Bytes,links: header_links(a,r)) ->
    {L.ancestry(True{},a,L.Field{encoded_header(r),tail}) == Done{Unit{}} : L.Reply(Unit)}:
  match a r:
    case L.Anchor{+h,+s,+l,+i,+g} L.Record{+ri,+rg,+p,+rl,+b}:
      Tuple{Tuple{head_ok,law_ok},Tuple{stage_ok,gen_ok}} = links
      +order = Nat.is_eq(i,U32.to_nat(ri)) && Nat.is_le(g,U32.to_nat(rg))
      +ordered = D.branch(L.Reply(Unit),order,u => Done{Unit{}},u => Fail{L.OutOfOrder{}})
      +pinned = D.branch(L.Reply(Unit),S.digest_eq(rl,l),u => ordered,u => Fail{L.WrongLaw{}})
      +linked = D.branch(L.Reply(Unit),S.digest_eq(p,h),u => pinned,u => Fail{L.BrokenLink{}})
      %Equal.sym(Bool,S.digest_eq(L.magic(),L.magic()),True{},bytes_refl(L.magic())) :
        {D.branch(L.Reply(Unit),_,u => linked,u => Fail{L.BadMagic{}}) == Done{Unit{}} : L.Reply(Unit)}
      %Equal.sym(Bool,S.digest_eq(p,h),True{},head_ok) : {D.branch(L.Reply(Unit),_,u => pinned,u => Fail{L.BrokenLink{}}) == Done{Unit{}} : L.Reply(Unit)}
      %Equal.sym(Bool,S.digest_eq(rl,l),True{},law_ok) : {D.branch(L.Reply(Unit),_,u => ordered,u => Fail{L.WrongLaw{}}) == Done{Unit{}} : L.Reply(Unit)}
      %Equal.sym(Bool,Nat.is_eq(i,U32.to_nat(ri)),True{},stage_ok) :
        {D.branch(L.Reply(Unit),_ && Nat.is_le(g,U32.to_nat(rg)),u => Done{Unit{}},u => Fail{L.OutOfOrder{}}) == Done{Unit{}} : L.Reply(Unit)}
      %Equal.sym(Bool,Nat.is_le(g,U32.to_nat(rg)),True{},gen_ok) :
        {D.branch(L.Reply(Unit),_,u => Done{Unit{}},u => Fail{L.OutOfOrder{}}) == Done{Unit{}} : L.Reply(Unit)}
      {==}

def export_parent(a: L.Anchor,r: L.Record,parent_ok: parent_link(a,r)) -> {L.export_check(a,Done{r}) == Done{r} : L.Reply(L.Record)}:
  match a r:
    case L.Anchor{_,+s,_,_,_} L.Record{i,g,p,l,+b}:
      %Equal.sym(Bool,S.digest_eq(s,L.parent(b)),True{},parent_ok) : {L.accepted(_,L.BrokenLink{},r) == Done{r} : L.Reply(L.Record)}
      {==}

def linked_frame(+a: L.Anchor,+r: L.Record,bounds: canonical(r),links: extends_anchor(a,r)) ->
    {L.verified_export(a,L.encode_record(r)) == Done{r} : L.Reply(L.Record)}:
  match a r:
    case L.Anchor{_,_,_,_,_} L.Record{_,_,_,_,_}:
      Tuple{+plen,Tuple{+llen,rest}} = bounds
      Tuple{pair1,Tuple{pair2,fifth}} = links
      +wire = L.encode_record(r)
      %Equal.sym(L.Parsed<L.Header>,L.read_header()(wire),L.Field{encoded_header(r),encoded_suffix(r)},frame_header(r,(plen,llen))) :
        {L.ordered_decode(L.ancestry(True{},a,_),u => L.export_check(a,L.decode_record(wire))) == Done{r} : L.Reply(L.Record)}
      %Equal.sym(L.Reply(Unit),L.ancestry(True{},a,L.Field{encoded_header(r),encoded_suffix(r)}),Done{Unit{}},ancestor_header(a,r,encoded_suffix(r),(pair1,pair2))) :
        {L.ordered_decode(_,u => L.export_check(a,L.decode_record(wire))) == Done{r} : L.Reply(L.Record)}
      %Equal.sym(L.Reply(L.Record),L.decode_record(wire),Done{r},canonical_roundtrip(r,(plen,(llen,rest)))) :
        {L.export_check(a,_) == Done{r} : L.Reply(L.Record)}
      export_parent(a,r,fifth)


def extent_reads(+b: S.Bytes,+tail: S.Bytes) -> {L.read_extent()(L.extent(b,tail)) == L.Field{b,tail} : L.Parsed<S.Bytes>}:
  consume(Nat,S.Bytes,L.take_bytes,L.read_nat()(L.extent(b,tail)),L.size(b),S.cat(b,tail),b,tail,
    nat_field(L.size(b),S.cat(b,tail)),split_cat(b,tail))

def after_frame(+a: L.Anchor,+r: L.Record) -> L.Anchor:
  +b = L.encode_record(r)
  L.advance(r,List.drop(&2,U32,b,Nat.sub(L.size(b),32n)))

def archive_wire(xs: +List<L.SealedStage>,+live: L.LiveStage,+a: L.Anchor) -> S.Bytes:
  match xs:
    case Nil{}: L.extent(L.encode_record(L.live_record(L.head(a),live)),[])
    case Con{s,t}:
      +r = L.frozen_record(L.head(a),s)
      L.extent(L.encode_record(r),archive_wire(t,live,after_frame(a,r)))

def live_indices(s: L.LiveStage) -> Type:
  L.LiveStage{+i,+g,_,_,_,_} = s
  {U32.to_nat(U32.from_nat(i)) == i : Nat} & {U32.to_nat(U32.from_nat(g)) == g : Nat}

def seal_indices(s: L.SealedStage) -> Type:
  L.SealedStage{+i,+g,_,_,_,_,_} = s
  {U32.to_nat(U32.from_nat(i)) == i : Nat} & {U32.to_nat(U32.from_nat(g)) == g : Nat}

# Only typed representability, record-local capital/codec invariants and
# the two ancestry relations are premises. No parsed wire is supplied.
def archive_shape(xs: +List<L.SealedStage>,+live: L.LiveStage,+a: L.Anchor) -> Type:
  match xs:
    case Nil{}:
      +r = L.live_record(L.head(a),live)
      (live_indices(live) & {L.live_bounds(live) == True{} : Bool}) & (canonical(r) & extends_anchor(a,r))
    case Con{+s,t}:
      +r = L.frozen_record(L.head(a),s)
      ((seal_indices(s) & {L.frozen_bounds(s) == True{} : Bool}) & (canonical(r) & extends_anchor(a,r))) &
        archive_shape(t,live,after_frame(a,r))

def export_valid(ok: Bool,+a: L.Anchor,+r: L.Record,yes: {ok == True{} : Bool},
    valid: {L.verified_export(a,L.encode_record(r)) == Done{r} : L.Reply(L.Record)}) ->
    {L.check_export(ok,a,L.encode_record(r)) == Done{r} : L.Reply(L.Record)}:
  %Equal.sym(Bool,ok,True{},yes) : {L.check_export(_,a,L.encode_record(r)) == Done{r} : L.Reply(L.Record)}
  valid

def live_restored(+s: L.LiveStage,+a: L.Anchor,+p: +List<L.SealedStage>,widths: live_indices(s),
    valid: {L.verified_export(a,L.encode_record(L.live_record(L.head(a),s))) == Done{L.live_record(L.head(a),s)} : L.Reply(L.Record)}) ->
    {L.decode_image(0n,archive_wire([],s,a),p,a) == Done{L.Ledger{p,s}} : L.Reply(L.Ledger)}:
  match s:
    case L.LiveStage{+i,+g,+parent,+law_id,+m,+e}:
      Tuple{iw,gw} = widths
      +r = L.live_record(L.head(a),s)
      +b = L.encode_record(r)
      %Equal.sym(L.Parsed<S.Bytes>,L.read_extent()(L.extent(b,[])),L.Field{b,[]},extent_reads(b,[])) :
        {L.restore_frame(False{},_,p,a,t => prefix => z => Fail{L.OutOfOrder{}}) == Done{L.Ledger{p,s}} : L.Reply(L.Ledger)}
      %Equal.sym(L.Reply(L.Record),L.verified_export(a,b),Done{r},valid) :
        {L.restore_record(L.restore_kind(False{},_),b,[],p,t => prefix => z => Fail{L.OutOfOrder{}}) == Done{L.Ledger{p,s}} : L.Reply(L.Ledger)}
      %iw : {Done{L.Ledger{p,L.LiveStage{U32.to_nat(U32.from_nat(i)),U32.to_nat(U32.from_nat(g)),parent,law_id,m,e}}} ==
        Done{L.Ledger{p,L.LiveStage{_,g,parent,law_id,m,e}}} : L.Reply(L.Ledger)}
      %gw : {Done{L.Ledger{p,L.LiveStage{U32.to_nat(U32.from_nat(i)),U32.to_nat(U32.from_nat(g)),parent,law_id,m,e}}} ==
        Done{L.Ledger{p,L.LiveStage{U32.to_nat(U32.from_nat(i)),_,parent,law_id,m,e}}} : L.Reply(L.Ledger)}
      {==}

def frozen_restored(+s: L.SealedStage,+a: L.Anchor,+p: +List<L.SealedStage>,+wire: S.Bytes,+k: Nat,+result: L.Ledger,widths: seal_indices(s),
    valid: {L.verified_export(a,L.encode_record(L.frozen_record(L.head(a),s))) == Done{L.frozen_record(L.head(a),s)} : L.Reply(L.Record)},
    ih: {L.decode_image(k,wire,s <> p,after_frame(a,L.frozen_record(L.head(a),s))) == Done{result} : L.Reply(L.Ledger)}) ->
    {L.decode_image(1n+k,L.extent(L.encode_record(L.frozen_record(L.head(a),s)),wire),p,a) == Done{result} : L.Reply(L.Ledger)}:
  match s:
    case L.SealedStage{+i,+g,+parent,+law_id,+d,+m,+c}:
      Tuple{iw,gw} = widths
      +r = L.frozen_record(L.head(a),s)
      +b = L.encode_record(r)
      %Equal.sym(L.Parsed<S.Bytes>,L.read_extent()(L.extent(b,wire)),L.Field{b,wire},extent_reads(b,wire)) :
        {L.restore_frame(True{},_,p,a,t => prefix => z => L.decode_image(k,t,prefix,z)) == Done{result} : L.Reply(L.Ledger)}
      %Equal.sym(L.Reply(L.Record),L.verified_export(a,b),Done{r},valid) :
        {L.restore_record(L.restore_kind(True{},_),b,wire,p,t => prefix => z => L.decode_image(k,t,prefix,z)) == Done{result} : L.Reply(L.Ledger)}
      %Equal.sym(Nat,U32.to_nat(U32.from_nat(i)),i,iw) : {L.decode_image(k,wire,L.SealedStage{_,U32.to_nat(U32.from_nat(g)),parent,law_id,d,m,c} <> p,after_frame(a,r)) == Done{result} : L.Reply(L.Ledger)}
      %Equal.sym(Nat,U32.to_nat(U32.from_nat(g)),g,gw) : {L.decode_image(k,wire,L.SealedStage{i,_,parent,law_id,d,m,c} <> p,after_frame(a,r)) == Done{result} : L.Reply(L.Ledger)}
      ih

def archive_step(+t: +List<L.SealedStage>,+s: L.LiveStage,+a: L.Anchor,+prefix: +List<L.SealedStage>,+item: L.SealedStage,width: seal_indices(item),
    verified: {L.verified_export(a,L.encode_record(L.frozen_record(L.head(a),item))) == Done{L.frozen_record(L.head(a),item)} : L.Reply(L.Record)},
    checked: {L.check_export(L.frozen_bounds(item),a,L.encode_record(L.frozen_record(L.head(a),item))) == Done{L.frozen_record(L.head(a),item)} : L.Reply(L.Record)},
    ih: {L.export_list(t,s,after_frame(a,L.frozen_record(L.head(a),item))) == Done{archive_wire(t,s,after_frame(a,L.frozen_record(L.head(a),item)))} : L.Reply(S.Bytes)} &
      {L.decode_image(List.length(&2,L.SealedStage,t),archive_wire(t,s,after_frame(a,L.frozen_record(L.head(a),item))),item <> prefix,after_frame(a,L.frozen_record(L.head(a),item))) ==
        Done{L.Ledger{List.reverse.go(&2,L.SealedStage,t,item <> prefix),s}} : L.Reply(L.Ledger)}) ->
    {L.export_list(item <> t,s,a) == Done{archive_wire(item <> t,s,a)} : L.Reply(S.Bytes)} &
    {L.decode_image(1n+List.length(&2,L.SealedStage,t),archive_wire(item <> t,s,a),prefix,a) ==
      Done{L.Ledger{List.reverse.go(&2,L.SealedStage,t,item <> prefix),s}} : L.Reply(L.Ledger)}:
  Tuple{encoded,decoded} = ih
  +r = L.frozen_record(L.head(a),item)
  +b = L.encode_record(r)
  +next = after_frame(a,r)
  +rest = archive_wire(t,s,next)
  +book = {L.Ledger{List.reverse.go(&2,L.SealedStage,t,item <> prefix),s} : L.Ledger}
  first = Equal.cong(L.Reply(L.Record),L.Reply(S.Bytes),v => L.export_after(v,b,z => L.export_list(t,s,z)),
    L.check_export(L.frozen_bounds(item),a,b),Done{r},checked)
  last = Equal.cong(L.Reply(S.Bytes),L.Reply(S.Bytes),L.prepend_export(b),L.export_list(t,s,next),Done{rest},encoded)
  (Equal.trans(L.Reply(S.Bytes),L.export_list(item <> t,s,a),L.prepend_export(b,L.export_list(t,s,next)),Done{L.extent(b,rest)},first,last),
    frozen_restored(item,a,prefix,rest,List.length(&2,L.SealedStage,t),book,width,verified,decoded))

def archive_roundtrip(xs: +List<L.SealedStage>,+s: L.LiveStage,+a: L.Anchor,+prefix: +List<L.SealedStage>,h: archive_shape(xs,s,a)) ->
    {L.export_list(xs,s,a) == Done{archive_wire(xs,s,a)} : L.Reply(S.Bytes)} &
    {L.decode_image(List.length(&2,L.SealedStage,xs),archive_wire(xs,s,a),prefix,a) ==
      Done{L.Ledger{List.reverse.go(&2,L.SealedStage,xs,prefix),s}} : L.Reply(L.Ledger)}:
  match xs:
    case Nil{}:
      Tuple{Tuple{width,bound},Tuple{shape,links}} = h
      +r = L.live_record(L.head(a),s)
      +wire = L.encode_record(r)
      +verified = linked_frame(a,r,shape,links)
      emitted = Equal.cong(L.Reply(L.Record),L.Reply(S.Bytes),v => L.export_after(v,wire,z => Done{[]}),
        L.check_export(L.live_bounds(s),a,wire),Done{r},export_valid(L.live_bounds(s),a,r,bound,verified))
      (emitted,live_restored(s,a,prefix,width,verified))
    case Con{+item,+t}:
      Tuple{Tuple{Tuple{width,bound},Tuple{shape,links}},rest} = h
      +r = L.frozen_record(L.head(a),item)
      +b = L.encode_record(r)
      +next = after_frame(a,r)
      +wire = archive_wire(t,s,next)
      +verified = linked_frame(a,r,shape,links)
      archive_step(t,s,a,prefix,item,width,verified,export_valid(L.frozen_bounds(item),a,r,bound,verified),
        archive_roundtrip(t,s,next,item <> prefix,rest))

def reverse_stages(xs: +List<L.SealedStage>,acc: +List<L.SealedStage>,tail: +List<L.SealedStage>) ->
    {List.reverse.go(&2,L.SealedStage,List.reverse.go(&2,L.SealedStage,xs,acc),tail) ==
     List.reverse.go(&2,L.SealedStage,acc,List.append(&2,L.SealedStage,xs,tail)) : +List<L.SealedStage>}:
  match xs:
    case Nil{}: {==}
    case Con{x,t}: reverse_stages(t,x <> acc,tail)

def empty_suffix(xs: +List<L.SealedStage>) -> {List.append(&2,L.SealedStage,xs,[]) == xs : +List<L.SealedStage>}:
  match xs:
    case Nil{}: {==}
    case Con{+x,+t}: Equal.cong(+List<L.SealedStage>,+List<L.SealedStage>,v => x <> v,List.append(&2,L.SealedStage,t,[]),t,empty_suffix(t))

def restored_order(+xs: +List<L.SealedStage>) -> {List.reverse(&2,L.SealedStage,List.reverse(&2,L.SealedStage,xs)) == xs : +List<L.SealedStage>}:
  Equal.trans(+List<L.SealedStage>,List.reverse(&2,L.SealedStage,List.reverse(&2,L.SealedStage,xs)),List.append(&2,L.SealedStage,xs,[]),xs,
    reverse_stages(xs,[],[]),empty_suffix(xs))

def representable(book: L.Ledger) -> Type:
  L.Ledger{p,+s} = book
  archive_shape(List.reverse(&2,L.SealedStage,p),s,L.genesis(L.live_law(s)))

def archive_bytes(book: L.Ledger) -> S.Bytes:
  L.Ledger{p,+s} = book
  +order = List.reverse(&2,L.SealedStage,p)
  L.put_nat(List.length(&2,L.SealedStage,order),archive_wire(order,s,L.genesis(L.live_law(s))))

def whole_ledger(+p: +List<L.SealedStage>,+s: L.LiveStage,
    result: {L.export_list(List.reverse(&2,L.SealedStage,p),s,L.genesis(L.live_law(s))) ==
      Done{archive_wire(List.reverse(&2,L.SealedStage,p),s,L.genesis(L.live_law(s)))} : L.Reply(S.Bytes)} &
    {L.decode_image(List.length(&2,L.SealedStage,List.reverse(&2,L.SealedStage,p)),archive_wire(List.reverse(&2,L.SealedStage,p),s,L.genesis(L.live_law(s))),[],L.genesis(L.live_law(s))) ==
      Done{L.Ledger{List.reverse(&2,L.SealedStage,List.reverse(&2,L.SealedStage,p)),s}} : L.Reply(L.Ledger)}) ->
    {L.encode(L.Ledger{p,s}) == Done{archive_bytes(L.Ledger{p,s})} : L.Reply(S.Bytes)} &
    {L.decode(L.live_law(s),archive_bytes(L.Ledger{p,s})) == Done{L.Ledger{p,s}} : L.Reply(L.Ledger)}:
  Tuple{encoded,decoded} = result
  +order = List.reverse(&2,L.SealedStage,p)
  +a = L.genesis(L.live_law(s))
  +n = List.length(&2,L.SealedStage,order)
  +raw = archive_wire(order,s,a)
  +wire = L.put_nat(n,raw)
  +book = {L.Ledger{p,s} : L.Ledger}
  parsed = Equal.cong(L.Parsed<Nat>,L.Reply(L.Ledger),L.restore_count(L.live_law(s)),L.read_nat()(wire),L.Field{n,raw},nat_field(n,raw))
  ordered = Equal.cong(+List<L.SealedStage>,L.Reply(L.Ledger),xs => Done{L.Ledger{xs,s}},List.reverse(&2,L.SealedStage,order),p,restored_order(p))
  (Equal.cong(L.Reply(S.Bytes),L.Reply(S.Bytes),L.with_count(n),L.export_list(order,s,a),Done{raw},encoded),
   Equal.trans(L.Reply(L.Ledger),L.decode(L.live_law(s),wire),L.decode_image(n,raw,[],a),Done{book},parsed,
     Equal.trans(L.Reply(L.Ledger),L.decode_image(n,raw,[],a),Done{L.Ledger{List.reverse(&2,L.SealedStage,order),s}},Done{book},decoded,ordered)))

def canonical_ledger_roundtrip(book: L.Ledger,h: representable(book)) ->
    {L.encode(book) == Done{archive_bytes(book)} : L.Reply(S.Bytes)} &
    {L.decode(L.live_law(L.live_stage(book)),archive_bytes(book)) == Done{book} : L.Reply(L.Ledger)}:
  match book:
    case L.Ledger{+p,+s}:
      +order = List.reverse(&2,L.SealedStage,p)
      +a = L.genesis(L.live_law(s))
      whole_ledger(p,s,archive_roundtrip(order,s,a,[],h))

def resume_result(v: L.Reply(L.Ledger),byte: U32) -> L.Reply(L.Ledger):
  match v:
    case Fail{e}: Fail{e}
    case Done{b}: Done{L.resume_observation(b,byte)}

def exact_next_observation(+book: L.Ledger,wire: S.Bytes,law_id: S.Bytes,byte: U32,
    restored: {L.decode(law_id,wire) == Done{book} : L.Reply(L.Ledger)}) ->
    {resume_result(L.decode(law_id,wire),byte) == Done{L.resume_observation(book,byte)} : L.Reply(L.Ledger)}:
  Equal.cong(L.Reply(L.Ledger),L.Reply(L.Ledger),v => resume_result(v,byte),L.decode(law_id,wire),Done{book},restored)

def roundtrip_reader(-P: Type,-Q: Type,pair: P & Q) -> Q:
  Tuple{_,v} = pair
  v

def restored_next_step(+book: L.Ledger,+byte: U32,h: representable(book)) ->
    {resume_result(L.decode(L.live_law(L.live_stage(book)),archive_bytes(book)),byte) ==
        Done{L.resume_observation(book,byte)} : L.Reply(L.Ledger)}:
  restored = roundtrip_reader({L.encode(book) == Done{archive_bytes(book)} : L.Reply(S.Bytes)},
    {L.decode(L.live_law(L.live_stage(book)),archive_bytes(book)) == Done{book} : L.Reply(L.Ledger)},canonical_ledger_roundtrip(book,h))
  exact_next_observation(book,archive_bytes(book),L.live_law(L.live_stage(book)),byte,restored)

def prefix_choice(ok: Bool,+book: L.Ledger,+next: L.Ledger,h: {L.sealed_prefix(next) == L.sealed_prefix(book) : +List<L.SealedStage>}) ->
    {L.sealed_prefix(D.branch(L.Ledger,ok,u => next,u => book)) == L.sealed_prefix(book) : +List<L.SealedStage>}:
  match ok:
    case True{}: h
    case False{}: {==}

def next_prefix(+book: L.Ledger,+byte: U32) ->
    {L.sealed_prefix(L.resume_observation(book,byte)) == L.sealed_prefix(book) : +List<L.SealedStage>}:
  match book:
    case L.Ledger{+p,L.LiveStage{+i,+g,+h,+law_id,L.Model{+core,+rev,L.Direct{+learner}},_}}:
      +next = M.advance(learner,byte,None{})
      prefix_choice(L.observation_open(learner,byte),book,L.Ledger{p,L.LiveStage{i,g,h,law_id,L.model(core,1n+rev,next),L.learner_funds(next)}},{==})

    case L.Ledger{_,L.LiveStage{_,_,_,_,L.Model{_,_,L.UninhabitedImage{_,empty}},_}}:
      Empty.absurd({L.sealed_prefix(L.resume_observation(book,byte)) == L.sealed_prefix(book) : +List<L.SealedStage>},empty)

def replacement_rejected(+law_id: S.Bytes,+trusted: S.Bytes,+wire: S.Bytes,
    opposite: {S.digest_eq(trusted,List.drop(&2,U32,wire,Nat.sub(L.size(wire),32n))) == False{} : Bool}) ->
    {L.restore_pinned(law_id,L.RecordHeadDigest{trusted},wire) == Fail{L.WrongHead{}} : L.Reply(L.Ledger)}:
  +same = S.digest_eq(trusted,List.drop(&2,U32,wire,Nat.sub(L.size(wire),32n)))
  %Equal.sym(Bool,same,False{},opposite) : {L.continue_pinned(_,law_id,wire) == Fail{L.WrongHead{}} : L.Reply(L.Ledger)}
  {==}

def archive_tip(xs: +List<L.SealedStage>,+anchor: L.Anchor) -> L.Anchor:
  match xs:
    case Nil{}: anchor
    case Con{s,t}: archive_tip(t,after_frame(anchor,L.frozen_record(L.head(anchor),s)))

# Extending an existing history requires checks on the new current frame.
# Every previously committed record inherits its original codec and link
# witnesses, including when two observations separate journal generations.
def replace_tip(xs: +List<L.SealedStage>,+old: L.LiveStage,+next: L.LiveStage,+anchor: L.Anchor,
    history: archive_shape(xs,old,anchor),tip: archive_shape([],next,archive_tip(xs,anchor))) ->
    archive_shape(xs,next,anchor):
  match xs:
    case Nil{}: tip
    case Con{+s,+t}:
      Tuple{sealed,remaining} = history
      (sealed,replace_tip(t,old,next,after_frame(anchor,L.frozen_record(L.head(anchor),s)),remaining,tip))

def same_history_law(+xs: +List<L.SealedStage>,+old: L.LiveStage,+from_law: S.Bytes,+to_law: S.Bytes,
    h: {from_law == to_law : S.Bytes},source: archive_shape(xs,old,L.genesis(from_law))) -> archive_shape(xs,old,L.genesis(to_law)):
  %h : archive_shape(xs,old,L.genesis(_))
  source

def reachable_live_roundtrip(+prefix: +List<L.SealedStage>,+old: L.LiveStage,+next: L.LiveStage,
    same_law: {L.live_law(old) == L.live_law(next) : S.Bytes},
    history: representable(L.Ledger{prefix,old}),
    tip: archive_shape([],next,archive_tip(List.reverse(&2,L.SealedStage,prefix),L.genesis(L.live_law(next))))) ->
    {L.encode(L.Ledger{prefix,next}) == Done{archive_bytes(L.Ledger{prefix,next})} : L.Reply(S.Bytes)} &
    {L.decode(L.live_law(next),archive_bytes(L.Ledger{prefix,next})) == Done{L.Ledger{prefix,next}} : L.Reply(L.Ledger)}:
  +xs = List.reverse(&2,L.SealedStage,prefix)
  prior = same_history_law(xs,old,L.live_law(old),L.live_law(next),same_law,history)
  canonical_ledger_roundtrip(L.Ledger{prefix,next},replace_tip(xs,old,next,L.genesis(L.live_law(next)),prior,tip))

def law_choice(ok: Bool,+book: L.Ledger,+next: L.Ledger,
    same: {L.live_law(L.live_stage(book)) == L.live_law(L.live_stage(next)) : S.Bytes}) ->
    {L.live_law(L.live_stage(book)) == L.live_law(L.live_stage(D.branch(L.Ledger,ok,u => next,u => book))) : S.Bytes}:
  match ok:
    case False{}: {==}
    case True{}: same

def observation_law(+book: L.Ledger,+x: U32) ->
    {L.live_law(L.live_stage(book)) == L.live_law(L.live_stage(L.resume_observation(book,x))) : S.Bytes}:
  match book:
    case L.Ledger{+p,L.LiveStage{+i,+g,+h,+l,L.Model{+core,+rev,+r},_}}:
      +learner = L.resident_value(r)
      +next = M.advance(learner,x,None{})
      law_choice(L.observation_open(learner,x),book,L.Ledger{p,L.LiveStage{i,g,h,l,L.model(core,1n+rev,next),L.learner_funds(next)}},{==})

def live_roundtrip(book: L.Ledger) -> Type:
  {L.encode(book) == Done{archive_bytes(book)} : L.Reply(S.Bytes)} &
    {L.decode(L.live_law(L.live_stage(book)),archive_bytes(book)) == Done{book} : L.Reply(L.Ledger)}

def unchanged_archive(+before: L.Ledger,+after: L.Ledger,history: representable(before),
    prefix: {L.sealed_prefix(after) == L.sealed_prefix(before) : +List<L.SealedStage>},
    law_ok: {L.live_law(L.live_stage(before)) == L.live_law(L.live_stage(after)) : S.Bytes},
    tip: archive_shape([],L.live_stage(after),archive_tip(List.reverse(&2,L.SealedStage,L.sealed_prefix(before)),L.genesis(L.live_law(L.live_stage(after)))))) ->
    live_roundtrip(after):
  match before after:
    case L.Ledger{+p,+old} L.Ledger{+q,+next}:
      %Equal.sym(+List<L.SealedStage>,q,p,prefix) : live_roundtrip(L.Ledger{_,next})
      reachable_live_roundtrip(p,old,next,law_ok,history,tip)

def observation_roundtrip(+book: L.Ledger,+x: U32,history: representable(book),
    tip: archive_shape([],L.live_stage(L.resume_observation(book,x)),
      archive_tip(List.reverse(&2,L.SealedStage,L.sealed_prefix(book)),L.genesis(L.live_law(L.live_stage(L.resume_observation(book,x))))))) ->
    live_roundtrip(L.resume_observation(book,x)):
  unchanged_archive(book,L.resume_observation(book,x),history,next_prefix(book,x),observation_law(book,x),tip)

# The complete step is a total pure function of one bounded live image and
# one octet. This proof ranges over that fixed image arena, independently of
# prior observations and sealed storage. The caller fixes a deterministic
# work or space metric. The resulting maximum is proof-only. Dispatch and
# parser limits in mdl_proof give smaller operational bounds on those jobs.
def measured_read(~meter: M.Learner -> U32 -> M.Learner -> Nat,r: L.Parsed<M.Learner>,+x: U32) -> Nat:
  match r:
    case L.Field{+s,Nil{}}: meter(s,x,M.advance(s,x,None{}))
    case _: 0n

def image_cost(~meter: M.Learner -> U32 -> M.Learner -> Nat,wire: S.Bytes) -> Nat:
  match wire:
    case Nil{}: 0n
    case Con{x,+b}: measured_read(~meter,L.read_learner(1n+L.size(b))(b),x)

def collect_word(+n: Nat,w: Word(n)) -> +List<Bool>:
  match n w:
    case 0n WNil{}: []
    case 1n+k WCon{x,t}: x <> collect_word(k,t)

def append_one(-A: Data,pre: +List<A>,+x: A,+tail: +List<A>) ->
    {List.append(&2,A,List.append(&2,A,pre,[x]),tail) == List.append(&2,A,pre,x <> tail) : +List<A>}:
  match pre:
    case Nil{}: {==}
    case Con{+h,+t}: Equal.cong(+List<A>,+List<A>,v => h <> v,List.append(&2,A,List.append(&2,A,t,[x]),tail),
      List.append(&2,A,t,x <> tail),append_one(A,t,x,tail))

def append_empty(-A: Data,pre: +List<A>) -> {List.append(&2,A,pre,[]) == pre : +List<A>}:
  match pre:
    case Nil{}: {==}
    case Con{+x,+t}: Equal.cong(+List<A>,+List<A>,v => x <> v,List.append(&2,A,t,[]),t,append_empty(A,t))

def le_reflex(n: Nat) -> {Nat.is_le(n,n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+k: le_reflex(k)

def le_zero(n: Nat) -> {Nat.is_le(0n,n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+k: {==}

def le_chain(a: Nat,b: Nat,c: Nat,h: {Nat.is_le(a,b) == True{} : Bool},j: {Nat.is_le(b,c) == True{} : Bool}) ->
    {Nat.is_le(a,c) == True{} : Bool}:
  match a b c:
    case 0n _ 0n: {==}
    case 0n _ 1n+_: {==}
    case 1n+k 0n z: Empty.absurd({Nat.is_le(1n+k,z) == True{} : Bool},bool_clash(False{},h))
    case 1n+k 1n+m 0n: j
    case 1n+k 1n+m 1n+n: le_chain(k,m,n,h,j)

def maximum_left(a: Nat,b: Nat) -> {Nat.is_le(a,Nat.max(a,b)) == True{} : Bool}:
  match a b:
    case 0n v: le_zero(v)
    case 1n+k 0n: le_reflex(k)
    case 1n+k 1n+m: maximum_left(k,m)

def maximum_right(a: Nat,b: Nat) -> {Nat.is_le(b,Nat.max(a,b)) == True{} : Bool}:
  match a b:
    case 0n v: le_reflex(v)
    case 1n+k 0n: {==}
    case 1n+k 1n+m: maximum_right(k,m)

type BlockRead<-A: Data> is Data:
  ShortBlock{}
  WholeBlock{data: A,more: +List<Bool>}

def read_head(-n: Nat,b: Bool,tail: BlockRead<Word(n)>) -> BlockRead<Word(1n+n)>:
  match tail:
    case ShortBlock{}: ShortBlock{}
    case WholeBlock{w,t}: WholeBlock{WCon{b,w},t}

def read_block(n: Nat,bits: +List<Bool>) -> BlockRead<Word(n)>:
  match n bits:
    case 0n t: WholeBlock{WNil{},t}
    case 1n+k Nil{}: ShortBlock{}
    case 1n++k Con{x,t}: read_head(k,x,read_block(k,t))

def block_roundtrip(+n: Nat,w: Word(n),+tail: +List<Bool>) ->
    {read_block(n,List.append(&2,Bool,collect_word(n,w),tail)) == WholeBlock{w,tail} : BlockRead<Word(n)>}:
  match n w:
    case 0n WNil{}: {==}
    case 1n++k WCon{+b,+v}:
      Equal.cong(BlockRead<Word(k)>,BlockRead<Word(1n+k)>,z => read_head(k,b,z),
        read_block(k,List.append(&2,Bool,collect_word(k,v),tail)),WholeBlock{v,tail},block_roundtrip(k,v,tail))

def collect_image(xs: S.Bytes) -> +List<Bool>:
  match xs:
    case Nil{}: []
    case Con{U32{w},t}: List.append(&2,Bool,collect_word(32n,w),collect_image(t))

def add_image_word(r: BlockRead<Word(32n)>,next: +List<Bool> -> S.Bytes) -> S.Bytes:
  match r:
    case ShortBlock{}: []
    case WholeBlock{w,t}: U32{w} <> next(t)

def unpack_image(slots: Nat,bits: +List<Bool>) -> S.Bytes:
  match slots:
    case 0n: []
    case 1n+k: add_image_word(read_block(32n,bits),t => unpack_image(k,t))

def arena_room(-A: Data,slots: Nat,xs: +List<A>) -> Data:
  match slots xs:
    case _ Nil{}: Unit
    case 0n Con{_,_}: Empty
    case 1n+k Con{_,t}: arena_room(A,k,t)

def unpack_collected(slots: Nat,xs: S.Bytes,room: arena_room(U32,slots,xs)) ->
    {unpack_image(slots,collect_image(xs)) == xs : S.Bytes}:
  match slots xs:
    case 0n Nil{}: {==}
    case 0n Con{x,t}: Empty.absurd({[] == x <> t : S.Bytes},room)
    case 1n+k Nil{}: {==}
    case 1n++k Con{U32{+w},+t}:
      +tail = collect_image(t)
      %Equal.sym(BlockRead<Word(32n)>,read_block(32n,List.append(&2,Bool,collect_word(32n,w),tail)),WholeBlock{w,tail},block_roundtrip(32n,w,tail)) :
        {add_image_word(_,z => unpack_image(k,z)) == U32{w} <> t : S.Bytes}
      Equal.cong(S.Bytes,S.Bytes,z => U32{w} <> z,unpack_image(k,tail),t,unpack_collected(k,t,room))

def word_room(n: Nat,w: Word(n),+slots: Nat,+tail: +List<Bool>,h: arena_room(Bool,slots,tail)) ->
    arena_room(Bool,Nat.add(n,slots),List.append(&2,Bool,collect_word(n,w),tail)):
  match n w:
    case 0n WNil{}: h
    case 1n+k WCon{_,t}: word_room(k,t,slots,tail,h)

def collected_room(slots: Nat,xs: S.Bytes,room: arena_room(U32,slots,xs)) ->
    arena_room(Bool,Nat.mul(slots,32n),collect_image(xs)):
  match slots xs:
    case 0n Nil{}: Unit{}
    case 0n Con{U32{w},t}: Empty.absurd(arena_room(Bool,0n,collect_image(U32{w} <> t)),room)
    case 1n+k Nil{}: Unit{}
    case 1n++k Con{U32{+w},+t}: word_room(32n,w,Nat.mul(k,32n),collect_image(t),collected_room(k,t,room))

def bit_cost(~meter: M.Learner -> U32 -> M.Learner -> Nat,slots: Nat,prefix: +List<Bool>) -> Nat:
  image_cost(~meter,unpack_image(slots,prefix))

# The universe includes malformed encodings. Their cost cannot lower the
# maximum for a well-formed encoding of an actual learner and contact.
def arena_max(~meter: M.Learner -> U32 -> M.Learner -> Nat,+slots: Nat,n: Nat,+prefix: +List<Bool>) -> Nat:
  match n:
    case 0n: bit_cost(~meter,slots,prefix)
    case 1n++k:
      Nat.max(bit_cost(~meter,slots,prefix),
        Nat.max(arena_max(~meter,slots,k,List.append(&2,Bool,prefix,[False{}])),
                arena_max(~meter,slots,k,List.append(&2,Bool,prefix,[True{}]))))

def selected_image(~meter: M.Learner -> U32 -> M.Learner -> Nat,+slots: Nat,+k: Nat,+prefix: +List<Bool>,b: Bool) ->
    {Nat.is_le(arena_max(~meter,slots,k,List.append(&2,Bool,prefix,[b])),arena_max(~meter,slots,1n+k,prefix)) == True{} : Bool}:
  match b:
    case False{}:
      +x = arena_max(~meter,slots,k,List.append(&2,Bool,prefix,[False{}]))
      +y = arena_max(~meter,slots,k,List.append(&2,Bool,prefix,[True{}]))
      le_chain(x,Nat.max(x,y),arena_max(~meter,slots,1n+k,prefix),maximum_left(x,y),
        maximum_right(bit_cost(~meter,slots,prefix),Nat.max(x,y)))
    case True{}:
      +x = arena_max(~meter,slots,k,List.append(&2,Bool,prefix,[False{}]))
      +y = arena_max(~meter,slots,k,List.append(&2,Bool,prefix,[True{}]))
      le_chain(y,Nat.max(x,y),arena_max(~meter,slots,1n+k,prefix),maximum_right(x,y),
        maximum_right(bit_cost(~meter,slots,prefix),Nat.max(x,y)))

def image_bound(~meter: M.Learner -> U32 -> M.Learner -> Nat,+slots: Nat,n: Nat,+bits: +List<Bool>,+prefix: +List<Bool>,
    room: arena_room(Bool,n,bits)) ->
    {Nat.is_le(bit_cost(~meter,slots,List.append(&2,Bool,prefix,bits)),arena_max(~meter,slots,n,prefix)) == True{} : Bool}:
  match n bits:
    case 0n Nil{}:
      %Equal.sym(+List<Bool>,List.append(&2,Bool,prefix,[]),prefix,append_empty(Bool,prefix)) :
        {Nat.is_le(bit_cost(~meter,slots,_),bit_cost(~meter,slots,prefix)) == True{} : Bool}
      le_reflex(bit_cost(~meter,slots,prefix))
    case 0n Con{b,t}: Empty.absurd({Nat.is_le(bit_cost(~meter,slots,List.append(&2,Bool,prefix,b <> t)),bit_cost(~meter,slots,prefix)) == True{} : Bool},room)
    case 1n++k Nil{}:
      %Equal.sym(+List<Bool>,List.append(&2,Bool,prefix,[]),prefix,append_empty(Bool,prefix)) :
        {Nat.is_le(bit_cost(~meter,slots,_),arena_max(~meter,slots,1n+k,prefix)) == True{} : Bool}
      maximum_left(bit_cost(~meter,slots,prefix),Nat.max(arena_max(~meter,slots,k,List.append(&2,Bool,prefix,[False{}])),
        arena_max(~meter,slots,k,List.append(&2,Bool,prefix,[True{}]))))
    case 1n++k Con{+b,+t}:
      +p = List.append(&2,Bool,prefix,[b])
      %append_one(Bool,prefix,b,t) : {Nat.is_le(bit_cost(~meter,slots,_),arena_max(~meter,slots,1n+k,prefix)) == True{} : Bool}
      le_chain(bit_cost(~meter,slots,List.append(&2,Bool,p,t)),arena_max(~meter,slots,k,p),arena_max(~meter,slots,1n+k,prefix),
        image_bound(~meter,slots,k,t,p,room),selected_image(~meter,slots,k,prefix,b))

def arena_cost_bound(~meter: M.Learner -> U32 -> M.Learner -> Nat,+capacity: Nat,+wire: S.Bytes,
    +room: arena_room(U32,capacity,wire)) ->
    {Nat.is_le(image_cost(~meter,wire),arena_max(~meter,capacity,Nat.mul(capacity,32n),[])) == True{} : Bool}:
  +bits = collect_image(wire)
  %unpack_collected(capacity,wire,room) :
    {Nat.is_le(image_cost(~meter,_),arena_max(~meter,capacity,Nat.mul(capacity,32n),[])) == True{} : Bool}
  image_bound(~meter,capacity,Nat.mul(capacity,32n),bits,[],collected_room(capacity,wire,room))

def complete_step_bound(~meter: M.Learner -> U32 -> M.Learner -> Nat,+capacity: Nat,+state: M.Learner,+x: U32,
    shape: learner_shape(1n+L.size(L.put_learner(state,[])),state),
    room: arena_room(U32,capacity,x <> L.put_learner(state,[]))) ->
    {Nat.is_le(meter(state,x,M.advance(state,x,None{})),arena_max(~meter,capacity,Nat.mul(capacity,32n),[])) == True{} : Bool}:
  +wire = L.put_learner(state,[])
  +fuel = {1n+L.size(wire) : Nat}
  %learner_field(fuel,state,[],shape) :
    {Nat.is_le(measured_read(~meter,_,x),arena_max(~meter,capacity,Nat.mul(capacity,32n),[])) == True{} : Bool}
  arena_cost_bound(~meter,capacity,x <> wire,room)

def restored_commit_generation(p: +List<L.SealedStage>,i: Nat,g: Nat,h: S.Bytes,l: S.Bytes,m: L.Model,e: E.EconomyState) ->
    {L.continue_committed(Done{L.Ledger{p,L.LiveStage{i,g,h,l,m,e}}}) ==
      Done{L.Ledger{p,L.LiveStage{i,1n+g,h,l,m,e}}} : L.Reply(L.Ledger)}:
  {==}
