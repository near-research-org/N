import Base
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

def reject_parts(a: L.Anchor,+p: S.Bytes,+d: S.Bytes,len: {L.size(d) == 32n : Nat},
    bad: {Bool.not(L.parity(p)) && S.digest_eq(L.record_hash(p),d) == False{} : Bool}) -> {denied(L.verify_checkpoint(a,S.cat(p,d))) == True{} : Bool}:
  failed_octets(L.octets_ok(S.cat(p,d)),a,S.cat(p,d),trailer_failure(p,d,len,bad))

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

def clash_offset(+k: Nat,a: L.Writes,b: L.Writes,+i: Nat,w: first_clash(k,a,b)) -> {L.join_writes(a,b,i) == L.ConflictCut{Nat.add(k,i)} : L.Join}:
  match k a b:
    case 0n L.Assign{+x,+t} L.Assign{+y,+u}:
      %Equal.sym(+Maybe<Nat>,L.common(x,y),None{},
          common_clash(x,y,w)) : {L.reconcile_cell(_,i,z => L.join_writes(t,u,1n+i)) == L.ConflictCut{i} : L.Join}
      {==}
    case 1n+p L.Pass{+t} L.Pass{+u}:
      %Equal.sym(L.Join,L.join_writes(t,u,1n+i),L.ConflictCut{Nat.add(p,1n+i)},
          clash_offset(p,t,u,1n+i,w)) : {L.prepend_pass(_) == L.ConflictCut{1n+Nat.add(p,i)} : L.Join}
      Equal.cong(Nat,L.Join,n => L.ConflictCut{n},Nat.add(p,1n+i),1n+Nat.add(p,i),add_right(p,i))
    case 1n+p L.Pass{+t} L.Assign{+y,+u}:
      %Equal.sym(L.Join,L.join_writes(t,u,1n+i),L.ConflictCut{Nat.add(p,1n+i)},
          clash_offset(p,t,u,1n+i,w)) : {L.prepend_write(y,_) == L.ConflictCut{1n+Nat.add(p,i)} : L.Join}
      Equal.cong(Nat,L.Join,n => L.ConflictCut{n},Nat.add(p,1n+i),1n+Nat.add(p,i),add_right(p,i))
    case 1n+p L.Assign{+x,+t} L.Pass{+u}:
      %Equal.sym(L.Join,L.join_writes(t,u,1n+i),L.ConflictCut{Nat.add(p,1n+i)},
          clash_offset(p,t,u,1n+i,w)) : {L.prepend_write(x,_) == L.ConflictCut{1n+Nat.add(p,i)} : L.Join}
      Equal.cong(Nat,L.Join,n => L.ConflictCut{n},Nat.add(p,1n+i),1n+Nat.add(p,i),add_right(p,i))
    case 1n+p L.Assign{+x,+t} L.Assign{+y,+u}:
      Tuple{eq,tail} = w
      %Equal.sym(+Maybe<Nat>,L.common(x,y),Some{x},
          common_equal(x,y,eq)) : {L.reconcile_cell(_,i,z => L.join_writes(t,u,1n+i)) == L.ConflictCut{1n+Nat.add(p,i)} : L.Join}
      %Equal.sym(L.Join,L.join_writes(t,u,1n+i),L.ConflictCut{Nat.add(p,1n+i)},
          clash_offset(p,t,u,1n+i,tail)) : {L.prepend_write(x,_) == L.ConflictCut{1n+Nat.add(p,i)} : L.Join}
      Equal.cong(Nat,L.Join,n => L.ConflictCut{n},Nat.add(p,1n+i),1n+Nat.add(p,i),add_right(p,i))
    case 0n L.EndWrites{} L.EndWrites{}: Empty.absurd({L.join_writes(L.EndWrites{},L.EndWrites{},i) == L.ConflictCut{Nat.add(0n,i)} : L.Join},w)
    case 0n L.EndWrites{} L.Pass{u}: Empty.absurd({L.join_writes(L.EndWrites{},L.Pass{u},i) == L.ConflictCut{Nat.add(0n,i)} : L.Join},w)
    case 0n L.EndWrites{} L.Assign{y,u}: Empty.absurd({L.join_writes(L.EndWrites{},L.Assign{y,u},i) == L.ConflictCut{Nat.add(0n,i)} : L.Join},w)
    case 0n L.Pass{t} L.EndWrites{}: Empty.absurd({L.join_writes(L.Pass{t},L.EndWrites{},i) == L.ConflictCut{Nat.add(0n,i)} : L.Join},w)
    case 0n L.Pass{t} L.Pass{u}: Empty.absurd({L.join_writes(L.Pass{t},L.Pass{u},i) == L.ConflictCut{Nat.add(0n,i)} : L.Join},w)
    case 0n L.Pass{t} L.Assign{y,u}: Empty.absurd({L.join_writes(L.Pass{t},L.Assign{y,u},i) == L.ConflictCut{Nat.add(0n,i)} : L.Join},w)
    case 0n L.Assign{x,t} L.EndWrites{}: Empty.absurd({L.join_writes(L.Assign{x,t},L.EndWrites{},i) == L.ConflictCut{Nat.add(0n,i)} : L.Join},w)
    case 0n L.Assign{x,t} L.Pass{u}: Empty.absurd({L.join_writes(L.Assign{x,t},L.Pass{u},i) == L.ConflictCut{Nat.add(0n,i)} : L.Join},w)
    case 1n+p L.EndWrites{} L.EndWrites{}: Empty.absurd({L.join_writes(L.EndWrites{},L.EndWrites{},i) == L.ConflictCut{Nat.add(1n+p,i)} : L.Join},w)
    case 1n+p L.EndWrites{} L.Pass{u}: Empty.absurd({L.join_writes(L.EndWrites{},L.Pass{u},i) == L.ConflictCut{Nat.add(1n+p,i)} : L.Join},w)
    case 1n+p L.EndWrites{} L.Assign{y,u}: Empty.absurd({L.join_writes(L.EndWrites{},L.Assign{y,u},i) == L.ConflictCut{Nat.add(1n+p,i)} : L.Join},w)
    case 1n+p L.Pass{t} L.EndWrites{}: Empty.absurd({L.join_writes(L.Pass{t},L.EndWrites{},i) == L.ConflictCut{Nat.add(1n+p,i)} : L.Join},w)
    case 1n+p L.Assign{x,t} L.EndWrites{}: Empty.absurd({L.join_writes(L.Assign{x,t},L.EndWrites{},i) == L.ConflictCut{Nat.add(1n+p,i)} : L.Join},w)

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

def model_shape(+fuel: Nat,v: L.Model) -> Type:
  match v:
    case L.Model{+x0,+x1,+x2,+x3,+x4,+x5,+x6,+x7,+x8,
        +x9}: (bank_shape(fuel,x0) & (list_shape(~D.DAG,~(d => y => dag_shape(d,y)),fuel,fuel,
        x1) & (list_shape(~L.Specialist,~(d => y => specialist_shape(d,y)),fuel,fuel,
        x2) & (list_shape(~L.Candidate,~(d => y => candidate_shape(d,y)),fuel,fuel,x3) & market_shape(fuel,x4)))))

def model_field(+fuel: Nat,v: L.Model,+tail: S.Bytes,
    ok: model_shape(fuel,v)) -> {L.read_model(fuel)(L.put_model(v,tail)) == L.Field{v,tail} : L.Parsed<L.Model>}:
  match v:
    case L.Model{+x0,+x1,+x2,+x3,+x4,+x5,+x6,+x7,+x8,+x9}:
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
      step9 = consume(Nat,L.Model,x9 => L.Read.pure(L.Model,L.Model{x0,x1,x2,x3,x4,x5,x6,x7,x8,x9}),L.read_nat()(rest9),x9,tail,
          L.Model{x0,x1,x2,x3,x4,x5,x6,x7,x8,x9},tail,
        nat_field(x9,tail),{==})
      step8 = consume(U32,L.Model,x8 => L.Read.bind(Nat,L.Model,L.read_nat(),x9 => L.Read.pure(L.Model,L.Model{x0,x1,x2,x3,x4,x5,x6,x7,x8,x9})),
          L.read_u32(rest8),x8,rest9,L.Model{x0,x1,x2,x3,x4,x5,x6,x7,x8,x9},tail,
        u32_field(x8,rest9),step9)
      step7 = consume(U32,L.Model,
          x7 => L.Read.bind(U32,L.Model,L.read_u32,
          x8 => L.Read.bind(Nat,L.Model,L.read_nat(),x9 => L.Read.pure(L.Model,L.Model{x0,x1,x2,x3,x4,x5,x6,x7,x8,x9}))),L.read_u32(rest7),x7,
          rest8,L.Model{x0,x1,x2,x3,x4,x5,x6,x7,x8,x9},tail,
        u32_field(x7,rest8),step8)
      step6 = consume(U32,L.Model,
          x6 => L.Read.bind(U32,L.Model,L.read_u32,
          x7 => L.Read.bind(U32,L.Model,L.read_u32,
          x8 => L.Read.bind(Nat,L.Model,L.read_nat(),x9 => L.Read.pure(L.Model,L.Model{x0,x1,x2,x3,x4,x5,x6,x7,x8,x9})))),L.read_u32(rest6),x6,
          rest7,L.Model{x0,x1,x2,x3,x4,x5,x6,x7,x8,x9},tail,
        u32_field(x6,rest7),step7)
      step5 = consume(U32,L.Model,
          x5 => L.Read.bind(U32,L.Model,L.read_u32,
          x6 => L.Read.bind(U32,L.Model,L.read_u32,
          x7 => L.Read.bind(U32,L.Model,L.read_u32,
          x8 => L.Read.bind(Nat,L.Model,L.read_nat(),x9 => L.Read.pure(L.Model,L.Model{x0,x1,x2,x3,x4,x5,x6,x7,x8,x9}))))),L.read_u32(rest5),x5,
          rest6,L.Model{x0,x1,x2,x3,x4,x5,x6,x7,x8,x9},tail,
        u32_field(x5,rest6),step6)
      step4 = consume(R.DeviceMarket,L.Model,
          x4 => L.Read.bind(U32,L.Model,L.read_u32,
          x5 => L.Read.bind(U32,L.Model,L.read_u32,
          x6 => L.Read.bind(U32,L.Model,L.read_u32,
          x7 => L.Read.bind(U32,L.Model,L.read_u32,
          x8 => L.Read.bind(Nat,L.Model,L.read_nat(),x9 => L.Read.pure(L.Model,L.Model{x0,x1,x2,x3,x4,x5,x6,x7,x8,x9})))))),
          L.read_market(fuel)(rest4),x4,rest5,L.Model{x0,x1,x2,x3,x4,x5,x6,x7,x8,x9},tail,
        market_field(fuel,x4,rest5,h4),step5)
      step3 = consume(+List<L.Candidate>,L.Model,
          x3 => L.Read.bind(R.DeviceMarket,L.Model,L.read_market(fuel),
          x4 => L.Read.bind(U32,L.Model,L.read_u32,
          x5 => L.Read.bind(U32,L.Model,L.read_u32,
          x6 => L.Read.bind(U32,L.Model,L.read_u32,
          x7 => L.Read.bind(U32,L.Model,L.read_u32,
          x8 => L.Read.bind(Nat,L.Model,L.read_nat(),x9 => L.Read.pure(L.Model,L.Model{x0,x1,x2,x3,x4,x5,x6,x7,x8,x9}))))))),
          L.read_list(~L.Candidate,~(d => L.read_candidate(d)),fuel,fuel)(rest3),x3,rest4,L.Model{x0,x1,x2,x3,x4,x5,x6,x7,x8,x9},tail,
        list_fields(~L.Candidate,~(d => y => candidate_shape(d,y)),~L.put_candidate,~(d => L.read_candidate(d)),
            ~(d => y => z => bound => candidate_field(d,y,z,bound)),fuel,fuel,x3,rest4,h3),step4)
      step2 = consume(+List<L.Specialist>,L.Model,
          x2 => L.Read.bind(+List<L.Candidate>,L.Model,L.read_list(~L.Candidate,~(d => L.read_candidate(d)),fuel,fuel),
          x3 => L.Read.bind(R.DeviceMarket,L.Model,L.read_market(fuel),
          x4 => L.Read.bind(U32,L.Model,L.read_u32,
          x5 => L.Read.bind(U32,L.Model,L.read_u32,
          x6 => L.Read.bind(U32,L.Model,L.read_u32,
          x7 => L.Read.bind(U32,L.Model,L.read_u32,
          x8 => L.Read.bind(Nat,L.Model,L.read_nat(),x9 => L.Read.pure(L.Model,L.Model{x0,x1,x2,x3,x4,x5,x6,x7,x8,x9})))))))),
          L.read_list(~L.Specialist,~(d => L.read_specialist(d)),fuel,fuel)(rest2),x2,rest3,L.Model{x0,x1,x2,x3,x4,x5,x6,x7,x8,x9},tail,
        list_fields(~L.Specialist,~(d => y => specialist_shape(d,y)),~L.put_specialist,~(d => L.read_specialist(d)),
            ~(d => y => z => bound => specialist_field(d,y,z,bound)),fuel,fuel,x2,rest3,h2),step3)
      step1 = consume(+List<D.DAG>,L.Model,
          x1 => L.Read.bind(+List<L.Specialist>,L.Model,L.read_list(~L.Specialist,~(d => L.read_specialist(d)),fuel,fuel),
          x2 => L.Read.bind(+List<L.Candidate>,L.Model,L.read_list(~L.Candidate,~(d => L.read_candidate(d)),fuel,fuel),
          x3 => L.Read.bind(R.DeviceMarket,L.Model,L.read_market(fuel),
          x4 => L.Read.bind(U32,L.Model,L.read_u32,
          x5 => L.Read.bind(U32,L.Model,L.read_u32,
          x6 => L.Read.bind(U32,L.Model,L.read_u32,
          x7 => L.Read.bind(U32,L.Model,L.read_u32,
          x8 => L.Read.bind(Nat,L.Model,L.read_nat(),x9 => L.Read.pure(L.Model,L.Model{x0,x1,x2,x3,x4,x5,x6,x7,x8,x9}))))))))),
          L.read_list(~D.DAG,~(d => L.read_dag(d)),fuel,fuel)(rest1),x1,rest2,L.Model{x0,x1,x2,x3,x4,x5,x6,x7,x8,x9},tail,
        list_fields(~D.DAG,~(d => y => dag_shape(d,y)),~L.put_dag,~(d => L.read_dag(d)),~(d => y => z => bound => dag_field(d,y,z,bound)),fuel,
            fuel,x1,rest2,h1),step2)
      consume(H.HQBank,L.Model,x0 => L.Read.bind(+List<D.DAG>,L.Model,L.read_list(~D.DAG,~(d => L.read_dag(d)),fuel,fuel),
          x1 => L.Read.bind(+List<L.Specialist>,L.Model,L.read_list(~L.Specialist,~(d => L.read_specialist(d)),fuel,fuel),
          x2 => L.Read.bind(+List<L.Candidate>,L.Model,L.read_list(~L.Candidate,~(d => L.read_candidate(d)),fuel,fuel),
          x3 => L.Read.bind(R.DeviceMarket,L.Model,L.read_market(fuel),
          x4 => L.Read.bind(U32,L.Model,L.read_u32,
          x5 => L.Read.bind(U32,L.Model,L.read_u32,
          x6 => L.Read.bind(U32,L.Model,L.read_u32,
          x7 => L.Read.bind(U32,L.Model,L.read_u32,
          x8 => L.Read.bind(Nat,L.Model,L.read_nat(),x9 => L.Read.pure(L.Model,L.Model{x0,x1,x2,x3,x4,x5,x6,x7,x8,x9})))))))))),
          L.read_bank(fuel)(L.put_bank(x0,rest1)),x0,rest1,L.Model{x0,x1,x2,x3,x4,x5,x6,x7,x8,x9},tail,
        bank_field(fuel,x0,rest1,h0),step1)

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
      Equal.cong(S.Bytes,S.Bytes,r => S.cat(L.magic(),1 <> S.be32(U32{x},S.be32(U32{y},S.be32(U32{z},r)))),S.cat(S.cat(p,S.cat(l,k <> b)),t),
          S.cat(p,S.cat(l,k <> S.cat(b,t))),tail_eq)

def fixed_digest(+p: S.Bytes,+t: S.Bytes,len: {L.size(p) == 32n : Nat}) -> {L.take_bytes(32n)(S.cat(p,t)) == L.Field{p,t} : L.Parsed<S.Bytes>}:
  %len : {L.split_count(_,S.cat(p,t)) == L.Field{p,t} : L.Parsed<S.Bytes>}
  split_cat(p,t)

def header_field(+i: U32,+g: U32,+n: U32,+p: S.Bytes,+l: S.Bytes,+k: U32,+tail: S.Bytes,plen: {L.size(p) == 32n : Nat},llen: {L.size(l) == 32n : Nat})
    -> {L.read_header()(L.header(i,g,n,p,l,k,tail)) == L.Field{L.Header{L.magic(),1n,i,g,n,p,l,U32.to_nat(k)},tail} : L.Parsed<L.Header>}:
  step5 = consume(Nat,L.Header,h => L.Read.pure(L.Header,L.Header{L.magic(),1n,i,g,n,p,l,h}),L.read_tag(k <> tail),U32.to_nat(k),tail,
      L.Header{L.magic(),1n,i,g,n,p,l,U32.to_nat(k)},tail,
    {==},{==})
  step4 = consume(S.Bytes,L.Header,e => L.Read.bind(Nat,L.Header,L.read_tag,h => L.Read.pure(L.Header,L.Header{L.magic(),1n,i,g,n,p,e,h})),
      L.take_bytes(32n)(S.cat(l,k <> tail)),l,k <> tail,L.Header{L.magic(),1n,i,g,n,p,l,U32.to_nat(k)},tail,
    fixed_digest(l,k <> tail,llen),step5)
  step3 = consume(S.Bytes,L.Header,
      d => L.Read.bind(S.Bytes,L.Header,L.take_bytes(32n),
      e => L.Read.bind(Nat,L.Header,L.read_tag,h => L.Read.pure(L.Header,L.Header{L.magic(),1n,i,g,n,d,e,h}))),
      L.take_bytes(32n)(S.cat(p,S.cat(l,k <> tail))),p,S.cat(l,k <> tail),L.Header{L.magic(),1n,i,g,n,p,l,U32.to_nat(k)},tail,
    fixed_digest(p,S.cat(l,k <> tail),plen),step4)
  step2 = consume(U32,L.Header,c => L.Read.bind(S.Bytes,L.Header,L.take_bytes(32n),
      d => L.Read.bind(S.Bytes,L.Header,L.take_bytes(32n),
      e => L.Read.bind(Nat,L.Header,L.read_tag,h => L.Read.pure(L.Header,L.Header{L.magic(),1n,i,g,c,d,e,h})))),
      L.read_u32(S.be32(n,S.cat(p,S.cat(l,k <> tail)))),n,S.cat(p,S.cat(l,k <> tail)),L.Header{L.magic(),1n,i,g,n,p,l,U32.to_nat(k)},tail,
    u32_field(n,S.cat(p,S.cat(l,k <> tail))),step3)
  step1 = consume(U32,L.Header,b => L.Read.bind(U32,L.Header,L.read_u32,
      c => L.Read.bind(S.Bytes,L.Header,L.take_bytes(32n),
      d => L.Read.bind(S.Bytes,L.Header,L.take_bytes(32n),
      e => L.Read.bind(Nat,L.Header,L.read_tag,h => L.Read.pure(L.Header,L.Header{L.magic(),1n,i,b,c,d,e,h}))))),
      L.read_u32(S.be32(g,S.be32(n,S.cat(p,S.cat(l,k <> tail))))),g,S.be32(n,S.cat(p,S.cat(l,k <> tail))),
      L.Header{L.magic(),1n,i,g,n,p,l,U32.to_nat(k)},tail,
    u32_field(g,S.be32(n,S.cat(p,S.cat(l,k <> tail)))),step2)
  consume(U32,L.Header,a => L.Read.bind(U32,L.Header,L.read_u32,
      b => L.Read.bind(U32,L.Header,L.read_u32,
      c => L.Read.bind(S.Bytes,L.Header,L.take_bytes(32n),
      d => L.Read.bind(S.Bytes,L.Header,L.take_bytes(32n),
      e => L.Read.bind(Nat,L.Header,L.read_tag,h => L.Read.pure(L.Header,L.Header{L.magic(),1n,a,b,c,d,e,h})))))),
      L.read_u32(S.be32(i,S.be32(g,S.be32(n,S.cat(p,S.cat(l,k <> tail)))))),i,S.be32(g,S.be32(n,S.cat(p,S.cat(l,k <> tail)))),
      L.Header{L.magic(),1n,i,g,n,p,l,U32.to_nat(k)},tail,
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
    case L.Current{_,m,e}: {L.model_ok(m) && L.capital_valid(e) == True{} : Bool}
    case L.Frozen{p,d,m,c}: {(L.model_ok(m) && L.history_valid(c)) && S.digest_eq(d,
        L.stage_commit(U32.to_nat(i),U32.to_nat(g),p,l,m,c)) == True{} : Bool}

def valid_record(+i: U32,+g: U32,+p: S.Bytes,+l: S.Bytes,b: L.Payload,
    ok: appropriate(i,g,l,b)) -> {L.validate_body(i,g,p,l,b) == Done{L.Record{i,g,p,l,b}} : L.Reply(L.Record)}:
  match b:
    case L.Current{+q,+m,+e}:
      %Equal.sym(Bool,L.model_ok(m) && L.capital_valid(e),True{},
          ok) : {L.accepted(_,L.Malformed{},L.Record{i,g,p,l,L.Current{q,m,e}}) == Done{L.Record{i,g,p,l,L.Current{q,m,e}}} : L.Reply(L.Record)}
      {==}
    case L.Frozen{+q,+d,+m,+c}:
      %Equal.sym(Bool,(L.model_ok(m) && L.history_valid(c)) && S.digest_eq(d,L.stage_commit(U32.to_nat(i),U32.to_nat(g),q,l,m,c)),True{},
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
  +h = {L.Header{L.magic(),1n,i,g,n,p,l,U32.to_nat(k)} : L.Header}
  %Equal.sym(S.Bytes,S.cat(first,[digit]),packet,
      header_suffix(i,g,n,p,l,k,raw,[digit])) : {L.interpret(L.read_header()(_)) == Done{r} : L.Reply(L.Record)}
  %Equal.sym(L.Parsed<L.Header>,L.read_header()(packet),L.Field{h,body},
      header_field(i,g,n,p,l,k,body,plen,llen)) : {L.interpret(_) == Done{r} : L.Reply(L.Record)}
  %Equal.sym(Bool,S.digest_eq(L.magic(),L.magic()),True{},
      bytes_refl(L.magic())) : {L.dispatch_header(_,1n,i,g,n,p,l,U32.to_nat(k),body) == Done{r} : L.Reply(L.Record)}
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

def linked_retained(ok: Bool,+book: L.Ledger,next: L.LiveStage) -> retained(L.sealed_prefix(book),L.linked_patch(ok,book,next)):
  match ok:
    case True{}: observe_prefix(book,next)
    case False{}: Unit{}

def import_retained(+book: L.Ledger,p: S.Bytes,i: Nat,g: Nat,l: S.Bytes,r: L.Reply(L.Record)) -> retained(L.sealed_prefix(book),
    L.import_live(book,p,i,g,l,r)):
  match r:
    case Fail{e}: Unit{}
    case Done{L.Record{_,_,_,_,L.Frozen{_,_,_,_}}}: Unit{}
    case Done{L.Record{_,_,_,_,L.Current{+q,m,e}}}: linked_retained(S.digest_eq(p,q),book,L.LiveStage{i,g,q,l,m,e})

def patch_retained(s: L.LiveStage,+book: L.Ledger,b: L.Reply(S.Bytes)) -> retained(L.sealed_prefix(book),L.import_patch(s,book,b)):
  match s b:
    case _ Fail{e}: Unit{}
    case L.LiveStage{+i,+g,p,+l,_,_} Done{+raw}: import_retained(book,p,i,g,l,L.validate_patch(i,g,l,raw,L.read_body(0n,1n+L.size(raw))(raw)))

def join_retained(+book: L.Ledger,+s: L.LiveStage,j: L.Join) -> retained(L.sealed_prefix(book),L.apply_join(book,s,j)):
  match j:
    case L.Joined{xs}: patch_retained(s,book,L.patch_payload(xs,L.body_bytes(L.live_payload(s))))
    case L.ConflictCut{_}: Unit{}
    case L.ParentCut{}: Unit{}
    case L.LawCut{}: Unit{}

def replicas_retained(ok: Bool,+book: L.Ledger,+s: L.LiveStage,a: L.Replica,b: L.Replica) -> retained(L.sealed_prefix(book),
    L.apply_replicas(ok,book,s,a,b)):
  match ok:
    case True{}: join_retained(book,s,L.merge(L.fork_id(s),a,b))
    case False{}: Unit{}

def merge_prefix(+book: L.Ledger,+a: L.Replica,b: L.Replica) -> retained(L.sealed_prefix(book),L.merge_live(book,a,b)):
  +s = L.live_stage(book)
  replicas_retained(S.digest_eq(L.live_law(s),L.replica_law(a)),book,s,a,b)
