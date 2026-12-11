import Base

# File ports in Base use U32 octets. Payload elements are in [0,255].
def Bytes() -> Data:
  List<&2,U32>

def cat(a: Bytes, b: Bytes) -> Bytes:
  List.append(&2,U32,a,b)

def ascii(s: String) -> Bytes:
  match s:
    case SNil{}: []
    case SCon{c,t}: Char.to_u32(c) <> ascii(t)

def digest_eq(a: Bytes, b: Bytes) -> Bool:
  match a b:
    case Nil{} Nil{}: True{}
    case Con{x,xs} Con{y,ys}: Bool.and(U32.is_eq(x,y),digest_eq(xs,ys))
    case _ _: False{}

def hex_digit(+n: U32) -> Char:
  Char.from_u32((n + Bool.pick(U32,U32.is_lt(n,10),48,87) : U32))

def digest_to_hex(d: Bytes) -> String:
  match d:
    case Nil{}: ""
    case Con{+x,t}: SCon{hex_digit((x >> 4n : U32)),SCon{hex_digit((x .&. 15 : U32)),digest_to_hex(t)}}

# Base stores the low bit at the head of a Word. At the byte boundary
# the highest group of eight bits is emitted first.
# Specialize each word width so the native backend uses the same bit
# representation at the octet boundary as the checked interpreter.
def low8(~n: Nat,w: Word(8n+n)) -> Word(8n):
  match w:
    case WCon{b0,WCon{b1,WCon{b2,WCon{b3,WCon{b4,WCon{b5,WCon{b6,WCon{b7,_}}}}}}}}: WCon{b0,
        WCon{b1,WCon{b2,WCon{b3,WCon{b4,WCon{b5,WCon{b6,WCon{b7,WNil{}}}}}}}}}

def upper(~n: Nat,w: Word(8n+n)) -> Word(n):
  match w:
    case WCon{_,WCon{_,WCon{_,WCon{_,WCon{_,WCon{_,WCon{_,WCon{_,t}}}}}}}}: t

def combine8(~n: Nat,w: Word(8n),t: Word(n)) -> Word(8n+n):
  match w:
    case WCon{b0,WCon{b1,WCon{b2,WCon{b3,WCon{b4,WCon{b5,WCon{b6,WCon{b7,WNil{}}}}}}}}}: WCon{b0,
        WCon{b1,WCon{b2,WCon{b3,WCon{b4,WCon{b5,WCon{b6,WCon{b7,t}}}}}}}}

def widen8(w: Word(8n)) -> U32:
  U32{combine8(~24n,w,Word.zero(24n))}

def narrow8(x: U32) -> Word(8n):
  U32{w} = x
  low8(~24n,w)

def be32(x: U32,t: Bytes) -> Bytes:
  U32{+a} = x
  +b = upper(~24n,a)
  +c = upper(~16n,b)
  widen8(upper(~8n,c)) <> widen8(low8(~8n,c)) <> widen8(low8(~16n,b)) <> widen8(low8(~24n,a)) <> t

def pack(a: U32,b: U32,c: U32,d: U32) -> U32:
  U32{combine8(~24n,narrow8(d),combine8(~16n,narrow8(c),combine8(~8n,narrow8(b),narrow8(a))))}

def rotr(+x: U32, +n: Nat) -> U32:
  ((x >> n) .|. (x << Nat.sub(32n,n)) : U32)

def choose(+x: U32,y: U32,z: U32) -> U32:
  ((x .&. y) .^. (U32.not(x) .&. z) : U32)

def majority(+x: U32,+y: U32,+z: U32) -> U32:
  ((x .&. y) .^. (x .&. z) .^. (y .&. z) : U32)

def big0(+x: U32) -> U32:
  (rotr(x,2n) .^. rotr(x,13n) .^. rotr(x,22n) : U32)

def big1(+x: U32) -> U32:
  (rotr(x,6n) .^. rotr(x,11n) .^. rotr(x,25n) : U32)

def small0(+x: U32) -> U32:
  (rotr(x,7n) .^. rotr(x,18n) .^. (x >> 3n) : U32)

def small1(+x: U32) -> U32:
  (rotr(x,17n) .^. rotr(x,19n) .^. (x >> 10n) : U32)

type State is Data:
  State{a: U32,b: U32,c: U32,d: U32,e: U32,f: U32,g: U32,h: U32}

# Initial hash words H0 through H7 (FIPS 180-4 section 5.3.3).
def initial() -> State:
  State{1779033703,3144134277,1013904242,2773480762,1359893119,2600822924,528734635,1541459225}

# FIPS 180-4 section 4.2.2, in round order.
def constants() -> Bytes:
  [1116352408, 1899447441, 3049323471, 3921009573, 961987163, 1508970993, 2453635748, 2870763221,
   3624381080, 310598401, 607225278, 1426881987, 1925078388, 2162078206, 2614888103, 3248222580,
   3835390401, 4022224774, 264347078, 604807628, 770255983, 1249150122, 1555081692, 1996064986,
   2554220882, 2821834349, 2952996808, 3210313671, 3336571891, 3584528711, 113926993, 338241895,
   666307205, 773529912, 1294757372, 1396182291, 1695183700, 1986661051, 2177026350, 2456956037,
   2730485921, 2820302411, 3259730800, 3345764771, 3516065817, 3600352804, 4094571909, 275423344,
   430227734, 506948616, 659060556, 883997877, 958139571, 1322822218, 1537002063, 1747873779,
   1955562222, 2024104815, 2227730452, 2361852424, 2428436474, 2756734187, 3204031479, 3329325298]

# Circular schedule, oldest (current round) word first.
type Schedule16 is Data:
  Schedule16{w0: U32,w1: U32,w2: U32,w3: U32,w4: U32,w5: U32,w6: U32,w7: U32,w8: U32,w9: U32,w10: U32,w11: U32,w12: U32,w13: U32,w14: U32,w15: U32}

def push(w: Schedule16, x: U32) -> Schedule16:
  Schedule16{_,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15} = w
  Schedule16{w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15,x}

def load(block: Bytes, w: Schedule16) -> Schedule16:
  match block:
    case Con{a,Con{b,Con{c,Con{d,t}}}}: load(t,push(w,pack(a,b,c,d)))
    case _: w

def expand(w: Schedule16) -> Schedule16:
  Schedule16{w0,+w1,w2,w3,w4,w5,w6,w7,w8,+w9,w10,w11,w12,w13,+w14,w15} = w
  Schedule16{w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15,(w0 + small0(w1) + w9 + small1(w14) : U32)}

def first(w: Schedule16) -> U32:
  Schedule16{w0,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_} = w
  w0

def round_step(s: State,k: U32,w: U32) -> State:
  State{+a,+b,+c,d,+e,+f,+g,h} = s
  +t = (h + big1(e) + choose(e,f,g) + k + w : U32)
  State{(t + big0(a) + majority(a,b,c) : U32),a,b,c,(d + t : U32),e,f,g}

def rounds(ks: Bytes, +w: Schedule16, s: State) -> State:
  match ks:
    case Nil{}: s
    case Con{k,t}: rounds(t,expand(w),round_step(s,k,first(w)))

def feed(h: State,r: State) -> State:
  State{aa,bb,cc,dd,ee,ff,gg,ii} = h
  State{a,b,c,d,e,f,g,i} = r
  State{(a + aa : U32),(b + bb : U32),(c + cc : U32),(d + dd : U32),(e + ee : U32),(f + ff : U32),(g + gg : U32),(i + ii : U32)}

def compress(+h: State,block: Bytes) -> State:
  w = load(block,Schedule16{0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0})
  feed(h,rounds(constants(),w,h))

def output(s: State) -> Bytes:
  State{a,b,c,d,e,f,g,h} = s
  be32(a,be32(b,be32(c,be32(d,be32(e,be32(f,be32(g,be32(h,[]))))))))

def pad(short: Bool, block: Bytes, used: Nat,length: Bytes,s: State) -> State:
  match short:
    case True{}: compress(s,cat(block,128 <> cat(List.replicate(U32,Nat.sub(55n,used),0),length)))
    case False{}:
      next = compress(s,cat(block,128 <> List.replicate(U32,Nat.sub(63n,used),0)))
      compress(next,cat(List.replicate(U32,56n,0),length))

def finish(+block: Bytes,+used: Nat, hi: U32, lo: U32, s: State) -> State:
  pad(Nat.is_le(used,55n),block,used,be32(hi,be32(lo,[])),s)

# The reversed block buffer has at most 63 octets between input steps.
def absorb(xs: Bytes, remaining: Nat, rev: Bytes, +hi: U32, +lo: U32,s: State) -> State:
  match xs remaining:
    case Nil{} r: finish(List.reverse(&2,U32,rev),Nat.sub(63n,r),hi,lo,s)
    case Con{x,t} 0n:
      absorb(t,63n,[],(hi + Bool.to_u32(U32.is_gt(lo,4294967287)) : U32),(lo + 8 : U32),compress(s,List.reverse(&2,U32,x <> rev)))
    case Con{x,t} 1n+p:
      absorb(t,p,x <> rev,(hi + Bool.to_u32(U32.is_gt(lo,4294967287)) : U32),(lo + 8 : U32),s)

def sha256(xs: Bytes) -> Bytes:
  output(absorb(xs,63n,[],0,0,initial()))

def sha256_domain(label: String, payload: Bytes) -> Bytes:
  sha256(cat(ascii(label),0 <> payload))

def array_octets(a: Array<U32>,tail: Bytes) -> Bytes:
  match a:
    case ALeaf{x}: x <> tail
    case ANode{left,right}: array_octets(left,array_octets(right,tail))

def sha256_array(a: Array<U32>) -> Bytes:
  sha256(array_octets(a,[]))

type OctetError is Data:
  NonOctet{offset: Nat,value: U32}

def octet_step(ok: Bool,x: U32,offset: Nat,next: Unit -> Result<&2,&2,OctetError,Unit>) -> Result<&2,&2,OctetError,Unit>:
  match ok:
    case False{}: Fail{NonOctet{offset,x}}
    case True{}: next(Unit{})

def check_input(xs: Bytes,+offset: Nat) -> Result<&2,&2,OctetError,Unit>:
  match xs:
    case Nil{}: Done{Unit{}}
    case Con{+x,t}:
      octet_step(U32.is_lt(x,256),x,offset,u => check_input(t,1n+offset))

def checked_digest(r: Result<&2,&2,OctetError,Unit>,xs: Bytes) -> Result<&2,&2,OctetError,Bytes>:
  match r:
    case Fail{e}: Fail{e}
    case Done{_}: Done{sha256(xs)}

def sha256_checked(+xs: Bytes) -> Result<&2,&2,OctetError,Bytes>:
  checked_digest(check_input(xs,0n),xs)

# Standard SHA-256 known answers for the two sides of the padding split.
def matches_digest(r: Result<&2,&2,OctetError,Bytes>,d: Bytes) -> Bool:
  match r:
    case Done{x}: digest_eq(x,d)
    case _: False{}

def padding_vector55() -> Bool:
  matches_digest(sha256_checked(List.replicate(U32,55n,97)),[159,67,144,248,211,12,45,217,46,201,240,149,182,94,43,154,233,176,169,37,165,37,142,36,28,159,30,145,15,115,67,24])

def padding_vector56() -> Bool:
  matches_digest(sha256_checked(List.replicate(U32,56n,97)),[179,84,57,164,172,111,9,72,182,214,249,227,198,175,15,95,89,12,226,15,27,222,112,144,239,121,112,104,110,198,115,138])
