import Base
import ./hq.bend as H
import ./dag.bend as D
import ./economy.bend as E
import ./router.bend as R
import ./sha256.bend as S
import ./ledger.bend as L
import ./mdl.bend as M
import ./hyperplane.bend as P

type HQMode is Data:
  NormalHQ{}
  ZeroHQ{}
  FreezeRoutingHQ{}
  FreezeBindingHQ{}

# The alphabet stores declaration order only. Its size is bounded by the
# octet domain. The continuation contains a capability and a lane offset.
type Symbol is Data:
  Symbol{ordinal: U32,key: Result<&2,&2,H.Cut,H.HQ>}

type Alphabet is Data:
  Alphabet{symbols: S.Bytes,index: H.Pool<Symbol>}
  OrderedAlphabet{ordinals: H.Pool<U32>,octets: H.Pool<U32>,keys: H.Pool<Symbol>,size: U32}
  UninhabitedAlphabet{prior: Alphabet,empty: Empty}

type Role is Data:
  Listening{}
  Held{cap: H.Capability}
  Emitting{cap: H.Capability,offset: U32}

# Each statistical specialist stores a bounded histogram over opaque
# outcomes. Its eligibility is scored before the next observation.
type Density is Data:
  Density{votes: +List<E.Vote>,contacts: Nat,loss: Nat,ticket: U32}

type PaidProgram is Data:
  PaidProgram{account: U32,graph: D.DAG,epoch: M.Epoch,admission_epoch: M.Epoch}

# Two bounded heavy hitters per cell. Each lane packs an opaque octet in
# the low byte and its frequency in the high byte. The ticket labels
# disjoint evidence windows, including windows following saturation.
type Associative is Data:
  Cell{first: U32,second: U32,contacts: U32,loss: U32,ticket: U32}
  Fork{used: Bool,left: Associative,right: Associative}

def allocate_cells(depth: Nat,+address: U32,+stride: U32) -> Associative:
  match depth:
    case 0n: Cell{0,0,0,0,address}
    case 1n++k: Fork{False{},allocate_cells(k,address,U32.shl(stride)),allocate_cells(k,U32.add(address,stride),U32.shl(stride))}

type Calibration is Data:
  Audit{contacts: U32,loss: U32,ticket: U32}

type ScaleAudits is Data:
  Audits{local: Calibration,phrase: Calibration,turn: Calibration,joint: Calibration}
  Geometric{epochs: ScaleAudits}
  UninhabitedAudits{prior: ScaleAudits,empty: Empty}

def empty_audits() -> ScaleAudits:
  Geometric{Audits{Audit{0,0,4096},Audit{0,0,4097},Audit{0,0,4098},Audit{0,0,4099}}}

def geometric_profile(a: ScaleAudits) -> Bool:
  match a:
    case Geometric{_}: True{}
    case _: False{}

def audit_at(a: ScaleAudits,id: U32) -> Calibration:
  match a:
    case Geometric{epochs}: audit_at(epochs,id)
    case UninhabitedAudits{_,empty}: Empty.absurd(Calibration,empty)
    case Audits{l,p,t,j}:
      match id:
        case 56: l
        case 57: p
        case 58: t
        case _: j

def record_loss(a: Calibration,b: U32) -> Calibration:
  Audit{+n,l,+id} = a
  D.branch(Calibration,U32.is_lt(n,4095),u => Audit{U32.inc(n),U32.add(l,b),id},
    u => Audit{0,0,U32.add(id,U32.min(4100,U32.sub(4294967295,id)))})

def audit_contact(a: ScaleAudits,id: U32,loss: U32) -> ScaleAudits:
  match a:
    case Geometric{epochs}: Geometric{audit_contact(epochs,id,loss)}
    case UninhabitedAudits{_,empty}: Empty.absurd(ScaleAudits,empty)
    case Audits{l,p,t,j}:
      match id:
        case 56: Audits{record_loss(l,loss),p,t,j}
        case 57: Audits{l,record_loss(p,loss),t,j}
        case 58: Audits{l,p,record_loss(t,loss),j}
        case _: Audits{l,p,t,record_loss(j,loss)}

type Portfolio is Data:
  Portfolio{warmup: Nat,threshold: H.Rat,below: Density,above: Density}
  Regions{cells: H.Pool<Density>,programs: +List<PaidProgram>}
  Scales{cells: Associative,programs: +List<PaidProgram>,audit: ScaleAudits}

def next_seed(seed: U32) -> U32:
  U32.add(U32.mul(seed,1664525),1013904223)

type StageHistogram is Data:
  StageHistogram{counts: E.VoteTree,clock: U32}

type StageExpert is Data:
  StageExpert{cells: Associative,unigram: StageHistogram}

type ExpertBank is Data:
  ExpertBank{active: Nat,sealed: +List<StageExpert>,current: StageExpert}

def unigram_tree(depth: Nat) -> E.VoteTree:
  match depth:
    case 0n: E.Votes{0,E.Vacant{},E.Vacant{}}
    case 1n++p:
      +child = unigram_tree(p)
      E.Votes{0,child,child}

def empty_stage_expert() -> StageExpert:
  StageExpert{allocate_cells(12n,0,1),StageHistogram{unigram_tree(8n),0}}

def stage_slots(fuel: Nat) -> +List<StageExpert>:
  List.replicate(StageExpert,fuel,empty_stage_expert())

def empty_expert_bank() -> ExpertBank:
  ExpertBank{0n,stage_slots(6n),empty_stage_expert()}

type DeltaCounts is Data:
  DeltaLeaf{count: U32}
  DeltaFork{peak: U32,low: DeltaCounts,high: DeltaCounts}

type Structural is Data:
  Structural{observations: U32,deltas: DeltaCounts,ranks: S.Bytes}

type Recency is Data:
  Recency{octets: S.Bytes}

def delta_pool(depth: Nat) -> DeltaCounts:
  match depth:
    case 0n: DeltaLeaf{0}
    case 1n++k:
      +child = delta_pool(k)
      DeltaFork{0,child,child}

def delta_peak(t: DeltaCounts) -> U32:
  match t:
    case DeltaLeaf{n}: n
    case DeltaFork{n,_,_}: n

def delta_fork(+l: DeltaCounts,+r: DeltaCounts) -> DeltaCounts:
  DeltaFork{U32.max(delta_peak(l),delta_peak(r)),l,r}

def empty_structural() -> Structural:
  Structural{0,delta_pool(8n),List.replicate(U32,16n,0)}

def empty_recency() -> Recency:
  Recency{List.replicate(U32,16n,256)}

type Experts is Data:
  PriorMarket{}
  Experts{stages: ExpertBank,structure: Structural,recent: Recency,weights: S.Bytes}

def empty_experts() -> Experts:
  Experts{empty_expert_bank(),empty_structural(),empty_recency(),[]}

type Context is Data:
  Context{alphabet: Alphabet,portfolio: Portfolio,operand: +Maybe<H.Capability>,experts: Experts}

def empty_portfolio() -> Portfolio:
  Scales{allocate_cells(12n,0,1),[],empty_audits()}

type Session is Data:
  Session{context: Context,role: Role,history: R.CompletionHistory,mode: HQMode,trace: +List<S.Bytes>}

type RSIState is Data:
  RSIState{ledger: L.Ledger,session: Session}
  UninhabitedState{prior: RSIState,empty: Empty}

def ledger(s: RSIState) -> L.Ledger:
  match s:
    case RSIState{l,_}: l
    case UninhabitedState{_,empty}: Empty.absurd(L.Ledger,empty)

def session(s: RSIState) -> Session:
  match s:
    case RSIState{_,c}: c
    case UninhabitedState{_,empty}: Empty.absurd(Session,empty)

def sealed_prefix(s: RSIState) -> +List<L.SealedStage>:
  L.sealed_prefix(ledger(s))

def live(s: RSIState) -> L.LiveStage:
  L.live_stage(ledger(s))

def core(s: L.LiveStage) -> L.Components:
  L.LiveStage{_,_,_,_,L.Model{c,_,_},_} = s
  c

def core_bank(c: L.Components) -> H.HQBank:
  L.Components{b,_,_,_,_,_,_,_,_,_} = c
  b

def bank(s: L.LiveStage) -> H.HQBank:
  core_bank(core(s))

def learner(s: L.LiveStage) -> M.Learner:
  L.LiveStage{_,_,_,_,L.Model{_,_,r},_} = s
  L.resident_value(r)

def funds(s: L.LiveStage) -> E.EconomyState:
  L.LiveStage{_,_,_,_,_,e} = s
  e

def total_capital(s: RSIState) -> Nat:
  E.total_capital(funds(live(s)))

def word_pool(depth: Nat) -> H.Pool<U32>:
  match depth:
    case 0n: H.Tip{0}
    case 1n++k: H.Branch{word_pool(k),word_pool(k)}

def key_catalog(depth: Nat,+index: U32,+stride: U32) -> H.Pool<Symbol>:
  match depth:
    case 0n:
      +ordinal = U32.inc(index)
      H.Tip{Symbol{ordinal,H.neutral_byte_key(ordinal)}}
    case 1n++k: H.Branch{key_catalog(k,index,U32.shl(stride)),key_catalog(k,U32.add(index,stride),U32.shl(stride))}

def fresh_alphabet() -> Alphabet:
  OrderedAlphabet{word_pool(8n),word_pool(8n),key_catalog(8n,0,1),0}

def indexed_word(t: H.Pool<U32>,i: U32) -> U32:
  Maybe.default(&2,U32,H.lookup(~U32,H.path_bits(8n,i),t),0)

def declared_octets(n: Nat,+i: U32,+t: H.Pool<U32>) -> S.Bytes:
  match n:
    case 0n: []
    case 1n+k: indexed_word(t,i) <> declared_octets(k,U32.inc(i),t)

def alphabet_wire(a: Alphabet) -> S.Bytes:
  match a:
    case Alphabet{xs,_}: xs
    case OrderedAlphabet{_,t,_,n}: declared_octets(U32.to_nat(n),0,t)
    case UninhabitedAlphabet{_,empty}: Empty.absurd(S.Bytes,empty)

# The receipt fields occupy at most 56 octets. Reserve eight 64-octet
# records. A zero tag denotes an unused slot and is excluded from the wire.
def trace_record(left: Nat,xs: S.Bytes) -> S.Bytes:
  match left xs:
    case 0n _: []
    case 1n+k Con{x,t}: x <> trace_record(k,t)
    case 1n+k Nil{}: 0 <> trace_record(k,[])

def trace_slots(n: Nat,xs: +List<S.Bytes>) -> +List<S.Bytes>:
  match n xs:
    case 0n _: []
    case 1n+k Con{x,t}: trace_record(64n,x) <> trace_slots(k,t)
    case 1n+k Nil{}: trace_record(64n,[]) <> trace_slots(k,[])

def live_traces(t: +List<S.Bytes>) -> +List<S.Bytes>:
  match t:
    case Nil{}: []
    case Con{Con{0,_},_}: []
    case Con{x,tail}: x <> live_traces(tail)

def store_trace(p: Portfolio,x: S.Bytes) -> S.Bytes:
  match p:
    case Scales{_,_,_}: trace_record(64n,x)
    case _: x

def resume_traces(p: Portfolio,t: +List<S.Bytes>) -> +List<S.Bytes>:
  match p:
    case Scales{_,_,_}: trace_slots(8n,t)
    case _: t

def fresh_session() -> Session:
  Session{Context{fresh_alphabet(),empty_portfolio(),None{},empty_experts()},Listening{},R.History{None{},None{}},NormalHQ{},trace_slots(8n,[])}

# Allocate half of genesis capital equally to the four context scales.
# The remaining treasury pays for independent MDL trials and admissions.
def seed_regions(n: Nat,+id: U32,e: E.EconomyState) -> E.EconomyState:
  match n:
    case 0n: e
    case 1n+k: seed_regions(k,U32.inc(id),E.endow_specialist(e,id,8192n))

def init_rsi(seed: U32) -> RSIState:
  +e = seed_regions(4n,56,E.initial(65536n))
  m = {M.Market{0,0,M.Demonstrated{D.TByte{},D.TByte{},[]},M.literal_interpreter(D.TByte{},D.TByte{}),e} : M.Market}
  l = {M.Learner{m,0,M.Fresh{},M.empty_frame(),M.Search{None{},None{},0,None{},M.empty_epoch()},M.Vacant{},None{},0,256n} : M.Learner}
  devices = R.browser_market(R.ShapeClass{0,0,16},R.supplier(0n,1n,True{}))
  c = {L.Components{H.empty_bank(),[],[],[],devices,seed,0,2,2,0n} : L.Components}
  RSIState{L.Ledger{[],L.LiveStage{0n,0n,L.zero_digest(),L.profile_law(),L.model(c,0n,l),e}},fresh_session()}

def intervene(s: RSIState,mode: HQMode) -> RSIState:
  match s:
    case RSIState{l,Session{a,r,h,_,t}}: RSIState{l,Session{a,r,h,mode,t}}
    case UninhabitedState{_,empty}: Empty.absurd(RSIState,empty)

def position(xs: S.Bytes,+byte: U32,+ordinal: U32) -> +Maybe<U32>:
  match xs:
    case Nil{}: None{}
    case Con{x,t}: D.branch(+Maybe<U32>,U32.is_eq(x,byte),u => Some{ordinal},u => position(t,byte,U32.inc(ordinal)))

type Declaration is Data:
  Declaration{alphabet: Alphabet,symbol: Symbol}

def declared(d: Declaration) -> Alphabet:
  Declaration{a,_} = d
  a

def key_of(d: Declaration) -> Result<&2,&2,H.Cut,H.HQ>:
  Declaration{_,Symbol{_,key}} = d
  key

def assign(found: +Maybe<Symbol>,+xs: S.Bytes,index: H.Pool<Symbol>,+b: U32) -> Declaration:
  match found:
    case Some{x}: Declaration{Alphabet{xs,index},x}
    case None{}:
      +ordinal = U32.inc(U32.from_nat(L.size(xs)))
      +x = {Symbol{ordinal,H.neutral_byte_key(ordinal)} : Symbol}
      Declaration{Alphabet{S.cat(xs,[b]),H.put(~Symbol,H.path_bits(8n,b),index,x)},x}

def ordinal_contact(+found: U32,+ords: H.Pool<U32>,+octets: H.Pool<U32>,+keys: H.Pool<Symbol>,+size: U32,+b: U32) -> Declaration:
  +ordinal = Bool.pick(U32,U32.is_zero(found),U32.inc(size),found)
  sym = Maybe.default(&2,Symbol,H.lookup(~Symbol,H.path_bits(8n,U32.sub(ordinal,1)),keys),Symbol{0,Fail{H.BadIndex{}}})
  next = D.branch(Alphabet,U32.is_zero(found),u =>
    OrderedAlphabet{H.put(~U32,H.path_bits(8n,b),ords,ordinal),H.put(~U32,H.path_bits(8n,size),octets,b),keys,ordinal},
    u => OrderedAlphabet{ords,octets,keys,size})
  Declaration{next,sym}

def contact(a: Alphabet,+b: U32) -> Declaration:
  match a:
    case Alphabet{xs,+index}: assign(H.lookup(~Symbol,H.path_bits(8n,b),index),xs,index,b)
    case OrderedAlphabet{+ord,octets,keys,n}: ordinal_contact(indexed_word(ord,b),ord,octets,keys,n,b)
    case UninhabitedAlphabet{_,empty}: Empty.absurd(Declaration,empty)

# The index and neutral keys are pure derivatives of declaration order.
# Checkpoints need only the canonical sequence of opaque octets.
def reindex(xs: S.Bytes,a: Alphabet) -> Alphabet:
  match xs:
    case Nil{}: a
    case Con{b,t}: reindex(t,declared(contact(a,b)))

type AmbientWrite is Data:
  AmbientWrite{bank: H.HQBank,report: S.Bytes}

def update_code(u: H.CellUpdate) -> U32:
  match u:
    case H.Kept{_}: 0
    case H.Written{_}: 1
    case H.Refused{_,_}: 2

def rate_code(r: H.RateReport) -> U32:
  match r:
    case H.Regular{u}: update_code(u)
    case H.PrecisionRebase{_,_,u}: U32.add(3,update_code(u))

def changes(out: H.HQBank & Result<&2,&2,H.Cut,H.AmbientReport>) -> AmbientWrite:
  match out:
    case Tuple{b,Done{H.RateChanges{a,x,y,z}}}: AmbientWrite{b,[update_code(a),rate_code(x),rate_code(y),rate_code(z)]}
    case Tuple{b,Done{H.Changes{a,x,y,z}}}: AmbientWrite{b,[update_code(a),update_code(x),update_code(y),update_code(z)]}
    case Tuple{b,Fail{_}}: AmbientWrite{b,[6]}

# Admission boundary for the ambient profile. Protected lanes retain the
# general HQ envelope. Apply the ceiling to the exact reduced coordinate.
def compact_scalar(q: H.Rat) -> Bool:
  match q:
    case H.Frac{_,n,d}: H.mag_valid(32n,n) && H.mag_valid(32n,d)
    case _: False{}

def compact_coordinates(q: H.HQ) -> Bool:
  H.HQ{w,x,y,z} = q
  (compact_scalar(w) && compact_scalar(x)) && (compact_scalar(y) && compact_scalar(z))

def compact_update(out: H.CellUpdate,+old: H.HQ) -> H.CellUpdate:
  match out:
    case H.Written{+q}: D.branch(H.CellUpdate,compact_coordinates(q),u => H.Written{q},u => H.Refused{old,H.Overflow{}})
    case x: x

def ambient_rate(+old: H.HQ,+key: H.HQ,+beta: H.Rat) -> H.RateReport:
  first = compact_update(H.delta(old,key,H.hq_one(),beta,True{}),old)
  H.offer_rebase(first,True{},old,key,H.hq_one(),beta)

# Native Nat temporaries are 48 bits. The width guard below leaves a carry
# bit for the signed sum. Larger intermediates use the same exact limb
# arithmetic as the full HQ evaluator.
def euclid(fuel: Nat,a: Nat,+b: Nat) -> Nat:
  match fuel b:
    case _ 0n: a
    case 0n _: 0n
    case 1n+k 1n+n: euclid(k,b,Nat.mod(a,b))

def reduced_word(s: Bool,+n: Nat,+d: Nat) -> H.Rat:
  +g = euclid(72n,n,d)
  +a = Nat.div(n,g)
  +b = Nat.div(d,g)
  D.branch(H.Rat,(Nat.is_gt(g,0n) && Nat.is_gt(b,0n)) && (Nat.is_le(a,4294967295n) && Nat.is_le(b,4294967295n)),
    u => H.Frac{s && Nat.is_gt(a,0n),H.mag_word(32n,U32.from_nat(a)),H.mag_word(32n,U32.from_nat(b))},u => H.Invalid{H.Overflow{}})

def signed_mean(s: Bool,+a: Nat,t: Bool,+b: Nat,den: Nat) -> H.Rat:
  match s t:
    case False{} False{}: reduced_word(False{},Nat.add(a,b),den)
    case True{} True{}: reduced_word(True{},Nat.add(a,b),den)
    case False{} True{}: reduced_word(Nat.is_lt(a,b),Nat.add(Nat.sub(a,b),Nat.sub(b,a)),den)
    case True{} False{}: reduced_word(Nat.is_gt(a,b),Nat.add(Nat.sub(a,b),Nat.sub(b,a)),den)

def word_value(m: H.Mag) -> Nat:
  U32.to_nat(H.mag_u32(m))

# After reducing (k-1)*a/d, write the two denominators as g*u and
# g*v with coprime u,v. The sum's reduced denominator is a multiple
# of u*v. Subsequent division by the positive integer k preserves this
# lower bound. Test the bound by division to avoid overflowing scratch.
def cannot_fit(+d: Nat,+e: Nat,+k: Nat) -> Bool:
  +left = Nat.div(d,euclid(48n,d,Nat.sub(k,1n)))
  +g = euclid(48n,left,e)
  Nat.is_gt(Nat.div(left,g),Nat.div(4294967295n,Nat.div(e,g)))

def dyadic_mag(+n: H.Mag,+d: H.Mag) -> U32:
  D.branch(U32,H.mag_valid(24n,n) && H.mag_valid(24n,d),
    u =>
      +wn = word_value(n)
      +wd = word_value(d)
      D.branch(U32,Nat.is_gt(wd,0n),
        v => U32.min(8388608,U32.from_nat(Nat.div(Nat.mul(wn,U32.to_nat(8388608)),wd))),
        v => 0),
    u => U32.min(8388608,H.mag_u32(H.quotient(H.mag_mul(n,H.mag_word(32n,8388608)),d))))

def dyadic_reduce(fuel: Nat,+s: Bool,+q: U32,+den: U32) -> H.Rat:
  match fuel:
    case 0n: H.Frac{s,H.mag_word(32n,q),H.mag_word(32n,den)}
    case 1n+k:
      D.branch(H.Rat,U32.is_zero(U32.and(q,1)) && U32.is_gt(den,1),
        u => dyadic_reduce(k,s,U32.shr(q),U32.shr(den)),
        u => H.Frac{s,H.mag_word(32n,q),H.mag_word(32n,den)})

def dyadic_rat(s: Bool,+q: U32) -> H.Rat:
  D.branch(H.Rat,U32.is_zero(q),u => H.rat_zero(),u => dyadic_reduce(23n,s,q,8388608))

def dyadic_diff(+p1: U32,+p2: U32) -> U32:
  Bool.pick(U32,U32.is_ge(p1,p2),U32.sub(p1,p2),U32.sub(p2,p1))

def dyadic_combine(s: Bool,+p1: U32,t: Bool,+p2: U32,+k: U32) -> H.Rat:
  match s t:
    case False{} False{}: dyadic_rat(False{},U32.div(U32.add(U32.add(p1,p2),U32.shr(k)),k))
    case True{} True{}: dyadic_rat(True{},U32.div(U32.add(U32.add(p1,p2),U32.shr(k)),k))
    case False{} True{}: dyadic_rat(U32.is_lt(p1,p2),U32.div(U32.add(dyadic_diff(p1,p2),U32.shr(k)),k))
    case True{} False{}: dyadic_rat(U32.is_gt(p1,p2),U32.div(U32.add(dyadic_diff(p1,p2),U32.shr(k)),k))

def weighted_coordinate(+old: H.Rat,+target: H.Rat,+k: U32) -> H.Rat:
  match old target:
    case H.Frac{s,n,d} H.Frac{t,m,e}:
      D.branch(H.Rat,H.wide_eq(old,target),u => old,u =>
        dyadic_combine(s,U32.mul(U32.sub(k,1),dyadic_mag(n,d)),t,dyadic_mag(m,e),k))
    case H.Invalid{fault} _: H.Invalid{fault}
    case _ H.Invalid{fault}: H.Invalid{fault}

def compact_valid(r: H.Rat) -> Bool:
  match r:
    case H.Frac{+s,+n,+d}:
      D.branch(Bool,H.mag_valid(32n,n) && H.mag_valid(32n,d),u =>
        H.signed_den_ok(s,n,d) && Nat.is_eq(euclid(48n,word_value(n),word_value(d)),1n),u => False{})
    case _: False{}

def canonical_cell(q: H.HQ) -> Bool:
  H.HQ{w,x,y,z} = q
  (compact_valid(w) && compact_valid(x)) && (compact_valid(y) && compact_valid(z))

def same_cell(a: H.HQ,b: H.HQ) -> Bool:
  H.HQ{w,x,y,z} = a
  H.HQ{p,q,r,s} = b
  (H.wide_eq(w,p) && H.wide_eq(x,q)) && (H.wide_eq(y,r) && H.wide_eq(z,s))

def weighted_cell(a: H.HQ,b: H.HQ,+k: U32) -> H.HQ:
  H.HQ{w,x,y,z} = a
  H.HQ{p,q,r,s} = b
  H.HQ{weighted_coordinate(w,p,k),weighted_coordinate(x,q,k),weighted_coordinate(y,r,k),weighted_coordinate(z,s,k)}

# For unit k and target one, (1-S*k)*conj(k) = conj(k)-S. All four
# components share the admitted rate. The second offer is recorded only
# when the reduced candidate exceeds the ambient representation.
def unit_rate(+old: H.HQ,+key: H.HQ,+goal: H.HQ,+k: U32) -> H.RateReport:
  D.branch(H.RateReport,canonical_cell(old),u =>
    D.branch(H.RateReport,same_cell(old,goal),v => H.Regular{H.Kept{old}},v =>
      D.branch(H.RateReport,U32.is_eq(k,1),z => H.Regular{H.Written{goal}},z =>
        +candidate = weighted_cell(old,goal,k)
        D.branch(H.RateReport,compact_coordinates(candidate),t => H.Regular{H.Written{candidate}},
          t => H.PrecisionRebase{H.rate(k),H.Refused{old,H.Overflow{}},H.Written{goal}}))),
    u => ambient_rate(old,key,H.rate(k)))

def unit_rates(r: H.Ambient,+key: H.HQ,+goal: H.HQ) -> H.AmbientReport:
  H.Rates{a,b,c,d} = r
  H.RateChanges{H.effective(unit_rate(a,key,goal,1)),unit_rate(b,key,goal,2),unit_rate(c,key,goal,16),unit_rate(d,key,goal,256)}

def compact_rates(r: H.Ambient,+key: H.HQ) -> H.AmbientReport:
  H.Rates{a,b,c,d} = r
  H.RateChanges{H.delta(a,key,H.hq_one(),H.rat_one(),True{}),ambient_rate(b,key,H.rate(2)),
    ambient_rate(c,key,H.rate(16)),ambient_rate(d,key,H.rate(256))}

def small_unit(q: H.HQ) -> Bool:
  match q:
    case H.HQ{H.Frac{_,+n,+d},H.Frac{_,+m,+e},+y,+z}:
      ok = (H.mag_valid(17n,n) && H.mag_valid(17n,d)) && (H.mag_valid(17n,m) && H.mag_valid(17n,e))
      D.branch(Bool,ok && (H.wide_eq(y,H.rat_zero()) && H.wide_eq(z,H.rat_zero())),u =>
        +a = word_value(n)
        +b = word_value(m)
        +den = word_value(e)
        (Nat.is_gt(den,0n) && (Nat.is_eq(a,0n) || Nat.is_eq(word_value(d),den))) &&
          Nat.is_eq(Nat.add(Nat.mul(a,a),Nat.mul(b,b)),Nat.mul(den,den)),u => False{})
    case _: False{}

def is_unit_4d(+q: H.HQ) -> Bool:
  D.branch(Bool,small_unit(q),u => True{},u => H.wide_eq(H.work_dot4(q,q),H.rat_one()))

def write_ambient(+bank: H.HQBank,+key: H.HQ) -> AmbientWrite:
  H.Bank{roles,_,_} = bank
  +path = H.path_bits(6n,0)
  +rates = H.ambient_at(path,roles)
  +report = D.branch(H.AmbientReport,canonical_cell(key) && is_unit_4d(key),
    u => unit_rates(rates,key,H.work_conj(key)),u => compact_rates(rates,key))
  changes(H.ambient_commit(H.some_write(report),path,bank,report))

def ambient_delta(b: H.HQBank,key: Result<&2,&2,H.Cut,H.HQ>) -> AmbientWrite:
  match key:
    case Fail{_}: AmbientWrite{b,[6]}
    case Done{k}: write_ambient(b,k)

def write_rates(mode: HQMode,b: H.HQBank,key: Result<&2,&2,H.Cut,H.HQ>) -> AmbientWrite:
  match mode:
    case FreezeRoutingHQ{}: AmbientWrite{b,[7]}
    case _: ambient_delta(b,key)

def written_bank(w: AmbientWrite) -> H.HQBank:
  AmbientWrite{b,_} = w
  b

def write_report(w: AmbientWrite) -> S.Bytes:
  AmbientWrite{_,r} = w
  r

def observe_rates(mode: HQMode,b: H.HQBank,key: Result<&2,&2,H.Cut,H.HQ>) -> H.HQBank:
  written_bank(write_rates(mode,b,key))

def increment_role(r: Role,+b: H.HQBank) -> Role:
  match r:
    case Listening{}: Listening{}
    case Held{k}: Held{k}
    case Emitting{+cap,+i}:
      D.branch(Role,Result.is_done(&2,&2,H.Cut,U32,H.read_byte(b,cap,U32.inc(i))),
        u => Emitting{cap,U32.inc(i)},u => Held{cap})

def role_cap(r: Role) -> +Maybe<H.Capability>:
  match r:
    case Listening{}: None{}
    case Held{k}: Some{k}
    case Emitting{c,_}: Some{c}

def lane(r: Role) -> U32:
  match r:
    case Listening{}: 0
    case Held{_}: 0
    case Emitting{_,i}: U32.shrn(i,4n)

def routing(mode: HQMode,b: H.HQBank,+r: Role) -> Result<&2,&2,H.Cut,H.Features>:
  match mode:
    case ZeroHQ{}: Done{H.readout_features(H.zero_readout())}
    case _: H.route_features(b,0,H.hq_one(),H.hq_one(),role_cap(r),lane(r))

def tree(b: H.HQBank) -> H.RouteTree:
  H.Bank{_,_,t} = b
  t

def ids(p: H.Ports) -> +List<U32>:
  match p:
    case H.NoPorts{}: []
    case H.OnePort{a}: [a]
    case H.TwoPorts{a,b}: [a,b]
    case H.ThreePorts{a,b,c}: [a,b,c]
    case H.FourPorts{a,b,c,d}: [a,b,c,d]

def read_octet(r: Result<&2,&2,H.Cut,U32>) -> +Maybe<U32>:
  match r:
    case Done{x}: Some{x}
    case Fail{_}: None{}

def recall(mode: HQMode,b: H.HQBank,r: Role) -> +Maybe<U32>:
  match mode r:
    case _ Listening{}: None{}
    case _ Held{_}: None{}
    case ZeroHQ{} Emitting{_,_}: None{}
    case _ Emitting{cap,i}: read_octet(H.read_byte(b,cap,i))

def mode_of(c: Session) -> HQMode:
  Session{_,_,_,m,_} = c
  m

def frame_cap(c: Session) -> +Maybe<H.Capability>:
  Session{Context{_,_,cap,_},_,_,_,_} = c
  cap

def operand_readout(mode: HQMode,b: H.HQBank,cap: H.Capability) -> Result<&2,&2,H.Cut,H.HQ>:
  match mode:
    case ZeroHQ{}: Done{H.hq_zero()}
    case _: H.read_slot(b,cap,0)

def resume_response(p: M.Phase,+consumed: Nat) -> M.Phase:
  match p:
    case M.Capture{}: M.Capture{}
    case M.Respond{r,x,y}: M.Respond{r,List.drop(&2,U32,x,consumed),List.drop(&2,U32,y,consumed)}

def restore_operand(found: Result<&2,&2,H.Cut,H.HQ>,+market: M.Market,+a: M.Alphabet,buf: S.Bytes,+n: Nat,parser: M.Parser) -> M.Frame:
  match found:
    case Fail{_}: M.empty_frame()
    case Done{q}:
      role = {M.BoundByte{q,H.hq_one()} : M.Roles}
      M.Frame{resume_response(M.streams(M.installed(market),a,role),n),buf,n,parser}

def resume_frame(cap: +Maybe<H.Capability>,mode: HQMode,b: H.HQBank,m: M.Market,a: M.Alphabet,f: M.Frame) -> M.Frame:
  match cap f:
    case Some{k} M.Frame{M.Respond{M.Datum{D.VUnit{}},Nil{},Nil{}},buf,n,p}:
      restore_operand(operand_readout(mode,b,k),m,a,buf,n,p)
    case _ old: old

def executable_reader(l: M.Learner,b: H.HQBank,+c: Session) -> M.Learner:
  M.Learner{+m,id,+a,f,s,p,last,cursor,h} = l
  M.Learner{m,id,a,resume_frame(frame_cap(c),mode_of(c),b,m,a,f),s,p,last,cursor,h}

def leaf_evidence(l: M.Learner) -> +List<E.Evidence>:
  match l:
    case M.Learner{M.Market{_,+slot,_,_,_},_,_,M.Frame{M.Respond{_,Con{x,_},_},_,_,_},M.Search{_,_,_,_,M.Epoch{_,g,c}},_,_,_,_}:
      +id = U32.sub(slot,1)
      D.branch(+List<E.Evidence>,U32.is_ne(slot,0),u => [E.Evidence{id,M.forecast(Some{x}),U32.to_nat(id),True{},g,c}],u => [])
    case _: []

def density_forecast(d: Density) -> E.Forecast:
  Density{vs,_,_,_} = d
  E.make_sparse_forecast(32,vs)

# The production auction can rank only a strictly positive net score.
# Check the same debit and score before materializing the 256-way forecast.
def rankable(s: E.Score) -> Bool:
  match s:
    case E.Nonnegative{1n+k}: True{}
    case _: False{}

def positive_density_gain(+gain: Nat,work: Nat) -> Bool:
  +bill = Nat.add(work,2n)
  rankable(E.signed_score(Nat.cmp(gain,bill),gain,bill))

def evidence(+d: Density,+id: U32,stage: U32) -> +List<E.Evidence>:
  Density{_,+n,+loss,+ticket} = d
  +baseline = Nat.mul(8n,n)
  +gain = Nat.sub(baseline,loss)
  D.branch(+List<E.Evidence>,positive_density_gain(gain,n) && (U32.is_ne(ticket,4294967295) && M.significant(stage,ticket,M.Loss{n,loss,baseline})),
    u => [E.Evidence{id,density_forecast(d),U32.to_nat(id),True{},gain,n}],u => [])

def scale_votes(xs: +List<E.Vote>) -> +List<E.Vote>:
  match xs:
    case Nil{}: []
    case Con{E.Vote{b,v},t}: E.Vote{b,U32.inc(U32.shr(U32.sub(v,1)))} <> scale_votes(t)

def saturated(xs: +List<E.Vote>,+byte: U32) -> Bool:
  match xs:
    case Nil{}: False{}
    case Con{E.Vote{b,u},t}: (U32.is_eq(b,byte) && U32.is_ge(u,255)) || saturated(t,byte)

def increment_vote(xs: +List<E.Vote>,+byte: U32) -> +List<E.Vote>:
  match xs:
    case Nil{}: [E.Vote{byte,1}]
    case Con{E.Vote{+b,+u},+t}: D.branch(+List<E.Vote>,U32.is_eq(b,byte),
      z => E.Vote{b,U32.inc(u)} <> t,z => E.Vote{b,u} <> increment_vote(t,byte))

# Admitted histograms contain one vote per octet. This is the same integer
# apportionment as make_sparse_forecast, projected onto a single outcome.
def demand(vs: +List<E.Vote>) -> U32:
  match vs:
    case Nil{}: 0
    case Con{E.Vote{_,u},t}: U32.add(u,demand(t))

def projected_count(vs: +List<E.Vote>,+b: U32,+total: U32,+base: U32,+extra: U32) -> U32:
  match vs:
    case Nil{}: U32.add(base,extra)
    case Con{E.Vote{x,+u},t}:
      +grant = Bool.pick(U32,U32.is_le(total,224),u,U32.div(U32.mul(224,u),total))
      projected_count(t,b,total,U32.sub(base,grant),U32.add(extra,Bool.pick(U32,U32.is_eq(x,b),U32.shln(grant,8n),0)))

def update_density(+d: Density,+b: U32,+stride: U32) -> Density:
  Density{+vs,+n,loss,+ticket} = d
  length = U32.to_nat(E.shannon_len(projected_count(vs,b,demand(vs),256,0)))
  +votes = increment_vote(D.branch(+List<E.Vote>,saturated(vs,b),u => scale_votes(vs),u => vs),b)
  D.branch(Density,Nat.is_lt(n,4095n),u => Density{votes,1n+n,Nat.add(loss,length),ticket},
    u => Density{votes,0n,0n,U32.add(ticket,U32.min(stride,U32.sub(4294967295,ticket)))})

def observe_density(d: Density,b: U32) -> Density:
  update_density(d,b,1)

def density_tree(threshold: H.Rat) -> H.RouteTree:
  weights = {H.HQ{H.rat_zero(),H.rat_zero(),H.rat_one(),H.rat_zero()} : H.HQ}
  split = {H.Test{H.PredictionEnergy{},weights,threshold,H.Leaf{H.OnePort{62}},H.Leaf{H.OnePort{63}}} : H.RouteTree}
  H.Test{H.PredictionEnergy{},H.hq_one(),H.rate(2),H.Leaf{H.NoPorts{}},split}

def ports(t: H.RouteTree,f: Result<&2,&2,H.Cut,H.Features>) -> H.Ports:
  Result.default(&2,&2,H.Cut,H.Ports,H.score_features(t,f),H.NoPorts{})

def split(p: Portfolio,f: Result<&2,&2,H.Cut,H.Features>) -> H.Ports:
  match p:
    case Portfolio{_,t,_,_}: ports(density_tree(t),f)
    case _: H.NoPorts{}

def observed_threshold(f: Result<&2,&2,H.Cut,H.Features>,old: H.Rat) -> H.Rat:
  match f:
    case Fail{_}: old
    case Done{x}:
      +t = H.select_word(2,H.feature_vector(H.PredictionEnergy{},x))
      Bool.pick(H.Rat,H.valid_rat(t),t,old)

def update_leaf(port: H.Ports,p: Portfolio,b: U32) -> Portfolio:
  match port p:
    case H.OnePort{62} Portfolio{n,t,left,right}: Portfolio{n,t,observe_density(left,b),right}
    case H.OnePort{63} Portfolio{n,t,left,right}: Portfolio{n,t,left,observe_density(right,b)}
    case _ old: old

type LeafEvidence is Data:
  LeafEvidence{leaf: H.Ports,density: H.Ports,threshold: H.Rat,rows: +List<E.Evidence>}

  Shadow{leaf: H.Ports,keys: H.Ports,rows: +List<E.Evidence>,account: U32,forecast: E.Forecast}
  UninhabitedEvidence{prior: LeafEvidence,empty: Empty}

def quoted_leaf(x: LeafEvidence) -> H.Ports:
  match x:
    case LeafEvidence{p,_,_,_}: p
    case Shadow{p,_,_,_,_}: p
    case UninhabitedEvidence{_,empty}: Empty.absurd(H.Ports,empty)

def priced_rows(x: LeafEvidence) -> +List<E.Evidence>:
  match x:
    case LeafEvidence{_,_,_,rs}: rs
    case Shadow{_,_,rs,_,_}: rs
    case UninhabitedEvidence{_,empty}: Empty.absurd(+List<E.Evidence>,empty)

def region_density(+id: U32,cells: H.Pool<Density>) -> Density:
  Maybe.default(&2,Density,H.lookup(~Density,H.path_bits(3n,id),cells),Density{[],0n,0n,id})

def update_region(p: H.Ports,+cells: H.Pool<Density>,b: U32) -> H.Pool<Density>:
  match p:
    case H.OnePort{+id}:
      H.put(~Density,H.path_bits(3n,id),cells,update_density(region_density(id,cells),b,8))
    case _: cells

def lane_weight(x: U32) -> U32:
  U32.and(U32.shrn(x,8n),255)

def lane_label(x: U32) -> U32:
  U32.and(x,255)

def matches_lane(+x: U32,b: U32) -> Bool:
  U32.is_ne(lane_weight(x),0) && U32.is_eq(lane_label(x),b)

def local_units(+x: U32,total: U32) -> U32:
  U32.div(U32.mul(224,lane_weight(x)),U32.add(4,total))

# The two counters lose a vote on a three-way mismatch. Leave that
# unrepresented mass, and eight prior observations, in the uniform escape.
def effective_demand(modern: Bool,+a: U32,+b: U32,n: U32) -> U32:
  +retained = U32.add(lane_weight(a),lane_weight(b))
  Bool.pick(U32,modern,U32.add(4,U32.max(retained,U32.min(n,255))),retained)

def lane_count(modern: Bool,+a: U32,+b: U32,+x: U32,n: U32) -> U32:
  +total = effective_demand(modern,a,b,n)
  +u = local_units(a,total)
  +v = local_units(b,total)
  U32.add(U32.sub(256,U32.add(u,v)),U32.shln(U32.add(Bool.pick(U32,matches_lane(a,x),u,0),Bool.pick(U32,matches_lane(b,x),v,0)),8n))

def half_lane(+x: U32) -> U32:
  U32.add(lane_label(x),U32.shln(U32.shr(U32.inc(lane_weight(x))),8n))

def take_contact(+a: U32,+b: U32,+x: U32) -> U32 & U32:
  D.branch(U32 & U32,matches_lane(a,x),u => (U32.add(256,a),b),u =>
    D.branch(U32 & U32,matches_lane(b,x),v => (a,U32.add(256,b)),v =>
      D.branch(U32 & U32,U32.is_zero(lane_weight(a)),w => (U32.add(256,x),b),w =>
        D.branch(U32 & U32,U32.is_zero(lane_weight(b)),z => (a,U32.add(256,x)),z => (U32.sub(a,256),U32.sub(b,256))))))

def record_cell(pair: U32 & U32,+n: U32,loss: U32,+ticket: U32) -> Associative:
  (+y,+z) = pair
  D.branch(Associative,U32.is_lt(n,4095),u => Cell{y,z,U32.inc(n),loss,ticket},
    u => Cell{y,z,0,0,U32.add(ticket,U32.min(4100,U32.sub(4294967295,ticket)))})

# The two unused high halfwords store the quantized key's tag. The low
# twelve address bits select the pool slot and never enter the counters.
def cell_tag(a: U32,b: U32) -> U32:
  U32.or(U32.shrn(a,16n),U32.and(b,4294901760))

def tagged_lanes(pair: U32 & U32,+tag: U32) -> U32 & U32:
  (a,b) = pair
  (U32.or(a,U32.shln(tag,16n)),U32.or(b,U32.and(tag,4294901760)))

def learn_lanes(+a: U32,+b: U32,+n: U32,l: U32,ticket: U32,+x: U32,modern: Bool,tag: U32) -> Associative:
  +loss = U32.add(l,E.shannon_len(lane_count(modern,a,b,x,n)))
  shrink = U32.is_ge(U32.max(lane_weight(a),lane_weight(b)),255)
  pair = D.branch(U32 & U32,shrink,u => take_contact(half_lane(a),half_lane(b),x),u => take_contact(a,b,x))
  record_cell(tagged_lanes(pair,tag),n,loss,ticket)

def replace_cell(+a: U32,+b: U32,+n: U32,+l: U32,+ticket: U32,+tag: U32,+x: U32) -> Associative:
  +occupied = U32.is_ne(cell_tag(a,b),0)
  earned = positive_density_gain(Nat.sub(Nat.mul(8n,U32.to_nat(n)),U32.to_nat(l)),U32.to_nat(n))
  +next = Bool.pick(U32,occupied,U32.add(ticket,U32.min(4100,U32.sub(4294967295,ticket))),ticket)
  D.branch(Associative,occupied && earned,u => Cell{a,b,n,l,ticket},u => learn_lanes(0,0,0,0,next,x,True{},tag))

def update_cell(t: Associative,+address: U32,+x: U32,+modern: Bool) -> Associative:
  match t:
    case Fork{_,+a,+b}: D.branch(Associative,U32.is_zero(U32.and(address,1)),
      u => Fork{True{},update_cell(a,U32.shr(address),x,modern),b},u => Fork{True{},a,update_cell(b,U32.shr(address),x,modern)})
    case Cell{+a,+b,+n,+l,+ticket}:
      +tag = Bool.pick(U32,modern,U32.inc(address),0)
      D.branch(Associative,U32.is_eq(tag,cell_tag(a,b)),
        u => learn_lanes(U32.and(a,65535),U32.and(b,65535),n,l,ticket,x,modern,tag),
        u => replace_cell(a,b,n,l,ticket,tag,x))

def lookup_cell(t: Associative,+address: U32,+modern: Bool) -> Associative:
  match t:
    case Fork{_,a,b}: D.branch(Associative,U32.is_zero(U32.and(address,1)),u => lookup_cell(a,U32.shr(address),modern),u => lookup_cell(b,U32.shr(address),modern))
    case Cell{+a,+b,n,l,ticket}: Bool.pick(Associative,modern && U32.is_ne(U32.inc(address),cell_tag(a,b)),
      Cell{0,0,0,0,0},Cell{a,b,n,l,ticket})

def update_scales(p: H.Ports,t: Associative,+b: U32,+modern: Bool) -> Associative:
  match p:
    case H.FourPorts{w,x,y,z}: update_cell(update_cell(update_cell(update_cell(t,w,b,modern),x,b,modern),y,b,modern),z,b,modern)
    case _: t

def adapt(p: Portfolio,book: LeafEvidence,+b: U32) -> Portfolio:
  match p book:
    case Scales{cells,ps,+audit} LeafEvidence{_,keys,_,_}: Scales{update_scales(keys,cells,b,geometric_profile(audit)),ps,audit}
    case Scales{cells,ps,+audit} Shadow{_,keys,_,id,f}: Scales{update_scales(keys,cells,b,geometric_profile(audit)),ps,audit_contact(audit,id,E.shannon_len(E.count_at(f,b)))}
    case old Shadow{_,_,_,_,_}: old
    case _ UninhabitedEvidence{_,empty}: Empty.absurd(Portfolio,empty)
    case Regions{cells,programs} LeafEvidence{_,port,_,_}: Regions{update_region(port,cells,b),programs}
    case Portfolio{1n+k,_,l,h} LeafEvidence{_,_,t,_}: Portfolio{k,t,l,h}
    case Portfolio{0n,t,l,h} LeafEvidence{_,port,_,_}: update_leaf(port,Portfolio{0n,t,l,h},b)

def eligible_density(p: H.Ports,pool: Portfolio,stage: U32) -> +List<E.Evidence>:
  match p pool:
    case H.OnePort{+id} Regions{cells,_}: evidence(region_density(id,cells),id,stage)
    case H.OnePort{62} Portfolio{0n,_,d,_}: evidence(d,62,stage)
    case H.OnePort{63} Portfolio{0n,_,_,d}: evidence(d,63,stage)
    case _ _: []

def combined_ports(p: H.Ports,q: H.Ports) -> H.Ports:
  match p q:
    case H.NoPorts{} x: x
    case H.OnePort{+x} H.OnePort{+y}: Bool.pick(H.Ports,U32.is_eq(x,y),H.OnePort{x},H.TwoPorts{x,y})
    case x _: x

def threshold(p: Portfolio) -> H.Rat:
  match p:
    case Portfolio{_,t,_,_}: t
    case _: H.rat_zero()

def active_operand(cap: +Maybe<H.Capability>,l: M.Learner) -> Role:
  match cap l:
    case Some{k} M.Learner{_,_,_,M.Frame{M.Respond{_,_,_},_,_,_},_,_,_,_,_}: Emitting{k,0}
    case _ _: Listening{}

type PricingFrame is Data:
  PricingFrame{state: RSIState,features: Result<&2,&2,H.Cut,H.Features>}
  UninhabitedPricingFrame{prior: PricingFrame,empty: Empty}

def portfolio(c: Session) -> Portfolio:
  Session{Context{_,p,_,_},_,_,_,_} = c
  p

def frame_state(f: PricingFrame) -> RSIState:
  match f:
    case PricingFrame{s,_}: s
    case UninhabitedPricingFrame{_,empty}: Empty.absurd(RSIState,empty)

def frame_features(f: PricingFrame) -> Result<&2,&2,H.Cut,H.Features>:
  match f:
    case PricingFrame{_,x}: x
    case UninhabitedPricingFrame{_,empty}: Empty.absurd(Result<&2,&2,H.Cut,H.Features>,empty)

def density_choice(+x: PricingFrame) -> H.Ports:
  split(portfolio(session(frame_state(x))),frame_features(x))

def program_choice(+x: PricingFrame) -> H.Ports:
  ports(tree(bank(live(frame_state(x)))),frame_features(x))

def funded_density(p: H.Ports,pool: Portfolio,stage: U32,e: E.EconomyState) -> +List<E.Evidence>:
  match p e:
    case H.OnePort{+id} E.EconomyState{_,_,_,a,_,E.Idle{},_}:
      D.branch(+List<E.Evidence>,E.eligible(E.lookup_balance(64n,a,id),E.WorkBid{1n,1n,1n}),
        u => eligible_density(H.OnePort{id},pool,stage),u => [])
    case _ _: []

def priced_reader(+v: L.LiveStage,c: Session) -> +List<E.Evidence>:
  leaf_evidence(executable_reader(learner(v),bank(v),c))

def priced_density(p: H.Ports,+v: L.LiveStage,c: Session) -> +List<E.Evidence>:
  funded_density(p,portfolio(c),U32.from_nat(L.stage_id(v)),funds(v))

def priced_evidence(+s: RSIState,p: H.Ports) -> +List<E.Evidence>:
  +v = live(s)
  +c = session(s)
  List.append(&2,E.Evidence,priced_reader(v,c),priced_density(p,v,c))

# A funded executable with an actual output owns the continuation until its
# response closes. Unframed byte histograms forecast and learn in the other
# leaves. Eligibility uses the published HQ tree and the economy's own
# read-only quote. The caller still opens and settles exactly one forecast.
def continuation_leaf(check: E.Instruction,program: H.Ports,+density: H.Ports,t: H.Rat,rows: +List<E.Evidence>) -> LeafEvidence:
  match check:
    case E.BookTransfer{_,_,_,E.Reserved{_,_},_}: LeafEvidence{program,H.NoPorts{},t,rows}
    case _: LeafEvidence{combined_ports(program,density),density,t,rows}

def routed_book(+program: H.Ports,+density: H.Ports,t: H.Rat,+rows: +List<E.Evidence>,market: E.EconomyState) -> LeafEvidence:
  match program:
    case H.NoPorts{}: LeafEvidence{density,density,t,rows}
    case +p: continuation_leaf(E.shortlist_order(market,ids(p),rows,E.WorkBid{1n,1n,1n}),p,density,t,rows)

def leaf_book(+x: PricingFrame) -> LeafEvidence:
  +p = density_choice(x)
  +s = frame_state(x)
  fitted = observed_threshold(frame_features(x),threshold(portfolio(session(s))))
  routed_book(program_choice(x),p,fitted,priced_evidence(s,p),funds(live(s)))

def legacy_readout(+s: L.LiveStage,+c: Session,r: Role,m: HQMode,p: Portfolio,cap: +Maybe<H.Capability>) -> LeafEvidence:
  match r:
    case Listening{}: leaf_book(PricingFrame{RSIState{L.Ledger{[],s},c},routing(m,bank(s),active_operand(cap,learner(s)))})
    case Held{k}: leaf_book(PricingFrame{RSIState{L.Ledger{[],s},c},routing(m,bank(s),Held{k})})
    case Emitting{_,_}: LeafEvidence{H.NoPorts{},H.NoPorts{},threshold(p),[]}

def legacy_prices(+s: L.LiveStage,+c: Session) -> LeafEvidence:
  Session{Context{_,p,cap,_},r,_,m,_} = c
  legacy_readout(s,c,r,m,p,cap)

# Quantize the real coordinate and the squared imaginary norm. Both
# measurements survive conjugation by an arbitrary unit rotor.
def shifted(n: Nat,m: H.Mag) -> H.Mag:
  match n:
    case 0n: m
    case 1n+k: H.Bit{False{},shifted(k,m)}

# 2048 offsets the signed dyadic exponent. Align leading bits before the
# final comparison so equivalent ratios always land in the same interval.
def exponent_bin(+n: H.Mag,+d: H.Mag) -> U32:
  +nw = H.width(n)
  +dw = H.width(d)
  +below = Cmp.is_lt(H.mag_cmp(shifted(Nat.sub(dw,nw),n),shifted(Nat.sub(nw,dw),d)))
  U32.sub(U32.from_nat(Nat.sub(Nat.add(2048n,nw),dw)),Bool.to_u32(below))

def magnitude_bin(q: H.Rat) -> U32:
  match q:
    case H.Frac{_,H.End{},_}: 0
    case H.Frac{s,n,d}: U32.add(U32.shl(exponent_bin(n,d)),Bool.to_u32(s))
    case _: 0

def length_bin(q: H.Rat) -> U32:
  match q:
    case H.Frac{_,H.End{},_}: 0
    case H.Frac{_,n,d}: U32.shr(U32.add(exponent_bin(n,d),2048))
    case _: 0

def spatial_bin(x: H.Rat,y: H.Rat,z: H.Rat) -> U32:
  match x y z:
    case H.Frac{_,H.End{},_} H.Frac{_,H.End{},_} H.Frac{_,H.End{},_}: 0
    case H.Frac{_,n,d} H.Frac{_,H.End{},_} H.Frac{_,H.End{},_}: exponent_bin(n,d)
    case a b c:
      +v = {H.HQ{H.rat_zero(),a,b,c} : H.HQ}
      length_bin(H.work_dot4(v,v))

def mix_signature(seed: U32,x: U32) -> U32:
  U32.mul(U32.xor(seed,x),16777619)

def scale_signature(q: H.HQ,h: U32) -> U32:
  H.HQ{w,x,y,z} = q
  mix_signature(mix_signature(h,magnitude_bin(w)),spatial_bin(x,y,z))

def bound_signature(k: H.Capability,x: +Maybe<U32>) -> U32:
  match k x:
    case H.Cap{slot,owner,generation} Some{ordinal}: mix_signature(mix_signature(mix_signature(ordinal,owner),slot),generation)
    case _ None{}: 0

def binding_feature(k: H.Capability,x: +Maybe<U32>) -> U32:
  match k x:
    case H.Cap{slot,owner,_} Some{ordinal}: mix_signature(mix_signature(ordinal,owner),slot)
    case _ None{}: 0

def choose_ordinal(n: U32) -> +Maybe<U32>:
  match n:
    case 0: None{}
    case v: Some{v}

def symbol_ordinal(a: Alphabet,b: U32) -> +Maybe<U32>:
  match a:
    case OrderedAlphabet{ord,_,_,_}: choose_ordinal(indexed_word(ord,b))
    case Alphabet{xs,_}: position(xs,b,1)
    case UninhabitedAlphabet{_,empty}: Empty.absurd(+Maybe<U32>,empty)

def protected_ordinal(+k: H.Capability,b: H.HQBank,a: Alphabet) -> +Maybe<U32>:
  Maybe.bind(&2,U32,U32,read_octet(H.read_byte(b,k,0)),x => symbol_ordinal(a,x))

def role_signature(cap: +Maybe<H.Capability>,bank: H.HQBank,alphabet: Alphabet) -> U32:
  match cap:
    case None{}: 0
    case Some{+k}: bound_signature(k,protected_ordinal(k,bank,alphabet))

def scale_role(cap: +Maybe<H.Capability>,bank: H.HQBank,alphabet: Alphabet) -> U32:
  match cap:
    case None{}: 0
    case Some{+k}: binding_feature(k,protected_ordinal(k,bank,alphabet))

def region_port(r: H.Ambient,+role: U32) -> H.Ports:
  H.Rates{+a,+b,+c,+d} = r
  +h = mix_signature(scale_signature(d,scale_signature(c,scale_signature(b,scale_signature(a,2166136261)))),role)
  D.branch(H.Ports,U32.is_zero(role) && ((same_cell(a,H.hq_zero()) && same_cell(b,H.hq_zero())) && (same_cell(c,H.hq_zero()) && same_cell(d,H.hq_zero()))),
    u => H.NoPorts{},u => H.OnePort{U32.add(56,U32.shrn(h,29n))})

def region_readout(mode: HQMode,+b: H.HQBank,r: Role,a: Alphabet) -> H.Ports:
  match mode b:
    case ZeroHQ{} _: region_port(H.idle_rates(),0)
    case _ H.Bank{rates,_,_}: region_port(H.ambient_at(H.path_bits(6n,0),rates),role_signature(role_cap(r),b,a))

# Hash progressively finer joint HQ readouts. Scalar and imaginary
# length are invariant under unit conjugation. The one-axis fast path
# avoids a full rational square on the neutral input frame.
def fixed_magnitude(+n: H.Mag,+d: H.Mag,+scale: U32) -> U32:
  D.branch(U32,H.mag_valid(32n,n) && H.mag_valid(32n,d) && U32.is_le(scale,32768),
    u => U32.from_nat(Nat.div(Nat.mul(word_value(n),U32.to_nat(scale)),word_value(d))),
    u => H.mag_u32(H.quotient(H.mag_mul(n,H.mag_word(32n,scale)),d)))

def fixed_fraction(q: H.Rat) -> U32:
  match q:
    case H.Frac{s,n,d}: U32.xor(fixed_magnitude(n,d,32768),Bool.pick(U32,s,2147483648,0))
    case _: 0

def root_bits(f: Nat,+n: Nat,+root: Nat,+bit: Nat) -> U32:
  match f:
    case 0n: U32.from_nat(root)
    case 1n+k:
      +v = Nat.add(root,bit)
      root_bits(k,n,Bool.pick(Nat,Nat.is_le(Nat.mul(v,v),n),v,root),Nat.div(bit,2n))

def length_root(r: H.Rat) -> U32:
  match r:
    case H.Frac{False{},n,d}: root_bits(16n,U32.to_nat(fixed_magnitude(n,d,1073741824)),0n,32768n)
    case _: 0

def radial_bin(x: H.Rat,y: H.Rat,z: H.Rat) -> U32:
  match x y z:
    case H.Frac{_,n,d} H.Frac{_,H.End{},_} H.Frac{_,H.End{},_}: fixed_magnitude(n,d,32768)
    case a b c:
      +v = {H.HQ{H.rat_zero(),a,b,c} : H.HQ}
      length_root(H.work_dot4(v,v))

def context_bin(q: H.HQ,+shift: Nat) -> U32:
  H.HQ{w,x,y,z} = q
  mix_signature(U32.shrn(fixed_fraction(w),shift),U32.shrn(radial_bin(x,y,z),shift))

def slot(base: U32,+h: U32) -> U32:
  +x = U32.mul(U32.xor(h,U32.shrn(h,16n)),2246822519)
  U32.add(base,U32.shrn(U32.mul(U32.xor(x,U32.shrn(x,13n)),3266489917),22n))

def scale_ports(r: H.Ambient,+role: U32) -> H.Ports:
  H.Rates{+a,+b,+c,+d} = r
  +local = mix_signature(role,context_bin(a,0n))
  +phrase = mix_signature(local,context_bin(b,3n))
  +turn = mix_signature(phrase,context_bin(c,7n))
  +joint = mix_signature(turn,context_bin(d,9n))
  D.branch(H.Ports,U32.is_zero(role) && ((same_cell(a,H.hq_zero()) && same_cell(b,H.hq_zero())) && (same_cell(c,H.hq_zero()) && same_cell(d,H.hq_zero()))),
    u => H.NoPorts{},u => H.FourPorts{slot(0,local),slot(1024,phrase),slot(2048,turn),slot(3072,joint)})

def scale_readout(mode: HQMode,+bank: H.HQBank,r: Role,a: Alphabet) -> H.Ports:
  match mode bank:
    case ZeroHQ{} _: scale_ports(H.idle_rates(),0)
    case _ H.Bank{rates,_,_}: scale_ports(H.ambient_at(H.path_bits(6n,0),rates),scale_role(role_cap(r),bank,a))

# Use the scalar and imaginary radius when the readouts share an axis.
# Away from that plane, signed dot products and the ordered volume locate
# the vector relative to two moving HQ axes. Conjugating all three leaves
# these coordinates invariant.
def imaginary(q: H.HQ) -> H.HQ:
  H.HQ{_,x,y,z} = q
  H.HQ{H.rat_zero(),x,y,z}

def relative_bin(+q: H.HQ,+a: H.HQ,+b: H.HQ,+shift: Nat) -> U32:
  +v = imaginary(q)
  +u = imaginary(a)
  +t = imaginary(b)
  +radius = context_bin(q,shift)
  +one = U32.shrn(fixed_fraction(H.work_dot4(v,u)),shift)
  +two = U32.shrn(fixed_fraction(H.work_dot4(v,t)),shift)
  +three = U32.shrn(fixed_fraction(H.work_dot4(v,H.mul(u,t))),shift)
  mix_signature(mix_signature(mix_signature(radius,one),two),three)

def orbit_bin(+q: H.HQ,+a: H.HQ,+b: H.HQ,+shift: Nat) -> U32:
  match q a b:
    case H.HQ{_,H.Frac{False{},_,_},H.Frac{_,H.End{},_},H.Frac{_,H.End{},_}} H.HQ{_,H.Frac{False{},_,_},H.Frac{_,H.End{},_},H.Frac{_,H.End{},_}} H.HQ{_,H.Frac{False{},_,_},H.Frac{_,H.End{},_},H.Frac{_,H.End{},_}}: context_bin(q,shift)
    case H.HQ{_,H.Frac{True{},_,_},H.Frac{_,H.End{},_},H.Frac{_,H.End{},_}} H.HQ{_,H.Frac{True{},_,_},H.Frac{_,H.End{},_},H.Frac{_,H.End{},_}} H.HQ{_,H.Frac{True{},_,_},H.Frac{_,H.End{},_},H.Frac{_,H.End{},_}}: context_bin(q,shift)
    case v u t:
      +x = imaginary(v)
      +y = imaginary(u)
      +z = imaginary(t)
      +xy = H.mul(x,y)
      +xz = H.mul(x,z)
      # Imaginary parts of these products are the cross products.
      aligned = (same_cell(imaginary(xy),H.hq_zero()) && same_cell(imaginary(xz),H.hq_zero())) &&
        (H.rat_le(H.rat_zero(),H.work_dot4(x,y)) && H.rat_le(H.rat_zero(),H.work_dot4(x,z)))
      D.branch(U32,aligned,w => context_bin(v,shift),w => relative_bin(v,u,t,shift))

def tagged_slot(base: U32,+h: U32) -> U32:
  U32.or(U32.and(h,4294963200),slot(base,h))

def mag_nat(m: H.Mag) -> Nat:
  match m:
    case H.End{}: 0n
    case H.Bit{b,t}: Nat.add(U32.to_nat(Bool.to_u32(b)),Nat.mul(2n,mag_nat(t)))

def fixed_fraction_23(q: H.Rat) -> U32:
  match q:
    case H.Frac{s,n,d}: U32.xor(dyadic_mag(n,d),Bool.pick(U32,s,2147483648,0))
    case _: 0

def length_root_23(r: H.Rat) -> U32:
  match r:
    case H.Frac{False{},n,d}:
      +scale = H.mag_mul(H.mag_word(32n,8388608),H.mag_word(32n,8388608))
      root_bits(24n,mag_nat(H.quotient(H.mag_mul(n,scale),d)),0n,8388608n)
    case _: 0

def radial_bin_23(x: H.Rat,y: H.Rat,z: H.Rat) -> U32:
  match x y z:
    case H.Frac{_,n,d} H.Frac{_,H.End{},_} H.Frac{_,H.End{},_}: dyadic_mag(n,d)
    case a b c:
      +v = {H.HQ{H.rat_zero(),a,b,c} : H.HQ}
      length_root_23(H.work_dot4(v,v))

def context_bin_23(q: H.HQ,+shift: Nat) -> U32:
  H.HQ{w,x,y,z} = q
  mix_signature(U32.shrn(fixed_fraction_23(w),shift),U32.shrn(radial_bin_23(x,y,z),shift))

def relative_bin_23(+q: H.HQ,+a: H.HQ,+b: H.HQ,+shift: Nat) -> U32:
  +v = imaginary(q)
  +u = imaginary(a)
  +t = imaginary(b)
  +radius = context_bin_23(q,shift)
  +one = U32.shrn(fixed_fraction_23(H.work_dot4(v,u)),shift)
  +two = U32.shrn(fixed_fraction_23(H.work_dot4(v,t)),shift)
  +three = U32.shrn(fixed_fraction_23(H.work_dot4(v,H.mul(u,t))),shift)
  mix_signature(mix_signature(mix_signature(radius,one),two),three)

def orbit_bin_23(+q: H.HQ,+a: H.HQ,+b: H.HQ,+shift: Nat) -> U32:
  match q a b:
    case H.HQ{_,H.Frac{False{},_,_},H.Frac{_,H.End{},_},H.Frac{_,H.End{},_}} H.HQ{_,H.Frac{False{},_,_},H.Frac{_,H.End{},_},H.Frac{_,H.End{},_}} H.HQ{_,H.Frac{False{},_,_},H.Frac{_,H.End{},_},H.Frac{_,H.End{},_}}: context_bin_23(q,shift)
    case H.HQ{_,H.Frac{True{},_,_},H.Frac{_,H.End{},_},H.Frac{_,H.End{},_}} H.HQ{_,H.Frac{True{},_,_},H.Frac{_,H.End{},_},H.Frac{_,H.End{},_}} H.HQ{_,H.Frac{True{},_,_},H.Frac{_,H.End{},_},H.Frac{_,H.End{},_}}: context_bin_23(q,shift)
    case v u t:
      +x = imaginary(v)
      +y = imaginary(u)
      +z = imaginary(t)
      +xy = H.mul(x,y)
      +xz = H.mul(x,z)
      aligned = (same_cell(imaginary(xy),H.hq_zero()) && same_cell(imaginary(xz),H.hq_zero())) &&
        (H.rat_le(H.rat_zero(),H.work_dot4(x,y)) && H.rat_le(H.rat_zero(),H.work_dot4(x,z)))
      D.branch(U32,aligned,w => context_bin_23(v,shift),w => relative_bin_23(v,u,t,shift))

def trajectory_ports(r: H.Ambient,+role: U32) -> H.Ports:
  H.Rates{+a,+b,+c,+d} = r
  +empty = U32.is_zero(role) && ((same_cell(a,H.hq_zero()) && same_cell(b,H.hq_zero())) && (same_cell(c,H.hq_zero()) && same_cell(d,H.hq_zero())))
  D.branch(H.Ports,empty,u => H.NoPorts{},u =>
    +head = context_bin_23(a,0n)
    +local = mix_signature(role,mix_signature(head,context_bin_23(b,13n)))
    +phrase = mix_signature(role,mix_signature(head,context_bin_23(b,9n)))
    +turn = mix_signature(role,mix_signature(head,context_bin_23(b,5n)))
    +long = mix_signature(role,mix_signature(head,orbit_bin_23(b,a,c,2n)))
    H.FourPorts{tagged_slot(0,local),tagged_slot(1024,phrase),tagged_slot(2048,turn),tagged_slot(3072,long)})

def trajectory_readout(mode: HQMode,+bank: H.HQBank,r: Role,a: Alphabet) -> H.Ports:
  match mode bank:
    case ZeroHQ{} _: H.NoPorts{}
    case _ H.Bank{rates,_,_}: trajectory_ports(H.ambient_at(H.path_bits(6n,0),rates),scale_role(role_cap(r),bank,a))

def eligible_program(t: H.RouteTree,m: HQMode,b: H.HQBank,r: Role) -> H.Ports:
  match t:
    case H.Leaf{p}: p
    case +other: ports(other,routing(m,b,r))

def context_alphabet(c: Session) -> Alphabet:
  Session{Context{a,_,_,_},_,_,_,_} = c
  a

def old_output(p: M.Phase,n: Nat) -> +Maybe<U32>:
  match p:
    case M.Capture{}: None{}
    case M.Respond{_,xs,_}: List.head(&2,U32,List.drop(&2,U32,xs,n))

def program_bid(out: +Maybe<U32>,+id: U32,e: M.Epoch) -> +List<E.Evidence>:
  match out e:
    case Some{x} M.Epoch{_,g,c}: [E.Evidence{id,M.forecast(Some{x}),U32.to_nat(id),True{},g,c}]
    case _ _: []

def accounts(e: E.EconomyState) -> +List<E.Account>:
  E.EconomyState{_,_,_,a,_,_,_} = e
  a

def offered_rows(rows: +List<E.Evidence>,remaining: Nat,next: Nat -> +List<E.Evidence>) -> +List<E.Evidence>:
  match rows:
    case Nil{}: next(1n+remaining)
    case Con{x,_}: x <> next(remaining)

def archive_rows(xs: +List<PaidProgram>,room: Nat,+slot: U32,+roles: M.Roles,+a: M.Alphabet,+n: Nat,+funds: E.EconomyState) -> +List<E.Evidence>:
  match xs room:
    case Nil{} _: []
    case _ 0n: []
    case Con{PaidProgram{+id,g,epoch,_},t} 1n+k:
      next = {left => archive_rows(t,left,slot,roles,a,n,funds) : Nat -> +List<E.Evidence>}
      +funded = Nat.is_gt(E.lookup_balance(64n,accounts(funds),id),0n)
      out = D.branch(+List<E.Evidence>,U32.is_ne(U32.inc(id),slot) && funded,
        u => program_bid(old_output(M.streams(Some{M.Executables{D.intern(g),Fail{Unit{}}}},a,roles),n),id,epoch),u => [])
      offered_rows(out,k,next)

def incumbent_slot(domain: M.Contract,id: U32) -> U32:
  match domain:
    case M.Demonstrated{_,_,_}: 0
    case M.Conditioned{_,inner}: incumbent_slot(inner,id)
    case _: id

def supplementary(p: Portfolio,reader: M.Learner,eligible: H.Ports) -> +List<E.Evidence>:
  match p reader eligible:
    case Scales{_,programs,_} M.Learner{M.Market{_,slot,domain,_,e},_,a,M.Frame{M.Respond{roles,_,_},_,n,_},_,_,_,_,_} H.OnePort{_}:
      archive_rows(programs,2n,incumbent_slot(domain,slot),roles,a,n,e)
    case Regions{_,programs} M.Learner{M.Market{_,slot,domain,_,e},_,a,M.Frame{M.Respond{roles,_,_},_,n,_},_,_,_,_,_} H.OnePort{_}:
      archive_rows(programs,2n,incumbent_slot(domain,slot),roles,a,n,e)
    case _ _ _: []

def add_port(id: U32,p: H.Ports) -> H.Ports:
  match p:
    case H.NoPorts{}: H.OnePort{id}
    case H.OnePort{b}: H.TwoPorts{b,id}
    case H.TwoPorts{a,b}: H.ThreePorts{a,b,id}
    case H.ThreePorts{a,b,c}: H.FourPorts{a,b,c,id}
    case full: full

def extra_ports(xs: +List<E.Evidence>,p: H.Ports) -> H.Ports:
  match xs:
    case Nil{}: p
    case Con{E.Evidence{id,_,_,_,_,_},t}: extra_ports(t,add_port(id,p))

def region_extra(+s: L.LiveStage,+c: Session,program: H.Ports) -> +List<E.Evidence>:
  supplementary(portfolio(c),executable_reader(learner(s),bank(s),c),program)

def region_build(+extra: +List<E.Evidence>,base: +List<E.Evidence>,+density: H.Ports,program: H.Ports) -> LeafEvidence:
  LeafEvidence{extra_ports(extra,combined_ports(program,density)),density,H.rat_zero(),List.append(&2,E.Evidence,base,extra)}

def region_finish(+s: L.LiveStage,+c: Session,+density: H.Ports,+program: H.Ports) -> LeafEvidence:
  region_build(region_extra(s,c,program),priced_evidence(RSIState{L.Ledger{[],s},c},density),density,program)

def region_prices(+s: L.LiveStage,+c: Session,+r: Role) -> LeafEvidence:
  +m = mode_of(c)
  +b = bank(s)
  region_finish(s,c,region_readout(m,b,r,context_alphabet(c)),eligible_program(tree(b),m,b,r))

type ScaleBid is Data:
  Abstaining{}
  Blend{owner: U32,capital: Nat,votes: +List<E.Vote>}

def discount(xs: +List<E.Vote>,+numerator: Nat,+denominator: Nat) -> +List<E.Vote>:
  match xs:
    case Nil{}: []
    case Con{E.Vote{x,v},t}: E.Vote{x,U32.from_nat(Nat.div(Nat.mul(U32.to_nat(v),numerator),denominator))} <> discount(t,numerator,denominator)

def combine_bid(prior: ScaleBid,id: U32,+weight: Nat,vs: +List<E.Vote>) -> ScaleBid:
  match prior:
    case Abstaining{}: Blend{id,weight,vs}
    case Blend{_,+old,previous}:
      +total = Nat.add(old,weight)
      Blend{id,total,List.append(&2,E.Vote,discount(previous,old,total),discount(vs,weight,total))}

def calibrated_bid(cell: Associative,+id: U32,+e: E.EconomyState,+prior: ScaleBid,+modern: Bool) -> ScaleBid:
  match cell:
    case Cell{+a,+b,+n,+l,+ticket}:
      +length = U32.to_nat(n)
      +baseline = Nat.mul(8n,length)
      +g = Nat.sub(baseline,U32.to_nat(l))
      +balance = E.lookup_balance(64n,accounts(e),id)
      # A positive local margin selects components of a shadow forecast.
      # Its own significance test below gates every bid on the public byte.
      ok = (positive_density_gain(g,length) && E.eligible(balance,E.WorkBid{1n,1n,1n})) &&
        (U32.is_ne(ticket,4294967295) && U32.is_ge(n,3))
      D.branch(ScaleBid,ok,u =>
        +total = effective_demand(modern,a,b,n)
        votes = {[E.Vote{lane_label(a),local_units(a,total)},E.Vote{lane_label(b),local_units(b,total)}] : +List<E.Vote>}
        +rate = Nat.div(Nat.mul(16n,g),length)
        # Capping capital in the weight prevents a rich diffuse cell from
        # displacing a repeatedly accurate context. The auction still prices
        # the actual account, gain, rent and stake.
        +weight = Bool.pick(Nat,modern,Nat.mul(Nat.min(balance,256n),Nat.mul(rate,rate)),Nat.mul(balance,rate))
        combine_bid(prior,id,weight,votes),u => prior)
    case _: prior

def scale_bid(keys: H.Ports,+t: Associative,+e: E.EconomyState,+modern: Bool) -> ScaleBid:
  match keys:
    case H.FourPorts{a,b,c,d}:
      base = calibrated_bid(lookup_cell(t,a,modern),56,e,Abstaining{},modern)
      phrase = calibrated_bid(lookup_cell(t,b,modern),57,e,base,modern)
      turn = calibrated_bid(lookup_cell(t,c,modern),58,e,phrase,modern)
      calibrated_bid(lookup_cell(t,d,modern),59,e,turn,modern)
    case _: Abstaining{}

# A component's past gain qualifies its participation. Price the combined
# distribution using its own pre-reveal shadow loss, including abstentions.
# A locally calibrated forecast remains eligible after unrelated cells
# change the global mixture's score. Check the local forecast's own bill,
# ticket, escape mass and account before exposing it to the auction.
def cell_offer(cell: Associative,+id: U32,stage: U32,e: E.EconomyState) -> +Maybe<E.Evidence>:
  match cell:
    case Cell{+a,+b,+n,l,+ticket}:
      +len = U32.to_nat(n)
      +baseline = Nat.mul(8n,len)
      +loss = U32.to_nat(l)
      +gain = Nat.sub(baseline,loss)
      ok = positive_density_gain(gain,len) && (U32.is_ne(ticket,4294967295) && M.significant(stage,ticket,M.Loss{len,loss,baseline}))
      D.branch(+Maybe<E.Evidence>,ok && E.eligible(E.lookup_balance(64n,accounts(e),id),E.WorkBid{1n,1n,1n}),u =>
        +total = effective_demand(True{},a,b,n)
        votes = {[E.Vote{lane_label(a),local_units(a,total)},E.Vote{lane_label(b),local_units(b,total)}] : +List<E.Vote>}
        Some{E.Evidence{id,E.make_sparse_forecast(32,votes),U32.to_nat(id),True{},gain,len}},u => None{})
    case _: None{}

def first_offer(x: +Maybe<E.Evidence>,next: Unit -> +Maybe<E.Evidence>) -> +Maybe<E.Evidence>:
  match x:
    case Some{row}: Some{row}
    case None{}: next(Unit{})

def local_offer(keys: H.Ports,+t: Associative,+stage: U32,+e: E.EconomyState) -> +Maybe<E.Evidence>:
  match keys:
    case H.FourPorts{a,b,c,d}: first_offer(cell_offer(lookup_cell(t,b,True{}),57,stage,e),u =>
      first_offer(cell_offer(lookup_cell(t,a,True{}),56,stage,e),v =>
        first_offer(cell_offer(lookup_cell(t,c,True{}),58,stage,e),w => cell_offer(lookup_cell(t,d,True{}),59,stage,e))))
    case _: None{}

def local_book(row: +Maybe<E.Evidence>,p: H.Ports,keys: H.Ports,rs: +List<E.Evidence>,shadow: U32,mix: E.Forecast) -> LeafEvidence:
  match row:
    case Some{+x}:
      E.Evidence{id,_,_,_,_,_} = x
      Shadow{add_port(id,p),keys,x <> rs,shadow,mix}
    case None{}: Shadow{p,keys,rs,shadow,mix}

def shadow_book(a: Calibration,+id: U32,stage: U32,+mix: E.Forecast,+keys: H.Ports,+p: H.Ports,+rs: +List<E.Evidence>,backup: Unit -> +Maybe<E.Evidence>) -> LeafEvidence:
  Audit{n,l,+ticket} = a
  +contacts = U32.to_nat(n)
  +loss = U32.to_nat(l)
  +base = Nat.mul(8n,contacts)
  +gain = Nat.sub(base,loss)
  eligible = positive_density_gain(gain,contacts) && (U32.is_ne(ticket,4294967295) && M.significant(stage,ticket,M.Loss{contacts,loss,base}))
  D.branch(LeafEvidence,eligible,u => Shadow{add_port(id,p),keys,E.Evidence{id,mix,U32.to_nat(id),True{},gain,contacts} <> rs,id,mix},
    u => local_book(backup(Unit{}),p,keys,rs,id,mix))

def scale_book(bid: ScaleBid,audit: ScaleAudits,stage: U32,keys: H.Ports,p: H.Ports,rs: +List<E.Evidence>,backup: Unit -> +Maybe<E.Evidence>) -> LeafEvidence:
  match bid:
    case Abstaining{}: LeafEvidence{p,keys,H.rat_zero(),rs}
    case Blend{+id,_,votes}: shadow_book(audit_at(audit,id),id,stage,E.make_sparse_forecast(32,votes),keys,p,rs,backup)

def frame_book(order: E.Instruction,p: H.Ports,rows: +List<E.Evidence>,ambient: Unit -> LeafEvidence) -> LeafEvidence:
  match order:
    case E.BookTransfer{_,_,_,E.Reserved{_,_},_}: LeafEvidence{p,H.NoPorts{},H.rat_zero(),rows}
    case _: ambient(Unit{})

# Every active expert starts with 2048 tickets. A 1/1024 fixed-share floor
# (2 tickets per expert) keeps trained CSPRNG overhead below 0.002 BPB while
# switching experts within 3-4 informative bytes.
def expert_weights(+size: Nat) -> S.Bytes:
  D.branch(S.Bytes,Nat.is_le(size,16n),
    u => List.replicate(U32,size,2048),u => [])

def valid_tickets(ws: S.Bytes,+remaining: U32) -> Bool:
  match ws:
    case Nil{}: U32.is_eq(remaining,0)
    case Con{+w,t}: (U32.is_ne(w,0) && U32.is_le(w,remaining)) && valid_tickets(t,U32.sub(remaining,w))

def session_tickets(+ws: S.Bytes,+n: Nat) -> S.Bytes:
  D.branch(S.Bytes,Nat.is_le(n,16n) && (Nat.is_eq(L.size(ws),n) && valid_tickets(ws,U32.mul(2048,U32.from_nat(n)))),
    u => ws,u => expert_weights(n))

type WeightedForecast is Data:
  WeightedForecast{common: U32, bonuses: E.VoteTree}

def weight_tree(depth: Nat,+room: U32,+scale: U32,+source: E.VoteTree,+acc: E.VoteTree) -> E.VoteTree:
  match depth room:
    case _ 0: acc
    case 0n n: E.Votes{U32.add(E.mass(acc),U32.mul(n,scale)),E.Vacant{},E.Vacant{}}
    case 1n++k +n:
      +l = E.left(source)
      +used = E.cap(n,E.mass(l))
      E.fork(weight_tree(k,used,scale,l,E.left(acc)),
             weight_tree(k,U32.sub(n,used),scale,E.right(source),E.right(acc)))

def weighted_add(+w: U32,f: E.Forecast,acc: WeightedForecast) -> WeightedForecast:
  match f acc:
    case E.Uniform{} WeightedForecast{base,tree}: WeightedForecast{U32.add(base,U32.mul(w,256)),tree}
    case E.Sparse{n,t} WeightedForecast{base,tree}:
      +u = E.cap(n,255)
      WeightedForecast{U32.add(base,U32.mul(w,U32.sub(256,u))),weight_tree(8n,u,U32.mul(w,256),t,tree)}
    case E.Exact{b,t} WeightedForecast{base,tree}:
      +common = U32.max(1,E.cap(b,256))
      +bonus = U32.sub(65536,U32.mul(256,common))
      WeightedForecast{U32.add(base,U32.mul(w,common)),weight_tree(8n,bonus,w,t,tree)}

def weighted_sum(ws: S.Bytes,fs: +List<E.Forecast>,acc: WeightedForecast) -> WeightedForecast:
  match ws fs:
    case Con{w,t} Con{f,rest}: weighted_sum(t,rest,weighted_add(w,f,acc))
    case _ _: acc

def bonus_ones(depth: Nat) -> E.VoteTree:
  match depth:
    case 0n: E.Votes{1,E.Vacant{},E.Vacant{}}
    case 1n+k:
      +child = bonus_ones(k)
      E.fork(child,child)

def bonus_prefix(depth: Nat,+width: U32,+occupied: U32,+full: E.VoteTree) -> E.VoteTree:
  match depth occupied:
    case _ 0: E.Vacant{}
    case 0n _: full
    case 1n++k +n:
      +half = U32.shr(width)
      +child = E.left(full)
      D.branch(E.VoteTree,U32.is_eq(n,width),u => full,u =>
        D.branch(E.VoteTree,U32.is_le(n,half),
          v => E.fork(bonus_prefix(k,half,n,child),E.Vacant{}),
          v => E.fork(child,bonus_prefix(k,half,U32.sub(n,half),child))))

def quota_tree(depth: Nat,+width: U32,t: E.VoteTree,+common: U32,+den: U32,+carry: U32,+full: E.VoteTree) -> E.VoteTree:
  match depth t:
    case +d E.Vacant{}:
      n = U32.div(U32.add(carry,U32.mul(width,common)),den)
      bonus_prefix(d,width,n,full)
    case 0n E.Votes{n,_,_}:
      +grant = U32.div(U32.add(carry,U32.add(n,common)),den)
      D.branch(E.VoteTree,U32.is_eq(grant,0),u => E.Vacant{},u => E.Votes{grant,E.Vacant{},E.Vacant{}})
    case 1n++k E.Votes{_,+l,r}:
      +half = U32.shr(width)
      +child = E.left(full)
      next = U32.mod(U32.add(carry,U32.add(E.mass(l),U32.mul(half,common))),den)
      E.fork(quota_tree(k,half,l,common,den,carry,child),quota_tree(k,half,r,common,den,next,child))

def quantized_forecast(value: WeightedForecast,+den: U32) -> E.Forecast:
  WeightedForecast{+common,tree} = value
  +base = U32.div(common,den)
  D.branch(E.Forecast,U32.is_eq(base,256),u => E.Uniform{},u =>
    E.Exact{base,quota_tree(8n,256,tree,U32.mod(common,den),den,0,bonus_ones(8n))})

def mixed_forecast(ws: S.Bytes,+fs: +List<E.Forecast>) -> E.Forecast:
  +n = List.length(&2,E.Forecast,fs)
  D.branch(E.Forecast,Nat.is_gt(n,0n) && Nat.is_le(n,16n),u =>
    quantized_forecast(weighted_sum(session_tickets(ws,n),fs,WeightedForecast{0,E.Vacant{}}),U32.mul(U32.from_nat(n),2048)),
    u => E.Uniform{})

def likelihoods(ws: S.Bytes,fs: +List<E.Forecast>,+b: U32) -> S.Bytes:
  match ws fs:
    case Con{w,t} Con{f,rest}: U32.mul(w,E.count_at(f,b)) <> likelihoods(t,rest,b)
    case _ _: []

def ticket_total(xs: S.Bytes,acc: U32) -> U32:
  match xs:
    case Nil{}: acc
    case Con{x,t}: ticket_total(t,U32.add(acc,x))

def share_tickets(xs: S.Bytes,+pool: Nat,+den: Nat,carry: Nat) -> S.Bytes:
  match xs:
    case Nil{}: []
    case Con{x,t}:
      +numerator = Nat.add(carry,Nat.mul(pool,U32.to_nat(x)))
      U32.add(2,U32.from_nat(Nat.div(numerator,den))) <> share_tickets(t,pool,den,Nat.mod(numerator,den))

def fixed_share(ws: S.Bytes,+fs: +List<E.Forecast>,+b: U32) -> S.Bytes:
  +n = List.length(&2,E.Forecast,fs)
  +tickets = session_tickets(ws,n)
  D.branch(S.Bytes,U32.is_lt(b,256) && (Nat.is_gt(n,0n) && Nat.is_le(n,16n)),u =>
    +terms = likelihoods(tickets,fs,b)
    share_tickets(terms,Nat.mul(2046n,n),U32.to_nat(ticket_total(terms,0)),0n),u => tickets)

def live_expert(bank: ExpertBank) -> StageExpert:
  ExpertBank{_,_,x} = bank
  x

def set_live_expert(bank: ExpertBank,x: StageExpert) -> ExpertBank:
  ExpertBank{n,slots,_} = bank
  ExpertBank{n,slots,x}

def insert_sealed_expert(bank: ExpertBank,x: StageExpert) -> ExpertBank:
  ExpertBank{n,slots,current} = bank
  ExpertBank{Nat.min(6n,1n+n),x <> List.take(&2,StageExpert,slots,5n),current}

def seal_experts(+bank: ExpertBank) -> ExpertBank:
  set_live_expert(insert_sealed_expert(bank,live_expert(bank)),empty_stage_expert())

def retire_unigram(depth: Nat,t: E.VoteTree,+rank: U32) -> E.VoteTree:
  match depth t:
    case 0n E.Votes{n,l,r}: E.Votes{U32.sub(n,7),l,r}
    case 1n++p E.Votes{_,+l,+r}:
      +left = E.mass(l)
      D.branch(E.VoteTree,U32.is_lt(rank,left),
        u => E.fork(retire_unigram(p,l,rank),r),
        u => E.fork(l,retire_unigram(p,r,U32.sub(rank,left))))
    case _ x: x

def train_unigram(h: StageHistogram,+byte: U32) -> StageHistogram:
  StageHistogram{+counts,clock} = h
  +next = next_seed(clock)
  smaller = D.branch(E.VoteTree,U32.is_eq(E.mass(counts),224),
    u => retire_unigram(8n,counts,U32.mul(7,U32.shrn(next,27n))),u => counts)
  StageHistogram{E.add_vote(8n,smaller,byte,7),next}

def expert_ports(p: H.Ports) -> H.Ports:
  match p:
    case H.FourPorts{w,x,y,z}: H.FourPorts{U32.shrn(w,2n),U32.shrn(x,2n),U32.shrn(y,2n),U32.shrn(z,2n)}
    case _: H.NoPorts{}

def train_stage_expert(s: StageExpert,p: H.Ports,+b: U32) -> StageExpert:
  match s p:
    case StageExpert{t,h} H.FourPorts{w,x,y,z}:
      StageExpert{update_scales(H.FourPorts{w,x,y,z},t,b,True{}),train_unigram(h,b)}
    case stage _: stage

def observe_experts(bank: ExpertBank,p: H.Ports,b: U32) -> ExpertBank:
  ExpertBank{n,slots,current} = bank
  ExpertBank{n,slots,train_stage_expert(current,p,b)}

def unigram_forecast(h: StageHistogram) -> E.Forecast:
  StageHistogram{+counts,_} = h
  E.freeze(counts,E.mass(counts))

def stage_backoff(cell: Associative,otherwise: Unit -> E.Forecast) -> E.Forecast:
  match cell:
    case Cell{+a,+b,+n,+loss,_}:
      D.branch(E.Forecast,U32.is_ge(n,2) && U32.is_gt(U32.mul(8,n),loss),
        u => +total = effective_demand(True{},a,b,n)
             +escape = U32.max(8,U32.div(256,U32.inc(n)))
             E.make_sparse_forecast(escape,[E.Vote{lane_label(a),local_units(a,total)},E.Vote{lane_label(b),local_units(b,total)}]),
        u => otherwise(Unit{}))
    case _: otherwise(Unit{})

def stage_distribution(s: StageExpert,p: H.Ports) -> E.Forecast:
  match s p:
    case StageExpert{+t,h} H.FourPorts{w,x,y,z}:
      stage_backoff(lookup_cell(t,z,True{}),u =>
        stage_backoff(lookup_cell(t,y,True{}),u =>
          stage_backoff(lookup_cell(t,x,True{}),u =>
            stage_backoff(lookup_cell(t,w,True{}),u => unigram_forecast(h)))))
    case _ _: E.Uniform{}

def sealed_distributions(n: Nat,slots: +List<StageExpert>,+p: H.Ports,tail: +List<E.Forecast>) -> +List<E.Forecast>:
  match n slots:
    case 1n+k Con{x,t}: sealed_distributions(k,t,p,stage_distribution(x,p) <> tail)
    case _ _: tail

def expert_forecasts(bank: ExpertBank,+p: H.Ports) -> +List<E.Forecast>:
  ExpertBank{n,slots,current} = bank
  sealed_distributions(n,slots,p,[stage_distribution(current,p)])

def insert_recent(slots: S.Bytes,previous: U32,+x: U32) -> S.Bytes:
  match slots:
    case Nil{}: []
    case Con{+b,+tail}:
      previous <> D.branch(S.Bytes,U32.is_eq(x,b) || U32.is_eq(b,256),
        u => tail,u => insert_recent(tail,b,x))

def structural_advance(r: Recency,route: H.Ports,+x: U32) -> Recency:
  match r route:
    case _ H.NoPorts{}: empty_recency()
    case Recency{xs} _: Recency{insert_recent(xs,x,x)}

def increment_delta(t: DeltaCounts,+delta: U32) -> DeltaCounts:
  match t:
    case DeltaLeaf{n}: DeltaLeaf{U32.inc(n)}
    case DeltaFork{_,+l,+r}:
      D.branch(DeltaCounts,U32.is_zero(U32.and(delta,1)),
        u => delta_fork(increment_delta(l,U32.shr(delta)),r),
        u => delta_fork(l,increment_delta(r,U32.shr(delta))))

def increment_rank(counts: S.Bytes,recent: S.Bytes,+x: U32) -> S.Bytes:
  match counts recent:
    case Con{+n,+rest} Con{+b,bs}:
      D.branch(S.Bytes,U32.is_eq(x,b),u => U32.inc(n) <> rest,u =>
        n <> D.branch(S.Bytes,U32.is_eq(b,256),v => rest,v => increment_rank(rest,bs,x)))
    case c _: c

def halve_delta(t: DeltaCounts) -> DeltaCounts:
  match t:
    case DeltaLeaf{n}: DeltaLeaf{U32.shr(n)}
    case DeltaFork{n,l,r}: DeltaFork{U32.shr(n),halve_delta(l),halve_delta(r)}

def halve_ranks(xs: S.Bytes) -> S.Bytes:
  match xs:
    case Nil{}: []
    case Con{n,r}: U32.shr(n) <> halve_ranks(r)

def decay_structural(s: Structural) -> Structural:
  match s:
    case Structural{16384,t,rs}: Structural{8192,halve_delta(t),halve_ranks(rs)}
    case prior: prior

def structural_contact(s: Structural,+recent: S.Bytes,p: U32,+x: U32) -> Structural:
  Structural{n,t,rs} = s
  delta = U32.and(U32.sub(x,p),255)
  Structural{U32.inc(n),increment_delta(t,delta),increment_rank(rs,recent,x)}

def structural_train(+s: Structural,r: Recency,route: H.Ports,+x: U32) -> Structural:
  match r route:
    case _ H.NoPorts{}: s
    case Recency{Con{256,_}} _: s
    case Recency{Con{+p,+bs}} _: structural_contact(decay_structural(s),p <> bs,p,x)
    case _ _: s

def delta_votes(t: DeltaCounts,+limit: U32,+floor: U32,+byte: U32,+offset: U32,+stride: U32,+tail: +List<E.Vote>) -> +List<E.Vote>:
  match t:
    case DeltaLeaf{+n}:
      D.branch(+List<E.Vote>,U32.is_gt(n,limit),u =>
        E.Vote{U32.and(U32.add(byte,offset),255),U32.sub(n,floor)} <> tail,u => tail)
    case DeltaFork{n,l,r}:
      D.branch(+List<E.Vote>,U32.is_gt(n,limit),u =>
        delta_votes(l,limit,floor,byte,offset,U32.shl(stride),
          delta_votes(r,limit,floor,byte,U32.add(offset,stride),U32.shl(stride),tail)),u => tail)

def rank_votes(counts: S.Bytes,recent: S.Bytes,+floor: U32) -> +List<E.Vote>:
  match counts recent:
    case Con{_,_} Con{256,_}: []
    case Con{+c,cs} Con{b,bs}:
      +tail = rank_votes(cs,bs,floor)
      D.branch(+List<E.Vote>,U32.is_gt(c,floor),u => E.Vote{b,U32.sub(c,floor)} <> tail,u => tail)
    case _ _: []

type StructuralVotes is Data:
  StructuralVotes{base: U32,bonuses: +List<E.Vote>}

def structural_apportion(vs: +List<E.Vote>,+sum: U32,+budget: U32,prefix: U32,old: U32) -> +List<E.Vote>:
  match vs:
    case Nil{}: []
    case Con{E.Vote{b,n},rest}:
      +next = U32.add(prefix,n)
      +paid = U32.div(U32.mul(next,budget),sum)
      E.Vote{b,U32.sub(paid,old)} <> structural_apportion(rest,sum,budget,next,paid)

def allocate_structural(+n: U32,vs: +List<E.Vote>,total: U32) -> StructuralVotes:
  match total:
    case 0: StructuralVotes{256,[]}
    case +sum:
      +units = E.cap(U32.div(U32.mul(255,sum),U32.shl(U32.inc(n))),255)
      StructuralVotes{U32.sub(256,units),structural_apportion(vs,sum,U32.shln(units,8n),0,0)}

def normalize_structural(n: U32,+vs: +List<E.Vote>) -> StructuralVotes:
  allocate_structural(n,vs,demand(vs))

def structural_votes(s: Structural,r: Recency,route: H.Ports) -> StructuralVotes:
  match s r route:
    case _ _ H.NoPorts{}: StructuralVotes{256,[]}
    case _ Recency{Con{256,_}} _: StructuralVotes{256,[]}
    case Structural{+n,t,rs} Recency{Con{+p,bs}} _:
      +floor = U32.shrn(n,8n)
      normalize_structural(n,delta_votes(t,U32.shrn(n,6n),floor,p,0,1,rank_votes(rs,p <> bs,floor)))
    case _ _ _: StructuralVotes{256,[]}

def finish_structural_forecast(v: StructuralVotes) -> E.Forecast:
  StructuralVotes{base,bonuses} = v
  Maybe.default(&2,E.Forecast,E.make_exact_forecast(base,bonuses),E.Uniform{})

def structural_forecast(s: Structural,r: Recency,route: H.Ports) -> E.Forecast:
  finish_structural_forecast(structural_votes(s,r,route))

def experts_of(c: Session) -> Experts:
  Session{Context{_,_,_,ex},_,_,_,_} = c
  ex

def pool_forecasts(ex: Experts,+keys: H.Ports) -> +List<E.Forecast>:
  match ex:
    case PriorMarket{}: [E.Uniform{}]
    case Experts{stages,structure,recent,_}:
      E.Uniform{} <> (structural_forecast(structure,recent,keys) <> expert_forecasts(stages,keys))

def is_uniform(f: E.Forecast) -> Bool:
  match f:
    case E.Uniform{}: True{}
    case _: False{}

def uniform_dominant(ws: S.Bytes,+n: Nat) -> Bool:
  match ws:
    case Con{w0,_}: Nat.is_gt(n,1n) && U32.is_gt(w0,U32.mul(1800,U32.from_nat(n)))
    case Nil{}: False{}

def pick_funded_account(xs: S.Bytes,+cash: E.EconomyState) -> +Maybe<U32>:
  match xs:
    case Nil{}: None{}
    case Con{+id,t}:
      D.branch(+Maybe<U32>,E.eligible(E.lookup_balance(64n,accounts(cash),id),E.WorkBid{1n,1n,1n}),
        u => Some{id},u => pick_funded_account(t,cash))

def experts_offer(acct: +Maybe<U32>,mix: E.Forecast,keys: H.Ports,p: H.Ports,rows: +List<E.Evidence>) -> LeafEvidence:
  match acct:
    case None{}: LeafEvidence{p,keys,H.rat_zero(),rows}
    case Some{+id}: LeafEvidence{add_port(id,p),keys,H.rat_zero(),E.Evidence{id,mix,U32.to_nat(id),True{},10n,1n} <> rows}

def experts_book(ex: Experts,+keys: H.Ports,cash: E.EconomyState,+p: H.Ports,+rows: +List<E.Evidence>) -> LeafEvidence:
  match ex:
    case PriorMarket{}: LeafEvidence{p,keys,H.rat_zero(),rows}
    case Experts{stages,structure,recent,+ws}:
      +pool = pool_forecasts(Experts{stages,structure,recent,ws},keys)
      +n = List.length(&2,E.Forecast,pool)
      +mix = mixed_forecast(ws,pool)
      D.branch(LeafEvidence,is_uniform(mix) || uniform_dominant(ws,n),
        u => LeafEvidence{p,keys,H.rat_zero(),rows},
        u => experts_offer(pick_funded_account([56,57,58,59],cash),mix,keys,p,rows))

def experts_train_step(ex: Experts,+keys: H.Ports,+b: U32) -> Experts:
  match ex:
    case PriorMarket{}: PriorMarket{}
    case Experts{+stages,+structure,+recent,+ws}:
      pool = pool_forecasts(Experts{stages,structure,recent,ws},keys)
      Experts{observe_experts(stages,keys,b),structural_train(structure,recent,keys,b),structural_advance(recent,keys,b),fixed_share(ws,pool,b)}

def experts_eval_step(ex: Experts,+keys: H.Ports,+b: U32) -> Experts:
  match ex:
    case PriorMarket{}: PriorMarket{}
    case Experts{+stages,+structure,+recent,+ws}:
      pool = pool_forecasts(Experts{stages,structure,recent,ws},keys)
      Experts{stages,structure,structural_advance(recent,keys,b),fixed_share(ws,pool,b)}

def experts_seal(ex: Experts) -> Experts:
  match ex:
    case PriorMarket{}: PriorMarket{}
    case Experts{stages,structure,_,_}: Experts{seal_experts(stages),structure,empty_recency(),[]}

def experts_reset(ex: Experts) -> Experts:
  match ex:
    case PriorMarket{}: PriorMarket{}
    case Experts{stages,structure,_,_}: Experts{stages,structure,empty_recency(),[]}

def clear_ambient_rates(b: H.HQBank) -> H.HQBank:
  H.Bank{_,slots,tree} = b
  H.Bank{H.Unused{},slots,tree}

def clear_live_ambient(s: L.LiveStage) -> L.LiveStage:
  L.LiveStage{i,g,p,d,L.Model{L.Components{b,gs,ss,cs,m,r,k,e,v,pub},rev,res},econ} = s
  L.LiveStage{i,g,p,d,L.Model{L.Components{clear_ambient_rates(b),gs,ss,cs,m,r,k,e,v,pub},rev,res},econ}

def reset_ledger_ambient(r: Role,l: L.Ledger) -> L.Ledger:
  match r l:
    case Listening{} L.Ledger{pre,cur}: L.Ledger{pre,clear_live_ambient(cur)}
    case _ prior: prior

def reset_session_experts(s: RSIState) -> RSIState:
  match s:
    case RSIState{l,Session{Context{a,p,cap,ex},+r,h,m,t}}:
      RSIState{reset_ledger_ambient(r,l),Session{Context{a,p,cap,experts_reset(ex)},r,h,m,t}}
    case UninhabitedState{_,empty}: Empty.absurd(RSIState,empty)

def prior_market_book(+keys: H.Ports,+t: Associative,+cash: E.EconomyState,+modern: Bool,audit: ScaleAudits,+stage: U32,p: H.Ports,rows: +List<E.Evidence>) -> LeafEvidence:
  scale_book(scale_bid(keys,t,cash,modern),audit,stage,keys,p,rows,
    v => D.branch(+Maybe<E.Evidence>,modern,w => local_offer(keys,t,stage,cash),w => None{}))

def ambient_book(ex: Experts,+keys: H.Ports,+t: Associative,+cash: E.EconomyState,+modern: Bool,audit: ScaleAudits,+stage: U32,p: H.Ports,rows: +List<E.Evidence>) -> LeafEvidence:
  match ex:
    case PriorMarket{}: prior_market_book(keys,t,cash,modern,audit,stage,p,rows)
    case active_ex: experts_book(active_ex,keys,cash,p,rows)

def scale_choice(order: E.Instruction,ex: Experts,keys: H.Ports,t: Associative,cash: E.EconomyState,modern: Bool,audit: ScaleAudits,stage: U32,p: H.Ports,rows: +List<E.Evidence>) -> LeafEvidence:
  match order:
    case E.BookTransfer{_,_,_,E.Reserved{_,_},_}: LeafEvidence{p,H.NoPorts{},H.rat_zero(),rows}
    case _: ambient_book(ex,keys,t,cash,modern,audit,stage,p,rows)

def scale_rows(+s: L.LiveStage,+c: Session,+program: H.Ports) -> H.Ports & +List<E.Evidence>:
  +reader = executable_reader(learner(s),bank(s),c)
  +extra = supplementary(portfolio(c),reader,program)
  (extra_ports(extra,program),List.append(&2,E.Evidence,leaf_evidence(reader),extra))

def scale_dispatch(pair: H.Ports & +List<E.Evidence>,+s: L.LiveStage,c: Session,keys: H.Ports,t: Associative,audit: ScaleAudits,+modern: Bool) -> LeafEvidence:
  (+p,+rows) = pair
  +cash = funds(s)
  order = D.branch(E.Instruction,modern && Bool.not(List.is_empty(&2,E.Evidence,rows)),
    u => E.shortlist_order(cash,ids(p),rows,E.WorkBid{1n,1n,1n}),u => E.Report{E.Abstain{}})
  scale_choice(order,experts_of(c),keys,t,cash,modern,audit,U32.from_nat(L.stage_id(s)),p,rows)

def scale_prices(+s: L.LiveStage,+c: Session,+r: Role,t: Associative,+audit: ScaleAudits) -> LeafEvidence:
  +b = bank(s)
  +mode = mode_of(c)
  +modern = geometric_profile(audit)
  keys = D.branch(H.Ports,modern,u => trajectory_readout(mode,b,r,context_alphabet(c)),u => scale_readout(mode,b,r,context_alphabet(c)))
  program = eligible_program(tree(b),mode,b,r)
  scale_dispatch(scale_rows(s,c,program),s,c,keys,t,audit,modern)

def prices_scale(+s: L.LiveStage,+c: Session,t: Associative,audit: ScaleAudits,cap: +Maybe<H.Capability>,r: Role) -> LeafEvidence:
  match r:
    case Listening{}: scale_prices(s,c,active_operand(cap,learner(s)),t,audit)
    case Held{k}: scale_prices(s,c,Held{k},t,audit)
    case Emitting{_,_}: legacy_prices(s,c)

def prices_region(+s: L.LiveStage,+c: Session,cap: +Maybe<H.Capability>,r: Role) -> LeafEvidence:
  match r:
    case Listening{}: region_prices(s,c,active_operand(cap,learner(s)))
    case Held{k}: region_prices(s,c,Held{k})
    case Emitting{_,_}: legacy_prices(s,c)

def prices_for_role(+s: L.LiveStage,+c: Session,p: Portfolio,cap: +Maybe<H.Capability>,r: Role) -> LeafEvidence:
  match p:
    case Scales{t,_,audit}: prices_scale(s,c,t,audit,cap,r)
    case Regions{_,_}: prices_region(s,c,cap,r)
    case Portfolio{_,_,_,_}: legacy_prices(s,c)

def prices(+s: L.LiveStage,+c: Session) -> LeafEvidence:
  Session{Context{_,p,cap,_},r,_,_,_} = c
  prices_for_role(s,c,p,cap,r)

def auction(+s: L.LiveStage,+book: LeafEvidence) -> E.EconomyState:
  E.choose_shortlist(funds(s),ids(quoted_leaf(book)),priced_rows(book),E.WorkBid{1n,1n,1n})

def distribution(bound: +Maybe<U32>,market: E.EconomyState) -> E.Forecast:
  match bound:
    case Some{b}: M.forecast(Some{b})
    case None{}: E.committed_forecast(market)

def prediction(s: L.LiveStage,c: Session,market: E.EconomyState) -> E.Forecast:
  Session{_,r,_,m,_} = c
  distribution(recall(m,bank(s),r),market)

def frequencies(left: Nat,+f: E.Forecast,+i: U32) -> S.Bytes:
  match left:
    case 0n: []
    case 1n+k: E.count_at(f,i) <> frequencies(k,f,U32.inc(i))

def put_mode(m: HQMode,t: S.Bytes) -> S.Bytes:
  match m:
    case NormalHQ{}: 0 <> t
    case ZeroHQ{}: 1 <> t
    case FreezeRoutingHQ{}: 2 <> t
    case FreezeBindingHQ{}: 3 <> t

def put_role(r: Role,t: S.Bytes) -> S.Bytes:
  match r:
    case Listening{}: 0 <> t
    case Held{H.Cap{i,o,g}}: 2 <> S.be32(i,S.be32(o,S.be32(g,t)))
    case Emitting{H.Cap{i,o,g},p}: 1 <> S.be32(i,S.be32(o,S.be32(g,S.be32(p,t))))

def put_sample(s: +Maybe<R.Sample>,t: S.Bytes) -> S.Bytes:
  match s:
    case None{}: 0 <> t
    case Some{R.Sample{tick,job}}: 1 <> L.put_nat(tick,L.put_nat(job,t))

def put_trace(h: S.Bytes,t: S.Bytes) -> S.Bytes:
  L.extent(h,t)

def put_vote(v: E.Vote,t: S.Bytes) -> S.Bytes:
  E.Vote{b,n} = v
  b <> (n <> t)

def put_density(d: Density,t: S.Bytes) -> S.Bytes:
  Density{vs,n,l,id} = d
  L.put_list(~E.Vote,~put_vote,vs,L.put_nat(n,L.put_nat(l,S.be32(id,t))))

def put_regions(t: H.Pool<Density>,tail: S.Bytes) -> S.Bytes:
  match t:
    case H.Unused{}: 0 <> tail
    case H.Tip{d}: 1 <> put_density(d,tail)
    case H.Branch{x,y}: 2 <> put_regions(x,put_regions(y,tail))

def put_program(p: PaidProgram,tail: S.Bytes) -> S.Bytes:
  PaidProgram{id,g,e,base} = p
  S.be32(id,L.put_dag(g,L.put_epoch(e,L.put_epoch(base,tail))))

def put_cells(t: Associative,+address: U32,+stride: U32,+tail: S.Bytes) -> S.Bytes:
  match t:
    case Cell{0,0,0,0,+id}: D.branch(S.Bytes,U32.is_eq(id,address),u => 0 <> tail,u => 1 <> S.be32(0,S.be32(0,S.be32(0,S.be32(0,S.be32(id,tail))))))
    case Cell{a,b,n,l,ticket}: 1 <> S.be32(a,S.be32(b,S.be32(n,S.be32(l,S.be32(ticket,tail)))))
    case Fork{False{},_,_}: 0 <> tail
    case Fork{True{},a,b}: 1 <> put_cells(a,address,U32.shl(stride),put_cells(b,U32.add(address,stride),U32.shl(stride),tail))

def put_audit(a: Calibration,tail: S.Bytes) -> S.Bytes:
  Audit{n,l,t} = a
  S.be32(n,S.be32(l,S.be32(t,tail)))

def put_audits(a: ScaleAudits,tail: S.Bytes) -> S.Bytes:
  match a:
    case Geometric{epochs}: put_audits(epochs,tail)
    case UninhabitedAudits{_,empty}: Empty.absurd(S.Bytes,empty)
    case Audits{l,p,t,j}:
      put_audit(l,put_audit(p,put_audit(t,put_audit(j,tail))))

def put_portfolio(p: Portfolio,t: S.Bytes) -> S.Bytes:
  match p:
    case Scales{cells,ps,+audit}: Bool.pick(U32,geometric_profile(audit),6,5) <> put_audits(audit,put_cells(cells,0,1,L.put_list(~PaidProgram,~put_program,ps,t)))
    case Regions{cells,ps}: 4 <> put_regions(cells,L.put_list(~PaidProgram,~put_program,ps,t))
    case Portfolio{n,cut,l,r}: L.put_nat(n,L.put_rat(cut,put_density(l,put_density(r,t))))

def put_operand(cap: +Maybe<H.Capability>,t: S.Bytes) -> S.Bytes:
  match cap:
    case None{}: 0 <> t
    case Some{H.Cap{i,o,g}}: 1 <> S.be32(i,S.be32(o,S.be32(g,t)))


def put_stage_hist(depth: Nat,+t: E.VoteTree,+tail: S.Bytes) -> S.Bytes:
  match depth:
    case 0n: U32.div(E.mass(t),7) <> tail
    case 1n++p:
      D.branch(S.Bytes,U32.is_zero(E.mass(t)),u => 0 <> tail,u =>
        1 <> put_stage_hist(p,E.left(t),put_stage_hist(p,E.right(t),tail)))

def put_be16(+v: U32,tail: S.Bytes) -> S.Bytes:
  U32.and(U32.shrn(v,8n),255) <> (U32.and(v,255) <> tail)

def put_stage_cells(t: Associative,+tail: S.Bytes) -> S.Bytes:
  match t:
    case Cell{+a,+b,+n,l,_}:
      empty = U32.is_zero(n) && (U32.is_zero(a) && U32.is_zero(b))
      D.branch(S.Bytes,empty,u => 0 <> tail,
        u => 1 <> S.be32(a,S.be32(b,put_be16(n,put_be16(l,tail)))))
    case Fork{False{},_,_}: 0 <> tail
    case Fork{True{},a,b}: 1 <> put_stage_cells(a,put_stage_cells(b,tail))

def put_stage_expert(s: StageExpert,tail: S.Bytes) -> S.Bytes:
  StageExpert{cells,StageHistogram{t,clock}} = s
  S.be32(clock,put_stage_hist(8n,t,put_stage_cells(cells,tail)))

def put_expert_bank(b: ExpertBank,tail: S.Bytes) -> S.Bytes:
  ExpertBank{_,_,current} = b
  put_stage_expert(current,tail)

def put_deltas(t: DeltaCounts,tail: S.Bytes) -> S.Bytes:
  match t:
    case DeltaLeaf{n}: S.be32(n,tail)
    case DeltaFork{_,l,r}: put_deltas(l,put_deltas(r,tail))

def put_rank_counts(rs: S.Bytes,tail: S.Bytes) -> S.Bytes:
  match rs:
    case Nil{}: tail
    case Con{n,t}: S.be32(n,put_rank_counts(t,tail))

def put_recency(r: Recency,tail: S.Bytes) -> S.Bytes:
  Recency{slots} = r
  put_rank_counts(slots,tail)

def put_structural(s: Structural,tail: S.Bytes) -> S.Bytes:
  Structural{n,t,rs} = s
  S.be32(n,put_deltas(t,put_rank_counts(rs,tail)))

def put_weights(+ws: S.Bytes,tail: S.Bytes) -> S.Bytes:
  L.put_nat(L.size(ws),put_rank_counts(ws,tail))

def put_experts(ex: Experts,tail: S.Bytes) -> S.Bytes:
  match ex:
    case PriorMarket{}: 0 <> tail
    case Experts{stages,structure,recent,ws}:
      1 <> put_expert_bank(stages,put_structural(structure,put_recency(recent,put_weights(ws,tail))))

def put_session(c: Session,t: S.Bytes) -> S.Bytes:
  Session{Context{a,p,cap,ex},r,R.History{cpu,gpu},m,h} = c
  L.extent(alphabet_wire(a),put_role(r,put_sample(cpu,put_sample(gpu,put_mode(m,L.put_list(~S.Bytes,~put_trace,live_traces(h),put_portfolio(p,put_operand(cap,put_experts(ex,t)))))))))

def counter(+n: Nat,t: S.Bytes) -> S.Bytes:
  S.be32(U32.from_nat(Nat.div(n,1n+4294967295n)),S.be32(U32.from_nat(n),t))

def account_wire(a: E.Account,t: S.Bytes) -> S.Bytes:
  E.Account{id,n} = a
  S.be32(id,counter(n,t))

def capital_wire(e: E.EconomyState,t: S.Bytes) -> S.Bytes:
  E.EconomyState{i,g,k,a,n,p,r} = e
  counter(i,counter(g,counter(k,L.put_list(~E.Account,~account_wire,a,S.be32(n,L.put_pending(p,L.put_receipt(r,t)))))))

def reader_wire(l: M.Learner,t: S.Bytes) -> S.Bytes:
  M.Learner{M.Market{s,id,c,g,e},n,a,f,search,trial,last,cursor,h} = l
  body = S.be32(n,L.put_alphabet(a,L.put_frame(f,L.put_search(search,L.put_mdl_pending(trial,L.put_optional_outcome(last,S.be32(cursor,counter(h,t))))))))
  S.be32(s,S.be32(id,L.put_contract(c,L.put_dag(g,capital_wire(e,body)))))

def digest(s: L.LiveStage,c: Session) -> S.Bytes:
  L.LiveStage{i,g,p,l,L.Model{fields,rev,r},e} = s
  body = L.put_components(fields,counter(rev,reader_wire(L.resident_value(r),capital_wire(e,put_session(c,[])))))
  S.sha256_domain("NEARRSI1.state",counter(i,counter(g,S.cat(p,S.cat(l,body)))))

type ForecastCommit is Data:
  ForecastCommit{counts: S.Bytes,forecast: E.Forecast,state_sha256: S.Bytes,quote_sha256: S.Bytes,leaf: H.Ports,selected: +Maybe<U32>}

  OpenForecast{before: RSIState,distribution: E.Forecast,leaf: H.Ports,market: E.EconomyState}

def selected(e: E.EconomyState) -> +Maybe<U32>:
  match e:
    case E.EconomyState{_,_,_,_,_,E.Reserved{_,E.Offer{id,_,_,_,_,_,_}},_}: Some{id}
    case _: None{}

def quote_digest(f: E.Forecast,p: H.Ports,e: E.EconomyState) -> S.Bytes:
  E.EconomyState{_,_,_,_,n,tx,_} = e
  S.sha256_domain("NEARRSI1.quote",L.put_forecast(f,L.put_ports(p,S.be32(n,L.put_pending(tx,[])))))

def count_sum(xs: S.Bytes) -> Nat:
  match xs:
    case Nil{}: 0n
    case Con{x,t}: Nat.add(U32.to_nat(x),count_sum(t))

def positive_counts(xs: S.Bytes) -> Bool:
  match xs:
    case Nil{}: True{}
    case Con{x,t}: U32.is_gt(x,0) && positive_counts(t)

def valid_counts(+xs: S.Bytes) -> Bool:
  Nat.is_eq(L.size(xs),256n) && (positive_counts(xs) && Nat.is_eq(count_sum(xs),65536n))

def make_commit(xs: S.Bytes,+f: E.Forecast,+d: S.Bytes,+p: H.Ports,+e: E.EconomyState) -> ForecastCommit:
  ForecastCommit{xs,f,d,S.sha256_domain("NEARRSI1.open",S.cat(d,quote_digest(f,p,e))),p,selected(e)}

def wire_commit(ok: Bool,xs: S.Bytes,f: E.Forecast,d: S.Bytes,p: H.Ports,e: E.EconomyState) -> ForecastCommit:
  match ok:
    case True{}: make_commit(xs,f,d,p,e)
    case False{}: make_commit(frequencies(256n,E.Uniform{},0),E.Uniform{},d,p,e)

def commit(+s: L.LiveStage,+c: Session,p: H.Ports,+e: E.EconomyState) -> ForecastCommit:
  +f = prediction(s,c,e)
  +xs = frequencies(256n,f,0)
  wire_commit(valid_counts(xs),xs,f,digest(s,c),p,e)

# Capture the paid pre-reveal distribution once. The bounded before-image
# contains only the live frontier and is owned by the caller's receipt.
def open_forecast(+s: L.LiveStage,+c: Session,p: H.Ports,+e: E.EconomyState) -> ForecastCommit:
  OpenForecast{RSIState{L.Ledger{[],s},c},prediction(s,c,e),p,e}

def materialize(+q: ForecastCommit) -> ForecastCommit:
  match q:
    case ForecastCommit{_,_,_,_,_,_}: q
    case OpenForecast{+before,+f,p,e}:
      +xs = frequencies(256n,f,0)
      wire_commit(valid_counts(xs),xs,f,digest(live(before),session(before)),p,e)

def counts(q: ForecastCommit) -> S.Bytes:
  match q:
    case ForecastCommit{xs,_,_,_,_,_}: xs
    case OpenForecast{_,f,_,_}: frequencies(256n,f,0)

def predict_next(+state: RSIState) -> ForecastCommit:
  +s = live(state)
  +c = session(state)
  +book = prices(s,c)
  commit(s,c,quoted_leaf(book),auction(s,book))

def next_distribution(+state: RSIState) -> E.Forecast:
  +s = live(state)
  +c = session(state)
  +book = prices(s,c)
  prediction(s,c,auction(s,book))

def forecast(q: ForecastCommit) -> E.Forecast:
  match q:
    case ForecastCommit{_,f,_,_,_,_}: f
    case OpenForecast{_,f,_,_}: f

def specialist_epoch(m: M.Market,+e: E.EconomyState,+s: M.Search,b: U32) -> M.Search:
  match m e:
    case M.Market{_,slot,_,_,_} E.EconomyState{_,_,_,_,_,E.Reserved{_,E.Offer{id,_,_,_,_,_,_}},_}:
      D.branch(M.Search,U32.is_eq(U32.inc(id),slot),u => M.contact_epoch(e,s,b),u => s)
    case _ _: s

def settled_reader(l: M.Learner,+e: E.EconomyState,+b: U32) -> M.Learner:
  M.Learner{+m,id,a,f,s,p,last,c,h} = l
  M.Learner{M.trading_market(m,M.close_quote(e,b)),id,a,f,specialist_epoch(m,e,s,b),p,last,c,h}

def replace(s: L.LiveStage,c: L.Components,+l: M.Learner) -> L.LiveStage:
  L.LiveStage{i,g,p,d,L.Model{_,rev,_},_} = s
  L.LiveStage{i,g,p,d,L.model(c,rev,l),L.learner_funds(l)}

def with_bank(c: L.Components,b: H.HQBank) -> L.Components:
  L.Components{_,gs,ss,cs,m,r,k,e,v,p} = c
  L.Components{b,gs,ss,cs,m,r,k,e,v,p}

# A successful purchase is the authority for publishing the installed
# executable's route. The fast projection remains representable at a slow
# precision rebase. Tree ties take the production upper port.
def publish_program(b: H.HQBank,l: M.Learner) -> H.HQBank:
  match l:
    case M.Learner{M.Market{_,slot,_,_,_},_,_,_,_,_,Some{M.Admitted{_,_}},_,_}:
      tree = {H.Test{H.PredictionEnergy{},H.hq_one(),H.rate(2),H.Leaf{H.NoPorts{}},H.Leaf{H.OnePort{U32.sub(slot,1)}}} : H.RouteTree}
      Pair.fst(H.HQBank,Result<&2,&2,H.Cut,Unit>,H.install_route_tree(b,tree))
    case _: b

type StepResult is Data:
  Advanced{state: RSIState,commitment: ForecastCommit}
  StepCut{state: RSIState,reason: H.Cut}

def step_state(r: StepResult) -> RSIState:
  match r:
    case Advanced{s,_}: s
    case StepCut{s,_}: s

def reader_ready(l: M.Learner,b: U32) -> Bool:
  M.Learner{_,_,_,_,_,_,_,cursor,_} = l
  U32.is_lt(b,256) && U32.is_ne(cursor,4294967295)

def quote_hash(q: ForecastCommit) -> S.Bytes:
  match q:
    case ForecastCommit{_,_,_,h,_,_}: h
    case OpenForecast{+s,f,p,e}: S.sha256_domain("NEARRSI1.open",S.cat(digest(live(s),session(s)),quote_digest(f,p,e)))

def reveal_digest(q: ForecastCommit,b: U32) -> S.Bytes:
  S.sha256_domain("NEARRSI1.reveal",S.cat(quote_hash(q),[b]))

def selected_wire(id: +Maybe<U32>,t: S.Bytes) -> S.Bytes:
  match id:
    case None{}: 0 <> t
    case Some{x}: 1 <> S.be32(x,t)

def quote_selection(q: ForecastCommit) -> +Maybe<U32>:
  match q:
    case ForecastCommit{_,_,_,_,_,id}: id
    case OpenForecast{_,_,_,e}: selected(e)

def phase_after(m: HQMode,+r: Role,b: H.HQBank) -> Role:
  match m:
    case FreezeBindingHQ{}: r
    case _: increment_role(r,b)

# A paid one-byte variable frame borrows the last protected slot. Only the
# remembered capability can rebind it. An explicitly taught owner keeps
# precedence. The frozen frame carries a unit marker and no decoded output.
type BoundFrame is Data:
  BoundFrame{bank: H.HQBank,cap: +Maybe<H.Capability>,captured: Bool}

def binding_bank(b: BoundFrame) -> H.HQBank:
  BoundFrame{x,_,_} = b
  x

def binding_cap(b: BoundFrame) -> +Maybe<H.Capability>:
  BoundFrame{_,c,_} = b
  c

# An operand rewrite revokes roles opened on its previous generation.
def role_generation(r: Role,old: +Maybe<H.Capability>,new: +Maybe<H.Capability>) -> Role:
  match old new:
    case Some{H.Cap{7,64,g}} Some{H.Cap{7,64,h}}:
      Bool.pick(Role,U32.is_eq(g,h),r,Listening{})
    case _ _: r

def current_role(+r: Role,new: +Maybe<H.Capability>) -> Role:
  role_generation(r,role_cap(r),new)

def binding_fresh(b: BoundFrame) -> Bool:
  BoundFrame{_,_,fresh} = b
  fresh

def frame_write(cap: +Maybe<H.Capability>,b: H.HQBank,x: U32) -> H.HQBank & Result<&2,&2,H.Cut,H.Capability>:
  match cap:
    case None{}: H.bind_slot(b,H.Cap{7,64,0},H.hq_one(),[x],True{})
    case Some{k}: H.rebind_protected(b,k,H.hq_one(),[x],True{})

def capture_result(out: H.HQBank & Result<&2,&2,H.Cut,H.Capability>,old: +Maybe<H.Capability>) -> BoundFrame:
  match out:
    case Tuple{b,Done{cap}}: BoundFrame{b,Some{cap},True{}}
    case Tuple{b,Fail{_}}: BoundFrame{b,old,False{}}

def capture_byte(r: Result<&2,&2,H.Cut,U32>,b: H.HQBank,+old: +Maybe<H.Capability>) -> BoundFrame:
  match r:
    case Fail{_}: BoundFrame{b,old,False{}}
    case Done{x}: capture_result(frame_write(old,b,x),old)

def binding_allowed(m: HQMode) -> Bool:
  match m:
    case FreezeBindingHQ{}: False{}
    case _: True{}

def capture_position(reuse: Bool,cell: H.HQ,key: H.HQ,+b: H.HQBank,+old: +Maybe<H.Capability>) -> BoundFrame:
  match reuse:
    case True{}: BoundFrame{b,old,True{}}
    case False{}: capture_byte(H.decode_byte(Done{H.read(cell,key)},0),b,old)

def capture_frame(l: M.Learner,+b: H.HQBank,+c: Session) -> BoundFrame:
  match l:
    case M.Learner{M.Market{_,slot,_,_,_},_,_,M.Frame{M.Respond{M.BoundByte{cell,key},_,_},_,n,_},_,_,_,_,_}:
      +old = frame_cap(c)
      D.branch(BoundFrame,U32.is_ne(slot,0) && binding_allowed(mode_of(c)),
        u => capture_position(Nat.is_gt(n,0n) && Maybe.is_some(&2,H.Capability,old),cell,key,b,old),
        u => BoundFrame{b,old,False{}})
    case _: BoundFrame{b,frame_cap(c),False{}}

def detach_frame(f: M.Frame) -> M.Frame:
  M.Frame{_,buf,n,p} = f
  M.Frame{M.Respond{M.Datum{D.VUnit{}},[],[]},buf,n,p}

def detached(fresh: Bool,l: M.Learner) -> M.Learner:
  M.Learner{m,id,a,+f,s,p,last,c,h} = l
  M.Learner{m,id,a,Bool.pick(M.Frame,fresh,detach_frame(f),f),s,p,last,c,h}

def last_receipt(e: E.EconomyState) -> E.Receipt:
  E.EconomyState{_,_,_,_,_,_,r} = e
  r

def mint_status(l: M.Learner) -> U32:
  match l:
    case M.Learner{_,_,_,_,_,_,Some{M.Admitted{_,_}},_,_}: 1
    case M.Learner{_,_,_,_,_,_,Some{M.Rejected{_,_}},_,_}: 2
    case _: 0

type Observation is Data:
  Observation{symbol: Declaration,write: AmbientWrite}

def excite(+state: RSIState,b: U32) -> Observation:
  +c = session(state)
  +sym = contact(context_alphabet(c),b)
  Observation{sym,write_rates(mode_of(c),bank(live(state)),key_of(sym))}

def observed_bank(o: Observation) -> H.HQBank:
  Observation{_,w} = o
  written_bank(w)

def observed_phase(+r: Role,+b: H.HQBank,+mode: HQMode,byte: U32) -> Role:
  match r:
    case Emitting{+k,_}:
      hit = Maybe.default(&2,Bool,Maybe.map(&2,U32,Bool,x => U32.is_eq(x,byte),recall(mode,b,r)),False{})
      D.branch(Role,hit,u => phase_after(mode,r,b),u => Held{k})
    case old: old

def settle_programs(xs: +List<PaidProgram>,+market: E.EconomyState,+b: U32) -> +List<PaidProgram>:
  match xs market:
    case Con{PaidProgram{+id,g,+epoch,admission},t} E.EconomyState{_,_,_,_,_,E.Reserved{_,E.Offer{+winner,f,_,claim,_,rent,_}},_}:
      e = D.branch(M.Epoch,U32.is_eq(winner,id),u => M.counted_contact(epoch,f,claim,b,rent),u => epoch)
      PaidProgram{id,g,e,admission} <> settle_programs(t,market,b)
    case prior _: prior

# Each canonical DAG octet has a list tag on the checkpoint wire. Reserve
# four account octets, the list tags, and two epochs with three native Nat fields each.
def program_charge(g: D.DAG) -> Nat:
  Nat.add(320n,Nat.mul(2n,List.length(&2,Word(8n),D.print_bytes(g))))

def fit_programs(xs: +List<PaidProgram>,+bytes: Nat) -> +List<PaidProgram>:
  match xs:
    case Nil{}: []
    case Con{+p,+t}:
      PaidProgram{_,g,_,_} = p
      +cost = program_charge(g)
      D.branch(+List<PaidProgram>,Nat.is_le(cost,bytes),u => p <> fit_programs(t,Nat.sub(bytes,cost)),u => fit_programs(t,bytes))

def retained_programs(l: M.Learner,+prior: +List<PaidProgram>) -> +List<PaidProgram>:
  match l:
    case M.Learner{_,_,_,_,_,_,Some{+outcome},_,_}:
      match outcome:
        case M.Admitted{M.Market{_,_,_,+g,_},M.CertReceipt{_,_,_,_,_,+id,_}}:
          D.branch(+List<PaidProgram>,U32.is_lt(id,56) && Nat.is_le(List.length(&2,Word(8n),D.print_bytes(g)),2048n),
            u =>
              +epoch = M.paid_epoch(outcome,M.empty_epoch())
              fit_programs(PaidProgram{id,g,epoch,epoch} <> prior,12288n),u => prior)
        case _: prior
    case _: prior

def program_transition(p: Portfolio,l: M.Learner,q: ForecastCommit,b: U32) -> Portfolio:
  match p q:
    case Scales{cells,ps,audit} OpenForecast{_,_,_,market}: Scales{cells,retained_programs(l,settle_programs(ps,market,b)),audit}
    case Regions{cells,ps} OpenForecast{_,_,_,market}: Regions{cells,retained_programs(l,settle_programs(ps,market,b))}
    case old _: old

def role_for_keys(c: Session,l: M.Learner) -> Role:
  match c:
    case Session{Context{_,_,cap,_},Listening{},_,_,_}: active_operand(cap,l)
    case Session{_,r,_,_,_}: r

def next_portfolio(ex: Experts,p: Portfolio,book: LeafEvidence,l: M.Learner,q: ForecastCommit,+b: U32) -> Portfolio:
  match ex:
    case PriorMarket{}: program_transition(adapt(p,book,b),l,q,b)
    case _: program_transition(p,l,q,b)

def session_after(c: Session,keys: H.Ports,o: Observation,+book: LeafEvidence,+updated: BoundFrame,+b: U32,+q: ForecastCommit,+l: L.Resident,receipt: E.Receipt) -> Session:
  Session{Context{_,+p,_,+ex},+r,h,+m,t} = c
  Observation{symbol,w} = o
  # Journal the decision fields directly. Hashing this ring on demand avoids
  # retaining a recursively linked series of pre-reveal state snapshots.
  data = L.put_ports(quoted_leaf(book),S.be32(E.count_at(forecast(q),b),L.put_receipt(receipt,
    mint_status(L.resident_value(l)) <> write_report(w))))
  trace = {1 <> b <> selected_wire(quote_selection(q),put_mode(m,put_role(r,data))) : S.Bytes}
  +cap = binding_cap(updated)
  Session{Context{declared(symbol),next_portfolio(ex,p,book,L.resident_value(l),q,b),cap,experts_train_step(ex,keys,b)},observed_phase(current_role(r,cap),binding_bank(updated),m,b),h,m,store_trace(p,trace) <> List.take(&2,S.Bytes,t,7n)}

def publish_step(+state: RSIState,+b: U32,book: LeafEvidence,+o: Observation,+image: L.Resident,+q: ForecastCommit,receipt: E.Receipt) -> StepResult:
  +s = live(state)
  +c = session(state)
  keys = trajectory_readout(mode_of(c),bank(s),role_for_keys(c,learner(s)),context_alphabet(c))
  updated = publish_program(observed_bank(o),L.resident_value(image))
  +frame = capture_frame(L.resident_value(image),updated,c)
  after = replace(s,with_bank(core(s),binding_bank(frame)),detached(binding_fresh(frame),L.resident_value(image)))
  Advanced{RSIState{L.observe_live(ledger(state),after),session_after(c,keys,o,book,frame,b,q,image,receipt)},q}

# Box the transit record so native continuations carry one address while
# executing the exact MDL and SHA implementations.
type Transaction is Data:
  Transaction{state: RSIState,byte: U32,quote: ForecastCommit,market: E.EconomyState,book: LeafEvidence}
  UninhabitedTransaction{prior: Transaction,empty: Empty}

def prepare(+state: RSIState,b: U32) -> Transaction:
  +s = live(state)
  +c = session(state)
  +book = prices(s,c)
  +e = auction(s,book)
  Transaction{state,b,open_forecast(s,c,quoted_leaf(book),e),e,book}

def settled_image(t: Transaction) -> L.Resident:
  match t:
    case Transaction{+s,+b,_,e,_}:
      +v = live(s)
      reader = executable_reader(learner(v),bank(v),session(s))
      L.resident(settled_reader(reader,e,b))
    case UninhabitedTransaction{_,empty}: Empty.absurd(L.Resident,empty)

type Revealed is Data:
  Revealed{transaction: Transaction,settled: L.Resident,observation: Observation}
  UninhabitedReveal{prior: Revealed,empty: Empty}

def reveal_transaction(+t: Transaction,settled: L.Resident) -> Revealed:
  match t:
    case Transaction{s,b,_,_,_}: Revealed{t,settled,excite(s,b)}
    case UninhabitedTransaction{_,empty}: Empty.absurd(Revealed,empty)

def synthesis_room(p: Portfolio,l: M.Learner) -> Bool:
  match p l:
    case Scales{_,_,_} M.Learner{M.Market{_,slot,_,_,_},_,_,_,_,_,_,_,_}: U32.is_lt(slot,56)
    case Regions{_,_} M.Learner{M.Market{_,slot,_,_,_},_,_,_,_,_,_,_,_}: U32.is_lt(slot,56)
    case _ _: True{}

# All program addresses are occupied. Continue executing, settling and
# advancing the input frame without opening a trial on a density account.
def full_bank_contact(l: M.Learner,+byte: U32) -> M.Learner:
  M.Learner{+m,id,a,f,s,_,_,cursor,n} = l
  +alpha = M.learn_symbol(a,byte)
  frame = M.next_frame(M.reveal(f,M.market_domain(m),alpha,M.installed(m),byte))
  M.Learner{m,id,alpha,frame,s,M.Vacant{},None{},U32.inc(cursor),n}

def admitted_contact(room: Bool,l: M.Learner,b: U32) -> M.Learner:
  match room:
    case True{}: M.learning_step(l,b,None{})
    case False{}: full_bank_contact(l,b)

def portfolio_contact(c: Session,+l: M.Learner,b: U32) -> M.Learner:
  admitted_contact(synthesis_room(portfolio(c),l),l,b)

def train(r: Revealed) -> L.Resident:
  match r:
    case Revealed{Transaction{s,b,_,_,_},l,_}: L.resident(portfolio_contact(session(s),L.resident_value(l),b))
    case Revealed{UninhabitedTransaction{_,empty},_,_}: Empty.absurd(L.Resident,empty)
    case UninhabitedReveal{_,empty}: Empty.absurd(L.Resident,empty)

def publish_transaction(r: Revealed,l: L.Resident) -> StepResult:
  match r:
    case Revealed{Transaction{s,b,q,_,book},priced,o}:
      publish_step(s,b,book,o,l,q,last_receipt(L.learner_funds(L.resident_value(priced))))
    case Revealed{UninhabitedTransaction{_,empty},_,_}: Empty.absurd(StepResult,empty)
    case UninhabitedReveal{_,empty}: Empty.absurd(StepResult,empty)

def transact(+t: Transaction) -> StepResult:
  +r = reveal_transaction(t,settled_image(t))
  publish_transaction(r,train(r))

def checked_step(ok: Bool,state: RSIState,+b: U32) -> StepResult:
  match ok:
    case False{}: StepCut{state,Bool.pick(H.Cut,U32.is_lt(b,256),H.Overflow{},H.BadIndex{})}
    case True{}: transact(prepare(state,b))

def step(+state: RSIState,+byte: U32) -> StepResult:
  checked_step(reader_ready(learner(live(state)),byte),state,byte)

type StreamResult is Data:
  StreamResult{state: RSIState,remaining: S.Bytes,cut: +Maybe<H.Cut>}

def continue_stream(out: StepResult,x: U32,t: S.Bytes,next: RSIState -> StreamResult) -> StreamResult:
  match out:
    case Advanced{s,_}: next(s)
    case StepCut{s,why}: StreamResult{s,x <> t,Some{why}}

def observe_stream(fuel: Nat,state: RSIState,bytes: S.Bytes) -> StreamResult:
  match fuel bytes:
    case _ Nil{}: StreamResult{state,[],None{}}
    case 0n Con{x,t}: StreamResult{state,x <> t,Some{H.Overflow{}}}
    case 1n+k Con{+x,+t}:
      continue_stream(step(state,x),x,t,s => observe_stream(k,s,t))

def stream_state(r: StreamResult) -> RSIState:
  StreamResult{s,_,_} = r
  s

# A typed teaching port grants a specific protected binding. Reading it
# requires the capability returned by that write, including its generation.
type TeachResult is Data:
  Taught{state: RSIState,cap: H.Capability,source_sha256: S.Bytes}
  TeachCut{state: RSIState,reason: H.Cut}

def teach_state(r: TeachResult) -> RSIState:
  match r:
    case Taught{s,_,_}: s
    case TeachCut{s,_}: s

def teaching_write(slot: +Maybe<H.Slot>,b: H.HQBank,+i: U32,xs: S.Bytes) -> H.HQBank & Result<&2,&2,H.Cut,H.Capability>:
  match slot:
    case None{}: H.bind_slot(b,H.Cap{i,i,0},H.hq_one(),xs,True{})
    case Some{H.Vacant{g}}: H.bind_slot(b,H.Cap{i,i,g},H.hq_one(),xs,True{})
    case Some{H.Resident{_,_,_,_,_}}: (b,Fail{H.Occupied{}})

def occupied(slot: +Maybe<H.Slot>) -> Bool:
  match slot:
    case Some{H.Resident{_,_,_,_,_}}: True{}
    case _: False{}

def unused(left: Nat,+b: H.HQBank,+i: U32) -> U32:
  match left:
    case 0n: i
    case 1n+k:
      found = H.slot_at(H.path_bits(6n,i),b)
      D.branch(U32,occupied(found),u => unused(k,b,U32.inc(i)),u => i)

def focus(c: Session,cap: H.Capability) -> Session:
  Session{a,_,h,m,t} = c
  Session{a,Emitting{cap,0},h,m,t}

type TeachingContext is Data:
  TeachingContext{alphabet: Alphabet,bank: H.HQBank}

def taught_context(xs: S.Bytes,+m: HQMode,a: Alphabet,b: H.HQBank) -> TeachingContext:
  match xs:
    case Nil{}: TeachingContext{a,b}
    case Con{x,t}:
      +d = contact(a,x)
      taught_context(t,m,declared(d),observe_rates(m,b,key_of(d)))

def taught_bank(t: TeachingContext) -> H.HQBank:
  TeachingContext{_,b} = t
  b

def operand_after_teach(old: +Maybe<H.Capability>,+cap: H.Capability) -> +Maybe<H.Capability>:
  match cap:
    case H.Cap{7,64,_}: Some{cap}
    case _: old

def taught_session(t: TeachingContext,c: Session,+cap: H.Capability) -> Session:
  TeachingContext{a,_} = t
  Session{Context{_,p,operand,ex},_,h,m,trace} = c
  Session{Context{a,p,operand_after_teach(operand,cap),experts_reset(ex)},Emitting{cap,0},h,m,trace}

def teach_commit(result: H.HQBank & Result<&2,&2,H.Cut,H.Capability>,+state: RSIState,+xs: S.Bytes) -> TeachResult:
  match result:
    case Tuple{_,Fail{why}}: TeachCut{state,why}
    case Tuple{b,Done{+cap}}:
      +s = live(state)
      +before = session(state)
      +t = taught_context(xs,mode_of(before),context_alphabet(before),b)
      next = replace(s,with_bank(core(s),taught_bank(t)),learner(s))
      c = taught_session(t,before,cap)
      Taught{RSIState{L.teach_live(ledger(state),next),c},cap,S.sha256_domain("NEARRSI1.teach",xs)}

def nonempty(xs: S.Bytes) -> Bool:
  match xs:
    case Nil{}: False{}
    case Con{_,_}: True{}

def teach(+state: RSIState,+payload: S.Bytes) -> TeachResult:
  +b = bank(live(state))
  +i = unused(8n,b,0)
  D.branch(TeachResult,binding_allowed(mode_of(session(state))) && (U32.is_lt(i,8) && nonempty(payload)),
    u => teach_commit(teaching_write(H.slot_at(H.path_bits(6n,i),b),b,i,payload),state,payload),
    u => TeachCut{state,H.Denied{}})

def rebind_teach(+state: RSIState,cap: H.Capability,+payload: S.Bytes) -> TeachResult:
  D.branch(TeachResult,nonempty(payload),u => teach_commit(H.rebind_protected(bank(live(state)),cap,H.hq_one(),payload,
    binding_allowed(mode_of(session(state)))),state,payload),u => TeachCut{state,H.BadPayload{}})

def open_role(+state: RSIState,+cap: H.Capability) -> Result<&2,&2,H.Cut,RSIState>:
  do Result<&2,&2,H.Cut,RSIState>:
    slot : H.Slot <- H.access(bank(live(state)),cap,True{})
    return RSIState{ledger(state),focus(session(state),cap)}

# Context-only decoding has its own reader transition. No market balance,
# trial loss, installed program or learned evidence is changed here.
def read_context(l: M.Learner,+byte: U32) -> M.Learner:
  M.Learner{+m,id,a,f,s,p,last,c,h} = l
  +alpha = M.learn_symbol(a,byte)
  frame = M.next_frame(M.reveal(f,M.market_domain(m),alpha,M.installed(m),byte))
  M.Learner{m,id,alpha,frame,s,p,last,c,h}

type ContextWrite is Data:
  ContextWrite{source: RSIState,observation: Observation,reader: L.Resident,byte: U32}
  UninhabitedContextWrite{prior: ContextWrite,empty: Empty}

def decoded_session(c: Session,keys: H.Ports,b: U32,d: Declaration,+frame: BoundFrame,consume: Bool) -> Session:
  Session{Context{_,p,_,ex},r,h,+m,t} = c
  +cap = binding_cap(frame)
  +active = current_role(r,cap)
  role = D.branch(Role,consume,u => phase_after(m,active,binding_bank(frame)),u => active)
  Session{Context{declared(d),p,cap,experts_eval_step(ex,keys,b)},role,h,m,t}

def context_commit(w: ContextWrite,+frame: BoundFrame,consume: Bool) -> RSIState:
  match w:
    case ContextWrite{+s,Observation{d,_},reader,b}:
      +v = live(s)
      +c = session(s)
      keys = trajectory_readout(mode_of(c),bank(v),role_for_keys(c,learner(v)),context_alphabet(c))
      next = replace(v,with_bank(core(v),binding_bank(frame)),detached(binding_fresh(frame),L.resident_value(reader)))
      RSIState{L.Ledger{[],next},decoded_session(c,keys,b,d,frame,consume)}
    case UninhabitedContextWrite{_,empty}: Empty.absurd(RSIState,empty)

def context_capture(+w: ContextWrite,consume: Bool) -> RSIState:
  match w:
    case ContextWrite{s,o,reader,_}: context_commit(w,capture_frame(L.resident_value(reader),observed_bank(o),session(s)),consume)
    case UninhabitedContextWrite{_,empty}: Empty.absurd(RSIState,empty)

def decode_context(+s: RSIState,+b: U32,consume: Bool) -> RSIState:
  +v = live(s)
  reader = read_context(executable_reader(learner(v),bank(v),session(s)),b)
  context_capture(ContextWrite{s,excite(s,b),L.resident(reader),b},consume)

def context_after(consume: Bool,s: L.LiveStage,c: Session,b: U32) -> RSIState:
  decode_context(RSIState{L.Ledger{[],s},c},b,consume)

def context_only(s: RSIState,b: U32) -> RSIState:
  decode_context(s,b,True{})

def sample(fuel: Nat,+f: E.Forecast,+i: U32,+rank: U32) -> U32:
  match fuel:
    case 0n: i
    case 1n+k:
      +mass = E.count_at(f,i)
      D.branch(U32,U32.is_lt(rank,mass),u => i,u => sample(k,f,U32.inc(i),U32.sub(rank,mass)))


type GenResult is Data:
  GenResult{bytes: S.Bytes,seed: U32,cut: +Maybe<H.Cut>}

# Break equal positive peaks by first declaration, which is transported
# with the alphabet. If there is no distinguished outcome, draw from the
# committed distribution with the caller's seed.
def declared_peak(xs: S.Bytes,+q: E.Forecast,prior: U32,+best: U32) -> U32:
  match xs:
    case Nil{}: prior
    case Con{+b,t}:
      +n = E.count_at(q,b)
      declared_peak(t,q,Bool.pick(U32,U32.is_gt(n,best),b,prior),U32.max(n,best))

def decode_distribution(q: E.Forecast,c: Session,seed: U32) -> U32:
  match q:
    case E.Uniform{}: U32.shrn(seed,24n)
    case +f:
      +winner = declared_peak(alphabet_wire(context_alphabet(c)),f,0,0)
      D.branch(U32,U32.is_gt(E.count_at(f,winner),256),u => winner,u => sample(256n,f,0,U32.shrn(seed,16n)))

def explicit_role(c: Session) -> Role:
  Session{_,r,_,_,_} = c
  r

def alternative_peak(xs: S.Bytes,+q: E.Forecast,+excluded: U32,prior: U32,+best: U32) -> U32:
  match xs:
    case Nil{}: prior
    case Con{+b,t}:
      +n = Bool.pick(U32,U32.is_eq(b,excluded),0,E.count_at(q,b))
      alternative_peak(t,q,excluded,Bool.pick(U32,U32.is_gt(n,best),b,prior),U32.max(n,best))

# On a statistical bid, break a generated run if the same committed
# forecast also supports another outcome above its uniform probability.
# Protected emissions and paid program continuations keep their decoder.
def decode_run(rev: S.Bytes,winner: +Maybe<U32>,role: Role,+q: E.Forecast,+c: Session,+seed: U32) -> U32:
  match rev winner role:
    case Con{+x,Con{y,_}} Some{id} Listening{}:
      +mode = decode_distribution(q,c,seed)
      D.branch(U32,U32.is_ge(id,56) && (U32.is_eq(x,y) && U32.is_eq(x,mode)),
        u => alternative_peak(alphabet_wire(context_alphabet(c)),q,x,mode,256),u => mode)
    case _ _ _: decode_distribution(q,c,seed)

def generation_after(+s: RSIState,rev: S.Bytes,seed: U32) -> +Maybe<U32>:
  +v = live(s)
  +c = session(s)
  +market = auction(v,prices(v,c))
  Some{decode_run(rev,selected(market),explicit_role(c),prediction(v,c,market),c,seed)}

def generation_choice(s: RSIState,seed: U32) -> +Maybe<U32>:
  generation_after(s,[],seed)

def closed_role(before: Role,after: Role) -> Bool:
  match before after:
    case Emitting{_,_} Held{_}: True{}
    case _ _: False{}

def emit_choice(choice: +Maybe<U32>,+s: RSIState,+rev: S.Bytes,+seed: U32,next: RSIState -> S.Bytes -> GenResult) -> GenResult:
  match choice:
    case None{}: GenResult{List.reverse(&2,U32,rev),seed,Some{H.Missing{}}}
    case Some{+x}:
      +after = context_only(s,x)
      D.branch(GenResult,closed_role(explicit_role(session(s)),explicit_role(session(after))),
        u => GenResult{List.reverse(&2,U32,x <> rev),seed,None{}},u => next(after,x <> rev))

def emit(fuel: Nat,+s: RSIState,remaining: Nat,seed: U32,+rev: S.Bytes) -> GenResult:
  match fuel remaining:
    case _ 0n: GenResult{List.reverse(&2,U32,rev),seed,None{}}
    case 0n 1n+k: GenResult{List.reverse(&2,U32,rev),seed,Some{H.Overflow{}}}
    case 1n+f 1n+k:
      +n = next_seed(seed)
      emit_choice(generation_after(s,rev,n),s,rev,n,after => xs => emit(f,after,k,n,xs))

def feed_prompt(fuel: Nat,+state: RSIState,prompt: S.Bytes,max_out: Nat,+seed: U32) -> GenResult:
  match fuel prompt:
    case +f Nil{}: emit(f,state,max_out,seed,[])
    case 0n Con{_,_}: GenResult{[],seed,Some{H.Overflow{}}}
    case 1n+f Con{+b,t}:
      D.branch(GenResult,U32.is_lt(b,256),u => feed_prompt(f,context_after(False{},live(state),session(state),b),t,max_out,seed),u => GenResult{[],seed,Some{H.BadIndex{}}})

def generate(fuel: Nat,+state: RSIState,prompt: S.Bytes,max_out: Nat,+seed: U32) -> GenResult:
  match prompt:
    case Nil{}: emit(fuel,state,max_out,seed,[])
    case Con{b,t}: feed_prompt(fuel,reset_session_experts(state),b <> t,max_out,seed)

type EvalResult is Data:
  EvalResult{frequencies: S.Bytes,byte_count: Nat,shannon_bits: Nat,trace_sha256: S.Bytes,cut: +Maybe<H.Cut>}

def score_digest(previous: S.Bytes,q: ForecastCommit,b: U32,c: U32) -> S.Bytes:
  match q:
    case ForecastCommit{_,_,d,h,_,_}: S.sha256_domain("NEARRSI1.score",S.cat(previous,S.cat(d,S.cat(h,b <> S.be32(c,[])))))
    case OpenForecast{+s,f,p,e}:
      +d = digest(live(s),session(s))
      h = S.sha256_domain("NEARRSI1.open",S.cat(d,quote_digest(f,p,e)))
      S.sha256_domain("NEARRSI1.score",S.cat(previous,S.cat(d,S.cat(h,b <> S.be32(c,[])))))

def score(xs: S.Bytes,+s: RSIState,+n: Nat,+bits: Nat,+rev: S.Bytes,+trace: S.Bytes) -> EvalResult:
  match xs:
    case Nil{}: EvalResult{List.reverse(&2,U32,rev),n,bits,trace,None{}}
    case Con{+b,t}:
      +q = predict_next(s)
      +count = E.count_at(forecast(q),b)
      D.branch(EvalResult,U32.is_lt(b,256),
        u => score(t,context_only(s,b),1n+n,Nat.add(bits,U32.to_nat(E.shannon_len(count))),count <> rev,score_digest(trace,q,b,count)),
        u => EvalResult{List.reverse(&2,U32,rev),n,bits,trace,Some{H.BadIndex{}}})

def eval_bpb(+state: RSIState,bytes: S.Bytes) -> EvalResult:
  score(bytes,reset_session_experts(state),0n,0n,[],S.sha256_domain("NEARRSI1.eval",[]))

# Freeze the session as typed data in the ledger's canonical table. These
# literal records belong to the persistence format and have no specialist
# addresses. The live execution path never scans the archive.
def vec(xs: S.Bytes) -> D.Value:
  match xs:
    case Nil{}: D.VNil{}
    case Con{x,t}: D.VCons{M.byte_value(x),vec(t)}

def metadata(xs: S.Bytes) -> D.DAG:
  D.Top0{M.sig(D.TUnit{},D.Vec{32n,D.TByte{}}),D.Literal{vec(xs)}}

def meta_blocks(fuel: Nat,+xs: S.Bytes) -> +List<D.DAG>:
  match fuel xs:
    case _ Nil{}: []
    case 0n _: []
    case 1n+k Con{_,_}: metadata(List.take(&2,U32,xs,32n)) <> meta_blocks(k,List.drop(&2,U32,xs,32n))

def with_table(c: L.Components,gs: +List<D.DAG>) -> L.Components:
  L.Components{b,_,ss,cs,m,r,k,e,v,p} = c
  L.Components{b,gs,ss,cs,m,r,k,e,v,p}

def persist_live(s: L.LiveStage,c: Session) -> L.LiveStage:
  L.LiveStage{i,g,p,d,L.Model{fields,rev,r},e} = s
  table = meta_blocks(8192n,put_session(c,[]))
  L.LiveStage{i,g,p,d,L.Model{with_table(fields,table),rev,r},e}

def persisted(+s: RSIState) -> L.Ledger:
  L.Ledger{sealed_prefix(s),persist_live(live(s),session(s))}

def read_mode(tag: Nat) -> L.Read(HQMode):
  match tag:
    case 0n: L.Read.pure(HQMode,NormalHQ{})
    case 1n: L.Read.pure(HQMode,ZeroHQ{})
    case 2n: L.Read.pure(HQMode,FreezeRoutingHQ{})
    case 3n: L.Read.pure(HQMode,FreezeBindingHQ{})
    case _: L.reject(HQMode)

def read_role(tag: Nat) -> L.Read(Role):
  match tag:
    case 0n: L.Read.pure(Role,Listening{})
    case 1n:
      do L.Read<Role>:
        i : U32 <- L.read_u32
        o : U32 <- L.read_u32
        g : U32 <- L.read_u32
        p : U32 <- L.read_u32
        return Emitting{H.Cap{i,o,g},p}
    case 2n:
      do L.Read<Role>:
        i : U32 <- L.read_u32
        o : U32 <- L.read_u32
        g : U32 <- L.read_u32
        return Held{H.Cap{i,o,g}}
    case _: L.reject(Role)

def read_sample(tag: Nat) -> L.Read(+Maybe<R.Sample>):
  match tag:
    case 0n: L.Read.pure(+Maybe<R.Sample>,None{})
    case 1n:
      do L.Read<+Maybe<R.Sample>>:
        tick : Nat <- L.read_nat()
        job : Nat <- L.read_nat()
        return Some{R.Sample{tick,job}}
    case _: L.reject(+Maybe<R.Sample>)

def read_vote(f: Nat) -> L.Read(E.Vote):
  do L.Read<E.Vote>:
    b : Nat <- L.read_tag
    +u : Nat <- L.read_tag
    L.guard(E.Vote,Nat.is_gt(u,0n) && Nat.is_le(u,255n),E.Vote{U32.from_nat(b),U32.from_nat(u)})

def read_density() -> L.Read(Density):
  do L.Read<Density>:
    vs : +List<E.Vote> <- L.read_list(~E.Vote,~read_vote,257n,0n)
    +n : Nat <- L.read_nat()
    +l : Nat <- L.read_nat()
    id : U32 <- L.read_u32
    L.guard(Density,Nat.is_lt(n,4096n) && Nat.is_le(l,Nat.mul(n,16n)),Density{vs,n,l,id})

def read_legacy_portfolio() -> L.Read(Portfolio):
  do L.Read<Portfolio>:
    +n : Nat <- L.read_nat()
    +cut : H.Rat <- L.read_rat(257n)
    l : Density <- read_density()
    r : Density <- read_density()
    L.guard(Portfolio,Nat.is_le(n,16n) && H.valid_rat(cut),Portfolio{n,cut,l,r})

def region_branch(left: L.Read(H.Pool<Density>),right: L.Read(H.Pool<Density>),tag: Nat) -> L.Read(H.Pool<Density>):
  match tag:
    case 0n: L.Read.pure(H.Pool<Density>,H.Unused{})
    case 1n: L.Read.bind(Density,H.Pool<Density>,read_density(),d => L.Read.pure(H.Pool<Density>,H.Tip{d}))
    case 2n:
      do L.Read<H.Pool<Density>>:
        x : H.Pool<Density> <- left
        y : H.Pool<Density> <- right
        return H.Branch{x,y}
    case _: L.reject(H.Pool<Density>)

def read_regions(f: Nat) -> L.Read(H.Pool<Density>):
  match f:
    case 0n: L.reject(H.Pool<Density>)
    case 1n++k: L.Read.bind(Nat,H.Pool<Density>,L.read_tag,region_branch(b => read_regions(k)(b),b => read_regions(k)(b)))

def read_program(+f: Nat,has_prior: Bool) -> L.Read(PaidProgram):
  do L.Read<PaidProgram>:
    +id : U32 <- L.read_u32
    +g : D.DAG <- L.read_dag(4097n)
    +e : M.Epoch <- L.read_epoch(f)
    +base : M.Epoch <- D.branch(L.Read(M.Epoch),has_prior,u => L.read_epoch(f),u => L.Read.pure(M.Epoch,e))
    L.guard(PaidProgram,M.search_bounded(M.Search{None{},None{},0,None{},base}) && U32.is_lt(id,56) && (M.search_bounded(M.Search{None{},None{},0,None{},e}) && Nat.is_le(List.length(&2,Word(8n),D.print_bytes(g)),2048n)),PaidProgram{id,g,e,base})

def read_program_list(fuel: Nat,+has_prior: Bool) -> L.Read(+List<PaidProgram>):
  match fuel:
    case 0n: L.reject(+List<PaidProgram>)
    case 1n+k: L.Read.bind(Nat,+List<PaidProgram>,L.read_tag,
      L.list_arm(PaidProgram,read_program(0n,has_prior),b => read_program_list(k,has_prior)(b)))

def read_bank(has_prior: Bool) -> L.Read(Portfolio):
  do L.Read<Portfolio>:
    cells : H.Pool<Density> <- read_regions(4n)
    programs : +List<PaidProgram> <- read_program_list(57n,has_prior)
    return Regions{cells,programs}

def read_cell(+address: U32,modern: Bool,tag: Nat) -> L.Read(Associative):
  match tag:
    case 0n: L.Read.pure(Associative,Cell{0,0,0,0,address})
    case 1n:
      do L.Read<Associative>:
        +a : U32 <- L.read_u32
        +b : U32 <- L.read_u32
        +n : U32 <- L.read_u32
        +l : U32 <- L.read_u32
        +id : U32 <- L.read_u32
        tag_ok : Bool = {Bool.pick(Bool,modern,U32.is_le(cell_tag(a,b),1048576),U32.is_zero(cell_tag(a,b))) : Bool}
        distinct : Bool = {Bool.not(matches_lane(a,lane_label(b))) || U32.is_zero(lane_weight(b)) : Bool}
        epoch : Bool = {U32.is_eq(id,4294967295) || U32.is_eq(U32.mod(id,4100),address) : Bool}
        L.guard(Associative,((tag_ok && distinct) && epoch) &&
          (U32.is_lt(n,4096) && U32.is_le(l,U32.mul(16,n))),Cell{a,b,n,l,id})
    case _: L.reject(Associative)

def used_fork(t: Associative,id: U32) -> Bool:
  match t:
    case Fork{on,_,_}: on
    case Cell{0,0,0,0,t}: U32.is_ne(t,id)
    case _: True{}

def read_fork(+depth: Nat,+address: U32,+stride: U32,left: L.Read(Associative),right: L.Read(Associative),tag: Nat) -> L.Read(Associative):
  match tag:
    case 0n: L.Read.pure(Associative,allocate_cells(depth,address,stride))
    case 1n:
      do L.Read<Associative>:
        +a : Associative <- left
        +b : Associative <- right
        L.guard(Associative,used_fork(a,address) || used_fork(b,U32.add(address,stride)),Fork{True{},a,b})
    case _: L.reject(Associative)

def read_cells(depth: Nat,+address: U32,+stride: U32,+modern: Bool) -> L.Read(Associative):
  match depth:
    case 0n: L.Read.bind(Nat,Associative,L.read_tag,read_cell(address,modern))
    case 1n++k:
      L.Read.bind(Nat,Associative,L.read_tag,read_fork(1n+k,address,stride,
        xs => read_cells(k,address,U32.shl(stride),modern)(xs),xs => read_cells(k,U32.add(address,stride),U32.shl(stride),modern)(xs)))
def read_audit(initial: U32) -> L.Read(Calibration):
  do L.Read<Calibration>:
    +n : U32 <- L.read_u32
    +l : U32 <- L.read_u32
    +id : U32 <- L.read_u32
    L.guard(Calibration,(U32.is_lt(n,4096) && U32.is_le(l,U32.mul(n,16))) &&
      (U32.is_eq(id,4294967295) || U32.is_eq(U32.mod(id,4100),initial)),Audit{n,l,id})

def read_scale_bank(+modern: Bool) -> L.Read(Portfolio):
  do L.Read<Portfolio>:
    l : Calibration <- read_audit(4096)
    p : Calibration <- read_audit(4097)
    t : Calibration <- read_audit(4098)
    j : Calibration <- read_audit(4099)
    cells : Associative <- read_cells(12n,0,1,modern)
    ps : +List<PaidProgram> <- read_program_list(57n,True{})
    +audit : ScaleAudits = {Audits{l,p,t,j} : ScaleAudits}
    return Scales{cells,ps,Bool.pick(ScaleAudits,modern,Geometric{audit},audit)}

def portfolio_wire(+bytes: S.Bytes) -> L.Parsed<Portfolio>:
  match bytes:
    case Con{3,t}: read_bank(False{})(t)
    case Con{4,t}: read_bank(True{})(t)
    case Con{5,t}: read_scale_bank(False{})(t)
    case Con{6,t}: read_scale_bank(True{})(t)
    case _: read_legacy_portfolio()(bytes)

def read_operand(tag: Nat) -> L.Read(+Maybe<H.Capability>):
  match tag:
    case 0n: L.Read.pure(+Maybe<H.Capability>,None{})
    case 1n:
      do L.Read<+Maybe<H.Capability>>:
        i : U32 <- L.read_u32
        o : U32 <- L.read_u32
        g : U32 <- L.read_u32
        return Some{H.Cap{i,o,g}}
    case _: L.reject(+Maybe<H.Capability>)

def trace_bytes(+n: Nat) -> L.Read(S.Bytes):
  D.branch(L.Read(S.Bytes),Nat.is_le(n,128n),u => L.take_bytes(n),u => L.reject(S.Bytes))

def read_trace() -> L.Read(S.Bytes):
  L.Read.bind(Nat,S.Bytes,L.read_nat(),n => trace_bytes(n))


def stage_hist_leaf(+tag: Nat) -> L.Read(E.VoteTree):
  L.guard(E.VoteTree,Nat.is_le(tag,32n),E.Votes{U32.mul(7,U32.from_nat(tag)),E.Vacant{},E.Vacant{}})

def stage_hist_fork(depth: Nat,left: L.Read(E.VoteTree),right: L.Read(E.VoteTree),tag: Nat) -> L.Read(E.VoteTree):
  match tag:
    case 0n: L.Read.pure(E.VoteTree,unigram_tree(depth))
    case 1n:
      do L.Read<E.VoteTree>:
        +a : E.VoteTree <- left
        +b : E.VoteTree <- right
        +total : U32 = U32.add(E.mass(a),E.mass(b))
        L.guard(E.VoteTree,U32.is_ne(total,0) && U32.is_le(total,224),E.Votes{total,a,b})
    case _: L.reject(E.VoteTree)

def read_stage_hist(depth: Nat) -> L.Read(E.VoteTree):
  match depth:
    case 0n: L.Read.bind(Nat,E.VoteTree,L.read_tag,t => stage_hist_leaf(t))
    case 1n++p: L.Read.bind(Nat,E.VoteTree,L.read_tag,stage_hist_fork(1n+p,
      xs => read_stage_hist(p)(xs),xs => read_stage_hist(p)(xs)))

def read_be16() -> L.Read(U32):
  do L.Read<U32>:
    hi : Nat <- L.read_tag
    lo : Nat <- L.read_tag
    return U32.add(U32.shln(U32.from_nat(hi),8n),U32.from_nat(lo))

def read_stage_cell(+address: U32,tag: Nat) -> L.Read(Associative):
  match tag:
    case 0n: L.Read.pure(Associative,Cell{0,0,0,0,address})
    case 1n:
      do L.Read<Associative>:
        +a : U32 <- L.read_u32
        +b : U32 <- L.read_u32
        +n : U32 <- read_be16()
        +l : U32 <- read_be16()
        tag_ok : Bool = {U32.is_le(cell_tag(a,b),1048576) : Bool}
        distinct : Bool = {Bool.not(matches_lane(a,lane_label(b))) || U32.is_zero(lane_weight(b)) : Bool}
        L.guard(Associative,(tag_ok && distinct) &&
          (U32.is_lt(n,4096) && U32.is_le(l,U32.mul(16,n))),Cell{a,b,n,l,address})
    case _: L.reject(Associative)

def read_stage_fork(+depth: Nat,+address: U32,+stride: U32,left: L.Read(Associative),right: L.Read(Associative),tag: Nat) -> L.Read(Associative):
  match tag:
    case 0n: L.Read.pure(Associative,allocate_cells(depth,address,stride))
    case 1n:
      do L.Read<Associative>:
        a : Associative <- left
        b : Associative <- right
        return Fork{True{},a,b}
    case _: L.reject(Associative)

def read_stage_cells(depth: Nat,+address: U32,+stride: U32) -> L.Read(Associative):
  match depth:
    case 0n: L.Read.bind(Nat,Associative,L.read_tag,read_stage_cell(address))
    case 1n++k:
      L.Read.bind(Nat,Associative,L.read_tag,read_stage_fork(1n+k,address,stride,
        xs => read_stage_cells(k,address,U32.shl(stride))(xs),xs => read_stage_cells(k,U32.add(address,stride),U32.shl(stride))(xs)))

def read_stage_expert() -> L.Read(StageExpert):
  do L.Read<StageExpert>:
    clock : U32 <- L.read_u32
    t : E.VoteTree <- read_stage_hist(8n)
    cells : Associative <- read_stage_cells(12n,0,1)
    return StageExpert{cells,StageHistogram{t,clock}}

def pad_stage_slots(n: Nat,xs: +List<StageExpert>) -> +List<StageExpert>:
  List.append(&2,StageExpert,xs,stage_slots(Nat.sub(6n,n)))

def read_expert_bank() -> L.Read(ExpertBank):
  do L.Read<ExpertBank>:
    cur : StageExpert <- read_stage_expert()
    return ExpertBank{0n,stage_slots(6n),cur}

def read_delta_counts(depth: Nat,+limit: U32) -> L.Read(DeltaCounts):
  match depth:
    case 0n:
      do L.Read<DeltaCounts>:
        +n : U32 <- L.read_u32
        L.guard(DeltaCounts,U32.is_le(n,limit),DeltaLeaf{n})
    case 1n++k:
      do L.Read<DeltaCounts>:
        l : DeltaCounts <- read_delta_counts(k,limit)
        r : DeltaCounts <- read_delta_counts(k,limit)
        return delta_fork(l,r)

def read_rank_counts(left: Nat,+limit: U32) -> L.Read(S.Bytes):
  match left:
    case 0n: L.Read.pure(S.Bytes,[])
    case 1n+k:
      do L.Read<S.Bytes>:
        +n : U32 <- L.read_u32
        t : S.Bytes <- read_rank_counts(k,limit)
        L.guard(S.Bytes,U32.is_le(n,limit),n <> t)

def delta_sum(t: DeltaCounts) -> U32:
  match t:
    case DeltaLeaf{n}: n
    case DeltaFork{_,l,r}: U32.add(delta_sum(l),delta_sum(r))

def read_structural() -> L.Read(Structural):
  do L.Read<Structural>:
    +n : U32 <- L.read_u32
    +bound : U32 = U32.min(n,16384)
    +t : DeltaCounts <- read_delta_counts(8n,bound)
    +rs : S.Bytes <- read_rank_counts(16n,bound)
    L.guard(Structural,U32.is_le(n,16384) && (U32.is_le(delta_sum(t),n) && Nat.is_le(count_sum(rs),U32.to_nat(n))),Structural{n,t,rs})

def read_recency() -> L.Read(Recency):
  do L.Read<Recency>:
    rs : S.Bytes <- read_rank_counts(16n,256)
    return Recency{rs}

def read_weights() -> L.Read(S.Bytes):
  do L.Read<S.Bytes>:
    +n : Nat <- L.read_nat()
    ok : Unit <- L.guard(Unit,Nat.is_le(n,64n),Unit{})
    read_rank_counts(n,131072)

def read_experts_tag(tag: Nat) -> L.Read(Experts):
  match tag:
    case 0n: L.Read.pure(Experts,PriorMarket{})
    case 1n:
      do L.Read<Experts>:
        stages : ExpertBank <- read_expert_bank()
        structure : Structural <- read_structural()
        recent : Recency <- read_recency()
        ws : S.Bytes <- read_weights()
        return Experts{stages,structure,recent,ws}
    case _: L.reject(Experts)

def read_experts(xs: S.Bytes) -> L.Parsed<Experts>:
  match xs:
    case Nil{}: L.Field{PriorMarket{},[]}
    case Con{b,t}: read_experts_tag(U32.to_nat(b))(t)

def read_session() -> L.Read(Session):
  do L.Read<Session>:
    a : S.Bytes <- L.read_extent()
    r : Role <- L.Read.bind(Nat,Role,L.read_tag,read_role)
    c : +Maybe<R.Sample> <- L.Read.bind(Nat,+Maybe<R.Sample>,L.read_tag,read_sample)
    g : +Maybe<R.Sample> <- L.Read.bind(Nat,+Maybe<R.Sample>,L.read_tag,read_sample)
    m : HQMode <- L.Read.bind(Nat,HQMode,L.read_tag,read_mode)
    t : +List<S.Bytes> <- L.read_list(~S.Bytes,~(d => read_trace()),9n,128n)
    p : Portfolio <- bytes => portfolio_wire(bytes)
    cap : +Maybe<H.Capability> <- L.Read.bind(Nat,+Maybe<H.Capability>,L.read_tag,read_operand)
    ex : Experts <- bytes => read_experts(bytes)
    return Session{Context{Alphabet{a,H.Unused{}},p,cap,ex},r,R.History{c,g},m,t}

def unvec(v: D.Value,tail: +Maybe<S.Bytes>) -> +Maybe<S.Bytes>:
  match v:
    case D.VNil{}: tail
    case D.VCons{D.VByte{w},t}: Maybe.map(&2,S.Bytes,S.Bytes,xs => S.widen8(w) <> xs,unvec(t,tail))
    case _: None{}

def proper_block(+n: Nat,tail: +List<D.DAG>) -> Bool:
  match tail:
    case Nil{}: Nat.is_gt(n,0n) && Nat.is_le(n,32n)
    case Con{_,_}: Nat.is_eq(n,32n)

def unpack_table(gs: +List<D.DAG>) -> +Maybe<S.Bytes>:
  match gs:
    case Nil{}: Some{[]}
    case Con{D.Top0{D.Sig{0n,0n,D.TUnit{},D.Vec{32n,D.TByte{}}},D.Literal{+v}},+t}:
      D.branch(+Maybe<S.Bytes>,proper_block(D.vec_len(v),t),u => unvec(v,unpack_table(t)),u => None{})
    case _: None{}

def table(s: L.Components) -> +List<D.DAG>:
  L.Components{_,gs,_,_,_,_,_,_,_,_} = s
  gs

def distinct_bytes(xs: S.Bytes,+seen: S.Bytes) -> Bool:
  match xs:
    case Nil{}: True{}
    case Con{+b,t}: Maybe.is_none(&2,U32,position(seen,b,1)) && distinct_bytes(t,b <> seen)

def valid_role(r: Role,b: H.HQBank) -> Bool:
  match r:
    case Listening{}: True{}
    case Held{cap}: Result.is_done(&2,&2,H.Cut,H.Slot,H.access(b,cap,True{}))
    case Emitting{cap,i}: Result.is_done(&2,&2,H.Cut,U32,H.read_byte(b,cap,i))

def operand_ok(cap: +Maybe<H.Capability>,b: H.HQBank) -> Bool:
  match cap:
    case None{}: True{}
    case Some{H.Cap{7,64,g}}: Result.is_done(&2,&2,H.Cut,U32,H.read_byte(b,H.Cap{7,64,g},0))
    case _: False{}

def histogram_ok(xs: +List<E.Vote>,+seen: S.Bytes) -> Bool:
  match xs:
    case Nil{}: True{}
    case Con{E.Vote{+b,_},t}: Maybe.is_none(&2,U32,position(seen,b,1)) && histogram_ok(t,b <> seen)

def density_ok(d: Density) -> Bool:
  Density{vs,_,_,_} = d
  histogram_ok(vs,[])

def registry_ok(xs: +List<PaidProgram>,+bytes: Nat,upper: U32) -> Bool:
  match xs:
    case Nil{}: True{}
    case Con{PaidProgram{+id,g,_,_},t}:
      +cost = program_charge(g)
      (U32.is_lt(id,upper) && Nat.is_le(cost,bytes)) && registry_ok(t,Nat.sub(bytes,cost),id)

def portfolio_ok(p: Portfolio) -> Bool:
  match p:
    case Scales{_,ps,_}: registry_ok(ps,12288n,56)
    case Regions{cells,ps}: L.pool_ok(~Density,~density_ok,3n,cells) && registry_ok(ps,12288n,56)
    case Portfolio{_,t,l,r}: H.valid_rat(H.rat_admit(t)) && (density_ok(l) && density_ok(r))

def restored_session(ok: Bool,book: L.Ledger,c: Session) -> L.Reply(RSIState):
  match ok book:
    case False{} _: Fail{L.Malformed{}}
    case True{} L.Ledger{p,L.LiveStage{i,g,h,d,L.Model{fields,rev,r},e}}:
      Done{RSIState{L.Ledger{p,L.LiveStage{i,g,h,d,L.Model{with_table(fields,[]),rev,r},e}},c}}

def check_session(parsed: L.Parsed<Session>,+book: L.Ledger) -> L.Reply(RSIState):
  match parsed:
    case L.Field{Session{Context{Alphabet{+xs,_},+p,+cap,ex},+r,h,m,t},Nil{}}:
      +b = bank(L.live_stage(book))
      ok = (Nat.is_le(L.size(xs),256n) && distinct_bytes(xs,[])) && (valid_role(r,b) && (operand_ok(cap,b) && portfolio_ok(p)))
      D.branch(L.Reply(RSIState),ok,u => restored_session(True{},book,Session{Context{reindex(xs,fresh_alphabet()),p,cap,ex},r,h,m,resume_traces(p,t)}),u => Fail{L.Malformed{}})
    case _: Fail{L.Malformed{}}

def restore_session(bytes: +Maybe<S.Bytes>,book: L.Ledger) -> L.Reply(RSIState):
  match bytes:
    case None{}: Fail{L.Malformed{}}
    case Some{xs}: check_session(read_session()(xs),book)

def restored(+book: L.Ledger) -> L.Reply(RSIState):
  restore_session(unpack_table(table(core(L.live_stage(book)))),book)

def export_checked(+state: RSIState) -> L.Reply(S.Bytes):
  L.encode(persisted(state))

def export_checkpoint(+state: RSIState) -> S.Bytes:
  Result.default(&2,&2,L.JournalFault,S.Bytes,export_checked(state),[])

def with_sealed_experts(ex: Experts,+xs: +List<StageExpert>) -> Experts:
  match ex:
    case PriorMarket{}: PriorMarket{}
    case Experts{ExpertBank{_,_,cur},structure,recent,ws}:
      +n = Nat.min(6n,List.length(&2,StageExpert,xs))
      Experts{ExpertBank{n,pad_stage_slots(n,List.take(&2,StageExpert,xs,6n)),cur},structure,recent,ws}

def hydrate_session(c: Session,xs: +List<StageExpert>) -> Session:
  Session{Context{a,p,cap,ex},r,h,m,t} = c
  Session{Context{a,p,cap,with_sealed_experts(ex,xs)},r,h,m,t}

def current_of_experts(ex: Experts) -> +Maybe<StageExpert>:
  match ex:
    case PriorMarket{}: None{}
    case Experts{ExpertBank{_,_,cur},_,_,_}: Some{cur}

def extract_stage_expert(r: L.Reply(RSIState)) -> +Maybe<StageExpert>:
  match r:
    case Done{s}: current_of_experts(experts_of(session(s)))
    case Fail{_}: None{}

def historical_with_prefix(prefix: +List<L.SealedStage>,s: L.SealedStage) -> L.Ledger:
  L.SealedStage{i,g,p,l,_,m,c} = s
  L.Ledger{prefix,L.LiveStage{i,g,p,l,m,L.historical_economy(c)}}

def historical(s: L.SealedStage) -> L.Ledger:
  historical_with_prefix([],s)

def cons_stage_expert(m: +Maybe<StageExpert>,tail: +List<StageExpert>) -> +List<StageExpert>:
  match m:
    case None{}: tail
    case Some{se}: se <> tail

def collect_sealed_experts(fuel: Nat,xs: +List<L.SealedStage>) -> +List<StageExpert>:
  match fuel xs:
    case 0n _: []
    case _ Nil{}: []
    case 1n+k Con{x,t}: cons_stage_expert(extract_stage_expert(restored(historical(x))),collect_sealed_experts(k,t))

def hydrated_state(r: L.Reply(RSIState),xs: +List<L.SealedStage>) -> L.Reply(RSIState):
  match r:
    case Fail{e}: Fail{e}
    case Done{s}:
      match s:
        case RSIState{book,c}: Done{RSIState{book,hydrate_session(c,collect_sealed_experts(6n,xs))}}
        case UninhabitedState{_,empty}: Empty.absurd(L.Reply(RSIState),empty)

def restored_hydrated(+book: L.Ledger) -> L.Reply(RSIState):
  hydrated_state(restored(book),L.sealed_prefix(book))

def valid_archive(xs: +List<L.SealedStage>) -> Bool:
  match xs:
    case Nil{}: True{}
    case Con{x,t}: Result.is_done(&2,&2,L.JournalFault,RSIState,restored(historical(x))) && valid_archive(t)

def restore_book(+l: L.Ledger) -> L.Reply(RSIState):
  D.branch(L.Reply(RSIState),valid_archive(L.sealed_prefix(l)),u => restored_hydrated(l),u => Fail{L.Malformed{}})

def import_checkpoint(pinned_head: +Maybe<S.Bytes>,+bytes: S.Bytes) -> L.Reply(RSIState):
  match pinned_head:
    case None{}:
      do Result<&2,&2,L.JournalFault,RSIState>:
        l : L.Ledger <- L.committed_image(L.profile_law(),bytes)
        restore_book(l)
    case Some{head}:
      do Result<&2,&2,L.JournalFault,RSIState>:
        l : L.Ledger <- L.restore_pinned(L.profile_law(),L.RecordHeadDigest{head},bytes)
        restore_book(l)

type SealResult is Data:
  SealResult{state: RSIState}

def seal_state(r: SealResult) -> RSIState:
  SealResult{s} = r
  s

# Historical account balances keep their earned capital. A successor
# starts scoring each executable from its actual admission witness.
def restart_programs(xs: +List<PaidProgram>) -> +List<PaidProgram>:
  match xs:
    case Nil{}: []
    case Con{PaidProgram{id,g,_,+base},t}: PaidProgram{id,g,base,base} <> restart_programs(t)

def successor_portfolio(p: Portfolio) -> Portfolio:
  match p:
    case Scales{cells,ps,audit}: Scales{cells,restart_programs(ps),audit}
    case Regions{cells,ps}: Regions{cells,restart_programs(ps)}
    case old: old

def successor_context(c: Session) -> Session:
  Session{Context{a,+p,cap,ex},_,h,m,_} = c
  Session{Context{a,successor_portfolio(p),cap,experts_seal(ex)},Listening{},h,m,resume_traces(p,[])}

def certified_epoch(xs: +List<PaidProgram>,+next: U32,+fallback: M.Epoch) -> M.Epoch:
  match xs:
    case Nil{}: fallback
    case Con{PaidProgram{id,_,_,base},t}:
      D.branch(M.Epoch,U32.is_eq(U32.inc(id),next),u => base,u => certified_epoch(t,next,fallback))

def promotion_epoch(p: Portfolio,id: U32,fallback: M.Epoch) -> M.Epoch:
  match p:
    case Scales{_,ps,_}: certified_epoch(ps,id,fallback)
    case Regions{_,ps}: certified_epoch(ps,id,fallback)
    case _: fallback

def inherited_epoch(s: M.Search) -> M.Epoch:
  M.Search{_,_,_,_,e} = s
  e

# A seal retires all balances to treasury. Explicitly re-endow each live
# account with its previous balance, including earlier admitted programs.
def promote_accounts(xs: +List<E.Account>,e: E.EconomyState) -> E.EconomyState:
  match xs:
    case Nil{}: e
    case Con{E.Account{id,n},t}: promote_accounts(t,E.endow_specialist(e,id,n))

def transferred(prior: E.EconomyState,e: E.EconomyState) -> E.EconomyState:
  E.EconomyState{_,_,_,a,_,_,_} = prior
  promote_accounts(a,e)

# An unfinished trial belongs to the sealed predecessor. Its next-slot
# stake returns to treasury so a successor can fund its own trial.
def promotable_market(+m: M.Market,p: M.Pending) -> E.EconomyState:
  match p:
    case M.Validating{_,_}: M.funds(M.release_trial(m))
    case _: M.funds(m)

def promoted(old: M.Learner,l: M.Learner,profile: Portfolio) -> M.Learner:
  M.Learner{market,_,alphabet,_,previous,pending,_,_,_} = old
  M.Learner{M.Market{i,+slot,domain,g,e},id,a,f,_,p,last,c,h} = l
  M.Learner{M.Market{i,slot,domain,g,transferred(promotable_market(market,pending),e)},id,alphabet,f,M.Search{None{},None{},0,None{},promotion_epoch(profile,slot,inherited_epoch(previous))},p,last,c,h}

def install_successor(book: L.Ledger,old: M.Learner,profile: Portfolio) -> L.Ledger:
  L.Ledger{p,+s} = book
  L.Ledger{p,replace(s,core(s),promoted(old,learner(s),profile))}

def seal_stage(+state: RSIState) -> SealResult:
  +s = live(state)
  SealResult{RSIState{install_successor(L.seal(persisted(state),s),learner(s),portfolio(session(state))),successor_context(session(state))}}

def locate(xs: +List<L.SealedStage>,+i: Nat) -> L.Reply(RSIState):
  match xs:
    case Nil{}: Fail{L.OutOfOrder{}}
    case Con{L.SealedStage{+id,g,p,l,d,m,c},+t}:
      D.branch(L.Reply(RSIState),Nat.is_eq(i,id),u => restored_hydrated(historical_with_prefix(t,L.SealedStage{id,g,p,l,d,m,c})),u => locate(t,i))

def eval_sealed_snapshot(+state: RSIState,stage_idx: Nat,bytes: S.Bytes) -> L.Reply(EvalResult):
  do Result<&2,&2,L.JournalFault,EvalResult>:
    s : RSIState <- locate(sealed_prefix(state),stage_idx)
    return eval_bpb(s,bytes)

def unopened(l: M.Learner) -> Bool:
  match l:
    case M.Learner{M.Market{stage,slot,_,_,_},0,_,_,_,M.Vacant{},None{},0,_}: U32.is_zero(slot) || U32.is_ne(stage,0)
    case _: False{}

# A fresh declared port pair starts with its literal comparator. Keep the
# next unallocated account and the established opaque symbol convention.
def fresh_comparator(prior: M.Learner,proposal: M.Learner) -> M.Learner:
  M.Learner{M.Market{_,next,_,_,_},_,alphabet,_,_,_,_,_,_} = prior
  M.Learner{M.Market{stage,_,c,g,e},ticket,_,f,search,p,last,cursor,h} = proposal
  M.Learner{M.Market{stage,next,c,g,e},ticket,alphabet,f,search,p,last,cursor,h}

def accept_schema(proposal: +Maybe<M.Learner>,+s: RSIState) -> L.Reply(RSIState):
  match proposal:
    case None{}: Fail{L.Malformed{}}
    case Some{l}:
      +v = live(s)
      Done{RSIState{L.teach_live(ledger(s),replace(v,core(v),fresh_comparator(learner(v),l))),session(s)}}

def declare_ports(+state: RSIState,domain: D.Ty,codomain: D.Ty) -> L.Reply(RSIState):
  +v = live(state)
  D.branch(L.Reply(RSIState),unopened(learner(v)),u => accept_schema(M.cold(U32.from_nat(L.stage_id(v)),domain,codomain,funds(v)),state),
    u => Fail{L.OutOfOrder{}})

def executable(l: M.Learner) -> D.DAG:
  M.Learner{M.Market{_,_,_,g,_},_,_,_,_,_,_,_,_} = l
  g

def active_root(s: L.LiveStage,anchor: S.Bytes,+g: D.DAG) -> P.Root:
  L.LiveStage{_,_,_,_,L.Model{_,revision,_},_} = s
  P.Root{P.Revision{anchor,P.root_digest(g),revision},g}

def anchor(c: Session,b: H.HQBank) -> +List<P.HQLabel>:
  Session{_,+r,_,m,_} = c
  readout = H.feature_vector(H.PredictionEnergy{},Result.default(&2,&2,H.Cut,H.Features,routing(m,b,r),H.readout_features(H.zero_readout())))
  [P.HQLabel{[],readout}]

# The address is a binary path with the leading one omitted (zero is the
# root). Open nodes retain their absolute paths in the mounted revision.
def path(fuel: Nat,+address: Nat,+acc: D.Bits) -> D.Bits:
  match fuel:
    case 0n: acc
    case 1n+k: D.branch(D.Bits,Nat.is_eq(address,0n),u => acc,u =>
      path(k,Nat.div(Nat.sub(address,1n),2n),Nat.is_eq(Nat.mod(address,2n),0n) <> acc))

def cone_at(+g: Result<&2,&2,P.MediaCut,D.DAG>,+p: D.Bits,+root: P.Root,+roles: +List<P.Role>,+labels: +List<P.HQLabel>,+budget: Nat) -> P.Cone:
  +policy = {P.ViewPolicy{budget,roles,labels} : P.ViewPolicy}
  D.branch(P.Cone,Result.is_done(&2,&2,P.MediaCut,D.DAG,g),
    u => P.walk_cone(budget,[P.Visit{List.reverse(&2,Bool,p),Result.default(&2,&2,P.MediaCut,D.DAG,g,D.Top0{M.grade(),D.One{}})}],root,roles,labels,[],[],policy),
    u => P.Cone{[],P.EditState{root,[],policy}})


def rows(+p: D.Bits,+root: P.Root,+roles: +List<P.Role>,labels: +List<P.HQLabel>,budget: Nat) -> P.Cone:
  P.Root{r,+g} = root
  focus = P.descend(p,g,[])
  subtree = P.read_focus(focus)
  cone_at(subtree,p,P.Root{r,g},roles,labels,budget)

def literal_roles(left: Nat,pending: +List<P.Visit>,acc: +List<P.Role>) -> +List<P.Role>:
  match left pending:
    case 0n _: acc
    case _ Nil{}: acc
    case 1n+k Con{P.Visit{p,D.Top0{_,D.Literal{_}}},t}:
      literal_roles(k,t,P.Role{List.reverse(&2,Bool,p),0,P.LiteralInput{}} <> acc)
    case 1n+k Con{P.Visit{p,g},t}: literal_roles(k,P.children(g,p,t),acc)

def decompile_cone(+state: RSIState,budget: Nat,address: Nat) -> P.Cone:
  +s = live(state)
  +graph = executable(learner(s))
  root = active_root(s,digest(s,session(state)),graph)
  offered = literal_roles(64n,[P.Visit{[],graph}],[])
  rows(path(48n,address,[]),root,offered,anchor(session(state),bank(s)),Nat.min(budget,64n))

def edit_view(+s: RSIState) -> P.EditState:
  P.view_state(decompile_cone(s,64n,0n))

type TurnResult is Data:
  Bottom{state: RSIState}
  Applied{state: RSIState,patch: P.Request}

def cancel_validation(p: M.Pending,m: M.Market) -> M.Market:
  match p:
    case M.Validating{_,_}: M.release_trial(m)
    case _: m

def edited_market(m: M.Market,g: D.DAG) -> M.Market:
  M.Market{i,id,c,_,e} = m
  M.Market{i,id,c,g,e}

def edited(l: M.Learner,g: D.DAG) -> M.Learner:
  M.Learner{m,ticket,a,_,_,p,_,cursor,h} = l
  M.Learner{edited_market(cancel_validation(p,m),g),ticket,a,M.empty_frame(),M.Search{None{},None{},0,None{},M.empty_epoch()},M.Vacant{},None{},cursor,h}

def publish_turn(t: P.Turn,+s: RSIState) -> TurnResult:
  match t:
    case P.Bottom{_}: Bottom{s}
    case P.Applied{P.EditState{P.Root{_,g},_,_},e}:
      +stage = live(s)
      after = replace(stage,core(stage),edited(learner(stage),g))
      Applied{RSIState{L.teach_live(ledger(s),after),session(s)},e}

def apply_edit_hole(+state: RSIState,hole_cmd: P.Request) -> TurnResult:
  publish_turn(P.turn(edit_view(state),hole_cmd),state)

# Dispatch returns a reservation and materialized work. The timing port
# separately supplies the measured start/end and the completed job identity.
def device_market(s: L.Components) -> R.DeviceMarket:
  L.Components{_,_,_,_,m,_,_,_,_,_} = s
  m

def with_devices(c: L.Components,m: R.DeviceMarket) -> L.Components:
  L.Components{b,gs,ss,cs,_,r,k,e,v,p} = c
  L.Components{b,gs,ss,cs,m,r,k,e,v,p}

def vector(q: H.HQ) -> H.F32HQ:
  H.HQ{w,x,y,z} = q
  H.F32HQ{P.rat_float(w),P.rat_float(x),P.rat_float(y),P.rat_float(z)}

def tile_input(depth: Nat,+q: H.F32HQ) -> H.Tiles:
  match depth:
    case 0n: H.Lane{H.F32HQ{0.0,0.0,0.0,0.0},H.Offer{H.F32HQ{1.0,0.0,0.0,0.0},q,1.0,True{},H.Finished{}}}
    case 1n++d: H.Fork{tile_input(d,q),tile_input(d,q)}

def tile_job(job: Nat & H.Tiles) -> H.Tiles:
  (depth,input) = job
  H.tile_step_tree(depth,input)

type TileDispatchResult is Data:
  Dispatched{state: RSIState,route: R.RouteDecision,output: H.Tiles}
  TileCut{state: RSIState}

def tile_result(s: RSIState,d: R.RouteDecision,t: Maybe<H.Tiles>) -> TileDispatchResult:
  match t:
    case Some{x}: Dispatched{s,d,x}
    case None{}: TileCut{s}

def fast_lane(r: H.Ambient) -> H.HQ:
  H.Rates{x,_,_,_} = r
  x

def ambient_tile(m: HQMode,b: H.HQBank) -> H.F32HQ:
  match m b:
    case ZeroHQ{} _: vector(H.hq_zero())
    case _ H.Bank{roles,_,_}: vector(fast_lane(H.ambient_at(H.path_bits(6n,0),roles)))

def reserve_supplier(s: R.Supplier,tick: Nat) -> R.Supplier:
  R.Supplier{_,p,ok} = s
  R.Supplier{tick,p,ok}

def reserved_market(d: R.RouteDecision,m: R.DeviceMarket) -> R.DeviceMarket:
  match d m:
    case R.TieCPU{t} R.DeviceMarket{sh,c,g}: R.DeviceMarket{sh,reserve_supplier(c,t),g}
    case R.StrictSpillCPU{t} R.DeviceMarket{sh,c,g}: R.DeviceMarket{sh,reserve_supplier(c,t),g}
    case R.SelectGPU{t} R.DeviceMarket{sh,c,g}: R.DeviceMarket{sh,c,reserve_supplier(g,t)}
    case R.NoSupplierCut{} old: old

def set_market(+s: RSIState,m: R.DeviceMarket) -> RSIState:
  +v = live(s)
  after = replace(v,with_devices(core(v),m),learner(v))
  RSIState{L.observe_live(ledger(s),after),session(s)}

def tile_bid(+m: R.DeviceMarket,now: Nat,+depth: Nat,+s: RSIState) -> TileDispatchResult:
  R.DeviceMarket{R.ShapeClass{_,sh,_},cpu,gpu} = m
  +d = R.route(now,cpu,gpu)
  D.branch(TileDispatchResult,Nat.is_le(depth,8n) && (U32.is_eq(U32.from_nat(depth),sh) && Maybe.is_some(&2,Nat,R.chosen_bid(d))),
    u => tile_result(set_market(s,reserved_market(d,m)),d,
      R.dispatch(~(Nat & H.Tiles),~H.Tiles,~tile_job,d,(depth,tile_input(depth,ambient_tile(mode_of(session(s)),bank(live(s))))))),
    u => TileCut{s})

def dispatch_hq_tile(+state: RSIState,now_tick: Nat,depth: Nat) -> TileDispatchResult:
  tile_bid(device_market(core(live(state))),now_tick,depth,state)

def completed_device(r: R.Completion & R.CompletionHistory,+s: RSIState,c: Session) -> RSIState:
  match r c:
    case Tuple{R.Recorded{m},h} Session{a,role,_,mode,t}:
      +v = live(s)
      next = replace(v,with_devices(core(v),m),learner(v))
      RSIState{L.observe_live(ledger(s),next),Session{a,role,h,mode,t}}
    case _ _: s

def completion_history(c: Session) -> R.CompletionHistory:
  Session{_,_,h,_,_} = c
  h

def record_tile_completion(+s: RSIState,d: R.Device,job: Nat,start: Nat,end: Nat) -> RSIState:
  c = session(s)
  completed_device(R.record_job_completion(device_market(core(live(s))),completion_history(c),d,job,start,end),s,session(s))


# Only this explicit execution port grants a successor. Ordinary prediction
# runs with the MDL environment, which has no stage grant.
type Measurement is Data:
  Measurement{start: Nat,end: Nat}

def calibrated_supplier(measurement: +Maybe<Measurement>) -> R.Supplier:
  match measurement:
    case None{}: R.Supplier{0n,0n,False{}}
    case Some{Measurement{+a,+b}}:
      R.supplier(b,Nat.sub(b,a),Nat.is_le(a,b) && Nat.is_lt(b,R.max_tick()))

def clear_history(c: Session) -> Session:
  Session{a,r,_,m,t} = c
  Session{a,r,R.History{None{},None{}},m,t}

def reset_history(+s: RSIState) -> RSIState:
  RSIState{ledger(s),clear_history(session(s))}

def calibrate_hq_tile(+s: RSIState,+depth: Nat,cpu: +Maybe<Measurement>,gpu: +Maybe<Measurement>) -> L.Reply(RSIState):
  +c = calibrated_supplier(cpu)
  +g = calibrated_supplier(gpu)
  ok = Nat.is_le(depth,8n) && Maybe.is_some(&2,Nat,R.chosen_bid(R.route(0n,c,g)))
  shape = {R.ShapeClass{0,U32.from_nat(depth),U32.from_nat(Nat.mul(16n,R.power_of_two(Nat.min(depth,8n))))} : R.ShapeClass}
  D.branch(L.Reply(RSIState),ok,u => Done{reset_history(set_market(s,R.DeviceMarket{shape,c,g}))},u => Fail{L.Malformed{}})

def granted_env(env: D.Env,+source: Nat,envelope: Nat) -> D.Env:
  D.Env{ports,_} = env
  D.Env{ports,[D.Successor{source,1n+source,envelope}]}

type ProgramResult is Data:
  Returned{state: RSIState,value: D.Value,bill: Nat}
  ProgramCut{state: RSIState,fault: D.Fault,bill: Nat}

def accept_receipt(+s: RSIState,receipt: D.StageSealResult,+envelope: Nat) -> L.Reply(RSIState):
  D.Sealed{D.Snapshot{source,_,_,_,_,_},target,offered} = receipt
  +current = L.stage_id(live(s))
  D.branch(L.Reply(RSIState),Nat.is_eq(source,current) && (Nat.is_eq(target,1n+current) && Nat.is_eq(offered,envelope)),
    u => Done{seal_state(seal_stage(s))},u => Fail{L.OutOfOrder{}})

def commit_seals(t: D.SealTrace,s: RSIState,+envelope: Nat) -> L.Reply(RSIState):
  match t:
    case D.SingleSeal{r}: accept_receipt(s,r,envelope)
    case D.InOrder{a,b}:
      do Result<&2,&2,L.JournalFault,RSIState>:
        next : RSIState <- commit_seals(a,s,envelope)
        commit_seals(b,next,envelope)

def finish_program(r: L.Reply(RSIState),before: RSIState,v: D.Value,bill: Nat) -> ProgramResult:
  match r:
    case Done{s}: Returned{s,v,bill}
    case Fail{_}: ProgramCut{before,D.InvalidGraph{},bill}

def program_result(work: D.Work,+s: RSIState,envelope: Nat) -> ProgramResult:
  match work:
    case D.Meter{D.Ok{x,n},_}: Returned{s,x,1n+n}
    case D.Meter{D.Cut{fault,n},_}: ProgramCut{s,fault,1n+n}
    case D.Transition{trace,D.Ok{x,n},_}: finish_program(commit_seals(trace,s,envelope),s,x,1n+n)
    case D.Transition{trace,D.Cut{fault,n},_}: ProgramCut{s,D.StageFailure{trace,fault},1n+n}

def execute_live_program(+state: RSIState,fuel: Nat,input: D.Value,+successor_envelope: Nat) -> ProgramResult:
  +v = live(state)
  env = granted_env(M.environment(),L.stage_id(v),successor_envelope)
  program_result(D.request(fuel,env,input,executable(learner(v))),state,successor_envelope)

