import Base
import ./hq.bend as H
import ./dag.bend as D
import ./economy.bend as E
import ./router.bend as R
import ./sha256.bend as S

def Bytes() -> Data:
  S.Bytes()

type Specialist is Data:
  Specialist{account: U32, root: Nat, continuation: Nat}

type Candidate is Data:
  Candidate{root: Nat, owner: U32, remaining: Nat, evidence: Nat, billed_work: Nat}

# The HQ bank owns the semantic routing tree. Specialist and candidate roots
# are indices in the ordered table of canonical production DAGs.
type Model is Data:
  Model{bank: H.HQBank, table: +List<D.DAG>, pool: +List<Specialist>, frontier: +List<Candidate>,
        market: R.DeviceMarket, rng: U32, coder: U32, evaluator: U32, codec: U32, publication: Nat}

type LiveStage is Data:
  LiveStage{stage_id: Nat, generation: Nat, parent_digest: Bytes, law_digest: Bytes, model: Model, economy: E.EconomyState}

# Balances in a historical report cannot be passed to economy settlement.
type HistoricalCapital is Data:
  HistoricalCapital{initial: Nat, treasury_before: Nat, escrow_before: Nat, accounts_before: +List<E.Account>, retired_total: Nat, next_ticket: U32,
                   pending_before: E.Pending, receipt_before: E.Receipt}

type SealedStage is Data:
  SealedStage{stage_id: Nat, generation: Nat, parent_digest: Bytes, law_digest: Bytes, stage_digest: Bytes, model: Model, capital: HistoricalCapital}

# Newest seal first. Cons adds one immutable node and shares the whole tail.
type Ledger is Data:
  Ledger{sealed: +List<SealedStage>, live: LiveStage}

def sealed_prefix(book: Ledger) -> +List<SealedStage>:
  Ledger{p,_} = book
  p

def live_stage(book: Ledger) -> LiveStage:
  Ledger{_,s} = book
  s

def stage_id(s: LiveStage) -> Nat:
  LiveStage{i,_,_,_,_,_} = s
  i

def replace_live(old: LiveStage,next: LiveStage) -> LiveStage:
  LiveStage{i,g,p,l,_,_} = old
  LiveStage{_,_,_,_,m,e} = next
  LiveStage{i,1n+g,p,l,m,e}

def observe_live(book: Ledger,next: LiveStage) -> Ledger:
  Ledger{p,old} = book
  Ledger{p,replace_live(old,next)}

def teach_live(book: Ledger,next: LiveStage) -> Ledger:
  observe_live(book,next)

type LiveStep is Data:
  Observe{next: LiveStage}
  Teach{next: LiveStage}
  Failed{reason: H.Cut}

def transition(event: LiveStep,book: Ledger) -> Ledger:
  match event:
    case Observe{s}: observe_live(book,s)
    case Teach{s}: teach_live(book,s)
    case Failed{_}: book

def fold_live(events: +List<LiveStep>,book: Ledger) -> Ledger:
  match events:
    case Nil{}: book
    case Con{e,t}: fold_live(t,transition(e,book))

type Parsed<-A: Data> is Data:
  Invalid{}
  Field{value: A, tail: Bytes}

def Read(-A: Data) -> Type:
  Bytes -> Parsed<A>

def Read.pure(-A: Data,x: A) -> Read(A):
  b => Field{x,b}

def Read.next(-A: Data,-B: Data,p: Parsed<A>,k: A -> Read(B)) -> Parsed<B>:
  match p:
    case Invalid{}: Invalid{}
    case Field{x,t}: k(x)(t)

def Read.bind(-A: Data,-B: Data,p: Read(A),k: A -> Read(B)) -> Read(B):
  b => Read.next(A,B,p(b),k)

def reject(-A: Data) -> Read(A):
  b => Invalid{}

def guard(-A: Data,valid: Bool,value: A) -> Read(A):
  match valid:
    case False{}: reject(A)
    case True{}: Read.pure(A,value)

def read_tag(b: Bytes) -> Parsed<Nat>:
  match b:
    case Nil{}: Invalid{}
    case Con{x,t}: Field{U32.to_nat(x),t}

def read_u32(b: Bytes) -> Parsed<U32>:
  match b:
    case Con{a,Con{c,Con{d,Con{e,t}}}}: Field{S.pack(a,c,d,e),t}
    case _: Invalid{}

# Bijective binary digits, least significant first, terminated by zero.
def put_digits(v: D.UInt,t: Bytes) -> Bytes:
  match v:
    case D.End{}: 0 <> t
    case D.LowZero{x}: 1 <> put_digits(x,t)
    case D.LowOne{x}: 2 <> put_digits(x,t)

def put_nat(n: Nat,t: Bytes) -> Bytes:
  put_digits(D.operand(n),t)

def read_digits(b: Bytes) -> Parsed<D.UInt>:
  match b:
    case Con{0,t}: Field{D.End{},t}
    case Con{1,t}: Read.next(D.UInt,D.UInt,read_digits(t),x => Read.pure(D.UInt,D.LowZero{x}))
    case Con{2,t}: Read.next(D.UInt,D.UInt,read_digits(t),x => Read.pure(D.UInt,D.LowOne{x}))
    case _: Invalid{}

def read_nat() -> Read(Nat):
  Read.bind(D.UInt,Nat,read_digits,x => Read.pure(Nat,D.uint_nat(x)))

def put_bool(x: Bool,t: Bytes) -> Bytes:
  Bool.to_u32(x) <> t

def read_bool(b: Bytes) -> Parsed<Bool>:
  match b:
    case Con{0,t}: Field{False{},t}
    case Con{1,t}: Field{True{},t}
    case _: Invalid{}

def put_list(~A: Data,~put: A -> Bytes -> Bytes,xs: +List<A>,t: Bytes) -> Bytes:
  match xs:
    case Nil{}: 0 <> t
    case Con{x,r}: 1 <> put(x,put_list(~A,~put,r,t))

def list_arm(-A: Data,item: Read(A),rest: Read(+List<A>),tag: Nat) -> Read(+List<A>):
  match tag:
    case 0n: Read.pure(+List<A>,[])
    case 1n:
      do Read<+List<A>>:
        h : A <- item
        t : +List<A> <- rest
        return h <> t
    case _: reject(+List<A>)

def read_list(~A: Data,~item: Nat -> Read(A),fuel: Nat,+depth: Nat) -> Read(+List<A>):
  match fuel:
    case 0n: reject(+List<A>)
    case 1n+f: Read.bind(Nat,+List<A>,read_tag,list_arm(A,item(depth),b => read_list(~A,~item,f,depth)(b)))

def put_octet(w: Word(8n),t: Bytes) -> Bytes:
  S.widen8(w) <> t

def read_octet(b: Bytes) -> Parsed<Word(8n)>:
  match b:
    case Nil{}: Invalid{}
    case Con{x,t}: Field{S.narrow8(x),t}

def put_dag(g: D.DAG,t: Bytes) -> Bytes:
  put_list(~Word(8n),~put_octet,D.print_bytes(g),t)

def graph_result(r: Result<&2,&2,Unit,D.DAG>) -> Read(D.DAG):
  match r:
    case Fail{_}: reject(D.DAG)
    case Done{g}: Read.pure(D.DAG,g)

def read_dag(+f: Nat) -> Read(D.DAG):
  Read.bind(D.Bytes(),D.DAG,read_list(~Word(8n),~(d => read_octet),f,f),b => graph_result(D.parse_bytes(b)))

def put_mag(v: H.Mag,t: Bytes) -> Bytes:
  match v:
    case H.End{}: 0 <> t
    case H.Bit{low,high}: 1 <> put_bool(low,put_mag(high,t))

def mag_tag(+f: Nat,self1: Read(H.Mag),tag: Nat) -> Read(H.Mag):
  match tag:
    case 0n:
      Read.pure(H.Mag,H.End{})
    case 1n:
      do Read<H.Mag>:
        low : Bool <- read_bool
        high : H.Mag <- self1
        return H.Bit{low,high}
    case _: reject(H.Mag)

def read_mag(+fuel: Nat) -> Read(H.Mag):
  match fuel:
    case 0n: reject(H.Mag)
    case 1n+f: Read.bind(Nat,H.Mag,read_tag,mag_tag(f,b => read_mag(f)(b)))

def put_rat(v: H.Rat,t: Bytes) -> Bytes:
  match v:
    case H.Frac{sign,numerator,denominator}: 0 <> put_bool(sign,put_mag(numerator,put_mag(denominator,t)))
    case H.Invalid{_}: 255 <> t

def rat_tag(+f: Nat,tag: Nat) -> Read(H.Rat):
  match tag:
    case 0n:
      do Read<H.Rat>:
        sign : Bool <- read_bool
        numerator : H.Mag <- read_mag(f)
        denominator : H.Mag <- read_mag(f)
        Read.bind(H.Rat,H.Rat,Read.pure(H.Rat,H.Frac{sign,numerator,denominator}),+q => guard(H.Rat,H.valid_rat(H.rat_admit(q)),q))
    case _: reject(H.Rat)

def read_rat(+fuel: Nat) -> Read(H.Rat):
  Read.bind(Nat,H.Rat,read_tag,rat_tag(fuel))

def put_hq(v: H.HQ,t: Bytes) -> Bytes:
  match v:
    case H.HQ{w,x,y,z}: put_rat(w,put_rat(x,put_rat(y,put_rat(z,t))))

def read_hq(+f: Nat) -> Read(H.HQ):
  do Read<H.HQ>:
    w : H.Rat <- read_rat(f)
    x : H.Rat <- read_rat(f)
    y : H.Rat <- read_rat(f)
    z : H.Rat <- read_rat(f)
    return H.HQ{w,x,y,z}

def put_ambient(v: H.Ambient,t: Bytes) -> Bytes:
  match v:
    case H.Rates{immediate,half,sixteenth,slow}: put_hq(immediate,put_hq(half,put_hq(sixteenth,put_hq(slow,t))))

def read_ambient(+f: Nat) -> Read(H.Ambient):
  do Read<H.Ambient>:
    immediate : H.HQ <- read_hq(f)
    half : H.HQ <- read_hq(f)
    sixteenth : H.HQ <- read_hq(f)
    slow : H.HQ <- read_hq(f)
    return H.Rates{immediate,half,sixteenth,slow}

def put_lanes(v: H.Lanes,t: Bytes) -> Bytes:
  match v:
    case H.NoLanes{}: 0 <> t
    case H.DataLane{cell,rest}: 1 <> put_hq(cell,put_lanes(rest,t))

def lanes_tag(+f: Nat,self1: Read(H.Lanes),tag: Nat) -> Read(H.Lanes):
  match tag:
    case 0n:
      Read.pure(H.Lanes,H.NoLanes{})
    case 1n:
      do Read<H.Lanes>:
        cell : H.HQ <- read_hq(f)
        rest : H.Lanes <- self1
        return H.DataLane{cell,rest}
    case _: reject(H.Lanes)

def read_lanes(+fuel: Nat) -> Read(H.Lanes):
  match fuel:
    case 0n: reject(H.Lanes)
    case 1n+f: Read.bind(Nat,H.Lanes,read_tag,lanes_tag(f,b => read_lanes(f)(b)))

def put_slot(v: H.Slot,t: Bytes) -> Bytes:
  match v:
    case H.Vacant{generation}: 0 <> S.be32(generation,t)
    case H.Resident{owner,generation,length,key,lanes}: 1 <> S.be32(owner,S.be32(generation,S.be32(length,put_hq(key,put_lanes(lanes,t)))))

def slot_tag(+f: Nat,tag: Nat) -> Read(H.Slot):
  match tag:
    case 0n:
      do Read<H.Slot>:
        generation : U32 <- read_u32
        return H.Vacant{generation}
    case 1n:
      do Read<H.Slot>:
        owner : U32 <- read_u32
        generation : U32 <- read_u32
        length : U32 <- read_u32
        key : H.HQ <- read_hq(f)
        lanes : H.Lanes <- read_lanes(f)
        return H.Resident{owner,generation,length,key,lanes}
    case _: reject(H.Slot)

def read_slot(+fuel: Nat) -> Read(H.Slot):
  Read.bind(Nat,H.Slot,read_tag,slot_tag(fuel))

def put_roles(v: H.Pool<H.Ambient>,t: Bytes) -> Bytes:
  match v:
    case H.Unused{}: 0 <> t
    case H.Tip{value}: 1 <> put_ambient(value,t)
    case H.Branch{left,right}: 2 <> put_roles(left,put_roles(right,t))

def roles_tag(+f: Nat,self0: Read(H.Pool<H.Ambient>),self1: Read(H.Pool<H.Ambient>),tag: Nat) -> Read(H.Pool<H.Ambient>):
  match tag:
    case 0n:
      Read.pure(H.Pool<H.Ambient>,H.Unused{})
    case 1n:
      do Read<H.Pool<H.Ambient>>:
        value : H.Ambient <- read_ambient(f)
        return H.Tip{value}
    case 2n:
      do Read<H.Pool<H.Ambient>>:
        left : H.Pool<H.Ambient> <- self0
        right : H.Pool<H.Ambient> <- self1
        return H.Branch{left,right}
    case _: reject(H.Pool<H.Ambient>)

def read_roles(+fuel: Nat) -> Read(H.Pool<H.Ambient>):
  match fuel:
    case 0n: reject(H.Pool<H.Ambient>)
    case 1n+f: Read.bind(Nat,H.Pool<H.Ambient>,read_tag,roles_tag(f,b => read_roles(f)(b),b => read_roles(f)(b)))

def put_slots(v: H.Pool<H.Slot>,t: Bytes) -> Bytes:
  match v:
    case H.Unused{}: 0 <> t
    case H.Tip{value}: 1 <> put_slot(value,t)
    case H.Branch{left,right}: 2 <> put_slots(left,put_slots(right,t))

def slots_tag(+f: Nat,self0: Read(H.Pool<H.Slot>),self1: Read(H.Pool<H.Slot>),tag: Nat) -> Read(H.Pool<H.Slot>):
  match tag:
    case 0n:
      Read.pure(H.Pool<H.Slot>,H.Unused{})
    case 1n:
      do Read<H.Pool<H.Slot>>:
        value : H.Slot <- read_slot(f)
        return H.Tip{value}
    case 2n:
      do Read<H.Pool<H.Slot>>:
        left : H.Pool<H.Slot> <- self0
        right : H.Pool<H.Slot> <- self1
        return H.Branch{left,right}
    case _: reject(H.Pool<H.Slot>)

def read_slots(+fuel: Nat) -> Read(H.Pool<H.Slot>):
  match fuel:
    case 0n: reject(H.Pool<H.Slot>)
    case 1n+f: Read.bind(Nat,H.Pool<H.Slot>,read_tag,slots_tag(f,b => read_slots(f)(b),b => read_slots(f)(b)))

def put_group(v: H.FeatureGroup,t: Bytes) -> Bytes:
  match v:
    case H.PredictionEnergy{}: 0 <> t
    case H.ResidualEnergy{}: 1 <> t
    case H.SurpriseDot{}: 2 <> t
    case H.PredictionBinding{}: 3 <> t
    case H.ResidualBinding{}: 4 <> t
    case H.BindingEnergy{}: 5 <> t

def group_tag(+f: Nat,tag: Nat) -> Read(H.FeatureGroup):
  match tag:
    case 0n:
      Read.pure(H.FeatureGroup,H.PredictionEnergy{})
    case 1n:
      Read.pure(H.FeatureGroup,H.ResidualEnergy{})
    case 2n:
      Read.pure(H.FeatureGroup,H.SurpriseDot{})
    case 3n:
      Read.pure(H.FeatureGroup,H.PredictionBinding{})
    case 4n:
      Read.pure(H.FeatureGroup,H.ResidualBinding{})
    case 5n:
      Read.pure(H.FeatureGroup,H.BindingEnergy{})
    case _: reject(H.FeatureGroup)

def read_group(+fuel: Nat) -> Read(H.FeatureGroup):
  Read.bind(Nat,H.FeatureGroup,read_tag,group_tag(fuel))

def put_ports(v: H.Ports,t: Bytes) -> Bytes:
  match v:
    case H.NoPorts{}: 0 <> t
    case H.OnePort{a}: 1 <> S.be32(a,t)
    case H.TwoPorts{a,b}: 2 <> S.be32(a,S.be32(b,t))
    case H.ThreePorts{a,b,c}: 3 <> S.be32(a,S.be32(b,S.be32(c,t)))
    case H.FourPorts{a,b,c,d}: 4 <> S.be32(a,S.be32(b,S.be32(c,S.be32(d,t))))

def ports_tag(+f: Nat,tag: Nat) -> Read(H.Ports):
  match tag:
    case 0n:
      Read.pure(H.Ports,H.NoPorts{})
    case 1n:
      do Read<H.Ports>:
        a : U32 <- read_u32
        return H.OnePort{a}
    case 2n:
      do Read<H.Ports>:
        a : U32 <- read_u32
        b : U32 <- read_u32
        return H.TwoPorts{a,b}
    case 3n:
      do Read<H.Ports>:
        a : U32 <- read_u32
        b : U32 <- read_u32
        c : U32 <- read_u32
        return H.ThreePorts{a,b,c}
    case 4n:
      do Read<H.Ports>:
        a : U32 <- read_u32
        b : U32 <- read_u32
        c : U32 <- read_u32
        d : U32 <- read_u32
        return H.FourPorts{a,b,c,d}
    case _: reject(H.Ports)

def read_ports(+fuel: Nat) -> Read(H.Ports):
  Read.bind(Nat,H.Ports,read_tag,ports_tag(fuel))

def put_tree(v: H.RouteTree,t: Bytes) -> Bytes:
  match v:
    case H.Leaf{ports}: 0 <> put_ports(ports,t)
    case H.Test{group,weights,threshold,below,above}: 1 <> put_group(group,put_hq(weights,put_rat(threshold,put_tree(below,put_tree(above,t)))))

def tree_tag(+f: Nat,self3: Read(H.RouteTree),self4: Read(H.RouteTree),tag: Nat) -> Read(H.RouteTree):
  match tag:
    case 0n:
      do Read<H.RouteTree>:
        ports : H.Ports <- read_ports(f)
        return H.Leaf{ports}
    case 1n:
      do Read<H.RouteTree>:
        group : H.FeatureGroup <- read_group(f)
        weights : H.HQ <- read_hq(f)
        threshold : H.Rat <- read_rat(f)
        below : H.RouteTree <- self3
        above : H.RouteTree <- self4
        return H.Test{group,weights,threshold,below,above}
    case _: reject(H.RouteTree)

def read_tree(+fuel: Nat) -> Read(H.RouteTree):
  match fuel:
    case 0n: reject(H.RouteTree)
    case 1n+f: Read.bind(Nat,H.RouteTree,read_tag,tree_tag(f,b => read_tree(f)(b),b => read_tree(f)(b)))

def put_bank(v: H.HQBank,t: Bytes) -> Bytes:
  match v:
    case H.Bank{roles,slots,tree}: put_roles(roles,put_slots(slots,put_tree(tree,t)))

def read_bank(+f: Nat) -> Read(H.HQBank):
  do Read<H.HQBank>:
    roles : H.Pool<H.Ambient> <- read_roles(f)
    slots : H.Pool<H.Slot> <- read_slots(f)
    tree : H.RouteTree <- read_tree(f)
    return H.Bank{roles,slots,tree}

def put_supplier(v: R.Supplier,t: Bytes) -> Bytes:
  match v:
    case R.Supplier{available,service,eligible}: put_nat(available,put_nat(service,put_bool(eligible,t)))

def read_supplier(+f: Nat) -> Read(R.Supplier):
  do Read<R.Supplier>:
    available : Nat <- read_nat()
    service : Nat <- read_nat()
    eligible : Bool <- read_bool
    return R.Supplier{available,service,eligible}

def put_shape(v: R.ShapeClass,t: Bytes) -> Bytes:
  match v:
    case R.ShapeClass{kernel,depth,span}: S.be32(kernel,S.be32(depth,S.be32(span,t)))

def read_shape(+f: Nat) -> Read(R.ShapeClass):
  do Read<R.ShapeClass>:
    kernel : U32 <- read_u32
    depth : U32 <- read_u32
    span : U32 <- read_u32
    return R.ShapeClass{kernel,depth,span}

def put_market(v: R.DeviceMarket,t: Bytes) -> Bytes:
  match v:
    case R.DeviceMarket{shape,cpu,gpu}: put_shape(shape,put_supplier(cpu,put_supplier(gpu,t)))

def read_market(+f: Nat) -> Read(R.DeviceMarket):
  do Read<R.DeviceMarket>:
    shape : R.ShapeClass <- read_shape(f)
    cpu : R.Supplier <- read_supplier(f)
    gpu : R.Supplier <- read_supplier(f)
    return R.DeviceMarket{shape,cpu,gpu}

def put_account(v: E.Account,t: Bytes) -> Bytes:
  match v:
    case E.Account{id,balance}: S.be32(id,put_nat(balance,t))

def read_account(+f: Nat) -> Read(E.Account):
  do Read<E.Account>:
    id : U32 <- read_u32
    balance : Nat <- read_nat()
    return E.Account{id,balance}

def put_vote_tree(v: E.VoteTree,t: Bytes) -> Bytes:
  match v:
    case E.Vacant{}: 0 <> t
    case E.Votes{total,left,right}: 1 <> S.be32(total,put_vote_tree(left,put_vote_tree(right,t)))

def vote_tree_tag(+f: Nat,self1: Read(E.VoteTree),self2: Read(E.VoteTree),tag: Nat) -> Read(E.VoteTree):
  match tag:
    case 0n:
      Read.pure(E.VoteTree,E.Vacant{})
    case 1n:
      do Read<E.VoteTree>:
        total : U32 <- read_u32
        left : E.VoteTree <- self1
        right : E.VoteTree <- self2
        return E.Votes{total,left,right}
    case _: reject(E.VoteTree)

def read_vote_tree(+fuel: Nat) -> Read(E.VoteTree):
  match fuel:
    case 0n: reject(E.VoteTree)
    case 1n+f: Read.bind(Nat,E.VoteTree,read_tag,vote_tree_tag(f,b => read_vote_tree(f)(b),b => read_vote_tree(f)(b)))

def put_forecast(v: E.Forecast,t: Bytes) -> Bytes:
  match v:
    case E.Uniform{}: 0 <> t
    case E.Sparse{units,tree}: 1 <> S.be32(units,put_vote_tree(tree,t))

def forecast_tag(+f: Nat,tag: Nat) -> Read(E.Forecast):
  match tag:
    case 0n:
      Read.pure(E.Forecast,E.Uniform{})
    case 1n:
      do Read<E.Forecast>:
        units : U32 <- read_u32
        tree : E.VoteTree <- read_vote_tree(f)
        return E.Sparse{units,tree}
    case _: reject(E.Forecast)

def read_forecast(+fuel: Nat) -> Read(E.Forecast):
  Read.bind(Nat,E.Forecast,read_tag,forecast_tag(fuel))

def put_claim(v: +Maybe<U32>,t: Bytes) -> Bytes:
  match v:
    case None{}: 0 <> t
    case Some{value}: 1 <> S.be32(value,t)

def claim_tag(+f: Nat,tag: Nat) -> Read(+Maybe<U32>):
  match tag:
    case 0n:
      Read.pure(+Maybe<U32>,None{})
    case 1n:
      do Read<+Maybe<U32>>:
        value : U32 <- read_u32
        return Some{value}
    case _: reject(+Maybe<U32>)

def read_claim(+fuel: Nat) -> Read(+Maybe<U32>):
  Read.bind(Nat,+Maybe<U32>,read_tag,claim_tag(fuel))

def put_score(v: E.Score,t: Bytes) -> Bytes:
  match v:
    case E.Nonnegative{score}: 0 <> put_nat(score,t)
    case E.Negative{deficit}: 1 <> put_nat(deficit,t)

def score_tag(+f: Nat,tag: Nat) -> Read(E.Score):
  match tag:
    case 0n:
      do Read<E.Score>:
        score : Nat <- read_nat()
        return E.Nonnegative{score}
    case 1n:
      do Read<E.Score>:
        deficit : Nat <- read_nat()
        return E.Negative{deficit}
    case _: reject(E.Score)

def read_score(+fuel: Nat) -> Read(E.Score):
  Read.bind(Nat,E.Score,read_tag,score_tag(fuel))

def put_offer(v: E.Offer,t: Bytes) -> Bytes:
  match v:
    case E.Offer{id,forecast,effect,claim,stake,rent,score}: S.be32(id,
        put_forecast(forecast,put_nat(effect,put_claim(claim,put_nat(stake,put_nat(rent,put_score(score,t)))))))

def read_offer(+f: Nat) -> Read(E.Offer):
  do Read<E.Offer>:
    id : U32 <- read_u32
    forecast : E.Forecast <- read_forecast(f)
    effect : Nat <- read_nat()
    claim : +Maybe<U32> <- read_claim(f)
    stake : Nat <- read_nat()
    rent : Nat <- read_nat()
    score : E.Score <- read_score(f)
    return E.Offer{id,forecast,effect,claim,stake,rent,score}

def put_pending(v: E.Pending,t: Bytes) -> Bytes:
  match v:
    case E.Idle{}: 0 <> t
    case E.Reserved{ticket,offer}: 1 <> S.be32(ticket,put_offer(offer,t))

def pending_tag(+f: Nat,tag: Nat) -> Read(E.Pending):
  match tag:
    case 0n:
      Read.pure(E.Pending,E.Idle{})
    case 1n:
      do Read<E.Pending>:
        ticket : U32 <- read_u32
        offer : E.Offer <- read_offer(f)
        return E.Reserved{ticket,offer}
    case _: reject(E.Pending)

def read_pending(+fuel: Nat) -> Read(E.Pending):
  Read.bind(Nat,E.Pending,read_tag,pending_tag(fuel))

def put_receipt(v: E.Receipt,t: Bytes) -> Bytes:
  match v:
    case E.MarketReady{}: 0 <> t
    case E.Abstain{}: 1 <> t
    case E.Busy{}: 2 <> t
    case E.InsufficientStake{}: 3 <> t
    case E.TicketExhausted{}: 4 <> t
    case E.Committed{ticket}: 5 <> S.be32(ticket,t)
    case E.Hit{length}: 6 <> S.be32(length,t)
    case E.ChuMinus{length}: 7 <> S.be32(length,t)
    case E.CutSettled{}: 8 <> t
    case E.Endowed{}: 9 <> t
    case E.CapacityCut{}: 10 <> t
    case E.Retired{}: 11 <> t

def receipt_tag(+f: Nat,tag: Nat) -> Read(E.Receipt):
  match tag:
    case 0n:
      Read.pure(E.Receipt,E.MarketReady{})
    case 1n:
      Read.pure(E.Receipt,E.Abstain{})
    case 2n:
      Read.pure(E.Receipt,E.Busy{})
    case 3n:
      Read.pure(E.Receipt,E.InsufficientStake{})
    case 4n:
      Read.pure(E.Receipt,E.TicketExhausted{})
    case 5n:
      do Read<E.Receipt>:
        ticket : U32 <- read_u32
        return E.Committed{ticket}
    case 6n:
      do Read<E.Receipt>:
        length : U32 <- read_u32
        return E.Hit{length}
    case 7n:
      do Read<E.Receipt>:
        length : U32 <- read_u32
        return E.ChuMinus{length}
    case 8n:
      Read.pure(E.Receipt,E.CutSettled{})
    case 9n:
      Read.pure(E.Receipt,E.Endowed{})
    case 10n:
      Read.pure(E.Receipt,E.CapacityCut{})
    case 11n:
      Read.pure(E.Receipt,E.Retired{})
    case _: reject(E.Receipt)

def read_receipt(+fuel: Nat) -> Read(E.Receipt):
  Read.bind(Nat,E.Receipt,read_tag,receipt_tag(fuel))

def put_economy(v: E.EconomyState,t: Bytes) -> Bytes:
  match v:
    case E.EconomyState{initial,treasury,escrow,accounts,next_ticket,pending,receipt}: put_nat(initial,
        put_nat(treasury,put_nat(escrow,put_list(~E.Account,~put_account,accounts,S.be32(next_ticket,put_pending(pending,put_receipt(receipt,t)))))))

def read_economy(+f: Nat) -> Read(E.EconomyState):
  do Read<E.EconomyState>:
    initial : Nat <- read_nat()
    treasury : Nat <- read_nat()
    escrow : Nat <- read_nat()
    accounts : +List<E.Account> <- read_list(~E.Account,~(d => read_account(d)),f,f)
    next_ticket : U32 <- read_u32
    pending : E.Pending <- read_pending(f)
    receipt : E.Receipt <- read_receipt(f)
    return E.EconomyState{initial,treasury,escrow,accounts,next_ticket,pending,receipt}

def put_specialist(v: Specialist,t: Bytes) -> Bytes:
  match v:
    case Specialist{account,root,continuation}: S.be32(account,put_nat(root,put_nat(continuation,t)))

def read_specialist(+f: Nat) -> Read(Specialist):
  do Read<Specialist>:
    account : U32 <- read_u32
    root : Nat <- read_nat()
    continuation : Nat <- read_nat()
    return Specialist{account,root,continuation}

def put_candidate(v: Candidate,t: Bytes) -> Bytes:
  match v:
    case Candidate{root,owner,remaining,evidence,billed_work}: put_nat(root,S.be32(owner,put_nat(remaining,put_nat(evidence,put_nat(billed_work,t)))))

def read_candidate(+f: Nat) -> Read(Candidate):
  do Read<Candidate>:
    root : Nat <- read_nat()
    owner : U32 <- read_u32
    remaining : Nat <- read_nat()
    evidence : Nat <- read_nat()
    billed_work : Nat <- read_nat()
    return Candidate{root,owner,remaining,evidence,billed_work}

def put_model(v: Model,t: Bytes) -> Bytes:
  match v:
    case Model{bank,dag_table,pool,frontier,market,rng,coder,evaluator,codec,publication}: put_bank(bank,
        put_list(~D.DAG,~put_dag,dag_table,
        put_list(~Specialist,~put_specialist,pool,
        put_list(~Candidate,~put_candidate,frontier,
        put_market(market,S.be32(rng,S.be32(coder,S.be32(evaluator,S.be32(codec,put_nat(publication,t))))))))))

def read_model(+f: Nat) -> Read(Model):
  do Read<Model>:
    bank : H.HQBank <- read_bank(f)
    dag_table : +List<D.DAG> <- read_list(~D.DAG,~(d => read_dag(d)),f,f)
    pool : +List<Specialist> <- read_list(~Specialist,~(d => read_specialist(d)),f,f)
    frontier : +List<Candidate> <- read_list(~Candidate,~(d => read_candidate(d)),f,f)
    market : R.DeviceMarket <- read_market(f)
    rng : U32 <- read_u32
    coder : U32 <- read_u32
    evaluator : U32 <- read_u32
    codec : U32 <- read_u32
    publication : Nat <- read_nat()
    return Model{bank,dag_table,pool,frontier,market,rng,coder,evaluator,codec,publication}

def put_history(v: HistoricalCapital,t: Bytes) -> Bytes:
  match v:
    case HistoricalCapital{initial,treasury,escrow,accounts,retired,next_ticket,pending,receipt}: put_nat(initial,
        put_nat(treasury,put_nat(escrow,
        put_list(~E.Account,~put_account,accounts,put_nat(retired,S.be32(next_ticket,put_pending(pending,put_receipt(receipt,t))))))))

def read_history(+f: Nat) -> Read(HistoricalCapital):
  do Read<HistoricalCapital>:
    initial : Nat <- read_nat()
    treasury : Nat <- read_nat()
    escrow : Nat <- read_nat()
    accounts : +List<E.Account> <- read_list(~E.Account,~(d => read_account(d)),f,f)
    retired : Nat <- read_nat()
    next_ticket : U32 <- read_u32
    pending : E.Pending <- read_pending(f)
    receipt : E.Receipt <- read_receipt(f)
    return HistoricalCapital{initial,treasury,escrow,accounts,retired,next_ticket,pending,receipt}

def history(before: E.EconomyState,after: E.EconomyState) -> HistoricalCapital:
  E.EconomyState{i,t,e,a,n,p,r} = before
  E.EconomyState{_,retired,_,_,_,_,_} = after
  HistoricalCapital{i,t,e,a,retired,n,p,r}

def stage_commit(i: Nat,g: Nat,p: Bytes,l: Bytes,m: Model,c: HistoricalCapital) -> Bytes:
  S.sha256_domain("NEARRSI1.stage",put_nat(i,put_nat(g,S.cat(p,S.cat(l,put_model(m,put_history(c,[])))))))

def freeze(s: LiveStage,retired: E.EconomyState) -> SealedStage:
  LiveStage{+i,+g,+p,+l,+m,e} = s
  +c = history(e,retired)
  SealedStage{i,g,p,l,stage_commit(i,g,p,l,m,c),m,c}

def successor(s: SealedStage,init: LiveStage,retired: E.EconomyState) -> LiveStage:
  SealedStage{i,g,_,l,d,_,_} = s
  LiveStage{_,_,_,_,m,_} = init
  LiveStage{1n+i,1n+g,d,l,m,retired}

def retire(s: LiveStage) -> E.EconomyState:
  LiveStage{_,_,_,_,_,e} = s
  E.retire_all_to_treasury(e)

def extend(p: +List<SealedStage>,+s: SealedStage,init: LiveStage,e: E.EconomyState) -> Ledger:
  Ledger{s <> p,successor(s,init,e)}

def seal(book: Ledger,init: LiveStage) -> Ledger:
  Ledger{p,+live} = book
  +e = retire(live)
  extend(p,freeze(live,e),init,e)

# Record and stage ancestry are distinct. A live commit advances the journal
# head while retaining the sealed parent. A seal advances both commitments.
type Payload is Data:
  Current{sealed_parent: Bytes, model: Model, economy: E.EconomyState}
  Frozen{sealed_parent: Bytes, stage_digest: Bytes, model: Model, capital: HistoricalCapital}

type Record is Data:
  Record{stage: U32,generation: U32,prior: Bytes,law_digest: Bytes,body: Payload}

type Anchor is Data:
  Anchor{head: Bytes,sealed_head: Bytes,law_digest: Bytes,next_stage: Nat,next_generation: Nat}

def zero_digest() -> Bytes:
  List.replicate(U32,32n,0)

def genesis(law_digest: Bytes) -> Anchor:
  Anchor{zero_digest(),zero_digest(),law_digest,0n,0n}

type JournalFault is Data:
  ShortFrame{}
  BadMagic{}
  UnknownVersion{}
  BadOctet{}
  DigestMismatch{}
  BadLength{}
  Malformed{}
  BrokenLink{}
  WrongLaw{}
  OutOfOrder{}
  BadCapital{}
  BadStageCommitment{}
  WrongHead{}
  SlotTooSmall{}

def Reply(-A: Data) -> Data:
  Result<&2,&2,JournalFault,A>

def kind(b: Payload) -> U32:
  match b:
    case Current{_,_,_}: 0
    case Frozen{_,_,_,_}: 1

def body_bytes(b: Payload) -> Bytes:
  match b:
    case Current{p,m,e}: S.cat(p,put_model(m,put_economy(e,[])))
    case Frozen{p,d,m,c}: S.cat(p,S.cat(d,0 <> put_model(m,put_history(c,[]))))

def magic() -> Bytes:
  S.ascii("NEARRSI1")

def size(b: Bytes) -> Nat:
  List.length(&2,U32,b)

def octets_ok(b: Bytes) -> Bool:
  List.all(~&2,~U32,~(x => U32.is_lt(x,256)),b)

def digest_ok(+b: Bytes) -> Bool:
  Nat.is_eq(size(b),32n) && octets_ok(b)

def header(stage: U32,generation: U32,length: U32,prior: Bytes,law_digest: Bytes,tag: U32,body: Bytes) -> Bytes:
  S.cat(magic(),1 <> S.be32(stage,S.be32(generation,S.be32(length,S.cat(prior,S.cat(law_digest,tag <> body))))))

# One parity bit at the end of the canonical body gives unconditional
# single-bit detection even in a hypothetical SHA-256 collision.
def word_parity(n: Nat,w: Word(n)) -> Bool:
  match n:
    case 0n: False{}
    case 1n+p:
      match w:
        case WCon{b,t}: Bool.xor(b,word_parity(p,t))

def byte_parity(v: U32) -> Bool:
  U32{w} = v
  word_parity(32n,w)

def parity(b: Bytes) -> Bool:
  match b:
    case Nil{}: False{}
    case Con{x,t}: Bool.xor(byte_parity(x),parity(t))

def protect(+packet: Bytes) -> Bytes:
  S.cat(packet,[Bool.to_u32(parity(packet))])

# Wire offsets in schema 1: magic [0,8), version 8, three BE32 fields
# at 9/13/17, prior at 21, law at 53, kind at 85, body at 86.
# body_len includes its final parity octet. The record digest follows.
def unsigned(r: Record) -> Bytes:
  Record{i,g,p,l,+b} = r
  +raw = body_bytes(b)
  protect(header(i,g,U32.from_nat(1n+size(raw)),p,l,kind(b),raw))

def record_hash(b: Bytes) -> Bytes:
  S.sha256_domain("NEARRSI1.record",b)

def wire_hash(b: Bytes) -> Bytes:
  S.sha256_domain("NEARRSI1.wire",b)

def attach(+packet: Bytes) -> Bytes:
  S.cat(packet,record_hash(packet))

def encode_record(r: Record) -> Bytes:
  attach(unsigned(r))

def prefix_octet(x: U32,r: Parsed<Bytes>) -> Parsed<Bytes>:
  match r:
    case Invalid{}: Invalid{}
    case Field{p,t}: Field{x <> p,t}

def split_count(n: Nat,b: Bytes) -> Parsed<Bytes>:
  match n b:
    case 0n t: Field{[],t}
    case 1n+k Con{x,t}: prefix_octet(x,split_count(k,t))
    case _ _: Invalid{}

def take_bytes(n: Nat) -> Read(Bytes):
  b => split_count(n,b)

type Header is Data:
  Header{magic_bytes: Bytes,version: Nat,stage: U32,generation: U32,length: U32,prior: Bytes,law_digest: Bytes,kind: Nat}

def read_header() -> Read(Header):
  do Read<Header>:
    m : Bytes <- take_bytes(8n)
    v : Nat <- read_tag
    i : U32 <- read_u32
    g : U32 <- read_u32
    n : U32 <- read_u32
    p : Bytes <- take_bytes(32n)
    l : Bytes <- take_bytes(32n)
    k : Nat <- read_tag
    return Header{m,v,i,g,n,p,l,k}

def read_body(tag: Nat,+f: Nat) -> Read(Payload):
  match tag:
    case 0n:
      do Read<Payload>:
        p : Bytes <- take_bytes(32n)
        m : Model <- read_model(f)
        e : E.EconomyState <- read_economy(f)
        return Current{p,m,e}
    case 1n:
      do Read<Payload>:
        p : Bytes <- take_bytes(32n)
        d : Bytes <- take_bytes(32n)
        escrow : Nat <- read_tag
        m : Model <- read_model(f)
        c : HistoricalCapital <- read_history(f)
        guard(Payload,Nat.is_eq(escrow,0n),Frozen{p,d,m,c})
    case _: reject(Payload)

def other_accounts(xs: +List<E.Account>,+id: U32) -> Bool:
  match xs:
    case Nil{}: True{}
    case Con{E.Account{j,_},t}: U32.is_ne(id,j) && other_accounts(t,id)

def accounts_ok(xs: +List<E.Account>) -> Bool:
  match xs:
    case Nil{}: True{}
    case Con{E.Account{_,0n},_}: False{}
    case Con{E.Account{j,1n+n},+t}: other_accounts(t,j) && accounts_ok(t)

def vote_tree_ok(+depth: Nat,tree: E.VoteTree) -> Bool:
  match depth tree:
    case _ E.Vacant{}: True{}
    case 0n E.Votes{n,E.Vacant{},E.Vacant{}}: U32.is_lt(n,256)
    case 0n _: False{}
    case 1n+p E.Votes{+n,+l,+r}:
      (U32.is_lt(n,256) && U32.is_eq(n,U32.add(E.mass(l),E.mass(r)))) && (vote_tree_ok(p,l) && vote_tree_ok(p,r))

def forecast_ok(f: E.Forecast) -> Bool:
  match f:
    case E.Uniform{}: True{}
    case E.Sparse{+n,+t}: U32.is_ne(n,0) && (U32.is_eq(n,E.mass(t)) && vote_tree_ok(8n,t))

def pending_escrow(p: E.Pending,esc: Nat,next: U32) -> Bool:
  match p:
    case E.Idle{}: Nat.is_eq(esc,0n)
    case E.Reserved{+ticket,E.Offer{_,+f,_,claim,stake,rent,_}}:
      (U32.is_ne(ticket,4294967295) && U32.is_eq(U32.inc(ticket),next)) &&
        (Nat.is_eq(esc,Nat.add(stake,rent)) && (forecast_ok(f) && E.valid_claim(claim,f)))

def capital_valid(+e: E.EconomyState) -> Bool:
  E.EconomyState{i,_,esc,+accounts,next,pending,_} = e
  total = Nat.is_eq(i,E.total_capital(e))
  total && ((E.room(65n,accounts) && accounts_ok(accounts)) && pending_escrow(pending,esc,next))

def history_valid(c: HistoricalCapital) -> Bool:
  HistoricalCapital{initial,t,+e,+a,+retired,n,p,_} = c
  (pending_escrow(p,e,n) && (E.room(65n,a) && accounts_ok(a))) && (Nat.is_eq(initial,retired) && Nat.is_eq(retired,
      Nat.add(E.sum_accounts(a),Nat.add(e,t))))

def accepted(ok: Bool,e: JournalFault,r: Record) -> Reply(Record):
  match ok:
    case True{}: Done{r}
    case False{}: Fail{e}

def lane_byte_valid(payload: Bool,decoded: Result<&2,&2,H.Cut,U32>) -> Bool:
  match decoded:
    case Fail{_}: False{}
    case Done{x}: payload || U32.is_zero(x)

def lane_bytes_ok(n: Nat,+offset: U32,+length: U32,+readout: H.HQ) -> Bool:
  match n:
    case 0n: True{}
    case 1n+p:
      lane_byte_valid(U32.is_lt(offset,length),H.decode_byte(Done{readout},offset)) &&
        lane_bytes_ok(p,U32.inc(offset),length,readout)

def lanes_ok(xs: H.Lanes,+remaining: Nat,+key: H.HQ) -> Bool:
  match xs remaining:
    case H.NoLanes{} 0n: True{}
    case H.DataLane{cell,t} 1n+p:
      lane_bytes_ok(16n,0,U32.from_nat(Nat.min(1n+p,16n)),H.read(cell,key)) &&
        lanes_ok(t,Nat.sub(1n+p,16n),key)
    case _ _: False{}

def slot_ok(s: H.Slot) -> Bool:
  match s:
    case H.Vacant{_}: True{}
    case H.Resident{_,_,+length,+key,lanes}:
      U32.is_le(length,1024) && (H.rat_eq(H.norm_sq(key),H.rat_one()) && lanes_ok(lanes,U32.to_nat(length),key))

def pool_ok(~A: Data,~check: A -> Bool,+depth: Nat,t: H.Pool<A>) -> Bool:
  match depth t:
    case _ H.Unused{}: True{}
    case 0n H.Tip{x}: check(x)
    case 1n+p H.Branch{a,b}: pool_ok(~A,~check,p,a) && pool_ok(~A,~check,p,b)
    case _ _: False{}

def roots_ok(pool: +List<Specialist>,+n: Nat) -> Bool:
  match pool:
    case Nil{}: True{}
    case Con{Specialist{_,root,_},t}: Nat.is_lt(root,n) && roots_ok(t,n)

def candidates_ok(xs: +List<Candidate>,+n: Nat) -> Bool:
  match xs:
    case Nil{}: True{}
    case Con{Candidate{root,_,remaining,_,_},t}: Nat.is_lt(root,n) && (Nat.is_le(remaining,4096n) && candidates_ok(t,n))

def arena_size(r: Result<&2,&2,Unit,D.Built(D.Address)>) -> Nat:
  match r:
    case Fail{_}: 65537n
    case Done{Tuple{_,D.Arena{_,n,_,_,_}}}: n

def graph_nodes(xs: +List<D.DAG>) -> Nat:
  match xs:
    case Nil{}: 0n
    case Con{g,t}: Nat.add(arena_size(D.intern(g)),graph_nodes(t))

def canonical_graph(+g: D.DAG) -> Bool:
  D.bits_eq(D.encode_canonical(g),D.print_bits(g))

def canonical_table(m: Model) -> Bool:
  Model{_,gs,_,_,_,_,_,_,_,_} = m
  List.all(~&2,~D.DAG,~(g => canonical_graph(g)),gs)

def model_ok(m: Model) -> Bool:
  Model{H.Bank{roles,slots,tree},+graphs,+pool,candidates,_,_,_,_,_,_} = m
  +n = List.length(&2,D.DAG,graphs)
  bank = pool_ok(~H.Ambient,~(x => True{}),6n,roles) && (pool_ok(~H.Slot,~slot_ok,6n,slots) && H.tree_valid(6n,tree))
  (bank && Nat.is_le(graph_nodes(graphs),65536n)) &&
    (Nat.is_le(List.length(&2,Specialist,pool),64n) && (roots_ok(pool,n) && candidates_ok(candidates,n)))

def validate_body(+i: U32,+g: U32,p: Bytes,+l: Bytes,b: Payload) -> Reply(Record):
  match b:
    case Current{s,+m,+e}:
      accepted(model_ok(m) && capital_valid(e),Malformed{},Record{i,g,p,l,Current{s,m,e}})
    case Frozen{+s,+d,+m,+c}:
      valid = (model_ok(m) && history_valid(c)) && S.digest_eq(d,stage_commit(U32.to_nat(i),U32.to_nat(g),s,l,m,c))
      accepted(valid,BadStageCommitment{},Record{i,g,p,l,Frozen{s,d,m,c}})

def unpack(i: U32,g: U32,p: Bytes,l: Bytes,body: Parsed<Payload>) -> Reply(Record):
  match body:
    case Field{b,Nil{}}: validate_body(i,g,p,l,b)
    case _: Fail{Malformed{}}

def with_length(ok: Bool,i: U32,g: U32,p: Bytes,l: Bytes,tag: Nat,+b: Bytes) -> Reply(Record):
  match ok:
    case False{}: Fail{BadLength{}}
    case True{}: unpack(i,g,p,l,read_body(tag,1n+size(b))(List.take(&2,U32,b,Nat.sub(size(b),1n))))

def dispatch_header(magic_ok: Bool,v: Nat,i: U32,g: U32,length: U32,p: Bytes,l: Bytes,tag: Nat,+b: Bytes) -> Reply(Record):
  match magic_ok v:
    case False{} _: Fail{BadMagic{}}
    case True{} 1n: with_length(Nat.is_eq(size(b),U32.to_nat(length)),i,g,p,l,tag,b)
    case _ _: Fail{UnknownVersion{}}

def interpret(h: Parsed<Header>) -> Reply(Record):
  match h:
    case Invalid{}: Fail{ShortFrame{}}
    case Field{Header{m,v,i,g,n,p,l,k},b}: dispatch_header(S.digest_eq(m,magic()),v,i,g,n,p,l,k,b)

def authenticated(ok: Bool,packet: Bytes) -> Reply(Record):
  match ok:
    case False{}: Fail{DigestMismatch{}}
    case True{}: interpret(read_header()(packet))

def check_trailer(parts: Parsed<Bytes>) -> Reply(Record):
  match parts:
    case Invalid{}: Fail{ShortFrame{}}
    case Field{+packet,d}: authenticated(Bool.not(parity(packet)) && S.digest_eq(record_hash(packet),d),packet)

def check_octets(ok: Bool,+b: Bytes) -> Reply(Record):
  match ok:
    case False{}: Fail{BadOctet{}}
    case True{}: check_trailer(take_bytes(Nat.sub(size(b),32n))(b))

# Require the actual serializer to reproduce every accepted octet. This
# also excludes alternate bodies or padding with the same decoded state.
def canonical_frame(+b: Bytes,v: Reply(Record)) -> Reply(Record):
  match v:
    case Fail{e}: Fail{e}
    case Done{+r}: accepted(S.digest_eq(b,encode_record(r)),Malformed{},r)

def decode_record(+b: Bytes) -> Reply(Record):
  canonical_frame(b,check_octets(octets_ok(b),b))

def parent(b: Payload) -> Bytes:
  match b:
    case Current{p,_,_}: p
    case Frozen{p,_,_,_}: p

def encode_bounds(+n: Nat) -> Bool:
  Nat.is_eq(n,U32.to_nat(U32.from_nat(n)))

def check_order(link: Bool,law_digest: Bool,order: Bool,r: Record) -> Reply(Record):
  match link law_digest order:
    case False{} _ _: Fail{BrokenLink{}}
    case True{} False{} _: Fail{WrongLaw{}}
    case True{} True{} False{}: Fail{OutOfOrder{}}
    case True{} True{} True{}: Done{r}

def check_anchor(a: Anchor,result: Reply(Record)) -> Reply(Record):
  match a result:
    case _ Fail{e}: Fail{e}
    case Anchor{h,s,l,i,g} Done{Record{+ri,+rg,+rp,+rl,+b}}:
      link = S.digest_eq(h,rp) && S.digest_eq(s,parent(b))
      order = Nat.is_eq(i,U32.to_nat(ri)) && Nat.is_eq(g,U32.to_nat(rg))
      check_order(link,S.digest_eq(l,rl),order,Record{ri,rg,rp,rl,b})

def verify_checkpoint(a: Anchor,b: Bytes) -> Reply(Record):
  check_anchor(a,decode_record(b))

def pinned(ok: Bool,a: Anchor,b: Bytes) -> Reply(Record):
  match ok:
    case False{}: Fail{WrongHead{}}
    case True{}: verify_checkpoint(a,b)

# A pinned wire head also detects a replacement with a fresh self-hash.
def verify_head(a: Anchor,trusted: Bytes,+b: Bytes) -> Reply(Record):
  pinned(S.digest_eq(trusted,wire_hash(b)),a,b)

def advance(r: Record,head: Bytes) -> Anchor:
  match r:
    case Record{i,g,_,l,Current{p,_,_}}: Anchor{head,p,l,U32.to_nat(i),1n+U32.to_nat(g)}
    case Record{i,g,_,l,Frozen{_,d,_,_}}: Anchor{head,d,l,1n+U32.to_nat(i),1n+U32.to_nat(g)}

def chain_step(r: Reply(Record),head: Bytes,next: Anchor -> Reply(Anchor)) -> Reply(Anchor):
  match r:
    case Fail{e}: Fail{e}
    case Done{s}: next(advance(s,head))

def verify_chain(frames: +List<Bytes>,a: Anchor) -> Reply(Anchor):
  match frames:
    case Nil{}: Done{a}
    case Con{+b,t}: chain_step(verify_checkpoint(a,b),List.drop(&2,U32,b,Nat.sub(size(b),32n)),z => verify_chain(t,z))

# Address zero is the first cell. Pass advances the cursor without writing.
# This affine patch representation makes duplicate addresses unrepresentable.
type Writes is Data:
  EndWrites{}
  Pass{rest: Writes}
  Assign{value: Nat,rest: Writes}

type Replica is Data:
  Replica{parent_digest: Bytes,law_digest: Bytes,writes: Writes}

type Join is Data:
  Joined{writes: Writes}
  ConflictCut{address: Nat}
  ParentCut{}
  LawCut{}

def prepend_pass(j: Join) -> Join:
  match j:
    case Joined{xs}: Joined{Pass{xs}}
    case x: x

def prepend_write(n: Nat,j: Join) -> Join:
  match j:
    case Joined{xs}: Joined{Assign{n,xs}}
    case x: x

# Build the common ordinate by structural comparison, stopping at mismatch.
def bump(x: +Maybe<Nat>) -> +Maybe<Nat>:
  match x:
    case None{}: None{}
    case Some{n}: Some{1n+n}

def common(a: Nat,b: Nat) -> +Maybe<Nat>:
  match a b:
    case 0n 0n: Some{0n}
    case 1n+p 1n+q: bump(common(p,q))
    case _ _: None{}

def reconcile_cell(v: +Maybe<Nat>,i: Nat,tail: Unit -> Join) -> Join:
  match v:
    case None{}: ConflictCut{i}
    case Some{x}: prepend_write(x,tail(Unit{}))

def join_writes(a: Writes,b: Writes,+i: Nat) -> Join:
  match a b:
    case EndWrites{} y: Joined{y}
    case x EndWrites{}: Joined{x}
    case Pass{x} Pass{y}: prepend_pass(join_writes(x,y,1n+i))
    case Assign{n,x} Pass{y}: prepend_write(n,join_writes(x,y,1n+i))
    case Pass{x} Assign{n,y}: prepend_write(n,join_writes(x,y,1n+i))
    case Assign{n,x} Assign{m,y}: reconcile_cell(common(n,m),i,u => join_writes(x,y,1n+i))

def join_checked(parents: Bool,laws: Bool,a: Writes,b: Writes) -> Join:
  match parents laws:
    case False{} _: ParentCut{}
    case True{} False{}: LawCut{}
    case True{} True{}: join_writes(a,b,0n)

def merge(+p: Bytes,a: Replica,b: Replica) -> Join:
  Replica{x,+l,ws} = a
  Replica{y,+k,ts} = b
  parents = digest_ok(p) && (S.digest_eq(p,x) && S.digest_eq(p,y))
  laws = (digest_ok(l) && digest_ok(k)) && S.digest_eq(l,k)
  join_checked(parents,laws,ws,ts)

# A slot stores one logical frame and a zero suffix. The digest covers the
# logical header/body. The physical suffix must independently be all zero.
type JournalTail is Data:
  Clean{head: Anchor}
  Partial{head: Anchor,missing: Nat}
  JournalCut{reason: JournalFault}

def slot_fill(fits: Bool,n: Nat,+frame: Bytes) -> Reply(Bytes):
  match fits:
    case False{}: Fail{SlotTooSmall{}}
    case True{}:
      +padded = S.cat(frame,List.replicate(U32,Nat.sub(Nat.sub(n,33n),size(frame)),0))
      Done{S.cat(padded,S.cat(wire_hash(padded),[165]))}

def frame_slot(+n: Nat,+r: Record) -> Reply(Bytes):
  +b = encode_record(r)
  slot_fill(encode_bounds(n) && Nat.is_le(Nat.add(33n,size(b)),n),n,b)

def zeros(b: Bytes) -> Bool:
  List.all(~&2,~U32,~U32.is_zero,b)

def slot_success(v: Reply(Record),head: Bytes,next: Anchor -> JournalTail) -> JournalTail:
  match v:
    case Fail{e}: JournalCut{e}
    case Done{r}: next(advance(r,head))

def check_padding(ok: Bool,a: Anchor,+frame: Bytes,next: Anchor -> JournalTail) -> JournalTail:
  match ok:
    case False{}: JournalCut{Malformed{}}
    case True{}: slot_success(verify_checkpoint(a,frame),List.drop(&2,U32,frame,Nat.sub(size(frame),32n)),next)

def logical_frame(parts: Parsed<Bytes>,a: Anchor,next: Anchor -> JournalTail) -> JournalTail:
  match parts:
    case Invalid{}: JournalCut{BadLength{}}
    case Field{+frame,padding}:
      check_padding(zeros(padding),a,frame,next)

def inspect_slot(+slot: Bytes,h: Parsed<Header>,a: Anchor,next: Anchor -> JournalTail) -> JournalTail:
  match h:
    case Invalid{}: JournalCut{ShortFrame{}}
    case Field{Header{_,_,_,_,length,_,_,_},_}:
      logical_frame(take_bytes(Nat.add(118n,U32.to_nat(length)))(slot),a,next)

# The final physical octet is written last. Zero is an abandoned slot.
# A complete logical prefix inside an abandoned slot has no spend authority.
def slot_digest(ok: Bool,+padded: Bytes,a: Anchor,next: Anchor -> JournalTail) -> JournalTail:
  match ok:
    case False{}: JournalCut{DigestMismatch{}}
    case True{}: inspect_slot(padded,read_header()(padded),a,next)

def slot_marker(tag: U32,+padded: Bytes,d: Bytes,+a: Anchor,next: Anchor -> JournalTail) -> JournalTail:
  match tag:
    case 0: next(a)
    case 165: slot_digest(S.digest_eq(wire_hash(padded),d),padded,a,next)
    case _: JournalCut{Malformed{}}

def slot_trailer(padded: Bytes,fields: Parsed<Bytes>,a: Anchor,next: Anchor -> JournalTail) -> JournalTail:
  match fields:
    case Field{d,Con{marker,Nil{}}}: slot_marker(marker,padded,d,a,next)
    case _: JournalCut{ShortFrame{}}

def physical_slot(fields: Parsed<Bytes>,a: Anchor,next: Anchor -> JournalTail) -> JournalTail:
  match fields:
    case Field{pad,t}: slot_trailer(pad,take_bytes(32n)(t),a,next)
    case Invalid{}: JournalCut{ShortFrame{}}

def slot_step(parts: Parsed<Bytes>,+a: Anchor,width: Nat,+original: Bytes,next: Bytes -> Anchor -> JournalTail) -> JournalTail:
  match parts:
    case Invalid{}: Partial{a,Nat.sub(width,size(original))}
    case Field{+slot,tail}: physical_slot(take_bytes(Nat.sub(width,33n))(slot),a,z => next(tail,z))

def journal_walk(fuel: Nat,+slot_size: Nat,bytes: Bytes,a: Anchor) -> JournalTail:
  match fuel bytes:
    case _ Nil{}: Clean{a}
    case 0n _: JournalCut{SlotTooSmall{}}
    case 1n+f Con{x,t}:
      +b = {x <> t : Bytes}
      slot_step(take_bytes(slot_size)(b),a,slot_size,b,r => z => journal_walk(f,slot_size,r,z))

def journal_size(ok: Bool,+n: Nat,+b: Bytes,a: Anchor) -> JournalTail:
  match ok:
    case False{}: JournalCut{SlotTooSmall{}}
    case True{}: journal_walk(1n+Nat.div(size(b),n),n,b,a)

def parse_journal_tail(+n: Nat,b: Bytes,a: Anchor) -> JournalTail:
  journal_size(encode_bounds(n) && Nat.is_ge(n,151n),n,b,a)

# Return only the suffix the writer may append. Never overwrite a frame.
def reconcile_partial_tail(t: JournalTail) -> Reply(Bytes):
  match t:
    case Clean{_}: Done{[]}
    case Partial{_,missing}: Done{List.replicate(U32,missing,0)}
    case JournalCut{e}: Fail{e}

def live_record(head: Bytes,s: LiveStage) -> Record:
  LiveStage{i,g,p,l,m,e} = s
  Record{U32.from_nat(i),U32.from_nat(g),head,l,Current{p,m,e}}

def frozen_record(head: Bytes,s: SealedStage) -> Record:
  SealedStage{i,g,p,l,d,m,c} = s
  Record{U32.from_nat(i),U32.from_nat(g),head,l,Frozen{p,d,m,c}}

def live_law(live: LiveStage) -> Bytes:
  LiveStage{_,_,_,l,_,_} = live
  l

def head(a: Anchor) -> Bytes:
  Anchor{p,_,_,_,_} = a
  p

def prepend_export(b: Bytes,next: Reply(Bytes)) -> Reply(Bytes):
  match next:
    case Fail{e}: Fail{e}
    case Done{t}: Done{S.cat(b,t)}

def export_after(v: Reply(Record),+b: Bytes,next: Anchor -> Reply(Bytes)) -> Reply(Bytes):
  match v:
    case Fail{e}: Fail{e}
    case Done{r}: prepend_export(b,next(advance(r,List.drop(&2,U32,b,Nat.sub(size(b),32n)))))

# A compact export omits intermediate live publications. Sealed IDs remain
# consecutive and the retained generation sequence is strictly increasing.
# Physical journal updates still require exactly the next logical generation.
def export_anchor(a: Anchor,r: U32) -> Anchor:
  Anchor{h,s,l,i,g} = a
  Anchor{h,s,l,i,Nat.max(g,U32.to_nat(r))}

def export_check(a: Anchor,v: Reply(Record)) -> Reply(Record):
  match v:
    case Fail{e}: Fail{e}
    case Done{Record{i,+g,p,l,b}}: check_anchor(export_anchor(a,g),Done{Record{i,g,p,l,b}})

def check_export(ok: Bool,a: Anchor,b: Bytes) -> Reply(Record):
  match ok:
    case False{}: Fail{OutOfOrder{}}
    case True{}: export_check(a,decode_record(b))

def live_bounds(s: LiveStage) -> Bool:
  LiveStage{i,g,p,l,m,_} = s
  (encode_bounds(i) && encode_bounds(g)) && ((digest_ok(p) && digest_ok(l)) && canonical_table(m))

def frozen_bounds(s: SealedStage) -> Bool:
  SealedStage{i,g,p,l,d,m,_} = s
  (encode_bounds(i) && encode_bounds(g)) && ((digest_ok(p) && digest_ok(l)) && (digest_ok(d) && canonical_table(m)))

def export_list(xs: +List<SealedStage>,+live: LiveStage,+a: Anchor) -> Reply(Bytes):
  match xs:
    case Nil{}:
      +b = encode_record(live_record(head(a),live))
      export_after(check_export(live_bounds(live),a,b),b,z => Done{[]})
    case Con{+s,rest}:
      +b = encode_record(frozen_record(head(a),s))
      export_after(check_export(frozen_bounds(s),a,b),b,z => export_list(rest,live,z))

def encode(book: Ledger) -> Reply(Bytes):
  Ledger{p,+s} = book
  export_list(List.reverse(&2,SealedStage,p),s,genesis(live_law(s)))

def end_export(t: Bytes,book: Ledger) -> Reply(Ledger):
  match t:
    case Nil{}: Done{book}
    case _: Fail{BadLength{}}

def restore_record(v: Reply(Record),+frame: Bytes,rest: Bytes,prefix: +List<SealedStage>,
    next: Bytes -> +List<SealedStage> -> Anchor -> Reply(Ledger)) -> Reply(Ledger):
  match v:
    case Fail{e}: Fail{e}
    case Done{Record{i,g,_,l,Current{p,m,e}}}:
      end_export(rest,Ledger{prefix,LiveStage{U32.to_nat(i),U32.to_nat(g),p,l,m,e}})
    case Done{Record{+i,+g,x,+l,Frozen{+p,+d,+m,+c}}}:
      s = {SealedStage{U32.to_nat(i),U32.to_nat(g),p,l,d,m,c} : SealedStage}
      a = advance(Record{i,g,x,l,Frozen{p,d,m,c}},List.drop(&2,U32,frame,Nat.sub(size(frame),32n)))
      next(rest,s <> prefix,a)

def restore_frame(parts: Parsed<Bytes>,prefix: +List<SealedStage>,a: Anchor,
    next: Bytes -> +List<SealedStage> -> Anchor -> Reply(Ledger)) -> Reply(Ledger):
  match parts:
    case Invalid{}: Fail{ShortFrame{}}
    case Field{+frame,t}: restore_record(export_check(a,decode_record(frame)),frame,t,prefix,next)

def restore_sized(header_fields: Parsed<Header>,b: Bytes,prefix: +List<SealedStage>,a: Anchor,
    next: Bytes -> +List<SealedStage> -> Anchor -> Reply(Ledger)) -> Reply(Ledger):
  match header_fields:
    case Invalid{}: Fail{ShortFrame{}}
    case Field{Header{_,_,_,_,length,_,_,_},_}: restore_frame(take_bytes(Nat.add(118n,U32.to_nat(length)))(b),prefix,a,next)

def restore(fuel: Nat,+b: Bytes,prefix: +List<SealedStage>,a: Anchor) -> Reply(Ledger):
  match fuel:
    case 0n: Fail{ShortFrame{}}
    case 1n+f: restore_sized(read_header()(b),b,prefix,a,t => p => z => restore(f,t,p,z))

def decode(law_digest: Bytes,+b: Bytes) -> Reply(Ledger):
  restore(1n+Nat.div(size(b),118n),b,[],genesis(law_digest))

def decode_trusted(ok: Bool,law_digest: Bytes,b: Bytes) -> Reply(Ledger):
  match ok:
    case False{}: Fail{WrongHead{}}
    case True{}: decode(law_digest,b)

def decode_pinned(law_digest: Bytes,trusted_head: Bytes,+b: Bytes) -> Reply(Ledger):
  decode_trusted(S.digest_eq(trusted_head,wire_hash(b)),law_digest,b)

# A lost acknowledgement is resolved against the verified head of the
# journal. The same logical request may be acknowledged without appending.
type Retry is Data:
  AlreadyCommitted{head: Anchor}
  Append{bytes: Bytes}
  Refused{reason: JournalFault}

def publishable(r: Reply(Record),b: Bytes) -> Retry:
  match r:
    case Fail{e}: Refused{e}
    case Done{_}: Append{b}

def retry_check(same: Bool,a: Anchor,+b: Bytes) -> Retry:
  match same:
    case True{}: AlreadyCommitted{a}
    case False{}: publishable(verify_checkpoint(a,b),b)

def reconcile_request(+a: Anchor,+b: Bytes) -> Retry:
  retry_check(octets_ok(b) && (S.digest_eq(head(a),record_hash(List.take(&2,U32,b,Nat.sub(size(b),32n)))) &&
    S.digest_eq(head(a),List.drop(&2,U32,b,Nat.sub(size(b),32n)))),a,b)

def tail_verified(ok: Bool,t: JournalTail) -> JournalTail:
  match ok:
    case True{}: t
    case False{}: JournalCut{WrongHead{}}

def check_known_head(t: JournalTail,+trusted: Bytes) -> JournalTail:
  match t:
    case Clean{+a}: tail_verified(S.digest_eq(head(a),trusted),Clean{a})
    case Partial{+a,n}: tail_verified(S.digest_eq(head(a),trusted),Partial{a,n})
    case JournalCut{e}: JournalCut{e}

def parse_pinned_tail(slot_width: Nat,b: Bytes,start: Anchor,expected_head: Bytes) -> JournalTail:
  check_known_head(parse_journal_tail(slot_width,b,start),expected_head)

# Address zero is the live body length. Later addresses are its octets.
# Every removed byte is a write of 256 when a payload shrinks. Expansion must assign every
# new byte. Applying a join reparses and checks the whole resulting state.
def difference(same: Bool,y: U32,t: Writes) -> Writes:
  match same t:
    case True{} EndWrites{}: EndWrites{}
    case True{} rest: Pass{rest}
    case False{} rest: Assign{U32.to_nat(y),rest}

def diff_bytes(a: Bytes,b: Bytes) -> Writes:
  match a b:
    case Nil{} Nil{}: EndWrites{}
    case Con{x,t} Nil{}: Assign{256n,diff_bytes(t,[])}
    case Nil{} Con{y,u}: Assign{U32.to_nat(y),diff_bytes([],u)}
    case Con{x,t} Con{+y,u}: difference(U32.is_eq(x,y),y,diff_bytes(t,u))

def live_payload(s: LiveStage) -> Payload:
  LiveStage{_,_,p,_,m,e} = s
  Current{p,m,e}

def fork_id(+s: LiveStage) -> Bytes:
  record_hash(unsigned(live_record(zero_digest(),s)))

def length_edit(same: Bool,n: Nat,tail: Writes) -> Writes:
  match same:
    case True{}: Pass{tail}
    case False{}: Assign{n,tail}

def payload_edits(+a: Bytes,+b: Bytes) -> Writes:
  length_edit(Nat.is_eq(size(a),size(b)),size(b),diff_bytes(a,b))

def fork_replica(+s: LiveStage,next: LiveStage) -> Replica:
  Replica{fork_id(s),live_law(s),payload_edits(body_bytes(live_payload(s)),body_bytes(live_payload(replace_live(s,next))))}

def patch_cell(ok: Bool,n: Nat,next: Unit -> Reply(Bytes)) -> Reply(Bytes):
  match ok:
    case False{}: Fail{BadOctet{}}
    case True{}: prepend_export([U32.from_nat(n)],next(Unit{}))

def erase_tail(xs: Writes,b: Bytes) -> Reply(Bytes):
  match xs b:
    case EndWrites{} Nil{}: Done{[]}
    case Assign{256n,t} Con{_,u}: erase_tail(t,u)
    case _ _: Fail{Malformed{}}

def patch_bytes(xs: Writes,b: Bytes) -> Reply(Bytes):
  match xs b:
    case EndWrites{} rest: Done{rest}
    case Pass{t} Con{x,rest}: prepend_export([x],patch_bytes(t,rest))
    case Assign{256n,t} Con{x,rest}: erase_tail(t,rest)
    case Assign{+n,t} Con{x,rest}: patch_cell(Nat.is_lt(n,256n),n,u => patch_bytes(t,rest))
    case Assign{+n,t} Nil{}: patch_cell(Nat.is_lt(n,256n),n,u => patch_bytes(t,[]))
    case _ _: Fail{Malformed{}}

def length_result(ok: Bool,b: Bytes) -> Reply(Bytes):
  match ok:
    case True{}: Done{b}
    case False{}: Fail{BadLength{}}

def expect_size(n: Nat,r: Reply(Bytes)) -> Reply(Bytes):
  match r:
    case Fail{e}: Fail{e}
    case Done{+b}: length_result(Nat.is_eq(n,size(b)),b)

def patch_payload(xs: Writes,+b: Bytes) -> Reply(Bytes):
  match xs:
    case EndWrites{}: Done{b}
    case Pass{t}: expect_size(size(b),patch_bytes(t,b))
    case Assign{n,t}: expect_size(n,patch_bytes(t,b))

type MergeResult is Data:
  Merged{book: Ledger}
  Contested{address: Nat}
  DeniedMerge{reason: JournalFault}

def linked_patch(ok: Bool,book: Ledger,next: LiveStage) -> MergeResult:
  match ok:
    case False{}: DeniedMerge{BrokenLink{}}
    case True{}: Merged{observe_live(book,next)}

def import_live(book: Ledger,p: Bytes,i: Nat,g: Nat,l: Bytes,r: Reply(Record)) -> MergeResult:
  match r:
    case Fail{e}: DeniedMerge{e}
    case Done{Record{_,_,_,_,Current{+q,m,e}}}: linked_patch(S.digest_eq(p,q),book,LiveStage{i,g,q,l,m,e})
    case _: DeniedMerge{Malformed{}}

def validate_patch_bytes(ok: Bool,i: Nat,g: Nat,l: Bytes,v: Payload) -> Reply(Record):
  match ok:
    case False{}: Fail{Malformed{}}
    case True{}: validate_body(U32.from_nat(i),U32.from_nat(g),zero_digest(),l,v)

def validate_patch(i: Nat,g: Nat,l: Bytes,b: Bytes,r: Parsed<Payload>) -> Reply(Record):
  match r:
    case Field{+v,Nil{}}: validate_patch_bytes(S.digest_eq(b,body_bytes(v)),i,g,l,v)
    case _: Fail{Malformed{}}

def import_patch(s: LiveStage,base: Ledger,bytes: Reply(Bytes)) -> MergeResult:
  match s bytes:
    case _ Fail{e}: DeniedMerge{e}
    case LiveStage{+i,+g,+p,+l,_,_} Done{+b}:
      import_live(base,p,i,g,l,validate_patch(i,g,l,b,read_body(0n,1n+size(b))(b)))

def apply_join(+book: Ledger,+s: LiveStage,j: Join) -> MergeResult:
  match j:
    case Joined{xs}: import_patch(s,book,patch_payload(xs,body_bytes(live_payload(s))))
    case ConflictCut{i}: Contested{i}
    case ParentCut{}: DeniedMerge{BrokenLink{}}
    case LawCut{}: DeniedMerge{WrongLaw{}}

def apply_replicas(laws: Bool,+book: Ledger,+s: LiveStage,a: Replica,b: Replica) -> MergeResult:
  match laws:
    case True{}: apply_join(book,s,merge(fork_id(s),a,b))
    case False{}: DeniedMerge{WrongLaw{}}

def replica_law(r: Replica) -> Bytes:
  Replica{_,l,_} = r
  l

def merge_live(+book: Ledger,+a: Replica,b: Replica) -> MergeResult:
  +s = live_stage(book)
  apply_replicas(S.digest_eq(live_law(s),replica_law(a)),book,s,a,b)
