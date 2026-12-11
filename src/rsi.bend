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
type Alphabet is Data:
  Alphabet{symbols: S.Bytes}

type Role is Data:
  Listening{}
  Held{cap: H.Capability}
  Emitting{cap: H.Capability,offset: U32}

# Each statistical specialist stores a bounded histogram over opaque
# outcomes. Its eligibility is scored before the next observation.
type Density is Data:
  Density{votes: +List<E.Vote>,contacts: Nat,loss: Nat,ticket: U32}

type Portfolio is Data:
  Portfolio{warmup: Nat,threshold: H.Rat,below: Density,above: Density}

type Context is Data:
  Context{alphabet: Alphabet,portfolio: Portfolio,operand: +Maybe<H.Capability>}

def empty_portfolio() -> Portfolio:
  +d = {Density{[],0n,0n,0} : Density}
  Portfolio{16n,H.rat_zero(),d,d}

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

def fresh_session() -> Session:
  Session{Context{Alphabet{[]},empty_portfolio(),None{}},Listening{},R.History{None{},None{}},NormalHQ{},[]}

def init_rsi(seed: U32) -> RSIState:
  +e = E.endow_specialist(E.endow_specialist(E.initial(65536n),62,2048n),63,2048n)
  m = {M.Market{0,0,M.Demonstrated{D.TByte{},D.TByte{},[]},M.literal_interpreter(D.TByte{},D.TByte{}),e} : M.Market}
  l = {M.Learner{m,0,M.Fresh{},M.empty_frame(),M.Search{None{},None{},0,None{},M.empty_epoch()},M.Vacant{},None{},0,256n} : M.Learner}
  devices = R.browser_market(R.ShapeClass{0,0,16},R.supplier(0n,1n,True{}))
  c = {L.Components{H.empty_bank(),[],[],[],devices,seed,0,1,2,0n} : L.Components}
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
  Declaration{alphabet: Alphabet,ordinal: U32}

def declared(d: Declaration) -> Alphabet:
  Declaration{a,_} = d
  a

def ordinal(d: Declaration) -> U32:
  Declaration{_,i} = d
  i

def assign(found: +Maybe<U32>,+xs: S.Bytes,b: U32) -> Declaration:
  match found:
    case Some{i}: Declaration{Alphabet{xs},i}
    case None{}: Declaration{Alphabet{S.cat(xs,[b])},U32.inc(U32.from_nat(L.size(xs)))}

def contact(a: Alphabet,+b: U32) -> Declaration:
  Alphabet{+xs} = a
  assign(position(xs,b,1),xs,b)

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

def ambient_delta(b: H.HQBank,key: Result<&2,&2,H.Cut,H.HQ>) -> AmbientWrite:
  match key:
    case Fail{_}: AmbientWrite{b,[6]}
    case Done{k}: changes(H.update_ambient(b,0,k,H.hq_one(),True{}))

def write_rates(mode: HQMode,b: H.HQBank,ordinal: U32) -> AmbientWrite:
  match mode:
    case FreezeRoutingHQ{}: AmbientWrite{b,[7]}
    case _: ambient_delta(b,H.neutral_byte_key(ordinal))

def written_bank(w: AmbientWrite) -> H.HQBank:
  AmbientWrite{b,_} = w
  b

def write_report(w: AmbientWrite) -> S.Bytes:
  AmbientWrite{_,r} = w
  r

def observe_rates(mode: HQMode,b: H.HQBank,ordinal: U32) -> H.HQBank:
  written_bank(write_rates(mode,b,ordinal))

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
    case ZeroHQ{} Emitting{_,i}: read_octet(H.decode_byte(Done{H.hq_zero()},i))
    case _ Emitting{cap,i}: read_octet(H.read_byte(b,cap,i))

def mode_of(c: Session) -> HQMode:
  Session{_,_,_,m,_} = c
  m

def frame_cap(c: Session) -> +Maybe<H.Capability>:
  Session{Context{_,_,cap},_,_,_,_} = c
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

def evidence(+d: Density,+id: U32,stage: U32) -> +List<E.Evidence>:
  Density{_,+n,+loss,+ticket} = d
  +baseline = Nat.mul(8n,n)
  D.branch(+List<E.Evidence>,U32.is_ne(ticket,4294967295) && M.significant(stage,ticket,M.Loss{n,loss,baseline}),
    u => [E.Evidence{id,density_forecast(d),U32.to_nat(id),True{},Nat.sub(baseline,loss),n}],u => [])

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

def observe_density(+d: Density,+b: U32) -> Density:
  Density{+vs,+n,loss,+ticket} = d
  length = U32.to_nat(E.shannon_len(E.count_at(density_forecast(d),b)))
  +votes = increment_vote(Bool.pick(+List<E.Vote>,saturated(vs,b),scale_votes(vs),vs),b)
  D.branch(Density,Nat.is_lt(n,4095n),u => Density{votes,1n+n,Nat.add(loss,length),ticket},
    u => Density{votes,0n,0n,U32.add(ticket,Bool.to_u32(U32.is_ne(ticket,4294967295)))})

def density_tree(threshold: H.Rat) -> H.RouteTree:
  weights = {H.HQ{H.rat_zero(),H.rat_zero(),H.rat_one(),H.rat_zero()} : H.HQ}
  split = {H.Test{H.PredictionEnergy{},weights,threshold,H.Leaf{H.OnePort{62}},H.Leaf{H.OnePort{63}}} : H.RouteTree}
  H.Test{H.PredictionEnergy{},H.hq_one(),H.rate(2),H.Leaf{H.NoPorts{}},split}

def ports(t: H.RouteTree,f: Result<&2,&2,H.Cut,H.Features>) -> H.Ports:
  Result.default(&2,&2,H.Cut,H.Ports,H.score_features(t,f),H.NoPorts{})

def split(p: Portfolio,f: Result<&2,&2,H.Cut,H.Features>) -> H.Ports:
  Portfolio{_,t,_,_} = p
  ports(density_tree(t),f)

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

def quoted_leaf(x: LeafEvidence) -> H.Ports:
  LeafEvidence{p,_,_,_} = x
  p

def priced_rows(x: LeafEvidence) -> +List<E.Evidence>:
  LeafEvidence{_,_,_,rs} = x
  rs

def adapt(p: Portfolio,book: LeafEvidence,b: U32) -> Portfolio:
  match p book:
    case Portfolio{1n+k,_,l,h} LeafEvidence{_,_,t,_}: Portfolio{k,t,l,h}
    case Portfolio{0n,t,l,h} LeafEvidence{_,port,_,_}: update_leaf(port,Portfolio{0n,t,l,h},b)

def eligible_density(p: H.Ports,pool: Portfolio,stage: U32) -> +List<E.Evidence>:
  match p pool:
    case H.OnePort{62} Portfolio{0n,_,d,_}: evidence(d,62,stage)
    case H.OnePort{63} Portfolio{0n,_,_,d}: evidence(d,63,stage)
    case _ _: []

def combined_ports(p: H.Ports,q: H.Ports) -> H.Ports:
  match p q:
    case H.NoPorts{} x: x
    case H.OnePort{+x} H.OnePort{+y}: Bool.pick(H.Ports,U32.is_eq(x,y),H.OnePort{x},H.TwoPorts{x,y})
    case x _: x

def threshold(p: Portfolio) -> H.Rat:
  Portfolio{_,t,_,_} = p
  t

def active_operand(cap: +Maybe<H.Capability>,l: M.Learner) -> Role:
  match cap l:
    case Some{k} M.Learner{_,_,_,M.Frame{M.Respond{_,_,_},_,_,_},_,_,_,_,_}: Emitting{k,0}
    case _ _: Listening{}

type PricingFrame is Data:
  PricingFrame{state: RSIState,features: Result<&2,&2,H.Cut,H.Features>}
  UninhabitedPricingFrame{prior: PricingFrame,empty: Empty}

def portfolio(c: Session) -> Portfolio:
  Session{Context{_,p,_},_,_,_,_} = c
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

def priced_evidence(+s: RSIState,p: H.Ports) -> +List<E.Evidence>:
  +v = live(s)
  +c = session(s)
  List.append(&2,E.Evidence,leaf_evidence(executable_reader(learner(v),bank(v),c)),
    eligible_density(p,portfolio(c),U32.from_nat(L.stage_id(v))))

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

def prices(+s: L.LiveStage,+c: Session) -> LeafEvidence:
  match c:
    case Session{Context{_,_,cap},Listening{},_,m,_}:
      readout = routing(m,bank(s),active_operand(cap,learner(s)))
      leaf_book(PricingFrame{RSIState{L.Ledger{[],s},c},readout})
    case Session{_,Held{k},_,m,_}:
      readout = routing(m,bank(s),Held{k})
      leaf_book(PricingFrame{RSIState{L.Ledger{[],s},c},readout})
    case Session{Context{_,p,_},Emitting{_,_},_,_,_}: LeafEvidence{H.NoPorts{},H.NoPorts{},threshold(p),[]}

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

def put_portfolio(p: Portfolio,t: S.Bytes) -> S.Bytes:
  Portfolio{n,cut,l,r} = p
  L.put_nat(n,L.put_rat(cut,put_density(l,put_density(r,t))))

def put_operand(cap: +Maybe<H.Capability>,t: S.Bytes) -> S.Bytes:
  match cap:
    case None{}: 0 <> t
    case Some{H.Cap{i,o,g}}: 1 <> S.be32(i,S.be32(o,S.be32(g,t)))

def put_session(c: Session,t: S.Bytes) -> S.Bytes:
  Session{Context{Alphabet{a},p,cap},r,R.History{cpu,gpu},m,h} = c
  L.extent(a,put_role(r,put_sample(cpu,put_sample(gpu,put_mode(m,L.put_list(~S.Bytes,~put_trace,h,put_portfolio(p,put_operand(cap,t))))))))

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

def counts(q: ForecastCommit) -> S.Bytes:
  ForecastCommit{xs,_,_,_,_,_} = q
  xs

def predict_next(+state: RSIState) -> ForecastCommit:
  +s = live(state)
  +c = session(state)
  +book = prices(s,c)
  commit(s,c,quoted_leaf(book),auction(s,book))

def forecast(q: ForecastCommit) -> E.Forecast:
  ForecastCommit{_,f,_,_,_,_} = q
  f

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

def context_alphabet(c: Session) -> Alphabet:
  Session{Context{a,_,_},_,_,_,_} = c
  a

def quote_hash(q: ForecastCommit) -> S.Bytes:
  ForecastCommit{_,_,_,h,_,_} = q
  h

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
  Observation{sym,write_rates(mode_of(c),bank(live(state)),ordinal(sym))}

def observed_bank(o: Observation) -> H.HQBank:
  Observation{_,w} = o
  written_bank(w)

def observed_phase(+r: Role,+b: H.HQBank,+mode: HQMode,byte: U32) -> Role:
  match r:
    case Emitting{+k,_}:
      hit = Maybe.default(&2,Bool,Maybe.map(&2,U32,Bool,x => U32.is_eq(x,byte),recall(mode,b,r)),False{})
      D.branch(Role,hit,u => phase_after(mode,r,b),u => Held{k})
    case old: old

def session_after(c: Session,o: Observation,+book: LeafEvidence,+updated: BoundFrame,+b: U32,+q: ForecastCommit,l: L.Resident,receipt: E.Receipt) -> Session:
  Session{Context{_,p,_},+r,h,+m,t} = c
  Observation{symbol,w} = o
  event = S.sha256_domain("NEARRSI1.reveal",S.cat(quote_hash(q),[b]))
  data = L.put_ports(quoted_leaf(book),S.be32(E.count_at(forecast(q),b),L.put_receipt(receipt,
    mint_status(L.resident_value(l)) <> write_report(w))))
  trace = S.cat(event,put_mode(m,put_role(r,data)))
  +cap = binding_cap(updated)
  Session{Context{declared(symbol),adapt(p,book,b),cap},observed_phase(current_role(r,cap),binding_bank(updated),m,b),h,m,trace <> List.take(&2,S.Bytes,t,7n)}

def publish_step(+state: RSIState,+b: U32,book: LeafEvidence,+o: Observation,+image: L.Resident,+q: ForecastCommit,receipt: E.Receipt) -> StepResult:
  +s = live(state)
  +c = session(state)
  updated = publish_program(observed_bank(o),L.resident_value(image))
  +frame = capture_frame(L.resident_value(image),updated,c)
  after = replace(s,with_bank(core(s),binding_bank(frame)),detached(binding_fresh(frame),L.resident_value(image)))
  Advanced{RSIState{L.observe_live(ledger(state),after),session_after(c,o,book,frame,b,q,image,receipt)},q}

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
  Transaction{state,b,commit(s,c,quoted_leaf(book),e),e,book}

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

def train(r: Revealed) -> L.Resident:
  match r:
    case Revealed{Transaction{_,b,_,_,_},l,_}: L.resident(M.learning_step(L.resident_value(l),b,None{}))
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
      taught_context(t,m,declared(d),observe_rates(m,b,ordinal(d)))

def taught_bank(t: TeachingContext) -> H.HQBank:
  TeachingContext{_,b} = t
  b

def operand_after_teach(old: +Maybe<H.Capability>,+cap: H.Capability) -> +Maybe<H.Capability>:
  match cap:
    case H.Cap{7,64,_}: Some{cap}
    case _: old

def taught_session(t: TeachingContext,c: Session,+cap: H.Capability) -> Session:
  TeachingContext{a,_} = t
  Session{Context{_,p,operand},_,h,m,trace} = c
  Session{Context{a,p,operand_after_teach(operand,cap)},Emitting{cap,0},h,m,trace}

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

def context_after(consume: Bool,+s: L.LiveStage,+c: Session,+b: U32) -> RSIState:
  Session{Context{+a,+pool,+cap},+r,+h,+mode,+t} = c
  +sym = contact(a,b)
  +updated = observe_rates(mode,bank(s),ordinal(sym))
  +reader = read_context(executable_reader(learner(s),bank(s),c),b)
  +frame = capture_frame(reader,updated,c)
  next = replace(s,with_bank(core(s),binding_bank(frame)),detached(binding_fresh(frame),reader))
  +active = current_role(r,binding_cap(frame))
  RSIState{L.Ledger{[],next},Session{Context{declared(sym),pool,binding_cap(frame)},Bool.pick(Role,consume,phase_after(mode,active,binding_bank(frame)),active),h,mode,t}}

def context_only(+s: RSIState,b: U32) -> RSIState:
  context_after(True{},live(s),session(s),b)

def sample(fuel: Nat,+f: E.Forecast,+i: U32,+rank: U32) -> U32:
  match fuel:
    case 0n: i
    case 1n+k:
      +mass = E.count_at(f,i)
      D.branch(U32,U32.is_lt(rank,mass),u => i,u => sample(k,f,U32.inc(i),U32.sub(rank,mass)))

def sample_mode(f: E.Forecast,top: +Maybe<U32>,seed: U32) -> U32:
  match top:
    case Some{x}: x
    case None{}: sample(256n,f,0,U32.shrn(seed,16n))

def next_seed(seed: U32) -> U32:
  U32.add(U32.mul(seed,1664525),1013904223)

type GenResult is Data:
  GenResult{bytes: S.Bytes,seed: U32,cut: +Maybe<H.Cut>}

def emit(fuel: Nat,+s: RSIState,remaining: Nat,seed: U32,rev: S.Bytes) -> GenResult:
  match fuel remaining:
    case _ 0n: GenResult{List.reverse(&2,U32,rev),seed,None{}}
    case 0n 1n+k: GenResult{List.reverse(&2,U32,rev),seed,Some{H.Overflow{}}}
    case 1n+f 1n+k:
      +q = forecast(predict_next(s))
      +n = next_seed(seed)
      +x = sample_mode(q,E.unique_mode(q),n)
      emit(f,context_only(s,x),k,n,x <> rev)

def generate(fuel: Nat,+state: RSIState,prompt: S.Bytes,max_out: Nat,+seed: U32) -> GenResult:
  match fuel prompt:
    case +f Nil{}: emit(f,state,max_out,seed,[])
    case 0n Con{_,_}: GenResult{[],seed,Some{H.Overflow{}}}
    case 1n+f Con{+b,t}:
      D.branch(GenResult,U32.is_lt(b,256),u => generate(f,context_after(False{},live(state),session(state),b),t,max_out,seed),u => GenResult{[],seed,Some{H.BadIndex{}}})

type EvalResult is Data:
  EvalResult{frequencies: S.Bytes,byte_count: Nat,shannon_bits: Nat,trace_sha256: S.Bytes,cut: +Maybe<H.Cut>}

def score_digest(previous: S.Bytes,q: ForecastCommit,b: U32,c: U32) -> S.Bytes:
  ForecastCommit{_,_,d,h,_,_} = q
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
  score(bytes,state,0n,0n,[],S.sha256_domain("NEARRSI1.eval",[]))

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
  table = meta_blocks(256n,put_session(c,[]))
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

def read_portfolio() -> L.Read(Portfolio):
  do L.Read<Portfolio>:
    +n : Nat <- L.read_nat()
    +cut : H.Rat <- L.read_rat(257n)
    l : Density <- read_density()
    r : Density <- read_density()
    L.guard(Portfolio,Nat.is_le(n,16n) && H.valid_rat(cut),Portfolio{n,cut,l,r})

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

def read_session() -> L.Read(Session):
  do L.Read<Session>:
    a : S.Bytes <- L.read_extent()
    r : Role <- L.Read.bind(Nat,Role,L.read_tag,read_role)
    c : +Maybe<R.Sample> <- L.Read.bind(Nat,+Maybe<R.Sample>,L.read_tag,read_sample)
    g : +Maybe<R.Sample> <- L.Read.bind(Nat,+Maybe<R.Sample>,L.read_tag,read_sample)
    m : HQMode <- L.Read.bind(Nat,HQMode,L.read_tag,read_mode)
    t : +List<S.Bytes> <- L.read_list(~S.Bytes,~(d => read_trace()),9n,128n)
    p : Portfolio <- read_portfolio()
    cap : +Maybe<H.Capability> <- L.Read.bind(Nat,+Maybe<H.Capability>,L.read_tag,read_operand)
    return Session{Context{Alphabet{a},p,cap},r,R.History{c,g},m,t}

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

def portfolio_ok(p: Portfolio) -> Bool:
  Portfolio{_,t,l,r} = p
  H.valid_rat(H.rat_admit(t)) && (density_ok(l) && density_ok(r))

def restored_session(ok: Bool,book: L.Ledger,c: Session) -> L.Reply(RSIState):
  match ok book:
    case False{} _: Fail{L.Malformed{}}
    case True{} L.Ledger{p,L.LiveStage{i,g,h,d,L.Model{fields,rev,r},e}}:
      Done{RSIState{L.Ledger{p,L.LiveStage{i,g,h,d,L.Model{with_table(fields,[]),rev,r},e}},c}}

def check_session(parsed: L.Parsed<Session>,+book: L.Ledger) -> L.Reply(RSIState):
  match parsed:
    case L.Field{Session{Context{Alphabet{+xs},+p,+cap},+r,h,m,t},Nil{}}:
      +b = bank(L.live_stage(book))
      ok = (Nat.is_le(L.size(xs),256n) && distinct_bytes(xs,[])) && (valid_role(r,b) && (operand_ok(cap,b) && portfolio_ok(p)))
      restored_session(ok,book,Session{Context{Alphabet{xs},p,cap},r,h,m,t})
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

def historical(s: L.SealedStage) -> L.Ledger:
  L.SealedStage{i,g,p,l,_,m,c} = s
  L.Ledger{[],L.LiveStage{i,g,p,l,m,L.historical_economy(c)}}

def valid_archive(xs: +List<L.SealedStage>) -> Bool:
  match xs:
    case Nil{}: True{}
    case Con{x,t}: Result.is_done(&2,&2,L.JournalFault,RSIState,restored(historical(x))) && valid_archive(t)

def restore_book(+l: L.Ledger) -> L.Reply(RSIState):
  D.branch(L.Reply(RSIState),valid_archive(L.sealed_prefix(l)),u => restored(l),u => Fail{L.Malformed{}})

def import_checkpoint(pinned_head: +Maybe<S.Bytes>,+bytes: S.Bytes) -> L.Reply(RSIState):
  match pinned_head:
    case None{}:
      do Result<&2,&2,L.JournalFault,RSIState>:
        l : L.Ledger <- L.decode(L.profile_law(),bytes)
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

def successor_context(c: Session) -> Session:
  Session{a,_,h,m,_} = c
  Session{a,Listening{},h,m,[]}

def previous_allowance(e: E.EconomyState,id: U32) -> Nat:
  E.EconomyState{_,_,_,accounts,_,_,_} = e
  E.lookup_balance(64n,accounts,id)

def inherited_epoch(s: M.Search) -> M.Epoch:
  M.Search{_,_,_,_,e} = s
  e

def promoted(old: M.Learner,l: M.Learner) -> M.Learner:
  M.Learner{market,_,_,_,previous,_,_,_,_} = old
  M.Learner{M.Market{i,+slot,domain,g,e},id,a,f,_,p,last,c,h} = l
  +new = E.endow_specialist(E.endow_specialist(e,62,2048n),63,2048n)
  +acct = U32.sub(slot,1)
  grant = previous_allowance(M.funds(market),acct)
  funds = D.branch(E.EconomyState,U32.is_ne(slot,0) && U32.is_lt(acct,62),
    u => E.endow_specialist(new,acct,grant),u => new)
  M.Learner{M.Market{i,slot,domain,g,funds},id,a,f,M.Search{None{},None{},0,None{},inherited_epoch(previous)},p,last,c,h}

def install_successor(book: L.Ledger,old: M.Learner) -> L.Ledger:
  L.Ledger{p,+s} = book
  L.Ledger{p,replace(s,core(s),promoted(old,learner(s)))}

def seal_stage(+state: RSIState) -> SealResult:
  +s = live(state)
  SealResult{RSIState{install_successor(L.seal(persisted(state),s),learner(s)),successor_context(session(state))}}

def locate(xs: +List<L.SealedStage>,+i: Nat) -> L.Reply(RSIState):
  match xs:
    case Nil{}: Fail{L.OutOfOrder{}}
    case Con{L.SealedStage{+id,g,p,l,d,m,c},t}:
      D.branch(L.Reply(RSIState),Nat.is_eq(i,id),u => restored(historical(L.SealedStage{id,g,p,l,d,m,c})),u => locate(t,i))

def eval_sealed_snapshot(+state: RSIState,stage_idx: Nat,bytes: S.Bytes) -> L.Reply(EvalResult):
  do Result<&2,&2,L.JournalFault,EvalResult>:
    s : RSIState <- locate(sealed_prefix(state),stage_idx)
    return eval_bpb(s,bytes)

def unopened(l: M.Learner) -> Bool:
  match l:
    case M.Learner{M.Market{_,0,_,_,_},0,_,_,_,M.Vacant{},None{},0,_}: True{}
    case _: False{}

def accept_schema(proposal: +Maybe<M.Learner>,+s: RSIState) -> L.Reply(RSIState):
  match proposal:
    case None{}: Fail{L.Malformed{}}
    case Some{l}:
      +v = live(s)
      Done{RSIState{L.teach_live(ledger(s),replace(v,core(v),l)),session(s)}}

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
