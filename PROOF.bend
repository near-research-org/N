import Base
import ./LAWS.bend as A
import ./src/rsi.bend as I
import ./src/ledger.bend as L
import ./src/economy.bend as E
import ./src/hq.bend as H
import ./src/dag.bend as D
import ./src/mdl.bend as M
import ./src/sha256.bend as S
import ./src/router.bend as R
import ./src/hyperplane.bend as P
import ./src/hq_proof.bend as HP
import ./src/dag_proof.bend as DP
import ./src/eco_router_proof.bend as EP
import ./src/ledger_proof.bend as LP
import ./src/mdl_proof.bend as MP
import ./src/hyperplane_proof.bend as PP

def hq_denied(s: H.HQ,k: H.HQ,v: H.HQ,b: H.Rat) -> A.hq_denied(s,k,v,b):
  HP.unauthorized_delta(s,k,v,b)

def dag_metered(f: Nat,e: D.Env,x: D.Value,g: D.DAG) -> A.dag_metered(f,e,x,g):
  DP.eval_positive(f,e,x,g)

def settlement_conserves(+e: E.EconomyState,id: U32,b: U32) -> A.settlement_conserves(e,id,b):
  EP.settle_conserves(e,id,b)

def cpu_tie(t: Nat) -> A.cpu_tie(t):
  {==}

def digest_width(xs: S.Bytes) -> A.digest_width(xs):
  LP.digest_size(xs)

def noise_margin(+s: U32,+id: U32,+l: M.Loss,h: {M.significant(s,id,l) == True{} : Bool}) -> A.noise_margin(s,id,l):
  match l:
    case M.Loss{n,x,y}: MP.noise_sound(s,id,M.Loss{n,x,y},h)

def published_prefix(+s: I.RSIState,b: U32,book: I.LeafEvidence,o: I.Observation,l: L.Resident,q: I.ForecastCommit,r: E.Receipt) ->
  {I.sealed_prefix(I.step_state(I.publish_step(s,b,book,o,l,q,r))) == I.sealed_prefix(s) : +List<L.SealedStage>}:
  match s:
    case I.RSIState{L.Ledger{_,_},_}: {==}
    case I.UninhabitedState{_,empty}: match empty:

def checked_prefix(ok: Bool,+s: I.RSIState,+b: U32) ->
  {I.sealed_prefix(I.step_state(I.checked_step(ok,s,b))) == I.sealed_prefix(s) : +List<L.SealedStage>}:
  match ok:
    case False{}: {==}
    case True{}:
      +v = I.live(s)
      +c = I.session(s)
      +book = I.prices(v,c)
      +e = I.auction(v,book)
      +priced = I.settled_reader(I.executable_reader(I.learner(v),I.bank(v),c),e,b)
      published_prefix(s,b,book,I.excite(s,b),L.resident(I.portfolio_contact(c,priced,b)),I.open_forecast(v,c,I.quoted_leaf(book),e),I.last_receipt(L.learner_funds(priced)))

def rsi_step_preserves_sealed(+s: I.RSIState,+b: U32) -> A.rsi_step_preserves_sealed(s,b):
  checked_prefix(I.reader_ready(I.learner(I.live(s)),b),s,b)

def continue_prefix(+r: I.StepResult,b: U32,+xs: S.Bytes,+f: Nat,
    ih: @s:I.RSIState -> A.rsi_observe_preserves_sealed(f,s,xs)) ->
  {I.sealed_prefix(I.stream_state(I.continue_stream(r,b,xs,s => I.observe_stream(f,s,xs)))) == I.sealed_prefix(I.step_state(r)) : +List<L.SealedStage>}:
  match r:
    case I.Advanced{s,_}: ih(s)
    case I.StepCut{s,_}: {==}

def rsi_observe_preserves_sealed(f: Nat,+s: I.RSIState,xs: S.Bytes) -> A.rsi_observe_preserves_sealed(f,s,xs):
  match f xs:
    case _ Nil{}: {==}
    case 0n Con{_,_}: {==}
    case 1n++k Con{+b,+t}:
      +r = I.step(s,b)
      Equal.trans(+List<L.SealedStage>,I.sealed_prefix(I.stream_state(I.observe_stream(1n+k,s,b <> t))),I.sealed_prefix(I.step_state(r)),
        I.sealed_prefix(s),continue_prefix(r,b,t,k,x => rsi_observe_preserves_sealed(k,x,t)),rsi_step_preserves_sealed(s,b))

def teaching_prefix(r: H.HQBank & Result<&2,&2,H.Cut,H.Capability>,s: I.RSIState,xs: S.Bytes) ->
  {I.sealed_prefix(I.teach_state(I.teach_commit(r,s,xs))) == I.sealed_prefix(s) : +List<L.SealedStage>}:
  match r s:
    case Tuple{_,Fail{_}} _: {==}
    case Tuple{_,Done{_}} I.RSIState{L.Ledger{_,_},_}: {==}
    case Tuple{_,Done{_}} I.UninhabitedState{_,empty}: match empty:

def permitted_teach(ok: Bool,+s: I.RSIState,+b: H.HQBank,+i: U32,+xs: S.Bytes) ->
  {I.sealed_prefix(I.teach_state(D.branch(I.TeachResult,ok,
      u => I.teach_commit(I.teaching_write(H.slot_at(H.path_bits(6n,i),b),b,i,xs),s,xs),
      u => I.TeachCut{s,H.Denied{}}))) == I.sealed_prefix(s) : +List<L.SealedStage>}:
  match ok:
    case True{}: teaching_prefix(I.teaching_write(H.slot_at(H.path_bits(6n,i),b),b,i,xs),s,xs)
    case False{}: {==}

def rsi_teach_preserves_sealed(+s: I.RSIState,+xs: S.Bytes) -> A.rsi_teach_preserves_sealed(s,xs):
  +b = I.bank(I.live(s))
  +i = I.unused(8n,b,0)
  permitted_teach(I.binding_allowed(I.mode_of(I.session(s))) && (U32.is_lt(i,8) && I.nonempty(xs)),s,b,i,xs)

def rsi_seal_monotonic(s: I.RSIState) -> A.rsi_seal_monotonic(s):
  match s:
    case I.RSIState{L.Ledger{p,L.LiveStage{i,g,h,d,L.Model{f,v,r},e}},c}: {==}
    case I.UninhabitedState{_,empty}: match empty:

def successor_prefix(book: L.Ledger,l: M.Learner,p: I.Portfolio) -> {L.sealed_prefix(I.install_successor(book,l,p)) == L.sealed_prefix(book) : +List<L.SealedStage>}:
  match book:
    case L.Ledger{_,_}: {==}

def rsi_seal_extension(+s: I.RSIState) -> A.rsi_seal_extension(s):
  +b = I.persisted(s)
  +v = I.live(s)
  +next = L.seal(b,v)
  +snap = L.live_stage(b)
  Equal.trans(+List<L.SealedStage>,I.sealed_prefix(I.seal_state(I.seal_stage(s))),L.sealed_prefix(next),L.freeze(snap,L.retire(snap)) <> I.sealed_prefix(s),successor_prefix(next,I.learner(v),I.portfolio(I.session(s))),LP.seal_extension(b,v))

def wire_valid(ok: Bool,+xs: S.Bytes,f: E.Forecast,d: S.Bytes,p: H.Ports,e: E.EconomyState,h: {I.valid_counts(xs) == ok : Bool}) ->
  {I.valid_counts(I.counts(I.wire_commit(ok,xs,f,d,p,e))) == True{} : Bool}:
  match ok:
    case True{}: h
    case False{}: {==}

def rsi_predict_valid(+s: I.RSIState) -> A.rsi_predict_valid(s):
  +v = I.live(s)
  +c = I.session(s)
  +book = I.prices(v,c)
  +e = I.auction(v,book)
  +f = I.prediction(v,c,e)
  +xs = I.frequencies(256n,f,0)
  wire_valid(I.valid_counts(xs),xs,f,I.digest(v,c),I.quoted_leaf(book),e,{==})

def rsi_unoffered_hole_noop(+s: I.RSIState,+e: P.Request) -> A.rsi_unoffered_hole_noop(s,e):
  h => Equal.cong(P.Turn,I.TurnResult,t => I.publish_turn(t,s),P.turn(I.edit_view(s),e),P.Bottom{I.edit_view(s)},PP.unoffered_rejected(I.edit_view(s),e,h))

def rsi_stale_hole_noop(+s: I.RSIState,+e: P.Request) -> A.rsi_stale_hole_noop(s,e):
  h => Equal.cong(P.Turn,I.TurnResult,t => I.publish_turn(t,s),P.turn(I.edit_view(s),e),P.Bottom{I.edit_view(s)},PP.stale_rejected(I.edit_view(s),e,h))

def published_stock(+s: I.RSIState,b: U32,book: I.LeafEvidence,o: I.Observation,+l: M.Learner,q: I.ForecastCommit,r: E.Receipt) ->
  {I.total_capital(I.step_state(I.publish_step(s,b,book,o,L.resident(l),q,r))) == MP.stock(l) : Nat}:
  match s l:
    case I.RSIState{L.Ledger{_,L.LiveStage{_,_,_,_,L.Model{_,_,_},_}},_} M.Learner{_,_,_,_,_,_,_,_,_}: {==}
    case I.UninhabitedState{_,empty} _: match empty:

def settled_stock(l: M.Learner,+e: E.EconomyState,+b: U32) ->
  {MP.stock(I.settled_reader(l,e,b)) == E.total_capital(e) : Nat}:
  match l:
    case M.Learner{m,_,_,_,_,_,_,_,_}:
      +after = M.close_quote(e,b)
      Equal.trans(Nat,E.total_capital(M.funds(M.trading_market(m,after))),E.total_capital(after),E.total_capital(e),MP.trading_stock(m,after),MP.quote_settled(e,b))

def bounded_contact_stock(room: Bool,+l: M.Learner,+b: U32) ->
    {MP.stock(I.admitted_contact(room,l,b)) == MP.stock(l) : Nat}:
  match room l:
    case True{} state: MP.learning_conserves(state,b,None{})
    case False{} M.Learner{_,_,_,_,_,_,_,_,_}: {==}

def checked_stock(ok: Bool,+s: I.RSIState,+b: U32) ->
  {I.total_capital(I.step_state(I.checked_step(ok,s,b))) == I.total_capital(s) : Nat}:
  match ok:
    case False{}: {==}
    case True{}:
      +v = I.live(s)
      +c = I.session(s)
      +l = I.executable_reader(I.learner(v),I.bank(v),c)
      +book = I.prices(v,c)
      +e = I.auction(v,book)
      +priced = I.settled_reader(l,e,b)
      +next = I.portfolio_contact(c,priced,b)
      Equal.trans(Nat,I.total_capital(I.step_state(I.checked_step(True{},s,b))),MP.stock(next),I.total_capital(s),
        published_stock(s,b,book,I.excite(s,b),next,I.open_forecast(v,c,I.quoted_leaf(book),e),I.last_receipt(L.learner_funds(priced))),
        Equal.trans(Nat,MP.stock(next),MP.stock(priced),I.total_capital(s),bounded_contact_stock(I.synthesis_room(I.portfolio(c),priced),priced,b),
          Equal.trans(Nat,MP.stock(priced),E.total_capital(e),I.total_capital(s),settled_stock(l,e,b),
            EP.execute_conserves(I.funds(v),E.shortlist_order(I.funds(v),I.ids(I.quoted_leaf(book)),I.priced_rows(book),E.WorkBid{1n,1n,1n})))))

def rsi_step_conserves_capital(+s: I.RSIState,+b: U32) -> A.rsi_step_conserves_capital(s,b):
  checked_stock(I.reader_ready(I.learner(I.live(s)),b),s,b)

def within_bid(a: +Maybe<Nat>,b: +Maybe<Nat>) -> {A.within_bid(a,b) == EP.within(a,b) : Bool}:
  match a b:
    case _ None{}: {==}
    case None{} Some{_}: {==}
    case Some{x} Some{y}: {==}

def route_minimum(+now: Nat,+cpu: R.Supplier,+gpu: R.Supplier) -> A.route_minimum(now,cpu,gpu):
  +choice = R.chosen_bid(R.route(now,cpu,gpu))
  +c = R.bid(now,cpu)
  +g = R.bid(now,gpu)
  (Equal.trans(Bool,A.within_bid(choice,c),EP.within(choice,c),True{},within_bid(choice,c),EP.route_min_cpu(now,cpu,gpu)),
   Equal.trans(Bool,A.within_bid(choice,g),EP.within(choice,g),True{},within_bid(choice,g),EP.route_min_gpu(now,cpu,gpu)))

def materialized_pre_reveal(+s: L.LiveStage,+c: I.Session,+p: H.Ports,+e: E.EconomyState) ->
    A.materialized_pre_reveal(s,c,p,e):
  {==}

def zero_region_readout(b: H.HQBank,r: I.Role,a: I.Alphabet) -> A.zero_region_readout(b,r,a):
  match b:
    case H.Bank{_,_,_}: {==}

# The numerator of the ambient update after clearing the rate denominator.
# For a unit key, the multiplier of the prior state reduces to d-1.
def ambient_hamilton_numerator(+env: List<&2,Nat>) ->
  HP.q_equal(
    HP.z_correct(HP.z_scale(HP.integer_parameter(16n,env),HP.integer_input(0n,env)),HP.integer_input(8n,env),
      HP.z_sub(HP.z_real(HP.z_one()),HP.z_product(HP.integer_input(0n,env),HP.integer_input(8n,env))),HP.z_one()),
    HP.z_add(HP.z_scale(HP.z_minus(HP.integer_parameter(16n,env),HP.z_norm(HP.integer_input(8n,env))),HP.integer_input(0n,env)),
      HP.z_conj(HP.integer_input(8n,env)))):
  +s = HP.unknown_q(0n)
  +k = HP.unknown_q(8n)
  +d = HP.unknown(16n)
  HP.reflect_quaternion(HP.e_correct(HP.e_scale(d,s),k,HP.e_sub(HP.e_real(HP.e_one()),HP.e_product(s,k)),HP.e_one()),
    HP.e_add(HP.e_scale(HP.e_minus(d,HP.e_norm(k)),s),HP.e_conj(k)),env,({==},({==},({==},{==}))))

def noncompetitive_rank(+score: E.Score,id: U32,f: E.Forecast,effect: Nat,claim: +Maybe<U32>,stake: Nat,rent: Nat,
    accounts: +List<E.Account>,+prior: E.Ranking) -> A.noncompetitive_rank(score,id,f,effect,claim,stake,rent,accounts,prior):
  match score:
    case E.Nonnegative{1n+k}: {==}
    case E.Nonnegative{0n}: {==}
    case E.Negative{_}: {==}

def funded_row_parity(+ok: Bool,+row: E.Evidence,+w: E.WorkBid,+tail: +List<E.Offer>) ->
    {E.list_offer(ok,D.branch(+Maybe<E.Evidence>,ok,u => Some{row},u => None{}),w,tail) ==
      E.list_offer(ok,Some{row},w,tail) : +List<E.Offer>}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def associative_zero(bank: H.HQBank,r: I.Role,a: I.Alphabet) -> A.associative_zero(bank,r,a):
  match bank:
    case H.Bank{_,_,_}: {==}

def chosen_slots(ok: Bool,+l: I.Associative,+r: I.Associative,+n: Nat,
    hl: {A.associative_slots(l) == n : Nat},hr: {A.associative_slots(r) == n : Nat}) ->
    {A.associative_slots(D.branch(I.Associative,ok,u => l,u => r)) == n : Nat}:
  match ok:
    case True{}: hl
    case False{}: hr

def record_slots(pair: U32 & U32,+n: U32,l: U32,+t: U32) -> {A.associative_slots(I.record_cell(pair,n,l,t)) == 1n : Nat}:
  (+a,+b) = pair
  chosen_slots(U32.is_lt(n,4095),I.Cell{a,b,U32.inc(n),l,t},I.Cell{a,b,0,0,U32.add(t,U32.min(4100,U32.sub(4294967295,t)))},1n,{==},{==})

def learn_slots(+a: U32,+b: U32,+n: U32,l: U32,ticket: U32,+x: U32,modern: Bool,tag: U32) ->
    {A.associative_slots(I.learn_lanes(a,b,n,l,ticket,x,modern,tag)) == 1n : Nat}:
  pair = D.branch(U32 & U32,U32.is_ge(U32.max(I.lane_weight(a),I.lane_weight(b)),255),
    u => I.take_contact(I.half_lane(a),I.half_lane(b),x),u => I.take_contact(a,b,x))
  record_slots(I.tagged_lanes(pair,tag),n,U32.add(l,E.shannon_len(I.lane_count(modern,a,b,x,n))),ticket)

def replace_slots(+a: U32,+b: U32,+n: U32,+l: U32,+ticket: U32,+tag: U32,+x: U32) ->
    {A.associative_slots(I.replace_cell(a,b,n,l,ticket,tag,x)) == 1n : Nat}:
  +occupied = U32.is_ne(I.cell_tag(a,b),0)
  +next = Bool.pick(U32,occupied,U32.add(ticket,U32.min(4100,U32.sub(4294967295,ticket))),ticket)
  ok = occupied && I.positive_density_gain(Nat.sub(Nat.mul(8n,U32.to_nat(n)),U32.to_nat(l)),U32.to_nat(n))
  chosen_slots(ok,I.Cell{a,b,n,l,ticket},I.learn_lanes(0,0,0,0,next,x,True{},tag),1n,{==},learn_slots(0,0,0,0,next,x,True{},tag))

def associative_update_size(+t: I.Associative,+i: U32,+b: U32,+modern: Bool) -> A.associative_update_size(t,i,b,modern):
  match t:
    case I.Cell{+x,+y,+n,+l,+ticket}:
      +tag = Bool.pick(U32,modern,U32.inc(i),0)
      +a = U32.and(x,65535)
      +c = U32.and(y,65535)
      chosen_slots(U32.is_eq(tag,I.cell_tag(x,y)),I.learn_lanes(a,c,n,l,ticket,b,modern,tag),I.replace_cell(x,y,n,l,ticket,tag,b),
        1n,learn_slots(a,c,n,l,ticket,b,modern,tag),replace_slots(x,y,n,l,ticket,tag,b))
    case I.Fork{_,+left,+right}:
      +lu = I.update_cell(left,U32.shr(i),b,modern)
      +ru = I.update_cell(right,U32.shr(i),b,modern)
      hi = Equal.cong(Nat,Nat,x => Nat.add(A.associative_slots(left),x),A.associative_slots(ru),A.associative_slots(right),associative_update_size(right,U32.shr(i),b,modern))
      lo = Equal.cong(Nat,Nat,x => Nat.add(x,A.associative_slots(right)),A.associative_slots(lu),A.associative_slots(left),associative_update_size(left,U32.shr(i),b,modern))
      chosen_slots(U32.is_zero(U32.and(i,1)),I.Fork{True{},lu,right},I.Fork{True{},left,ru},
        Nat.add(A.associative_slots(left),A.associative_slots(right)),lo,hi)

def associative_genesis(d: Nat,+i: U32,+stride: U32) -> A.associative_genesis(d,i,stride):
  match d:
    case 0n: {==}
    case 1n++k:
      +next = U32.shl(stride)
      +j = U32.add(i,stride)
      +l = A.associative_slots(I.allocate_cells(k,i,next))
      +r = A.associative_slots(I.allocate_cells(k,j,next))
      +n = A.slots_at_depth(k)
      Equal.trans(Nat,Nat.add(l,r),Nat.add(n,r),Nat.add(n,n),
        Equal.cong(Nat,Nat,x => Nat.add(x,r),l,n,associative_genesis(k,i,next)),
        Equal.cong(Nat,Nat,x => Nat.add(n,x),r,n,associative_genesis(k,j,next)))

def associative_reveal(p: H.Ports,+t: I.Associative,+b: U32,+modern: Bool) -> A.associative_reveal(p,t,b,modern):
  match p:
    case H.FourPorts{+w,+x,+y,+z}:
      +one = I.update_cell(t,w,b,modern)
      +two = I.update_cell(one,x,b,modern)
      +three = I.update_cell(two,y,b,modern)
      +four = I.update_cell(three,z,b,modern)
      Equal.trans(Nat,A.associative_slots(four),A.associative_slots(three),A.associative_slots(t),
        associative_update_size(three,z,b,modern),Equal.trans(Nat,A.associative_slots(three),A.associative_slots(two),A.associative_slots(t),
          associative_update_size(two,y,b,modern),Equal.trans(Nat,A.associative_slots(two),A.associative_slots(one),A.associative_slots(t),
            associative_update_size(one,x,b,modern),associative_update_size(t,w,b,modern))))
    case H.NoPorts{}: {==}
    case H.OnePort{_}: {==}
    case H.TwoPorts{_,_}: {==}
    case H.ThreePorts{_,_,_}: {==}

def trajectory_zero(bank: H.HQBank,r: I.Role,a: I.Alphabet) -> A.trajectory_zero(bank,r,a):
  match bank:
    case H.Bank{_,_,_}: {==}
