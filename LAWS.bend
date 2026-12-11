import Base
import ./src/rsi.bend as I
import ./src/hq.bend as H
import ./src/dag.bend as D
import ./src/economy.bend as E
import ./src/router.bend as R
import ./src/sha256.bend as S
import ./src/ledger.bend as L
import ./src/mdl.bend as M
import ./src/hyperplane.bend as P

def rsi_step_preserves_sealed(+s: I.RSIState,b: U32) -> Type:
  {I.sealed_prefix(I.step_state(I.step(s,b))) == I.sealed_prefix(s) : +List<L.SealedStage>}

def rsi_observe_preserves_sealed(f: Nat,+s: I.RSIState,xs: S.Bytes) -> Type:
  {I.sealed_prefix(I.stream_state(I.observe_stream(f,s,xs))) == I.sealed_prefix(s) : +List<L.SealedStage>}

def rsi_teach_preserves_sealed(+s: I.RSIState,xs: S.Bytes) -> Type:
  {I.sealed_prefix(I.teach_state(I.teach(s,xs))) == I.sealed_prefix(s) : +List<L.SealedStage>}

def rsi_seal_monotonic(+s: I.RSIState) -> Type:
  {L.stage_id(I.live(I.seal_state(I.seal_stage(s)))) == 1n+L.stage_id(I.live(s)) : Nat}

def rsi_seal_extension(+s: I.RSIState) -> Type:
  +snap = L.live_stage(I.persisted(s))
  {I.sealed_prefix(I.seal_state(I.seal_stage(s))) == L.freeze(snap,L.retire(snap)) <> I.sealed_prefix(s) : +List<L.SealedStage>}

def rsi_step_conserves_capital(+s: I.RSIState,b: U32) -> Type:
  {I.total_capital(I.step_state(I.step(s,b))) == I.total_capital(s) : Nat}

def rsi_predict_valid(s: I.RSIState) -> Type:
  {I.valid_counts(I.counts(I.predict_next(s))) == True{} : Bool}

def rsi_denied(+s: I.RSIState,e: P.Request) -> Type:
  {I.apply_edit_hole(s,e) == I.Bottom{s} : I.TurnResult}

def hq_denied(+s: H.HQ,k: H.HQ,v: H.HQ,b: H.Rat) -> Type:
  {H.delta(s,k,v,b,False{}) == H.Kept{s} : H.CellUpdate}

def dag_metered(f: Nat,env: D.Env,x: D.Value,g: D.DAG) -> Type:
  {Nat.is_lt(0n,D.tariff_bill(D.eval(f,env,x,g))) == True{} : Bool}

def settlement_conserves(+e: E.EconomyState,id: U32,b: U32) -> Type:
  {E.total_capital(E.settle(e,id,b)) == E.total_capital(e) : Nat}

def digest_width(xs: S.Bytes) -> Type:
  {L.size(S.sha256(xs)) == 32n : Nat}

def cpu_tie(t: Nat) -> Type:
  {R.compare_bids(t,t,EQ{}) == R.TieCPU{t} : R.RouteDecision}

def noise_margin(s: U32,id: U32,l: M.Loss) -> Type:
  M.Loss{n,x,_} = l
  {Nat.is_gt(Nat.sub(Nat.mul(8n,n),x),Nat.add(80n,Nat.add(M.gamma_next(s),M.gamma_next(id)))) == True{} : Bool}

def rsi_unoffered_hole_noop(+s: I.RSIState,+e: P.Request) -> Type:
  {P.is_offered(I.edit_view(s),e) == False{} : Bool} -> rsi_denied(s,e)

def rsi_stale_hole_noop(+s: I.RSIState,+e: P.Request) -> Type:
  {P.is_current(I.edit_view(s),e) == False{} : Bool} -> rsi_denied(s,e)

def within_bid(chosen: +Maybe<Nat>,offer: +Maybe<Nat>) -> Bool:
  match chosen offer:
    case _ None{}: True{}
    case None{} Some{_}: False{}
    case Some{x} Some{y}: Nat.is_le(x,y)

def route_minimum(+now: Nat,+cpu: R.Supplier,+gpu: R.Supplier) -> Type:
  +chosen = R.chosen_bid(R.route(now,cpu,gpu))
  {within_bid(chosen,R.bid(now,cpu)) == True{} : Bool} &
    {within_bid(chosen,R.bid(now,gpu)) == True{} : Bool}

def materialized_pre_reveal(+s: L.LiveStage,+c: I.Session,+p: H.Ports,+e: E.EconomyState) -> Type:
  {I.materialize(I.open_forecast(s,c,p,e)) == I.commit(s,c,p,e) : I.ForecastCommit}

def zero_region_readout(b: H.HQBank,r: I.Role,a: I.Alphabet) -> Type:
  {I.region_readout(I.ZeroHQ{},b,r,a) == H.NoPorts{} : H.Ports}

def noncompetitive_rank(+score: E.Score,id: U32,f: E.Forecast,effect: Nat,claim: +Maybe<U32>,stake: Nat,rent: Nat,
    accounts: +List<E.Account>,+prior: E.Ranking) -> Type:
    +offer = {E.Offer{id,f,effect,claim,stake,rent,score} : E.Offer}
    {D.branch(E.Ranking,I.rankable(score),u => E.consider(offer,accounts,prior),u => prior) ==
      E.consider(offer,accounts,prior) : E.Ranking}

def associative_slots(t: I.Associative) -> Nat:
  match t:
    case I.Cell{_,_,_,_,_}: 1n
    case I.Fork{_,l,r}: Nat.add(associative_slots(l),associative_slots(r))

def associative_update_size(+t: I.Associative,i: U32,b: U32,modern: Bool) -> Type:
  {associative_slots(I.update_cell(t,i,b,modern)) == associative_slots(t) : Nat}

def associative_zero(bank: H.HQBank,r: I.Role,a: I.Alphabet) -> Type:
  {I.scale_readout(I.ZeroHQ{},bank,r,a) == H.NoPorts{} : H.Ports}

def slots_at_depth(d: Nat) -> Nat:
  match d:
    case 0n: 1n
    case 1n+k:
      +n = slots_at_depth(k)
      Nat.add(n,n)

def associative_genesis(d: Nat,i: U32,stride: U32) -> Type:
  {associative_slots(I.allocate_cells(d,i,stride)) == slots_at_depth(d) : Nat}

def associative_reveal(p: H.Ports,+t: I.Associative,b: U32,modern: Bool) -> Type:
  {associative_slots(I.update_scales(p,t,b,modern)) == associative_slots(t) : Nat}

def trajectory_zero(bank: H.HQBank,r: I.Role,a: I.Alphabet) -> Type:
  {I.trajectory_readout(I.ZeroHQ{},bank,r,a) == H.NoPorts{} : H.Ports}
