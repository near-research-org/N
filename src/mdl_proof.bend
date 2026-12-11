import Base
import ./mdl.bend as M
import ./dag.bend as D
import ./hq.bend as H
import ./economy.bend as E
import ./eco_router_proof.bend as Capital

# A dependent result predicate. The acceptance arm must provide P.
def on_admission(P: Type,r: M.Admission) -> Type:
  match r:
    case M.Admitted{_,_}: P
    case M.Rejected{_,_}: Unit

def on_pass(P: Type,v: M.Verdict) -> Type:
  match v:
    case M.Pass{}: P
    case M.Deny{_}: Unit

def installed(P: Type,paid: Bool,s: M.Market,new: M.Market,r: M.CertReceipt,h: P) -> on_admission(P,M.install(paid,s,new,r)):
  match paid:
    case False{}: Unit{}
    case True{}: h

def bought(P: Type,+m: M.Market,id: U32,+g: D.DAG,+l: M.Loss,+r: M.Record,+fee: Nat,h: P) -> on_admission(P,M.buy(m,id,g,l,r,fee)):
  match m:
    case M.Market{+s,+slot,+c,old,+e}:
      +after = E.endow_specialist(e,slot,fee)
      ok = M.exact_debit(e,after,slot,fee)
      installed(P,ok,m,M.Market{s,U32.add(slot,1),M.support(c),g,after},M.CertReceipt{s,id,M.support(c),r,l,slot,fee},h)

def purchased(P: Type,r: +Maybe<M.Record>,s: M.Market,id: U32,g: D.DAG,l: M.Loss,h: P) -> on_admission(P,M.purchase(r,s,id,g,l)):
  match r:
    case None{}: Unit{}
    case Some{M.Record{+d,e,b,f,+p}}: bought(P,s,id,g,l,M.Record{d,e,b,f,p},Nat.add(d,p),h)

def fulfilled() -> M.Obligations:
  M.Obligations{True{},True{},True{},True{},True{},True{},True{},True{}}

def judgment(o: M.Obligations) -> on_pass({o == fulfilled() : M.Obligations},M.judge(o)):
  match o:
    case M.Obligations{False{},_,_,_,_,_,_,_}: Unit{}
    case M.Obligations{True{},False{},_,_,_,_,_,_}: Unit{}
    case M.Obligations{True{},True{},False{},_,_,_,_,_}: Unit{}
    case M.Obligations{True{},True{},True{},False{},_,_,_,_}: Unit{}
    case M.Obligations{True{},True{},True{},True{},False{},_,_,_}: Unit{}
    case M.Obligations{True{},True{},True{},True{},True{},False{},_,_}: Unit{}
    case M.Obligations{True{},True{},True{},True{},True{},True{},False{},_}: Unit{}
    case M.Obligations{True{},True{},True{},True{},True{},True{},True{},False{}}: Unit{}
    case M.Obligations{True{},True{},True{},True{},True{},True{},True{},True{}}: {==}

def balance(a: M.Admission) -> Nat:
  E.total_capital(M.funds(M.resulting(a)))

def install_conserves(paid: Bool,s: M.Market,new: M.Market,r: M.CertReceipt,h: {E.total_capital(M.funds(new)) == E.total_capital(M.funds(s)) : Nat})
    -> {balance(M.install(paid,s,new,r)) == E.total_capital(M.funds(s)) : Nat}:
  match paid:
    case False{}: {==}
    case True{}: h

def buy_conserves(+m: M.Market,id: U32,g: D.DAG,l: M.Loss,r: M.Record,+fee: Nat) -> {balance(M.buy(m,id,g,l,r,fee)) == E.total_capital(M.funds(m)) : Nat}:
  match m:
    case M.Market{+s,+slot,+c,old,+e}:
      +after = E.endow_specialist(e,slot,fee)
      ok = M.exact_debit(e,after,slot,fee)
      install_conserves(ok,m,M.Market{s,U32.add(slot,1),M.support(c),g,after},M.CertReceipt{s,id,M.support(c),r,l,slot,fee},Capital.endow_conserves(e,slot,fee))

def purchase_conserves(r: +Maybe<M.Record>,s: M.Market,id: U32,g: D.DAG,l: M.Loss) -> {balance(M.purchase(r,s,id,g,l)) == E.total_capital(M.funds(s)) : Nat}:
  match r:
    case None{}: {==}
    case Some{M.Record{+d,e,b,f,+p}}: buy_conserves(s,id,g,l,M.Record{d,e,b,f,p},Nat.add(d,p))

def paid(before: E.EconomyState,outcome: M.Admission) -> Type:
  match outcome:
    case M.Rejected{_,_}: Unit
    case M.Admitted{m,M.CertReceipt{_,_,_,_,_,id,fee}}:
      {M.exact_debit(before,M.funds(m),id,fee) == True{} : Bool}

def receipt_debit(before: E.EconomyState,new: M.Market,r: M.CertReceipt) -> Bool:
  match r:
    case M.CertReceipt{_,_,_,_,_,id,fee}: M.exact_debit(before,M.funds(new),id,fee)

def install_paid(ok: Bool,before: E.EconomyState,s: M.Market,new: M.Market,r: M.CertReceipt,
    h: {ok == receipt_debit(before,new,r) : Bool}) -> paid(before,M.install(ok,s,new,r)):
  match ok r:
    case False{} _: Unit{}
    case True{} M.CertReceipt{_,_,_,_,_,+id,+fee}: Equal.sym(Bool,True{},M.exact_debit(before,M.funds(new),id,fee),h)

def buy_paid(+m: M.Market,id: U32,g: D.DAG,l: M.Loss,r: M.Record,+fee: Nat) -> paid(M.funds(m),M.buy(m,id,g,l,r,fee)):
  match m:
    case M.Market{+s,+slot,+c,old,+e}:
      +after = E.endow_specialist(e,slot,fee)
      install_paid(M.exact_debit(e,after,slot,fee),e,m,M.Market{s,U32.add(slot,1),M.support(c),g,after},M.CertReceipt{s,id,M.support(c),r,l,slot,fee},{==})

def purchase_paid(r: +Maybe<M.Record>,s: M.Market,id: U32,g: D.DAG,l: M.Loss) -> paid(M.funds(s),M.purchase(r,s,id,g,l)):
  match r:
    case None{}: Unit{}
    case Some{M.Record{+d,e,b,f,+p}}: buy_paid(s,id,g,l,M.Record{d,e,b,f,p},Nat.add(d,p))

def shares_endpoint(b: M.Boundary,r: +Maybe<M.Segment>) -> Type:
  match r:
    case None{}: Unit
    case Some{M.Segment{origin,_}}: {origin == b : M.Boundary}

def begins_at(q: H.HQ,p: H.HQ,acc: H.HQ,ok: Bool) -> shares_endpoint(M.Boundary{q,p},M.seam(q,p,acc,ok)):
  match ok:
    case True{}: {==}
    case False{}: Unit{}

def begin_result(+q: H.HQ,+p: H.HQ,r: D.EvalResult) -> shares_endpoint(M.Boundary{q,p},M.begin_segment(q,p,r)):
  match r:
    case D.Ok{D.VHQ{w,x,y,z},_}:
      +a = M.as_hq(D.VHQ{w,x,y,z})
      begins_at(q,p,a,H.valid_vector(q) && (H.valid_vector(p) && H.valid_vector(a)))
    case D.Ok{D.VUnit{},_}: Unit{}
    case D.Ok{D.VBool{_},_}: Unit{}
    case D.Ok{D.VByte{_},_}: Unit{}
    case D.Ok{D.VNat{_},_}: Unit{}
    case D.Ok{D.VInt{_},_}: Unit{}
    case D.Ok{D.VRat{_},_}: Unit{}
    case D.Ok{D.VPair{_,_},_}: Unit{}
    case D.Ok{D.VLeft{_},_}: Unit{}
    case D.Ok{D.VRight{_},_}: Unit{}
    case D.Ok{D.VNil{},_}: Unit{}
    case D.Ok{D.VCons{_,_},_}: Unit{}
    case D.Ok{D.VClosure{_,_,_,_,_},_}: Unit{}
    case D.Cut{_,_}: Unit{}

def jet_origin(g: D.DAG,b: M.Boundary) -> shares_endpoint(b,M.jet_at(g,b)):
  match b:
    case M.Boundary{q,+p}: begin_result(q,p,M.run(g,M.as_value(p)))

def continuation_seam(+s: M.Segment,+h: H.Rat,g: D.DAG) -> shares_endpoint(M.endpoint(s,h),M.continue_segment(s,h,g)):
  jet_origin(g,M.endpoint(s,h))


def true_right(a: Bool,b: Bool,h: {a && b == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}: h
    case False{}: Empty.absurd({b == True{} : Bool},Capital.impossible(h))

# Independent statement of each arithmetic obligation. Both sides retain
# the exact evaluator tariff. The certificate pays its own description.
def strict_bill(r: +Maybe<M.Record>,new_loss: Nat,old_loss: Nat) -> Type:
  match r:
    case None{}: Empty
    case Some{M.Record{d,e,b,f,p}}:
      {Cmp.is_lt(H.mag_cmp(H.mag_plus(H.mag_plus(e,M.magnitude(d)),H.mag_plus(M.magnitude(p),M.magnitude(new_loss))),
        H.mag_plus(H.mag_plus(f,M.magnitude(b)),M.magnitude(old_loss)))) == True{} : Bool}

def strict_sound(r: +Maybe<M.Record>,+nl: Nat,+ol: Nat,h: {M.improves(r,nl,ol) == True{} : Bool}) -> strict_bill(r,nl,ol):
  match r:
    case None{}: Capital.impossible(h)
    case Some{M.Record{d,e,b,f,p}}:
      +new = H.mag_plus(H.mag_plus(e,M.magnitude(d)),H.mag_plus(M.magnitude(p),M.magnitude(nl)))
      +old = H.mag_plus(H.mag_plus(f,M.magnitude(b)),M.magnitude(ol))
      true_right(H.mag_valid(256n,new) && H.mag_valid(256n,old),Cmp.is_lt(H.mag_cmp(new,old)),h)

def uniform_bar(s: U32,t: U32,l: M.Loss) -> Bool:
  M.Loss{n,x,_} = l
  Nat.is_gt(Nat.sub(Nat.mul(8n,n),x),Nat.add(80n,Nat.add(M.gamma_next(s),M.gamma_next(t))))

def noise_sound(+s: U32,+t: U32,l: M.Loss,h: {M.significant(s,t,l) == True{} : Bool}) -> {uniform_bar(s,t,l) == True{} : Bool}:
  match l:
    case M.Loss{+n,+x,+y}:
      +limit = Nat.mul(16n,n)
      true_right((Nat.is_le(n,4096n) && Nat.is_le(x,limit)) && Nat.is_le(y,limit),uniform_bar(s,t,l),h)

def true_left(a: Bool,b: Bool,h: {a && b == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: h

def same_observation(a: D.EvalResult,b: D.EvalResult,t: D.Ty) -> Type:
  match a b:
    case D.Ok{+x,_} D.Ok{+y,_}:
      ({D.inhabits(x,t) == True{} : Bool} & {D.inhabits(y,t) == True{} : Bool}) & {D.value_same(x,y) == True{} : Bool}
    case D.Cut{f,_} D.Cut{g,_}: {M.fault_same(f,g) == True{} : Bool}
    case _ _: Empty

def observation_equal(a: D.EvalResult,b: D.EvalResult,+t: D.Ty,+h: {M.outcome_same(a,b,t) == True{} : Bool}) -> same_observation(a,b,t):
  match a b:
    case D.Ok{+x,_} D.Ok{+y,_}:
      +lx = D.inhabits(x,t)
      +rx = D.inhabits(y,t)
      +equal = D.value_same(x,y)
      +typed = true_left(lx && rx,equal,h)
      ((true_left(lx,rx,typed),true_right(lx,rx,typed)),true_right(lx && rx,equal,h))
    case D.Cut{_,_} D.Cut{_,_}: h
    case D.Ok{_,_} D.Cut{_,_}: Capital.impossible(h)
    case D.Cut{_,_} D.Ok{_,_}: Capital.impossible(h)

def probe_laws(xs: +List<D.Value>,+t: D.Ty,+g: D.DAG,+old: D.DAG) -> Type:
  match xs:
    case Nil{}: Unit
    case Con{+x,tail}: same_observation(M.run(g,x),M.run(old,x),t) & probe_laws(tail,t,g,old)

def probe_agreement(xs: +List<D.Value>,+t: D.Ty,+g: D.DAG,+old: D.DAG,+h: {M.agreement(xs,t,g,old) == True{} : Bool}) -> probe_laws(xs,t,g,old):
  match xs:
    case Nil{}: Unit{}
    case Con{+x,+tail}:
      +a = M.run(g,x)
      +b = M.run(old,x)
      +front = M.outcome_same(a,b,t)
      +rest = M.agreement(tail,t,g,old)
      (observation_equal(a,b,t,true_left(front,rest,h)),probe_agreement(tail,t,g,old,true_right(front,rest,h)))

def row_laws(xs: +List<M.Demonstration>,+rows: +List<M.Demonstration>,+t: D.Ty,+g: M.Index,+old: M.Index) -> Type:
  match xs:
    case Nil{}: Unit
    case Con{M.Reduction{+x,+y},tail}:
      +prior = M.table_result(M.table_lookup(rows,x,0n),x,t,old)
      ({M.equal_read(M.output(prior),y) == True{} : Bool} & same_observation(M.cached_eval(g,x),prior,t)) &
        row_laws(tail,rows,t,g,old)

def row_agreement(xs: +List<M.Demonstration>,+rows: +List<M.Demonstration>,+t: D.Ty,+g: M.Index,+old: M.Index,
    +h: {M.table_agrees(xs,rows,t,g,old) == True{} : Bool}) -> row_laws(xs,rows,t,g,old):
  match xs:
    case Nil{}: Unit{}
    case Con{M.Reduction{+x,+y},+tail}:
      +prior = M.table_result(M.table_lookup(rows,x,0n),x,t,old)
      +actual = M.cached_eval(g,x)
      +expected = M.equal_read(M.output(prior),y)
      +equiv = M.outcome_same(actual,prior,t)
      +rest = M.table_agrees(tail,rows,t,g,old)
      +both = true_right(expected,equiv && rest,h)
      ((true_left(expected,equiv && rest,h),observation_equal(actual,prior,t,true_left(equiv,rest,both))),
       row_agreement(tail,rows,t,g,old,true_right(equiv,rest,both)))

def contract_laws(c: M.Contract,g: D.DAG,old: D.DAG) -> Type:
  match c:
    case M.Contract{_,t,xs}: probe_laws(xs,t,g,old)
    case M.Demonstrated{_,t,+rows}: row_laws(rows,rows,t,D.intern(g),D.intern(old))
    case M.Conditioned{_,inner}: contract_laws(inner,g,old)

def compared(c: M.Contract,+g: D.DAG,+old: D.DAG,h: {M.compare_contract(c,g,old) == True{} : Bool}) -> contract_laws(c,g,old):
  match c:
    case M.Contract{_,t,xs}: probe_agreement(xs,t,g,old,h)
    case M.Demonstrated{_,t,+rows}: row_agreement(rows,rows,t,D.intern(g),D.intern(old),h)
    case M.Conditioned{_,inner}: compared(inner,g,old,h)

def laws(f: M.Frozen,l: M.Loss) -> Type:
  match f l:
    case M.Frozen{+s,+t,+c,+g,+old} M.Loss{n,x,y}:
      +r = M.bill(c,g,old,s,t)
      ({M.type_check(c,g,old) == True{} : Bool} & contract_laws(c,g,old)) &
        ((strict_bill(r,0n,0n) & strict_bill(r,x,y)) & {uniform_bar(s,t,l) == True{} : Bool})

def domain_of(o: M.Obligations) -> Bool:
  M.Obligations{_,x,_,_,_,_,_,_} = o
  x

def typing_of(o: M.Obligations) -> Bool:
  M.Obligations{_,_,x,_,_,_,_,_} = o
  x

def agreement_of(o: M.Obligations) -> Bool:
  M.Obligations{_,_,_,x,_,_,_,_} = o
  x

def cost_of(o: M.Obligations) -> Bool:
  M.Obligations{_,_,_,_,_,x,_,_} = o
  x

def future_of(o: M.Obligations) -> Bool:
  M.Obligations{_,_,_,_,_,_,x,_} = o
  x

def noise_of(o: M.Obligations) -> Bool:
  M.Obligations{_,_,_,_,_,_,_,x} = o
  x


def semantic(ready: Bool,+s: U32,+t: U32,+c: M.Contract,+g: D.DAG,+old: D.DAG,+l: M.Loss,
    +h: {M.bounded_checks(ready,s,t,c,g,old,l) == fulfilled() : M.Obligations}) -> laws(M.Frozen{s,t,c,g,old},l):
  match ready l:
    case False{} loss:
      wrong = Equal.cong(M.Obligations,Bool,domain_of,M.invalid_domain(M.reusable(g)),fulfilled(),h)
      Empty.absurd(laws(M.Frozen{s,t,c,g,old},loss),Capital.impossible(wrong))
    case True{} M.Loss{n,+x,+y}:
      +r = M.bill(c,g,old,s,t)
      +o = M.assess(s,t,c,g,old,l,r)
      ((Equal.cong(M.Obligations,Bool,typing_of,o,fulfilled(),h),compared(c,g,old,Equal.cong(M.Obligations,Bool,agreement_of,o,fulfilled(),h))),
       ((strict_sound(r,0n,0n,Equal.cong(M.Obligations,Bool,cost_of,o,fulfilled(),h)),
         strict_sound(r,x,y,Equal.cong(M.Obligations,Bool,future_of,o,fulfilled(),h))),
         noise_sound(s,t,l,Equal.cong(M.Obligations,Bool,noise_of,o,fulfilled(),h))))

def full_semantics(f: M.Frozen,+l: M.Loss,h: {M.checks(f,l) == fulfilled() : M.Obligations}) -> laws(f,l):
  match f:
    case M.Frozen{s,t,+c,g,old}: semantic(M.contract_ok(c),s,t,c,g,old,l,h)

def mapped_pass(P: Type,Q: Type,v: M.Verdict,h: on_pass(P,v),f: P -> Q) -> on_pass(Q,v):
  match v:
    case M.Deny{_}: Unit{}
    case M.Pass{}: f(h)

def publish_laws(v: M.Verdict,f: M.Frozen,+l: M.Loss,+m: M.Market,w: {M.screen(f,l) == v : M.Verdict},h: on_pass(laws(f,l),v)) ->
    on_admission(laws(f,l),M.settle_checks(v,f,l,m,w)) & paid(M.funds(m),M.settle_checks(v,f,l,m,w)):
  match v f:
    case M.Deny{_} M.Frozen{_,_,_,_,_}: (Unit{},Unit{})
    case M.Pass{} M.Frozen{+s,+t,+c,+g,+old}:
      +r = M.bill(c,g,old,s,t)
      (purchased(laws(f,l),r,m,t,g,l,h),purchase_paid(r,m,t,g,l))

def checked_laws(valid: Bool,+t: M.TrialCommit,+l: M.Loss,+m: M.Market,id: U32,cursor: U32,-w: {M.current(t,m,id,cursor,l) == valid : Bool}) ->
    on_admission(laws(M.frozen(t),l),M.close_commit(valid,t,l,m,id,cursor,w)) & paid(M.funds(M.release_trial(m)),M.close_commit(valid,t,l,m,id,cursor,w)):
  match valid:
    case False{}: (Unit{},Unit{})
    case True{}:
      +f = M.frozen(t)
      +o = M.checks(f,l)
      p = mapped_pass({o == fulfilled() : M.Obligations},laws(f,l),M.judge(o),judgment(o),h => full_semantics(f,l,h))
      publish_laws(M.screen(f,l),f,l,M.release_trial(m),{==},p)

def released_capital(i: Nat,+t: Nat,+esc: Nat,r: E.Located,n: U32,p: E.Pending,receipt: E.Receipt) ->
    {E.total_capital(M.released(i,t,esc,r,n,p,receipt)) == Nat.add(Capital.located_sum(r),Nat.add(esc,t)) : Nat}:
  match r:
    case E.Located{+credit,+others}:
      +sum = E.sum_accounts(others)
      %Equal.sym(Nat,Nat.add(Nat.add(credit,sum),Nat.add(esc,t)),Nat.add(credit,Nat.add(sum,Nat.add(esc,t))),Capital.assoc(credit,sum,Nat.add(esc,t))) : {Nat.add(sum,Nat.add(esc,Nat.add(credit,t))) == _ : Nat}
      %Capital.swap_front(sum,credit,Nat.add(esc,t)) : {Nat.add(sum,Nat.add(esc,Nat.add(credit,t))) == _ : Nat}
      Equal.cong(Nat,Nat,r => Nat.add(sum,r),Nat.add(esc,Nat.add(credit,t)),Nat.add(credit,Nat.add(esc,t)),Capital.swap_front(esc,credit,t))

def release_conserves(m: M.Market) -> {E.total_capital(M.funds(M.release_trial(m))) == E.total_capital(M.funds(m)) : Nat}:
  match m:
    case M.Market{_,+slot,_,_,E.EconomyState{i,+t,+esc,+ac,n,p,r}}:
      %Capital.locate_sum(ac,slot) : {E.total_capital(M.released(i,t,esc,E.locate(ac,slot),n,p,r)) == Nat.add(_,Nat.add(esc,t)) : Nat}
      released_capital(i,t,esc,E.locate(ac,slot),n,p,r)

def settle_conserves(v: M.Verdict,f: M.Frozen,l: M.Loss,+m: M.Market,w: {M.screen(f,l) == v : M.Verdict}) ->
    {balance(M.settle_checks(v,f,l,m,w)) == E.total_capital(M.funds(m)) : Nat}:
  match v f:
    case M.Deny{_} M.Frozen{_,_,_,_,_}: {==}
    case M.Pass{} M.Frozen{s,+t,c,+g,old}: purchase_conserves(M.bill(c,g,old,s,t),m,t,g,l)

def closed_conserves(ok: Bool,+t: M.TrialCommit,+l: M.Loss,+m: M.Market,id: U32,cursor: U32,-w: {M.current(t,m,id,cursor,l) == ok : Bool}) -> {balance(M.close_commit(ok,t,l,m,id,cursor,w)) == E.total_capital(M.funds(m)) : Nat}:
  match ok:
    case False{}: {==}
    case True{}:
      +f = M.frozen(t)
      %release_conserves(m) : {balance(M.settle_checks(M.screen(f,l),f,l,M.release_trial(m),{==})) == _ : Nat}
      settle_conserves(M.screen(f,l),f,l,M.release_trial(m),{==})

# The receipt is produced at the final live contact. Its theorem uses
# the forecast held in the preceding reader and the newly observed octet.
def sound_close(+valid: Bool,+commit: M.TrialCommit,+loss: M.Loss,+m: M.Market,+id: U32,+cursor: U32,-w: {M.current(commit,m,id,cursor,loss) == valid : Bool}) ->
    (on_admission(laws(M.frozen(commit),loss),M.close_commit(valid,commit,loss,m,id,cursor,w)) &
      paid(M.funds(M.release_trial(m)),M.close_commit(valid,commit,loss,m,id,cursor,w))) &
      {balance(M.close_commit(valid,commit,loss,m,id,cursor,w)) == E.total_capital(M.funds(m)) : Nat}:
  (checked_laws(valid,commit,loss,m,id,cursor,w),closed_conserves(valid,commit,loss,m,id,cursor,w))

def live_sound(ok: Bool,+t: M.TrialCommit,+reader: M.Frame,+l: M.Loss,+byte: U32,+m: M.Market,+id: U32,+cursor: U32) ->
    (on_admission(laws(M.frozen(t),M.charge(l,reader,byte)),D.branch(M.Admission,ok,
        u => M.close_validation(M.validate_byte(M.Validation{t,reader,l},byte),m,id,cursor),u => M.Rejected{m,M.TraceMismatch{}})) &
     paid(M.funds(M.release_trial(m)),D.branch(M.Admission,ok,
        u => M.close_validation(M.validate_byte(M.Validation{t,reader,l},byte),m,id,cursor),u => M.Rejected{m,M.TraceMismatch{}}))) &
     {balance(D.branch(M.Admission,ok,u => M.close_validation(M.validate_byte(M.Validation{t,reader,l},byte),m,id,cursor),
        u => M.Rejected{m,M.TraceMismatch{}})) == E.total_capital(M.funds(m)) : Nat}:
  match ok:
    case False{}: ((Unit{},Unit{}),{==})
    case True{}:
      +loss = M.charge(l,reader,byte)
      sound_close(M.current(t,m,id,cursor,loss),t,loss,m,id,cursor,{==})

def funded_soundness(+m: M.Market,+id: U32,a: M.Alphabet,f: M.Frame,s: M.Search,+t: M.TrialCommit,+reader: M.Frame,+l: M.Loss,
    previous: +Maybe<M.Admission>,+cursor: U32,h: Nat,+byte: U32) ->
    (on_admission(laws(M.frozen(t),M.charge(l,reader,byte)),M.admit_priced(M.Learner{m,id,a,f,s,M.Validating{1n,M.Validation{t,reader,l}},previous,cursor,h},byte)) &
     paid(M.funds(M.release_trial(m)),M.admit_priced(M.Learner{m,id,a,f,s,M.Validating{1n,M.Validation{t,reader,l}},previous,cursor,h},byte))) &
     {balance(M.admit_priced(M.Learner{m,id,a,f,s,M.Validating{1n,M.Validation{t,reader,l}},previous,cursor,h},byte)) == E.total_capital(M.funds(m)) : Nat}:
  live_sound(U32.is_lt(byte,256) && U32.is_ne(cursor,4294967295),t,reader,l,byte,m,id,U32.inc(cursor))

def rejected(a: M.Admission) -> Bool:
  match a:
    case M.Rejected{_,_}: True{}
    case M.Admitted{_,_}: False{}

def below_bar(f: M.Frozen,l: M.Loss) -> Type:
  match f:
    case M.Frozen{s,t,_,_,_}: {uniform_bar(s,t,l) == False{} : Bool}

def refute_gain(f: M.Frozen,l: M.Loss,outcome: M.Admission,bad: below_bar(f,l),sound: on_admission(laws(f,l),outcome)) ->
    {rejected(outcome) == True{} : Bool}:
  match f l outcome:
    case M.Frozen{s,t,_,_,_} M.Loss{_,_,_} M.Rejected{_,_}: {==}
    case M.Frozen{+s,+t,_,_,_} M.Loss{n,x,y} M.Admitted{_,_}:
      Tuple{_,Tuple{_,passed}} = sound
      Empty.absurd({False{} == True{} : Bool},Capital.impossible(Equal.trans(Bool,False{},uniform_bar(s,t,l),True{},
        Equal.sym(Bool,uniform_bar(s,t,l),False{},bad),passed)))

def evidence_for_refutation(f: M.Frozen,l: M.Loss,+r: M.Admission,e: E.EconomyState,total: Nat,bad: below_bar(f,l),
    h: (on_admission(laws(f,l),r) & paid(e,r)) & {balance(r) == total : Nat}) -> {rejected(r) == True{} : Bool}:
  Tuple{Tuple{sound,_},_} = h
  refute_gain(f,l,r,bad,sound)

def funded_refutation(+m: M.Market,+id: U32,+a: M.Alphabet,+f: M.Frame,+s: M.Search,+t: M.TrialCommit,+reader: M.Frame,+l: M.Loss,
    +previous: +Maybe<M.Admission>,+cursor: U32,+h: Nat,+byte: U32,bad: below_bar(M.frozen(t),M.charge(l,reader,byte))) ->
    {rejected(M.admit_priced(M.Learner{m,id,a,f,s,M.Validating{1n,M.Validation{t,reader,l}},previous,cursor,h},byte)) == True{} : Bool}:
  evidence_for_refutation(M.frozen(t),M.charge(l,reader,byte),M.admit_priced(M.Learner{m,id,a,f,s,M.Validating{1n,M.Validation{t,reader,l}},previous,cursor,h},byte),
    M.funds(M.release_trial(m)),E.total_capital(M.funds(m)),bad,funded_soundness(m,id,a,f,s,t,reader,l,previous,cursor,h,byte))

# External replay reads chronological observations and reconstructs each
# forecast from the frozen graph pair. The live fold stores just its frame
# and totals. These two computations agree after every accepted octet.
def trace_loss(v: M.Validation) -> M.Loss:
  M.Validation{_,_,l} = v
  l

def live_trace(xs: +List<U32>,v: M.Validation) -> M.Validation:
  match xs:
    case Nil{}: v
    case Con{x,t}: live_trace(t,M.validate_byte(v,x))

def octet_interval(fuel: Nat,xs: +List<U32>) -> Type:
  match fuel xs:
    case _ Nil{}: Unit
    case 0n Con{_,_}: Empty
    case 1n+k Con{x,t}: {U32.is_lt(x,256) == True{} : Bool} & octet_interval(k,t)

def authenticated_replay(fuel: Nat,xs: +List<U32>,+t: M.TrialCommit,+frame: M.Frame,+loss: M.Loss,h: octet_interval(fuel,xs)) ->
    {M.score(fuel,xs,M.declared(M.frozen(t)),M.prepare(M.frozen(t)),M.trial_alphabet(t),frame,loss) ==
      Some{trace_loss(live_trace(xs,M.Validation{t,frame,loss}))} : +Maybe<M.Loss>}:
  match fuel xs:
    case _ Nil{}: {==}
    case 0n Con{x,xs}: Empty.absurd({None{} == Some{trace_loss(live_trace(x <> xs,M.Validation{t,frame,loss}))} : +Maybe<M.Loss>},h)
    case 1n++k Con{+x,+xs}:
      Tuple{octet,rest} = h
      +c = M.declared(M.frozen(t))
      +programs = M.prepare(M.frozen(t))
      +alpha = M.trial_alphabet(t)
      +next = M.next_frame(M.reveal(frame,c,alpha,Some{programs},x))
      +sum = M.charge(loss,frame,x)
      %Equal.sym(Bool,U32.is_lt(x,256),True{},octet) : {D.branch(+Maybe<M.Loss>,_,u => M.score(k,xs,c,programs,alpha,next,sum),
        u => None{}) == Some{trace_loss(live_trace(xs,M.Validation{t,next,sum}))} : +Maybe<M.Loss>}
      authenticated_replay(k,xs,t,next,sum,rest)

def replay_from_commit(+t: M.TrialCommit,+xs: +List<U32>,h: octet_interval(4096n,xs)) ->
    {M.score(4096n,xs,M.declared(M.frozen(t)),M.prepare(M.frozen(t)),M.trial_alphabet(t),M.empty_frame(),M.Loss{0n,0n,0n}) ==
      Some{trace_loss(live_trace(xs,M.begin_validation(t)))} : +Maybe<M.Loss>}:
  authenticated_replay(4096n,xs,t,M.empty_frame(),M.Loss{0n,0n,0n},h)

def learning_authentic(+state: M.Learner,+x: U32,external: +Maybe<M.Episode>) ->
    {M.learning_step(state,x,external) == M.learning_step(state,x,None{}) : M.Learner}:
  match state:
    case M.Learner{_,_,_,_,_,_,_,_,_}: {==}

def last_result(l: M.Learner) -> +Maybe<M.Admission>:
  M.Learner{_,_,_,_,_,_,r,_,_} = l
  r

def final_contact(v: M.Validation,c: M.Contact,m: M.Market,id: U32,a: M.Alphabet,s: M.Search,x: U32,cursor: U32,h: Nat) ->
    {last_result(M.advance_contact(M.Validating{1n,v},c,m,id,a,s,x,cursor,h)) == Some{M.last_contact(v,m,id,cursor,x)} : +Maybe<M.Admission>}:
  match c:
    case M.Contact{_,_}: {==}

def closed_by_learning(+m: M.Market,+id: U32,+a: M.Alphabet,+f: M.Frame,+s: M.Search,+v: M.Validation,+previous: +Maybe<M.Admission>,+cursor: U32,+h: Nat,+x: U32,
    +ok: {U32.is_lt(x,256) && U32.is_ne(cursor,4294967295) == True{} : Bool}) ->
    {last_result(M.learning_step(M.Learner{m,id,a,f,s,M.Validating{1n,v},previous,cursor,h},x,None{})) ==
       Some{M.admit_priced(M.Learner{m,id,a,f,s,M.Validating{1n,v},previous,cursor,h},x)} : +Maybe<M.Admission>}:
  +state = {M.Learner{m,id,a,f,s,M.Validating{1n,v},previous,cursor,h} : M.Learner}
  +eligible = U32.is_lt(x,256) && U32.is_ne(cursor,4294967295)
  +alpha = M.learn_symbol(a,x)
  +contact = M.reveal(f,M.market_domain(m),alpha,M.installed(m),x)
  +next = U32.inc(cursor)
  %Equal.sym(Bool,eligible,True{},ok) : {last_result(D.branch(M.Learner,_,u => M.advance_contact(M.Validating{1n,v},contact,m,id,alpha,s,x,next,h),u => state)) ==
    Some{D.branch(M.Admission,eligible,u => M.last_contact(v,m,id,next,x),u => M.Rejected{m,M.TraceMismatch{}})} : +Maybe<M.Admission>}
  %Equal.sym(Bool,eligible,True{},ok) : {last_result(M.advance_contact(M.Validating{1n,v},contact,m,id,alpha,s,x,next,h)) ==
    Some{D.branch(M.Admission,_,u => M.last_contact(v,m,id,next,x),u => M.Rejected{m,M.TraceMismatch{}})} : +Maybe<M.Admission>}
  final_contact(v,contact,m,id,alpha,s,x,next,h)

def stock(s: M.Learner) -> Nat:
  M.Learner{m,_,_,_,_,_,_,_,_} = s
  E.total_capital(M.funds(m))

def opening_stock(o: M.Opening) -> Nat:
  M.Opening{m,_} = o
  E.total_capital(M.funds(m))

def opening_branch(ok: Bool,+before: M.Market,+after: M.Market,p: M.Pending,
    h: {E.total_capital(M.funds(after)) == E.total_capital(M.funds(before)) : Nat}) ->
    {opening_stock(D.branch(M.Opening,ok,u => M.Opening{after,p},u => M.Opening{before,M.Vacant{}})) == E.total_capital(M.funds(before)) : Nat}:
  match ok:
    case False{}: {==}
    case True{}: h

def funded_stock(+m: M.Market,+g: D.DAG,+id: U32,+a: M.Alphabet,+cursor: U32,+n: Nat) ->
    {opening_stock(M.fund_trial(m,g,id,a,cursor,n)) == E.total_capital(M.funds(m)) : Nat}:
  match m:
    case M.Market{+stage,+slot,+c,+old,+e}:
      +after = E.endow_specialist(e,slot,1n)
      +terms = {M.Frozen{stage,id,c,g,old} : M.Frozen}
      commit = {M.TrialCommit{terms,a,cursor,n,M.comparator_digest(terms),slot,1n} : M.TrialCommit}
      opening_branch(M.horizon_room(cursor,n) && M.exact_debit(e,after,slot,1n),
        m,M.Market{stage,slot,c,old,after},M.Validating{n,M.begin_validation(commit)},Capital.endow_conserves(e,slot,1n))

def awaiting_stock(ready: Bool,k: Nat,+m: M.Market,g: D.DAG,id: U32,a: M.Alphabet,cursor: U32,n: Nat) ->
    {opening_stock(M.await_frame(ready,k,m,g,id,a,cursor,n)) == E.total_capital(M.funds(m)) : Nat}:
  match ready k:
    case True{} _: funded_stock(m,g,id,a,cursor,n)
    case False{} 0n: {==}
    case False{} 1n+_: {==}

def starting_stock(g: +Maybe<D.DAG>,+m: M.Market,id: U32,a: M.Alphabet,f: M.Frame,cursor: U32,n: Nat) ->
    {opening_stock(M.start(g,m,id,a,f,cursor,n)) == E.total_capital(M.funds(m)) : Nat}:
  match g:
    case None{}: {==}
    case Some{v}: awaiting_stock(M.aligned(f),256n,m,v,id,a,cursor,n)

def opened_stock(o: M.Opening,id: U32,a: M.Alphabet,f: M.Frame,s: M.Search,cursor: U32,n: Nat) ->
    {stock(M.opened_trial(o,id,a,f,s,cursor,n)) == opening_stock(o) : Nat}:
  match o:
    case M.Opening{_,_}: {==}

def scheduled_stock(done: Bool,+m: M.Market,+id: U32,+a: M.Alphabet,+f: M.Frame,+prev: +Maybe<M.Episode>,+anchor: +Maybe<M.Episode>,
    phase: U32,+g: +Maybe<D.DAG>,+fresh: +Maybe<M.Episode>,+epoch: M.Epoch,+cursor: U32,+n: Nat) ->
    {stock(M.schedule(done,m,id,a,f,prev,anchor,phase,g,fresh,epoch,cursor,n)) == E.total_capital(M.funds(m)) : Nat}:
  match done:
    case False{}: {==}
    case True{}:
      +o = M.start(g,m,U32.sub(id,1),a,f,cursor,n)
      +s = {M.Search{anchor,fresh,0,None{},epoch} : M.Search}
      Equal.trans(Nat,stock(M.opened_trial(o,id,a,f,s,cursor,n)),opening_stock(o),E.total_capital(M.funds(m)),
        opened_stock(o,id,a,f,s,cursor,n),starting_stock(g,m,U32.sub(id,1),a,f,cursor,n))

def enumerated_stock(open: Bool,+m: M.Market,+id: U32,+a: M.Alphabet,+f: M.Frame,s: M.Search,+fresh: +Maybe<M.Episode>,cursor: U32,n: Nat) ->
    {stock(M.enumerate_open(open,m,id,a,f,s,fresh,cursor,n)) == E.total_capital(M.funds(m)) : Nat}:
  match open s:
    case False{} _: {==}
    case True{} M.Search{None{},_,_,_,_}: {==}
    case True{} M.Search{Some{_},None{},_,_,_}: {==}
    case True{} M.Search{Some{+prev},Some{+anchor},+phase,best,epoch}:
      scheduled_stock(U32.is_eq(phase,72),m,U32.add(id,1),a,f,Some{prev},Some{anchor},phase,
        M.cheaper(best,M.competitive(m,M.synthesize(M.rule(phase),prev,anchor),id)),fresh,epoch,cursor,n)

def observed_stock(m: M.Market,e: +Maybe<M.Episode>) ->
    {E.total_capital(M.funds(M.add_observation(m,e))) == E.total_capital(M.funds(m)) : Nat}:
  match m:
    case M.Market{_,_,_,_,_}: {==}

def validation_stock(v: M.Validation,+m: M.Market,+id: U32,+cursor: U32) ->
    {balance(M.close_validation(v,m,id,cursor)) == E.total_capital(M.funds(m)) : Nat}:
  match v:
    case M.Validation{+t,_,+l}: closed_conserves(M.current(t,m,id,cursor,l),t,l,m,id,cursor,{==})

def contact_stock(p: M.Pending,c: M.Contact,+m: M.Market,+id: U32,+a: M.Alphabet,+s: M.Search,+byte: U32,+cursor: U32,+n: Nat) ->
    {stock(M.advance_contact(p,c,m,id,a,s,byte,cursor,n)) == E.total_capital(M.funds(m)) : Nat}:
  match p c:
    case M.Vacant{} M.Contact{+f,+e}:
      +added = M.add_observation(m,e)
      Equal.trans(Nat,stock(M.enumerate(added,id,a,f,s,e,cursor,n)),E.total_capital(M.funds(added)),E.total_capital(M.funds(m)),
        enumerated_stock(U32.is_ne(id,4294967295),added,id,a,f,s,e,cursor,n),observed_stock(m,e))
    case M.Aligning{1n++k,+g,+t} M.Contact{+f,_}:
      +o = M.await_frame(M.aligned(f),k,m,g,t,a,cursor,n)
      Equal.trans(Nat,stock(M.opened_trial(o,id,a,f,s,cursor,n)),opening_stock(o),E.total_capital(M.funds(m)),
        opened_stock(o,id,a,f,s,cursor,n),awaiting_stock(M.aligned(f),k,m,g,t,a,cursor,n))
    case M.Validating{1n+0n,v} M.Contact{_,_}: validation_stock(M.validate_byte(v,byte),m,id,cursor)
    case M.Validating{1n+(1n+k),_} M.Contact{_,_}: {==}
    case M.Validating{0n,_} M.Contact{_,_}: {==}
    case M.Aligning{0n,_,_} M.Contact{_,_}: {==}

def stock_branch(ok: Bool,+state: M.Learner,+next: M.Learner,h: {stock(next) == stock(state) : Nat}) ->
    {stock(D.branch(M.Learner,ok,u => next,u => state)) == stock(state) : Nat}:
  match ok:
    case True{}: h
    case False{}: {==}

def learning_conserves(+state: M.Learner,+byte: U32,trace: +Maybe<M.Episode>) ->
    {stock(M.learning_step(state,byte,trace)) == stock(state) : Nat}:
  match state:
    case M.Learner{+m,+id,+a,+f,+s,+p,_,+cursor,+n}:
      +alpha = M.learn_symbol(a,byte)
      +contact = M.reveal(f,M.market_domain(m),alpha,M.installed(m),byte)
      +end = U32.inc(cursor)
      stock_branch(U32.is_lt(byte,256) && U32.is_ne(cursor,4294967295),state,M.advance_contact(p,contact,m,id,alpha,s,byte,end,n),
        contact_stock(p,contact,m,id,alpha,s,byte,end,n))

def quote_branch(ok: Bool,+e: E.EconomyState,+id: U32,+row: E.Evidence) ->
    {E.total_capital(D.branch(E.EconomyState,ok,u => E.choose_shortlist(e,[id],[row],E.WorkBid{1n,1n,1n}),u => e)) == E.total_capital(e) : Nat}:
  match ok:
    case False{}: {==}
    case True{}: Capital.execute_conserves(e,E.shortlist_order(e,[id],[row],E.WorkBid{1n,1n,1n}))

def quote_stock(m: M.Market,f: M.Frame,s: M.Search) ->
    {E.total_capital(M.quote_live(m,f,s)) == E.total_capital(M.funds(m)) : Nat}:
  match m f s:
    case M.Market{_,+slot,_,_,e} M.Frame{M.Respond{_,Con{x,_},_},_,_,_} M.Search{_,_,_,_,M.Epoch{_,g,c}}:
      +id = U32.sub(slot,1)
      quote_branch(U32.is_ne(slot,0),e,id,E.Evidence{id,M.forecast(Some{x}),U32.to_nat(id),True{},g,c})
    case M.Market{_,_,_,_,_} M.Frame{M.Capture{},_,_,_} _: {==}
    case M.Market{_,_,_,_,_} M.Frame{M.Respond{_,Nil{},_},_,_,_} _: {==}

def quote_settled(+e: E.EconomyState,b: U32) ->
    {E.total_capital(M.close_quote(e,b)) == E.total_capital(e) : Nat}:
  match e:
    case E.EconomyState{_,_,_,_,_,E.Idle{},_}: {==}
    case E.EconomyState{_,_,_,_,_,E.Reserved{+tx,_},_}: Capital.settle_conserves(e,tx,b)

def trading_stock(m: M.Market,e: E.EconomyState) -> {E.total_capital(M.funds(M.trading_market(m,e))) == E.total_capital(e) : Nat}:
  match m:
    case M.Market{_,_,_,_,_}: {==}

def priced_stock(+l: M.Learner,+byte: U32) -> {stock(M.priced_state(l,byte)) == stock(l) : Nat}:
  match l:
    case M.Learner{+m,_,_,+f,+s,_,_,_,_}:
      +quoted = M.quote_live(m,f,s)
      +settled = M.close_quote(quoted,byte)
      Equal.trans(Nat,stock(M.priced_state(l,byte)),E.total_capital(settled),stock(l),trading_stock(m,settled),
        Equal.trans(Nat,E.total_capital(settled),E.total_capital(quoted),stock(l),quote_settled(quoted,byte),quote_stock(m,f,s)))

def available_stock(ok: Bool,+s: M.Learner,+byte: U32) -> {stock(M.available_byte(ok,s,byte)) == stock(s) : Nat}:
  match ok:
    case False{}: {==}
    case True{}:
      +p = M.priced_state(s,byte)
      Equal.trans(Nat,stock(M.learning_step(p,byte,None{})),stock(p),stock(s),learning_conserves(p,byte,None{}),priced_stock(s,byte))

def advance_conserves(+state: M.Learner,+byte: U32,trace: +Maybe<M.Episode>) ->
    {stock(M.advance(state,byte,trace)) == stock(state) : Nat}:
  match state:
    case M.Learner{_,_,_,_,_,_,_,cursor,_}: available_stock(U32.is_lt(byte,256) && U32.is_ne(cursor,4294967295),state,byte)

def observed_fold(xs: +List<U32>,s: M.Learner) -> M.Learner:
  match xs:
    case Nil{}: s
    case Con{x,t}: observed_fold(t,M.advance(s,x,None{}))

def fold_conserves(xs: +List<U32>,+s: M.Learner) -> {stock(observed_fold(xs,s)) == stock(s) : Nat}:
  match xs:
    case Nil{}: {==}
    case Con{+x,+t}:
      +p = M.advance(s,x,None{})
      Equal.trans(Nat,stock(observed_fold(t,p)),stock(p),stock(s),fold_conserves(t,p),advance_conserves(s,x,None{}))

def training_authentic(+state: M.Learner,+x: U32,external: +Maybe<M.Episode>) ->
    {M.advance(state,x,external) == M.advance(state,x,None{}) : M.Learner}:
  match state:
    case M.Learner{_,_,_,_,_,_,_,_,_}: {==}

def valid_contact(l: M.Learner,x: U32) -> Bool:
  M.Learner{_,_,_,_,_,_,_,cursor,_} = l
  U32.is_lt(x,256) && U32.is_ne(cursor,4294967295)

def closing_branch(ok: Bool,+s: M.Learner,+m: M.Market,+x: U32,h: {ok == True{} : Bool},
    proof: {last_result(M.learning_step(M.priced_state(s,x),x,None{})) == Some{M.admit_priced(M.priced_state(s,x),x)} : +Maybe<M.Admission>}) ->
    {last_result(M.available_byte(ok,s,x)) ==
       Some{D.branch(M.Admission,ok,u => M.admit_priced(M.priced_state(s,x),x),u => M.Rejected{m,M.TraceMismatch{}})} : +Maybe<M.Admission>}:
  match ok:
    case False{}: Empty.absurd({last_result(s) == Some{M.Rejected{m,M.TraceMismatch{}}} : +Maybe<M.Admission>},Capital.impossible(h))
    case True{}: proof

def closed_by_advance(+m: M.Market,+id: U32,+a: M.Alphabet,+f: M.Frame,+s: M.Search,+v: M.Validation,+previous: +Maybe<M.Admission>,+cursor: U32,+h: Nat,+x: U32,
    +ok: {U32.is_lt(x,256) && U32.is_ne(cursor,4294967295) == True{} : Bool}) ->
    {last_result(M.advance(M.Learner{m,id,a,f,s,M.Validating{1n,v},previous,cursor,h},x,None{})) ==
       Some{M.live_admission(M.Learner{m,id,a,f,s,M.Validating{1n,v},previous,cursor,h},x)} : +Maybe<M.Admission>}:
  +state = {M.Learner{m,id,a,f,s,M.Validating{1n,v},previous,cursor,h} : M.Learner}
  +q = M.quote_live(m,f,s)
  closing_branch(valid_contact(state,x),state,m,x,ok,
    closed_by_learning(M.trading_market(m,M.close_quote(q,x)),id,a,f,M.contact_epoch(q,s,x),v,previous,cursor,h,x,ok))

def sound_arm(ok: Bool,-P: Type,+r: M.Admission,+old: M.Market,h: on_admission(P,r)) ->
    on_admission(P,D.branch(M.Admission,ok,u => r,u => M.Rejected{old,M.TraceMismatch{}})):
  match ok:
    case False{}: Unit{}
    case True{}: h

def chosen_laws(-P: Type,+r: M.Admission,e: E.EconomyState,total: Nat,
    h: (on_admission(P,r) & paid(e,r)) & {balance(r) == total : Nat}) -> on_admission(P,r):
  Tuple{Tuple{verified,_},_} = h
  verified

def live_admission_soundness(+m: M.Market,+id: U32,+a: M.Alphabet,+f: M.Frame,+s: M.Search,+t: M.TrialCommit,+reader: M.Frame,+l: M.Loss,
    +previous: +Maybe<M.Admission>,+cursor: U32,+h: Nat,+byte: U32) ->
    on_admission(laws(M.frozen(t),M.charge(l,reader,byte)),M.live_admission(M.Learner{m,id,a,f,s,M.Validating{1n,M.Validation{t,reader,l}},previous,cursor,h},byte)):
  +state = {M.Learner{m,id,a,f,s,M.Validating{1n,M.Validation{t,reader,l}},previous,cursor,h} : M.Learner}
  +q = M.quote_live(m,f,s)
  +paid_m = M.trading_market(m,M.close_quote(q,byte))
  +r = M.admit_priced(M.priced_state(state,byte),byte)
  sound_arm(valid_contact(state,byte),laws(M.frozen(t),M.charge(l,reader,byte)),r,m,chosen_laws(laws(M.frozen(t),M.charge(l,reader,byte)),r,M.funds(M.release_trial(paid_m)),E.total_capital(M.funds(paid_m)),
    funded_soundness(paid_m,id,a,f,M.contact_epoch(q,s,byte),t,reader,l,previous,cursor,h,byte)))

def live_uniform_refutation(+m: M.Market,+id: U32,+a: M.Alphabet,+f: M.Frame,+s: M.Search,+t: M.TrialCommit,+reader: M.Frame,+l: M.Loss,
    +previous: +Maybe<M.Admission>,+cursor: U32,+h: Nat,+byte: U32,bad: below_bar(M.frozen(t),M.charge(l,reader,byte))) ->
    {rejected(M.live_admission(M.Learner{m,id,a,f,s,M.Validating{1n,M.Validation{t,reader,l}},previous,cursor,h},byte)) == True{} : Bool}:
  +r = M.live_admission(M.Learner{m,id,a,f,s,M.Validating{1n,M.Validation{t,reader,l}},previous,cursor,h},byte)
  refute_gain(M.frozen(t),M.charge(l,reader,byte),r,bad,live_admission_soundness(m,id,a,f,s,t,reader,l,previous,cursor,h,byte))

def parser_visits(r: M.ParserRun) -> Nat:
  M.ParserRun{_,n} = r
  n

def zero_le(n: Nat) -> {Nat.is_le(0n,n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+k: {==}

def visited_within(r: M.ParserRun,k: Nat,h: {Nat.is_le(parser_visits(r),k) == True{} : Bool}) ->
    {Nat.is_le(parser_visits(M.visited(r)),1n+k) == True{} : Bool}:
  match r:
    case M.ParserRun{_,_}: h

def parser_work(fuel: Nat,todo: +List<D.Ty>) -> {Nat.is_le(parser_visits(M.normalize_run(fuel,todo)),fuel) == True{} : Bool}:
  match fuel todo:
    case 0n Nil{}: {==}
    case 0n Con{_,_}: {==}
    case 1n+k Nil{}: {==}
    case 1n++k Con{D.TUnit{},+t}: visited_within(M.normalize_run(k,t),k,parser_work(k,t))
    case 1n++k Con{D.Prod{+l,+r},+t}: visited_within(M.normalize_run(k,l <> r <> t),k,parser_work(k,l <> r <> t))
    case 1n+k Con{D.TBool{},_}: zero_le(k)
    case 1n+k Con{D.TByte{},_}: zero_le(k)
    case 1n+k Con{D.THQ{},_}: zero_le(k)
    case 1n+k Con{D.TNat{},_}: zero_le(k)
    case 1n+k Con{D.TInt{},_}: zero_le(k)
    case 1n+k Con{D.TRat{},_}: zero_le(k)
    case 1n+k Con{D.Sum{_,_},_}: zero_le(k)
    case 1n+k Con{D.Vec{_,_},_}: zero_le(k)
    case 1n+k Con{D.Fun{_,_},_}: zero_le(k)
    case 1n+k Con{D.Port{_},_}: zero_le(k)

def dispatch_cost(d: M.Dispatch) -> Nat:
  M.Dispatch{_,used} = d
  used

def tick_within(d: M.Dispatch,k: Nat,h: {Nat.is_le(dispatch_cost(d),k) == True{} : Bool}) ->
    {Nat.is_le(dispatch_cost(M.ticked(d)),1n+k) == True{} : Bool}:
  match d:
    case M.Dispatch{_,_}: h

def bounded_dispatch(fuel: Nat,job: M.ByteJob) -> {Nat.is_le(dispatch_cost(M.dispatch(fuel,job)),fuel) == True{} : Bool}:
  match fuel job:
    case 0n _: {==}
    case 1n+k M.FinishedByte{_}: {==}
    case 1n++k M.PriceByte{+s,+x}:
      +next = {M.ReadByte{M.priced_state(s,x),x} : M.ByteJob}
      tick_within(M.dispatch(k,next),k,bounded_dispatch(k,next))
    case 1n++k M.ReadByte{+s,+x}:
      +next = {M.FinishedByte{M.learning_step(s,x,None{})} : M.ByteJob}
      tick_within(M.dispatch(k,next),k,bounded_dispatch(k,next))

def advance_work(+s: M.Learner,+x: U32,+ok: {valid_contact(s,x) == True{} : Bool}) ->
    {M.dispatch(2n,M.PriceByte{s,x}) == M.Dispatch{M.FinishedByte{M.advance(s,x,None{})},2n} : M.Dispatch}:
  match s:
    case M.Learner{_,_,_,_,_,_,_,_,_}:
      %Equal.sym(Bool,valid_contact(s,x),True{},ok) :
        {M.dispatch(2n,M.PriceByte{s,x}) == M.Dispatch{M.FinishedByte{M.available_byte(_,s,x)},2n} : M.Dispatch}
      {==}

def escrowed_start(o: M.Opening,+m: M.Market,+terms: M.Frozen,+alpha: M.Alphabet,+cursor: U32,+n: Nat,slot: U32) -> Type:
  match o:
    case M.Opening{_,M.Vacant{}}: Unit
    case M.Opening{active,M.Validating{left,v}}:
      +commit = {M.TrialCommit{terms,alpha,cursor,n,M.comparator_digest(terms),slot,1n} : M.TrialCommit}
      ({left == n : Nat} & {v == M.begin_validation(commit) : M.Validation}) &
        {M.exact_debit(M.funds(m),M.funds(active),slot,1n) == True{} : Bool}
    case M.Opening{_,M.Aligning{_,_,_}}: Empty

def paying_arm(ok: Bool,+m: M.Market,+next: M.Market,+commit: M.TrialCommit,+terms: M.Frozen,+alpha: M.Alphabet,+cursor: U32,+n: Nat,+slot: U32,
    same: {commit == M.TrialCommit{terms,alpha,cursor,n,M.comparator_digest(terms),slot,1n} : M.TrialCommit},
    debit: {ok == True{} : Bool} -> {M.exact_debit(M.funds(m),M.funds(next),slot,1n) == True{} : Bool}) ->
    escrowed_start(D.branch(M.Opening,ok,u => M.Opening{next,M.Validating{n,M.begin_validation(commit)}},u => M.Opening{m,M.Vacant{}}),m,terms,alpha,cursor,n,slot):
  match ok:
    case False{}: Unit{}
    case True{}:
      (({==},Equal.cong(M.TrialCommit,M.Validation,v => M.begin_validation(v),commit,M.TrialCommit{terms,alpha,cursor,n,M.comparator_digest(terms),slot,1n},same)),debit({==}))

def paid_before_reveal(+stage: U32,+slot: U32,+c: M.Contract,+g: D.DAG,+old: D.DAG,+e: E.EconomyState,+id: U32,+alpha: M.Alphabet,+cursor: U32,+n: Nat) ->
    escrowed_start(M.fund_trial(M.Market{stage,slot,c,old,e},g,id,alpha,cursor,n),M.Market{stage,slot,c,old,e},M.Frozen{stage,id,c,g,old},alpha,cursor,n,slot):
  +m = {M.Market{stage,slot,c,old,e} : M.Market}
  +after = E.endow_specialist(e,slot,1n)
  +terms = {M.Frozen{stage,id,c,g,old} : M.Frozen}
  +commit = {M.TrialCommit{terms,alpha,cursor,n,M.comparator_digest(terms),slot,1n} : M.TrialCommit}
  +room = M.horizon_room(cursor,n)
  +debit = M.exact_debit(e,after,slot,1n)
  paying_arm(room && debit,m,M.Market{stage,slot,c,old,after},commit,terms,alpha,cursor,n,slot,{==},yes => true_right(room,debit,yes))

def shadow(l: M.Learner) -> M.Pending:
  M.Learner{_,_,_,_,_,p,_,_,_} = l
  p

def shadow_contact(+k: Nat,+v: M.Validation,c: M.Contact,m: M.Market,id: U32,a: M.Alphabet,s: M.Search,+x: U32,cursor: U32,n: Nat) ->
    {shadow(M.advance_contact(M.Validating{1n+(1n+k),v},c,m,id,a,s,x,cursor,n)) == M.Validating{1n+k,M.validate_byte(v,x)} : M.Pending}:
  match c:
    case M.Contact{_,_}: {==}

def live_shadow_byte(+m: M.Market,+id: U32,+a: M.Alphabet,+f: M.Frame,+s: M.Search,+k: Nat,+v: M.Validation,+previous: +Maybe<M.Admission>,+cursor: U32,+n: Nat,+x: U32,
    +ok: {U32.is_lt(x,256) && U32.is_ne(cursor,4294967295) == True{} : Bool}) ->
    {shadow(M.advance(M.Learner{m,id,a,f,s,M.Validating{1n+(1n+k),v},previous,cursor,n},x,None{})) ==
      M.Validating{1n+k,M.validate_byte(v,x)} : M.Pending}:
  +base = {M.Learner{m,id,a,f,s,M.Validating{1n+(1n+k),v},previous,cursor,n} : M.Learner}
  +paid = M.priced_state(base,x)
  +q = M.quote_live(m,f,s)
  +stock = M.trading_market(m,M.close_quote(q,x))
  +alpha = M.learn_symbol(a,x)
  +contact = M.reveal(f,M.market_domain(stock),alpha,M.installed(stock),x)
  +frontier = M.contact_epoch(q,s,x)
  +answer = {M.Validating{1n+k,M.validate_byte(v,x)} : M.Pending}
  %Equal.sym(Bool,valid_contact(base,x),True{},ok) :
    {shadow(M.available_byte(_,base,x)) == answer : M.Pending}
  %Equal.sym(Bool,valid_contact(base,x),True{},ok) :
    {shadow(D.branch(M.Learner,_,u => M.advance_contact(M.Validating{1n+(1n+k),v},contact,stock,id,alpha,frontier,x,U32.inc(cursor),n),u => paid)) == answer : M.Pending}
  shadow_contact(k,v,contact,stock,id,alpha,frontier,x,U32.inc(cursor),n)

def fresh_identity(choice: +Maybe<U32>,+g: D.DAG,+input: D.Value,+output: D.Value) -> Type:
  match choice:
    case None{}: Unit
    case Some{+x}: {M.contains_symbol(input,x) || (M.contains_symbol(output,x) || M.literal_symbol(g,x)) == False{} : Bool}

def fresh_choice(taken: Bool,+x: U32,+g: D.DAG,+input: D.Value,+out: D.Value,next: Unit -> +Maybe<U32>,
    same: {M.contains_symbol(input,x) || (M.contains_symbol(out,x) || M.literal_symbol(g,x)) == taken : Bool},
    rest: fresh_identity(next(Unit{}),g,input,out)) -> fresh_identity(D.branch(+Maybe<U32>,taken,next,u => Some{x}),g,input,out):
  match taken:
    case True{}: rest
    case False{}: same

def fresh_search(fuel: Nat,+x: U32,+g: D.DAG,+input: D.Value,+out: D.Value) ->
    fresh_identity(M.unseen_symbol(fuel,x,g,input,out),g,input,out):
  match fuel:
    case 0n: Unit{}
    case 1n++k:
      +next = U32.and(U32.inc(x),255)
      fresh_choice(M.contains_symbol(input,x) || (M.contains_symbol(out,x) || M.literal_symbol(g,x)),x,g,input,out,
        u => M.unseen_symbol(k,next,g,input,out),{==},fresh_search(k,next,g,input,out))

def transported(choice: +Maybe<U32>,g: D.DAG,ctx: M.ValueContext) -> Type:
  match choice:
    case None{}: Empty
    case Some{+x}: {M.transported_byte(M.run(g,M.plug(ctx,M.byte_value(x))),x) == True{} : Bool}

def role_transport(choice: +Maybe<U32>,g: D.DAG,ctx: M.ValueContext,
    ok: {M.substitute_byte(choice,ctx,g) == True{} : Bool}) -> transported(choice,g,ctx):
  match choice:
    case None{}: Capital.impossible(ok)
    case Some{_}: ok

def opaque_substitution(+g: D.DAG,+ctx: M.ValueContext,+whole: D.Value,+baseline: D.Value,+start: U32,
    ok: {M.substitute_byte(M.unseen_symbol(256n,start,g,whole,baseline),ctx,g) == True{} : Bool}) ->
    fresh_identity(M.unseen_symbol(256n,start,g,whole,baseline),g,whole,baseline) &
    transported(M.unseen_symbol(256n,start,g,whole,baseline),g,ctx):
  (fresh_search(256n,start,g,whole,baseline),role_transport(M.unseen_symbol(256n,start,g,whole,baseline),g,ctx,ok))

def byte_count(fuel: Nat,xs: +List<U32>,h: {M.octets_bounded(fuel,xs) == True{} : Bool}) ->
    {Nat.is_le(List.length(&2,U32,xs),fuel) == True{} : Bool}:
  match fuel xs:
    case 0n Nil{}: {==}
    case 0n Con{_,_}: h
    case 1n+k Nil{}: {==}
    case 1n++k Con{+x,+t}: byte_count(k,t,true_right(U32.is_lt(x,256),M.octets_bounded(k,t),h))

def point_count(fuel: Nat,+a: D.Ty,xs: +List<D.Value>,h: {M.valid_points(fuel,a,xs) == True{} : Bool}) ->
    {Nat.is_le(List.length(&2,D.Value,xs),fuel) == True{} : Bool}:
  match fuel xs:
    case 0n Nil{}: {==}
    case 0n Con{_,_}: h
    case 1n+k Nil{}: {==}
    case 1n++k Con{+x,+t}: point_count(k,a,t,true_right(M.valid_value(x,a),M.valid_points(k,a,t),h))

def row_count(fuel: Nat,+a: D.Ty,+b: D.Ty,xs: +List<M.Demonstration>,h: {M.tape_rows(fuel,a,b,xs) == True{} : Bool}) ->
    {Nat.is_le(List.length(&2,M.Demonstration,xs),fuel) == True{} : Bool}:
  match fuel xs:
    case 0n Nil{}: {==}
    case 0n Con{_,_}: h
    case 1n+k Nil{}: {==}
    case 1n++k Con{M.Reduction{+x,+y},+t}:
      row_count(k,a,b,t,true_right(M.valid_value(x,a) && M.valid_value(y,b),M.tape_rows(k,a,b,t),h))

def support_count(c: M.Contract) -> Nat:
  match c:
    case M.Contract{_,_,xs}: List.length(&2,D.Value,xs)
    case M.Demonstrated{_,_,xs}: List.length(&2,M.Demonstration,xs)
    case M.Conditioned{_,inner}: support_count(inner)

def bounded_inner(ok: Bool,+c: M.Contract,h: {D.branch(Bool,ok,u => M.in_bounds(c),u => False{}) == True{} : Bool}) ->
    {M.in_bounds(c) == True{} : Bool}:
  match ok:
    case True{}: h
    case False{}: Empty.absurd({M.in_bounds(c) == True{} : Bool},Capital.impossible(h))

def finite_support(c: M.Contract,h: {M.in_bounds(c) == True{} : Bool}) -> {Nat.is_le(support_count(c),64n) == True{} : Bool}:
  match c:
    case M.Contract{+a,+b,+xs}:
      point_count(64n,a,xs,true_right(M.bounded_type(8n,a) && M.bounded_type(8n,b),M.valid_points(64n,a,xs),h))
    case M.Demonstrated{+a,+b,+xs}:
      row_count(64n,a,b,xs,true_right(M.bounded_type(8n,a) && M.bounded_type(8n,b),M.tape_rows(64n,a,b,xs),h))
    case M.Conditioned{_,+inner}: finite_support(inner,bounded_inner(M.role_domain(inner),inner,h))

def frame_limit(ok: Bool,+p: M.Phase,+buf: +List<U32>,+n: Nat,+r: M.Parser,h:
    {D.branch(Bool,ok,u => Nat.is_eq(n,List.length(&2,U32,buf)) && (M.phase_bounded(p) && M.parser_bounded(r)),u => False{}) == True{} : Bool},
    same: {M.octets_bounded(256n,buf) == ok : Bool}) -> {Nat.is_le(List.length(&2,U32,buf),256n) == True{} : Bool}:
  match ok:
    case False{}: Empty.absurd({Nat.is_le(List.length(&2,U32,buf),256n) == True{} : Bool},Capital.impossible(h))
    case True{}: byte_count(256n,buf,same)

def capture_count(f: M.Frame) -> Nat:
  M.Frame{_,b,_,_} = f
  List.length(&2,U32,b)

def finite_capture(f: M.Frame,h: {M.frame_bounded(f) == True{} : Bool}) -> {Nat.is_le(capture_count(f),256n) == True{} : Bool}:
  match f:
    case M.Frame{p,+buf,n,r}: frame_limit(M.octets_bounded(256n,buf),p,buf,n,r,h,{==})


def admission_soundness(-seed: M.Market,-limit: Nat,-root: M.Learner,-xs: +List<U32>,+m: M.Market,+id: U32,+a: M.Alphabet,+f: M.Frame,+s: M.Search,+t: M.TrialCommit,+reader: M.Frame,+l: M.Loss,
    +previous: +Maybe<M.Admission>,+cursor: U32,+h: Nat,+byte: U32,-boot: {M.initial_horizon(seed,limit) == Some{root} : +Maybe<M.Learner>},
    -path: {M.observations(xs,root) == M.Learner{m,id,a,f,s,M.Validating{1n,M.Validation{t,reader,l}},previous,cursor,h} : M.Learner}) ->
    on_admission(laws(M.frozen(t),M.charge(l,reader,byte)),
      M.admit(seed,limit,root,M.Learner{m,id,a,f,s,M.Validating{1n,M.Validation{t,reader,l}},previous,cursor,h},byte,xs,boot,path)):
  live_admission_soundness(m,id,a,f,s,t,reader,l,previous,cursor,h,byte)

def uniform_refutation(-seed: M.Market,-limit: Nat,-root: M.Learner,-xs: +List<U32>,+m: M.Market,+id: U32,+a: M.Alphabet,+f: M.Frame,+s: M.Search,+t: M.TrialCommit,+reader: M.Frame,+l: M.Loss,
    +previous: +Maybe<M.Admission>,+cursor: U32,+h: Nat,+byte: U32,-boot: {M.initial_horizon(seed,limit) == Some{root} : +Maybe<M.Learner>},
    -path: {M.observations(xs,root) == M.Learner{m,id,a,f,s,M.Validating{1n,M.Validation{t,reader,l}},previous,cursor,h} : M.Learner},
    bad: below_bar(M.frozen(t),M.charge(l,reader,byte))) ->
    {rejected(M.admit(seed,limit,root,M.Learner{m,id,a,f,s,M.Validating{1n,M.Validation{t,reader,l}},previous,cursor,h},byte,xs,boot,path)) == True{} : Bool}:
  live_uniform_refutation(m,id,a,f,s,t,reader,l,previous,cursor,h,byte,bad)

# A rounded query bill pays one more unit exactly when division leaves a
# remainder. Empty probe distributions cannot produce a successful bill.
def rounding(pair: H.Mag & H.Mag) -> Type:
  (q,r) = pair
  match r:
    case H.End{}: {M.ceiling_quotient((q,H.End{})) == q : H.Mag}
    case H.Bit{b,t}: {M.ceiling_quotient((q,H.Bit{b,t})) == H.mag_inc(q) : H.Mag}

def rounding_sound(pair: H.Mag & H.Mag) -> rounding(pair):
  (q,r) = pair
  match r:
    case H.End{}: {==}
    case H.Bit{_,_}: {==}

def no_empty_distribution(total: H.Mag) ->
    {M.mean_charge(Done{total},H.End{}) == Fail{D.BadArgument{}} : Result<&2,&2,D.Fault,H.Mag>}:
  {==}
