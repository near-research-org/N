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

def allowed(P: Type,ok: Bool,v: M.Verdict,h: on_pass(P,v)) -> on_pass(P,M.authorized(ok,v)):
  match ok:
    case False{}: Unit{}
    case True{}: h

def published(P: Type,v: M.Verdict,t: M.Trial,l: M.Loss,live: M.Market,h: on_pass(P,v)) -> on_admission(P,M.publish(v,t,l,live)):
  match v t:
    case M.Deny{_} M.Trial{_,_,_,_,_}: Unit{}
    case M.Pass{} M.Trial{M.Market{+s,slot,+c,+old,e},+id,_,+g,_}:
      purchased(P,M.bill(c,g,old,s,id),live,id,g,l,h)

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

def validated(l: +Maybe<M.Loss>,f: M.Frozen) -> Type:
  match l:
    case None{}: Empty
    case Some{x}: {M.checks(f,x) == fulfilled() : M.Obligations}

def scored_sound(l: +Maybe<M.Loss>,+t: M.Trial,+live: M.Market) -> on_admission(validated(l,M.frozen(t)),M.finish(M.review(l,M.frozen(t)),t,live)):
  match l:
    case None{}: Unit{}
    case Some{+x}:
      +f = M.frozen(t)
      +v = M.screen(f,x)
      +ok = M.current(M.original(t),live)
      published(validated(Some{x},f),M.authorized(ok,v),t,x,live,allowed(validated(Some{x},f),ok,v,judgment(M.checks(f,x))))

def admit_checks(+live: M.Market,+t: M.Trial) -> on_admission(validated(M.measured(t),M.frozen(t)),M.admit(live,t)):
  scored_sound(M.measured(t),t,live)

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

def publish_conserves(v: M.Verdict,t: M.Trial,l: M.Loss,live: M.Market) -> {balance(M.publish(v,t,l,live)) == E.total_capital(M.funds(live)) : Nat}:
  match v t:
    case M.Deny{_} M.Trial{_,_,_,_,_}: {==}
    case M.Pass{} M.Trial{M.Market{+s,slot,+c,+old,e},+id,_,+g,_}:
      purchase_conserves(M.bill(c,g,old,s,id),live,id,g,l)

def scored_conserves(l: +Maybe<M.Loss>,+t: M.Trial,+live: M.Market) -> {balance(M.finish(M.review(l,M.frozen(t)),t,live)) == E.total_capital(M.funds(live)) : Nat}:
  match l:
    case None{}: {==}
    case Some{+x}: publish_conserves(M.authorized(M.current(M.original(t),live),M.screen(M.frozen(t),x)),t,x,live)

def certified_and_conserved(+live: M.Market,+t: M.Trial) -> on_admission(validated(M.measured(t),M.frozen(t)),M.admit(live,t)) &
    {balance(M.admit(live,t)) == E.total_capital(M.funds(live)) : Nat}:
  (admit_checks(live,t),scored_conserves(M.measured(t),t,live))

type Test is Data:
  Shape{}
  Cost{}
  Noise{}

def field(which: Test,o: M.Obligations) -> Bool:
  match which o:
    case Shape{} M.Obligations{x,_,_,_,_,_,_,_}: x
    case Cost{} M.Obligations{_,_,_,_,_,x,_,_}: x
    case Noise{} M.Obligations{_,_,_,_,_,_,_,x}: x

def condition(which: Test,f: M.Frozen,l: M.Loss) -> Bool:
  match which f:
    case Shape{} M.Frozen{_,_,_,g,_}: M.reusable(g)
    case Cost{} M.Frozen{s,t,c,g,old}: M.improves(M.bill(c,g,old,s,t),0n,0n)
    case Noise{} M.Frozen{s,t,_,_,_}: M.significant(s,t,l)

def failed_field(which: Test,ok: Bool,s: U32,t: U32,c: M.Contract,g: D.DAG,old: D.DAG,l: M.Loss,
    h: {condition(which,M.Frozen{s,t,c,g,old},l) == False{} : Bool}) ->
    {field(which,M.bounded_checks(ok,s,t,c,g,old,l)) == False{} : Bool}:
  match which ok:
    case Shape{} True{}: h
    case Shape{} False{}: h
    case Cost{} True{}: h
    case Cost{} False{}: {==}
    case Noise{} True{}: h
    case Noise{} False{}: {==}

def failed_check(which: Test,f: M.Frozen,l: M.Loss,h: {condition(which,f,l) == False{} : Bool}) -> {field(which,M.checks(f,l)) == False{} : Bool}:
  match f:
    case M.Frozen{s,t,+c,g,old}: failed_field(which,M.contract_ok(c),s,t,c,g,old,l,h)

def full(which: Test) -> {field(which,fulfilled()) == True{} : Bool}:
  match which:
    case Shape{}: {==}
    case Cost{}: {==}
    case Noise{}: {==}

def contradict(+w: Test,+o: M.Obligations,bad: {field(w,o) == False{} : Bool},ok: {o == fulfilled() : M.Obligations}) -> Empty:
  passed = Equal.cong(M.Obligations,Bool,field(w),o,fulfilled(),ok)
  wrong = Equal.trans(Bool,False{},field(w,o),field(w,fulfilled()),Equal.sym(Bool,field(w,o),False{},bad),passed)
  Capital.impossible(Equal.trans(Bool,False{},field(w,fulfilled()),True{},wrong,full(w)))

def rejected(a: M.Admission) -> Bool:
  match a:
    case M.Admitted{_,_}: False{}
    case M.Rejected{_,_}: True{}

def refuted(P: Type,a: M.Admission,h: on_admission(P,a),contra: P -> Empty) -> {rejected(a) == True{} : Bool}:
  match a:
    case M.Admitted{_,_}: Empty.absurd({False{} == True{} : Bool},contra(h))
    case M.Rejected{_,_}: {==}

def failure(w: Test,f: M.Frozen,l: +Maybe<M.Loss>) -> Type:
  match l:
    case None{}: Unit
    case Some{x}: {condition(w,f,x) == False{} : Bool}

def scored_refutation(+w: Test,+live: M.Market,+t: M.Trial,l: +Maybe<M.Loss>,h: failure(w,M.frozen(t),l)) -> {rejected(M.finish(M.review(l,M.frozen(t)),t,live)) == True{} : Bool}:
  match l:
    case None{}: {==}
    case Some{+x}:
      +f = M.frozen(t)
      +o = M.checks(f,x)
      bad = failed_check(w,f,x,h)
      refuted({o == fulfilled() : M.Obligations},M.finish(M.review(Some{x},M.frozen(t)),t,live),scored_sound(Some{x},t,live),ok => contradict(w,o,bad,ok))

def uniform_refutation(+live: M.Market,+t: M.Trial,h: failure(Noise{},M.frozen(t),M.measured(t))) -> {rejected(M.admit(live,t)) == True{} : Bool}:
  scored_refutation(Noise{},live,t,M.measured(t),h)

def inflation_refutation(+live: M.Market,+t: M.Trial,h: failure(Cost{},M.frozen(t),M.measured(t))) -> {rejected(M.admit(live,t)) == True{} : Bool}:
  scored_refutation(Cost{},live,t,M.measured(t),h)

def shape_failure(f: M.Frozen,l: +Maybe<M.Loss>,h: {condition(Shape{},f,M.Loss{0n,0n,0n}) == False{} : Bool}) -> failure(Shape{},f,l):
  match f l:
    case M.Frozen{_,_,_,_,_} None{}: Unit{}
    case M.Frozen{_,_,_,_,_} Some{_}: h

def invalid_lift(+live: M.Market,+t: M.Trial,h: {condition(Shape{},M.frozen(t),M.Loss{0n,0n,0n}) == False{} : Bool}) -> {rejected(M.admit(live,t)) == True{} : Bool}:
  scored_refutation(Shape{},live,t,M.measured(t),shape_failure(M.frozen(t),M.measured(t),h))

def literal_refutation(live: M.Market,m: M.Market,id: U32,a: M.Alphabet,sig: D.Header,v: D.Value,xs: +List<U32>) ->
    {rejected(M.admit(live,M.Trial{m,id,a,D.Top0{sig,D.Literal{v}},xs})) == True{} : Bool}:
  match m:
    case M.Market{s,slot,c,g,e}: invalid_lift(live,M.Trial{M.Market{s,slot,c,g,e},id,a,D.Top0{sig,D.Literal{v}},xs},{==})

def empty_refutation(live: M.Market,m: M.Market,id: U32,a: M.Alphabet,sig: D.Header,body: D.DAG,xs: +List<U32>) ->
    {rejected(M.admit(live,M.Trial{m,id,a,D.Lift{D.Bind{sig,[],body}},xs})) == True{} : Bool}:
  match m:
    case M.Market{s,slot,c,g,e}: invalid_lift(live,M.Trial{M.Market{s,slot,c,g,e},id,a,D.Lift{D.Bind{sig,[],body}},xs},{==})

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

def publish_paid(v: M.Verdict,t: M.Trial,l: M.Loss,live: M.Market) -> paid(M.funds(live),M.publish(v,t,l,live)):
  match v t:
    case M.Deny{_} M.Trial{_,_,_,_,_}: Unit{}
    case M.Pass{} M.Trial{M.Market{+s,slot,+c,+old,e},+id,_,+g,_}:
      purchase_paid(M.bill(c,g,old,s,id),live,id,g,l)

def scored_paid(l: +Maybe<M.Loss>,+t: M.Trial,+live: M.Market) -> paid(M.funds(live),M.finish(M.review(l,M.frozen(t)),t,live)):
  match l:
    case None{}: Unit{}
    case Some{+x}: publish_paid(M.authorized(M.current(M.original(t),live),M.screen(M.frozen(t),x)),t,x,live)

def literal_body(live: M.Market,m: M.Market,id: U32,a: M.Alphabet,h: D.Header,ts: +List<D.Ty>,sig: D.Header,v: D.Value,xs: +List<U32>) ->
    {rejected(M.admit(live,M.Trial{m,id,a,D.Lift{D.Bind{h,ts,D.Top0{sig,D.Literal{v}}}},xs})) == True{} : Bool}:
  match m ts:
    case M.Market{s,slot,c,g,e} Nil{}:
      empty_refutation(live,M.Market{s,slot,c,g,e},id,a,h,D.Top0{sig,D.Literal{v}},xs)
    case M.Market{s,slot,c,g,e} Con{x,rest}:
      invalid_lift(live,M.Trial{M.Market{s,slot,c,g,e},id,a,D.Lift{D.Bind{h,x <> rest,D.Top0{sig,D.Literal{v}}}},xs},{==})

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

# Relate the installed executable and the actual receipt to the graph,
# evaluator costs, and prequential losses that the preceding laws check.
def candidate(t: M.Trial) -> D.DAG:
  match t:
    case M.Trial{_,_,_,g,_}: g

def installed_graph(m: M.Market) -> D.DAG:
  match m:
    case M.Market{_,_,_,g,_}: g

def quoted(f: M.Frozen) -> +Maybe<M.Record>:
  match f:
    case M.Frozen{s,id,c,g,old}: M.bill(c,g,old,s,id)

def publication(a: M.Admission,g: D.DAG,l: +Maybe<M.Loss>,r: +Maybe<M.Record>,live: M.Market) -> Type:
  match a:
    case M.Rejected{m,_}: {m == live : M.Market}
    case M.Admitted{m,M.CertReceipt{_,_,c,bits,loss,_,_}}:
      ({installed_graph(m) == g : D.DAG} & {Some{loss} == l : +Maybe<M.Loss>}) &
        ({Some{bits} == r : +Maybe<M.Record>} & {c == M.support(M.market_domain(live)) : M.Contract})

def installed_publication(ok: Bool,live: M.Market,new: M.Market,receipt: M.CertReceipt,g: D.DAG,l: M.Loss,r: M.Record,
    h: publication(M.Admitted{new,receipt},g,Some{l},Some{r},live)) -> publication(M.install(ok,live,new,receipt),g,Some{l},Some{r},live):
  match ok:
    case False{}: {==}
    case True{}: h

def bought_publication(+live: M.Market,id: U32,+g: D.DAG,+l: M.Loss,+r: M.Record,+fee: Nat) ->
    publication(M.buy(live,id,g,l,r,fee),g,Some{l},Some{r},live):
  match live:
    case M.Market{+s,+slot,+c,old,+e}:
      +after = E.endow_specialist(e,slot,fee)
      +domain = M.support(c)
      installed_publication(M.exact_debit(e,after,slot,fee),live,M.Market{s,U32.add(slot,1),domain,g,after},
        M.CertReceipt{s,id,domain,r,l,slot,fee},g,l,r,(({==},{==}),({==},{==})))

def purchased_publication(r: +Maybe<M.Record>,live: M.Market,id: U32,g: D.DAG,l: M.Loss) ->
    publication(M.purchase(r,live,id,g,l),g,Some{l},r,live):
  match r:
    case None{}: {==}
    case Some{M.Record{+d,e,b,f,+p}}: bought_publication(live,id,g,l,M.Record{d,e,b,f,p},Nat.add(d,p))

def published_identity(v: M.Verdict,t: M.Trial,l: M.Loss,live: M.Market) ->
    publication(M.publish(v,t,l,live),candidate(t),Some{l},quoted(M.frozen(t)),live):
  match v t:
    case M.Deny{_} _: {==}
    case M.Pass{} M.Trial{M.Market{+s,slot,+c,+old,e},+id,_,+g,_}: purchased_publication(M.bill(c,g,old,s,id),live,id,g,l)

def scored_identity(l: +Maybe<M.Loss>,+t: M.Trial,+live: M.Market) ->
    publication(M.finish(M.review(l,M.frozen(t)),t,live),candidate(t),l,quoted(M.frozen(t)),live):
  match l:
    case None{}: {==}
    case Some{+x}: published_identity(M.authorized(M.current(M.original(t),live),M.screen(M.frozen(t),x)),t,x,live)

def same_incumbent(ok: Bool,v: M.Verdict) -> on_pass({ok == True{} : Bool},M.authorized(ok,v)):
  match ok v:
    case False{} _: Unit{}
    case True{} M.Deny{_}: Unit{}
    case True{} M.Pass{}: {==}

def commit_incumbent(v: M.Certification,+t: M.Trial,+live: M.Market) ->
    on_admission({M.current(M.original(t),live) == True{} : Bool},M.finish(v,t,live)):
  match v:
    case M.BadWindow{}: Unit{}
    case M.Reviewed{loss,+decision}:
      +ok = M.current(M.original(t),live)
      published({ok == True{} : Bool},M.authorized(ok,decision),t,loss,live,same_incumbent(ok,decision))

def admission_soundness(+live: M.Market,+t: M.Trial) -> (on_admission(validated(M.measured(t),M.frozen(t)),M.admit(live,t)) &
    {balance(M.admit(live,t)) == E.total_capital(M.funds(live)) : Nat}) &
    ((paid(M.funds(live),M.admit(live,t)) & publication(M.admit(live,t),candidate(t),M.measured(t),quoted(M.frozen(t)),live)) &
      on_admission({M.current(M.original(t),live) == True{} : Bool},M.admit(live,t))):
  (certified_and_conserved(live,t),((scored_paid(M.measured(t),t,live),scored_identity(M.measured(t),t,live)),
    commit_incumbent(M.certify(t),t,live)))
