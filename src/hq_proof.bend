import Base
import ./hq.bend as H

# Two tree addresses are apart if they take opposite ports at a common fork.
# Prefixes are excluded because replacing an ancestor can replace its subtree.
def apart(p: H.Path,q: H.Path) -> Type:
  match p q:
    case H.Lo{a} H.Lo{b}: apart(a,b)
    case H.Hi{a} H.Hi{b}: apart(a,b)
    case H.Lo{_} H.Hi{_}: Unit
    case H.Hi{_} H.Lo{_}: Unit
    case _ _: Empty

law untouched:
  for p: H.Path
  for q: H.Path
  for pool: H.Pool<H.Slot>
  for value: H.Slot
  for distinct: apart(p,q)
  {H.lookup(~H.Slot,p,H.put(~H.Slot,q,pool,value)) == H.lookup(~H.Slot,p,pool) : Maybe<&2,H.Slot>}

def untouched(p,q,pool,value,distinct):
  match p q:
    case H.Lo{a} H.Lo{b}: untouched(a,b,H.lower(~H.Slot,pool),value,distinct)
    case H.Hi{a} H.Hi{b}: untouched(a,b,H.upper(~H.Slot,pool),value,distinct)
    case H.Lo{_} H.Hi{_}: {==}
    case H.Hi{_} H.Lo{_}: {==}
    case H.Here{} _: match distinct:
    case H.Lo{_} H.Here{}: match distinct:
    case H.Hi{_} H.Here{}: match distinct:

def independent(p: H.Path,e: H.Publication) -> Type:
  match e:
    case H.Install{q,_}: apart(p,q)
    case H.SetRates{_,_}: Unit

def independent_list(+p: H.Path,events: List<&2,H.Publication>) -> Type:
  match events:
    case Nil{}: Unit
    case Con{h,t}: independent(p,h) & independent_list(p,t)

law one_publication:
  for p: H.Path
  for e: H.Publication
  for bank: H.HQBank
  for h: independent(p,e)
  {H.slot_at(p,H.publish(e,bank)) == H.slot_at(p,bank) : Maybe<&2,H.Slot>}

def one_publication(p,e,bank,h):
  match e bank:
    case H.Install{q,s} H.Bank{_,slots,_}: untouched(p,q,slots,s,h)
    case H.SetRates{_,_} H.Bank{_,_,_}: {==}

law publication_persistence:
  for events: List<&2,H.Publication>
  for +p: H.Path
  for +bank: H.HQBank
  for hs: independent_list(p,events)
  {H.slot_at(p,H.publish_all(events,bank)) == H.slot_at(p,bank) : Maybe<&2,H.Slot>}

def publication_persistence(events,p,bank,hs):
  match events:
    case Nil{}: {==}
    case Con{+e,t}:
      (h,rest) = hs
      Equal.trans(Maybe<&2,H.Slot>,H.slot_at(p,H.publish_all(t,H.publish(e,bank))),
        H.slot_at(p,H.publish(e,bank)),H.slot_at(p,bank),
        publication_persistence(t,p,H.publish(e,bank),rest),one_publication(p,e,bank,h))

law unauthorized_delta:
  for s: H.HQ
  for k: H.HQ
  for v: H.HQ
  for b: H.Rat
  {H.delta(s,k,v,b,False{}) == H.Kept{s} : H.CellUpdate}

def unauthorized_delta(s,k,v,b):
  {==}

def axis_i() -> H.HQ:
  H.HQ{H.rat_zero(),H.rat_one(),H.rat_zero(),H.rat_zero()}

def axis_j() -> H.HQ:
  H.HQ{H.rat_zero(),H.rat_zero(),H.rat_one(),H.rat_zero()}

def axis_k() -> H.HQ:
  H.HQ{H.rat_zero(),H.rat_zero(),H.rat_zero(),H.rat_one()}

law ij_order:
  {H.mul(axis_i(),axis_j()) == axis_k() : H.HQ}

def ij_order():
  {==}

law ji_order:
  {H.mul(axis_j(),axis_i()) == H.conj(axis_k()) : H.HQ}

def ji_order():
  {==}

law noncommuting:
  {H.hq_eq(H.mul(axis_i(),axis_j()),H.mul(axis_j(),axis_i())) == False{} : Bool}

def noncommuting():
  {==}

# A monomial lists variable IDs in ascending order. Equal normal forms prove
# identities after every substitution by the evaluation induction below.
type Mono is Data:
  Scalar{}
  Power{variable: Nat,rest: Mono}

def mono_order(c: Cmp,tail: Cmp) -> Cmp:
  match c:
    case EQ{}: tail
    case different: different

def mono_cmp(a: Mono,b: Mono) -> Cmp:
  match a b:
    case Scalar{} Scalar{}: EQ{}
    case Scalar{} _: LT{}
    case _ Scalar{}: GT{}
    case Power{i,t} Power{j,s}: mono_order(Nat.cmp(i,j),mono_cmp(t,s))

def var_insert(m: Mono,+i: Nat) -> Mono:
  match m:
    case Scalar{}: Power{i,Scalar{}}
    case Power{+j,+s}:
      Bool.pick(Mono,Nat.is_le(i,j),Power{i,Power{j,s}},Power{j,var_insert(s,i)})

def monomial_product(a: Mono,b: Mono) -> Mono:
  match a:
    case Scalar{}: b
    case Power{i,t}: var_insert(monomial_product(t,b),i)

# Semantic reflection for integer substitutions. The checker models Nat by
# constructors, so this proof uses structural induction and no machine words.
def backwards(-x: Nat,-y: Nat,e: {x == y : Nat}) -> {y == x : Nat}:
  Equal.sym(Nat,x,y,e)

def add_right_zero(+n: Nat) -> {Nat.add(n,0n) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+p: Equal.cong(Nat,Nat,x => 1n+x,Nat.add(p,0n),p,add_right_zero(p))

def add_right_succ(+n: Nat,+m: Nat) -> {Nat.add(n,1n+m) == 1n+Nat.add(n,m) : Nat}:
  match n:
    case 0n: {==}
    case 1n+p: Equal.cong(Nat,Nat,x => 1n+x,Nat.add(p,1n+m),1n+Nat.add(p,m),add_right_succ(p,m))

def sum_comm(+a: Nat,+b: Nat) -> {Nat.add(a,b) == Nat.add(b,a) : Nat}:
  match a:
    case 0n: Equal.sym(Nat,Nat.add(b,0n),b,add_right_zero(b))
    case 1n+p:
      %backwards(Nat.add(b,1n+p),1n+Nat.add(b,p),add_right_succ(b,p)) : {1n+Nat.add(p,b) == _ : Nat}
      Equal.cong(Nat,Nat,x => 1n+x,Nat.add(p,b),Nat.add(b,p),sum_comm(p,b))

def sum_assoc(+a: Nat,+b: Nat,+c: Nat) -> {Nat.add(Nat.add(a,b),c) == Nat.add(a,Nat.add(b,c)) : Nat}:
  match a:
    case 0n: {==}
    case 1n+p:
      Equal.cong(Nat,Nat,x => 1n+x,Nat.add(Nat.add(p,b),c),Nat.add(p,Nat.add(b,c)),sum_assoc(p,b,c))

def sum_swap(+a: Nat,+b: Nat,+c: Nat) -> {Nat.add(a,Nat.add(b,c)) == Nat.add(b,Nat.add(a,c)) : Nat}:
  %sum_assoc(a,b,c) :
    {_ == Nat.add(b,Nat.add(a,c)) : Nat}
  %sum_comm(b,a) : {Nat.add(_,c) == Nat.add(b,Nat.add(a,c)) : Nat}
  sum_assoc(b,a,c)

def mul_right_zero(+a: Nat) -> {Nat.mul(a,0n) == 0n : Nat}:
  match a:
    case 0n: {==}
    case 1n+p: mul_right_zero(p)

def distribute_left(+a: Nat,+b: Nat,+c: Nat) ->
  {Nat.mul(Nat.add(a,b),c) == Nat.add(Nat.mul(a,c),Nat.mul(b,c)) : Nat}:
  match a:
    case 0n: {==}
    case 1n+p:
      %backwards(Nat.mul(Nat.add(p,b),c),Nat.add(Nat.mul(p,c),Nat.mul(b,c)),distribute_left(p,b,c)) : {Nat.add(c,_) == Nat.add(Nat.add(c,Nat.mul(p,c)),Nat.mul(b,c)) : Nat}
      Equal.sym(Nat,Nat.add(Nat.add(c,Nat.mul(p,c)),Nat.mul(b,c)),
        Nat.add(c,Nat.add(Nat.mul(p,c),Nat.mul(b,c))),sum_assoc(c,Nat.mul(p,c),Nat.mul(b,c)))

def mul_right_succ(+a: Nat,+b: Nat) -> {Nat.mul(a,1n+b) == Nat.add(a,Nat.mul(a,b)) : Nat}:
  match a:
    case 0n: {==}
    case 1n+p:
      %backwards(Nat.mul(p,1n+b),Nat.add(p,Nat.mul(p,b)),mul_right_succ(p,b)) : {1n+Nat.add(b,_) == 1n+Nat.add(p,Nat.add(b,Nat.mul(p,b))) : Nat}
      Equal.cong(Nat,Nat,x => 1n+x,Nat.add(b,Nat.add(p,Nat.mul(p,b))),
        Nat.add(p,Nat.add(b,Nat.mul(p,b))),sum_swap(b,p,Nat.mul(p,b)))

def times_comm(+a: Nat,+b: Nat) -> {Nat.mul(a,b) == Nat.mul(b,a) : Nat}:
  match a:
    case 0n: Equal.sym(Nat,Nat.mul(b,0n),0n,mul_right_zero(b))
    case 1n+p:
      %backwards(Nat.mul(b,1n+p),Nat.add(b,Nat.mul(b,p)),mul_right_succ(b,p)) : {Nat.add(b,Nat.mul(p,b)) == _ : Nat}
      Equal.cong(Nat,Nat,x => Nat.add(b,x),Nat.mul(p,b),Nat.mul(b,p),times_comm(p,b))

def times_assoc(+a: Nat,+b: Nat,+c: Nat) -> {Nat.mul(Nat.mul(a,b),c) == Nat.mul(a,Nat.mul(b,c)) : Nat}:
  match a:
    case 0n: {==}
    case 1n+p:
      %backwards(Nat.mul(Nat.add(b,Nat.mul(p,b)),c),Nat.add(Nat.mul(b,c),Nat.mul(Nat.mul(p,b),c)),distribute_left(b,Nat.mul(p,b),c)) : {_ == Nat.add(Nat.mul(b,c),Nat.mul(p,Nat.mul(b,c))) : Nat}
      Equal.cong(Nat,Nat,x => Nat.add(Nat.mul(b,c),x),
        Nat.mul(Nat.mul(p,b),c),Nat.mul(p,Nat.mul(b,c)),times_assoc(p,b,c))

def times_swap(+a: Nat,+b: Nat,+c: Nat) -> {Nat.mul(a,Nat.mul(b,c)) == Nat.mul(b,Nat.mul(a,c)) : Nat}:
  %times_assoc(a,b,c) :
    {_ == Nat.mul(b,Nat.mul(a,c)) : Nat}
  %times_comm(b,a) : {Nat.mul(_,c) == Nat.mul(b,Nat.mul(a,c)) : Nat}
  times_assoc(b,a,c)

type Exp is Data:
  EZero{}
  EOne{}
  Input{index: Nat}
  Sum{left: Exp,right: Exp}
  Times{left: Exp,right: Exp}

def binding(i: Nat,env: List<&2,Nat>) -> Nat:
  match i env:
    case _ Nil{}: 0n
    case 0n Con{v,_}: v
    case 1n+j Con{_,t}: binding(j,t)

def eval_exp(e: Exp,+env: List<&2,Nat>) -> Nat:
  match e:
    case EZero{}: 0n
    case EOne{}: 1n
    case Input{i}: binding(i,env)
    case Sum{a,b}: Nat.add(eval_exp(a,env),eval_exp(b,env))
    case Times{a,b}: Nat.mul(eval_exp(a,env),eval_exp(b,env))

def eval_mono(m: Mono,+env: List<&2,Nat>) -> Nat:
  match m:
    case Scalar{}: 1n
    case Power{i,t}: Nat.mul(binding(i,env),eval_mono(t,env))

def eval_terms(p: List<&2,Mono>,+env: List<&2,Nat>) -> Nat:
  match p:
    case Nil{}: 0n
    case Con{m,t}: Nat.add(eval_mono(m,env),eval_terms(t,env))

def term_place(first: Bool,m: Mono,n: Mono,t: List<&2,Mono>,rest: List<&2,Mono>) -> List<&2,Mono>:
  match first:
    case True{}: Con{m,Con{n,t}}
    case False{}: Con{n,rest}

def term_insert(p: List<&2,Mono>,+m: Mono) -> List<&2,Mono>:
  match p:
    case Nil{}: Con{m,Nil{}}
    case Con{+n,+t}: term_place(Cmp.is_le(mono_cmp(m,n)),m,n,t,term_insert(t,m))

def term_sum(a: List<&2,Mono>,b: List<&2,Mono>) -> List<&2,Mono>:
  match a:
    case Nil{}: b
    case Con{m,t}: term_insert(term_sum(t,b),m)

def term_scale(a: List<&2,Mono>,+m: Mono) -> List<&2,Mono>:
  match a:
    case Nil{}: Nil{}
    case Con{n,t}: term_insert(term_scale(t,m),monomial_product(n,m))

def term_product(a: List<&2,Mono>,+b: List<&2,Mono>) -> List<&2,Mono>:
  match a:
    case Nil{}: Nil{}
    case Con{m,t}: term_sum(term_scale(b,m),term_product(t,b))

def normal(e: Exp) -> List<&2,Mono>:
  match e:
    case EZero{}: Nil{}
    case EOne{}: [Scalar{}]
    case Input{i}: [Power{i,Scalar{}}]
    case Sum{a,b}: term_sum(normal(a),normal(b))
    case Times{a,b}: term_product(normal(a),normal(b))

def times_one(+a: Nat) -> {Nat.mul(a,1n) == a : Nat}:
  Equal.trans(Nat,Nat.mul(a,1n),Nat.mul(1n,a),a,times_comm(a,1n),add_right_zero(a))

def insert_var_choice(b: Bool,+i: Nat,+j: Nat,+t: Mono,+env: List<&2,Nat>,
  ih: {eval_mono(var_insert(t,i),env) == Nat.mul(binding(i,env),eval_mono(t,env)) : Nat}) ->
  {eval_mono(Bool.pick(Mono,b,Power{i,Power{j,t}},Power{j,var_insert(t,i)}),env) ==
   Nat.mul(binding(i,env),eval_mono(Power{j,t},env)) : Nat}:
  match b:
    case True{}: {==}
    case False{}:
      %backwards(eval_mono(var_insert(t,i),env),Nat.mul(binding(i,env),eval_mono(t,env)),ih) :
        {Nat.mul(binding(j,env),_) == Nat.mul(binding(i,env),eval_mono(Power{j,t},env)) : Nat}
      times_swap(binding(j,env),binding(i,env),eval_mono(t,env))

def insert_var_sound(m: Mono,+i: Nat,+env: List<&2,Nat>) ->
  {eval_mono(var_insert(m,i),env) == Nat.mul(binding(i,env),eval_mono(m,env)) : Nat}:
  match m:
    case Scalar{}: {==}
    case Power{+j,+t}: insert_var_choice(Nat.is_le(i,j),i,j,t,env,insert_var_sound(t,i,env))

def monomial_sound(a: Mono,+b: Mono,+env: List<&2,Nat>) ->
  {eval_mono(monomial_product(a,b),env) == Nat.mul(eval_mono(a,env),eval_mono(b,env)) : Nat}:
  match a:
    case Scalar{}: backwards(Nat.add(eval_mono(b,env),0n),eval_mono(b,env),add_right_zero(eval_mono(b,env)))
    case Power{+i,+t}:
      %backwards(eval_mono(var_insert(monomial_product(t,b),i),env),Nat.mul(binding(i,env),eval_mono(monomial_product(t,b),env)),
        insert_var_sound(monomial_product(t,b),i,env)) :
        {_ == Nat.mul(eval_mono(Power{i,t},env),eval_mono(b,env)) : Nat}
      %backwards(eval_mono(monomial_product(t,b),env),Nat.mul(eval_mono(t,env),eval_mono(b,env)),monomial_sound(t,b,env)) :
        {Nat.mul(binding(i,env),_) == Nat.mul(eval_mono(Power{i,t},env),eval_mono(b,env)) : Nat}
      backwards(Nat.mul(eval_mono(Power{i,t},env),eval_mono(b,env)),
        Nat.mul(binding(i,env),Nat.mul(eval_mono(t,env),eval_mono(b,env))),
        times_assoc(binding(i,env),eval_mono(t,env),eval_mono(b,env)))

def place_sound(b: Bool,+m: Mono,+n: Mono,+t: List<&2,Mono>,+env: List<&2,Nat>,
  ih: {eval_terms(term_insert(t,m),env) == Nat.add(eval_mono(m,env),eval_terms(t,env)) : Nat}) ->
  {eval_terms(term_place(b,m,n,t,term_insert(t,m)),env) ==
   Nat.add(eval_mono(m,env),eval_terms(Con{n,t},env)) : Nat}:
  match b:
    case True{}: {==}
    case False{}:
      %backwards(eval_terms(term_insert(t,m),env),Nat.add(eval_mono(m,env),eval_terms(t,env)),ih) :
        {Nat.add(eval_mono(n,env),_) == Nat.add(eval_mono(m,env),eval_terms(Con{n,t},env)) : Nat}
      sum_swap(eval_mono(n,env),eval_mono(m,env),eval_terms(t,env))

def insert_sound(p: List<&2,Mono>,+m: Mono,+env: List<&2,Nat>) ->
  {eval_terms(term_insert(p,m),env) == Nat.add(eval_mono(m,env),eval_terms(p,env)) : Nat}:
  match p:
    case Nil{}: {==}
    case Con{+n,+t}: place_sound(Cmp.is_le(mono_cmp(m,n)),m,n,t,env,insert_sound(t,m,env))

def sum_sound(a: List<&2,Mono>,+b: List<&2,Mono>,+env: List<&2,Nat>) ->
  {eval_terms(term_sum(a,b),env) == Nat.add(eval_terms(a,env),eval_terms(b,env)) : Nat}:
  match a:
    case Nil{}: {==}
    case Con{+m,+t}:
      %backwards(eval_terms(term_insert(term_sum(t,b),m),env),Nat.add(eval_mono(m,env),eval_terms(term_sum(t,b),env)),
        insert_sound(term_sum(t,b),m,env)) : {_ == Nat.add(eval_terms(Con{m,t},env),eval_terms(b,env)) : Nat}
      %backwards(eval_terms(term_sum(t,b),env),Nat.add(eval_terms(t,env),eval_terms(b,env)),sum_sound(t,b,env)) :
        {Nat.add(eval_mono(m,env),_) == Nat.add(eval_terms(Con{m,t},env),eval_terms(b,env)) : Nat}
      backwards(Nat.add(eval_terms(Con{m,t},env),eval_terms(b,env)),
        Nat.add(eval_mono(m,env),Nat.add(eval_terms(t,env),eval_terms(b,env))),
        sum_assoc(eval_mono(m,env),eval_terms(t,env),eval_terms(b,env)))

def scale_sound(a: List<&2,Mono>,+m: Mono,+env: List<&2,Nat>) ->
  {eval_terms(term_scale(a,m),env) == Nat.mul(eval_terms(a,env),eval_mono(m,env)) : Nat}:
  match a:
    case Nil{}: {==}
    case Con{+n,+t}:
      %backwards(eval_terms(term_insert(term_scale(t,m),monomial_product(n,m)),env),
        Nat.add(eval_mono(monomial_product(n,m),env),eval_terms(term_scale(t,m),env)),
        insert_sound(term_scale(t,m),monomial_product(n,m),env)) :
        {_ == Nat.mul(eval_terms(Con{n,t},env),eval_mono(m,env)) : Nat}
      %backwards(eval_mono(monomial_product(n,m),env),Nat.mul(eval_mono(n,env),eval_mono(m,env)),monomial_sound(n,m,env)) :
        {Nat.add(_,eval_terms(term_scale(t,m),env)) == Nat.mul(eval_terms(Con{n,t},env),eval_mono(m,env)) : Nat}
      %backwards(eval_terms(term_scale(t,m),env),Nat.mul(eval_terms(t,env),eval_mono(m,env)),scale_sound(t,m,env)) :
        {Nat.add(Nat.mul(eval_mono(n,env),eval_mono(m,env)),_) == Nat.mul(eval_terms(Con{n,t},env),eval_mono(m,env)) : Nat}
      backwards(Nat.mul(eval_terms(Con{n,t},env),eval_mono(m,env)),
        Nat.add(Nat.mul(eval_mono(n,env),eval_mono(m,env)),Nat.mul(eval_terms(t,env),eval_mono(m,env))),
        distribute_left(eval_mono(n,env),eval_terms(t,env),eval_mono(m,env)))

def product_sound(a: List<&2,Mono>,+b: List<&2,Mono>,+env: List<&2,Nat>) ->
  {eval_terms(term_product(a,b),env) == Nat.mul(eval_terms(a,env),eval_terms(b,env)) : Nat}:
  match a:
    case Nil{}: {==}
    case Con{+m,+t}:
      %backwards(eval_terms(term_sum(term_scale(b,m),term_product(t,b)),env),
        Nat.add(eval_terms(term_scale(b,m),env),eval_terms(term_product(t,b),env)),
        sum_sound(term_scale(b,m),term_product(t,b),env)) : {_ == Nat.mul(eval_terms(Con{m,t},env),eval_terms(b,env)) : Nat}
      %backwards(eval_terms(term_scale(b,m),env),Nat.mul(eval_terms(b,env),eval_mono(m,env)),scale_sound(b,m,env)) :
        {Nat.add(_,eval_terms(term_product(t,b),env)) == Nat.mul(eval_terms(Con{m,t},env),eval_terms(b,env)) : Nat}
      %times_comm(eval_mono(m,env),eval_terms(b,env)) :
        {Nat.add(_,eval_terms(term_product(t,b),env)) == Nat.mul(eval_terms(Con{m,t},env),eval_terms(b,env)) : Nat}
      %backwards(eval_terms(term_product(t,b),env),Nat.mul(eval_terms(t,env),eval_terms(b,env)),product_sound(t,b,env)) :
        {Nat.add(Nat.mul(eval_mono(m,env),eval_terms(b,env)),_) == Nat.mul(eval_terms(Con{m,t},env),eval_terms(b,env)) : Nat}
      backwards(Nat.mul(eval_terms(Con{m,t},env),eval_terms(b,env)),
        Nat.add(Nat.mul(eval_mono(m,env),eval_terms(b,env)),Nat.mul(eval_terms(t,env),eval_terms(b,env))),
        distribute_left(eval_mono(m,env),eval_terms(t,env),eval_terms(b,env)))

def evaluation(e: Exp,+env: List<&2,Nat>) -> {eval_exp(e,env) == eval_terms(normal(e),env) : Nat}:
  match e:
    case EZero{}: {==}
    case EOne{}: {==}
    case Input{i}:
      +n = binding(i,env)
      backwards(Nat.add(Nat.mul(n,1n),0n),n,
        Equal.trans(Nat,Nat.add(Nat.mul(n,1n),0n),Nat.mul(n,1n),n,add_right_zero(Nat.mul(n,1n)),times_one(n)))
    case Sum{+a,+b}:
      %backwards(eval_exp(a,env),eval_terms(normal(a),env),evaluation(a,env)) :
        {Nat.add(_,eval_exp(b,env)) == eval_terms(normal(Sum{a,b}),env) : Nat}
      %backwards(eval_exp(b,env),eval_terms(normal(b),env),evaluation(b,env)) :
        {Nat.add(eval_terms(normal(a),env),_) == eval_terms(normal(Sum{a,b}),env) : Nat}
      backwards(eval_terms(normal(Sum{a,b}),env),Nat.add(eval_terms(normal(a),env),eval_terms(normal(b),env)),
        sum_sound(normal(a),normal(b),env))
    case Times{+a,+b}:
      %backwards(eval_exp(a,env),eval_terms(normal(a),env),evaluation(a,env)) :
        {Nat.mul(_,eval_exp(b,env)) == eval_terms(normal(Times{a,b}),env) : Nat}
      %backwards(eval_exp(b,env),eval_terms(normal(b),env),evaluation(b,env)) :
        {Nat.mul(eval_terms(normal(a),env),_) == eval_terms(normal(Times{a,b}),env) : Nat}
      backwards(eval_terms(normal(Times{a,b}),env),Nat.mul(eval_terms(normal(a),env),eval_terms(normal(b),env)),
        product_sound(normal(a),normal(b),env))

def reflect(+a: Exp,+b: Exp,+env: List<&2,Nat>,same: {normal(a) == normal(b) : List<&2,Mono>}) ->
  {eval_exp(a,env) == eval_exp(b,env) : Nat}:
  %backwards(eval_exp(a,env),eval_terms(normal(a),env),evaluation(a,env)) : {_ == eval_exp(b,env) : Nat}
  %Equal.sym(List<&2,Mono>,normal(a),normal(b),same) : {eval_terms(_,env) == eval_exp(b,env) : Nat}
  backwards(eval_exp(b,env),eval_terms(normal(b),env),evaluation(b,env))

def esum(a: Exp,b: Exp) -> Exp:
  Sum{a,b}

def etimes(a: Exp,b: Exp) -> Exp:
  Times{a,b}

def nsum(a: Nat,b: Nat) -> Nat:
  Nat.add(a,b)

def ntimes(a: Nat,b: Nat) -> Nat:
  Nat.mul(a,b)

def integer_equal(a: H.Difference<Nat>,b: H.Difference<Nat>) -> Data:
  H.Diff{p,n} = a
  H.Diff{q,m} = b
  {Nat.add(p,m) == Nat.add(q,n) : Nat}

def signed_normal(a: H.Difference<Exp>,b: H.Difference<Exp>) -> Type:
  H.Diff{p,n} = a
  H.Diff{q,m} = b
  {normal(Sum{p,m}) == normal(Sum{q,n}) : List<&2,Mono>}

def subst(a: H.Difference<Exp>,+env: List<&2,Nat>) -> H.Difference<Nat>:
  H.Diff{p,n} = a
  H.Diff{eval_exp(p,env),eval_exp(n,env)}

def reflect_integer(a: H.Difference<Exp>,b: H.Difference<Exp>,+env: List<&2,Nat>,proof: signed_normal(a,b)) ->
  integer_equal(subst(a,env),subst(b,env)):
  H.Diff{p,n} = a
  H.Diff{q,m} = b
  reflect(Sum{p,m},Sum{q,n},env,proof)

def q_equal(a: H.Q4<H.Difference<Nat>>,b: H.Q4<H.Difference<Nat>>) -> Type:
  H.Q4{w,x,y,z} = a
  H.Q4{i,j,k,l} = b
  integer_equal(w,i) & (integer_equal(x,j) & (integer_equal(y,k) & integer_equal(z,l)))

def q_normal(a: H.Q4<H.Difference<Exp>>,b: H.Q4<H.Difference<Exp>>) -> Type:
  H.Q4{w,x,y,z} = a
  H.Q4{i,j,k,l} = b
  signed_normal(w,i) & (signed_normal(x,j) & (signed_normal(y,k) & signed_normal(z,l)))

def subst_q(a: H.Q4<H.Difference<Exp>>,+env: List<&2,Nat>) -> H.Q4<H.Difference<Nat>>:
  H.Q4{w,x,y,z} = a
  H.Q4{subst(w,env),subst(x,env),subst(y,env),subst(z,env)}

def reflect_quaternion(a: H.Q4<H.Difference<Exp>>,b: H.Q4<H.Difference<Exp>>,+env: List<&2,Nat>,ps: q_normal(a,b)) ->
  q_equal(subst_q(a,env),subst_q(b,env)):
  H.Q4{w,x,y,z} = a
  H.Q4{i,j,k,l} = b
  (pw,(px,(py,pz))) = ps
  (reflect_integer(w,i,env,pw),(reflect_integer(x,j,env,px),
    (reflect_integer(y,k,env,py),reflect_integer(z,l,env,pz))))

def unknown(+i: Nat) -> H.Difference<Exp>:
  H.Diff{Input{i},Input{1n+i}}

def unknown_q(+i: Nat) -> H.Q4<H.Difference<Exp>>:
  H.Q4{unknown(i),unknown(2n+i),unknown(4n+i),unknown(6n+i)}

def z_plus(a: H.Difference<Nat>,b: H.Difference<Nat>) -> H.Difference<Nat>:
  H.dplus(~Nat,~nsum,a,b)

def z_minus(a: H.Difference<Nat>,b: H.Difference<Nat>) -> H.Difference<Nat>:
  H.dminus(~Nat,~nsum,a,b)

def z_times(a: H.Difference<Nat>,b: H.Difference<Nat>) -> H.Difference<Nat>:
  H.dtimes(~Nat,~nsum,~ntimes,a,b)

def z_negative(a: H.Difference<Nat>) -> H.Difference<Nat>:
  H.dneg(~Nat,a)

def z_product(a: H.Q4<H.Difference<Nat>>,b: H.Q4<H.Difference<Nat>>) -> H.Q4<H.Difference<Nat>>:
  H.q4_mul(~H.Difference<Nat>,~z_plus,~z_minus,~z_times,a,b)

def z_conj(a: H.Q4<H.Difference<Nat>>) -> H.Q4<H.Difference<Nat>>:
  H.q4_conj(~H.Difference<Nat>,~z_negative,a)

def z_norm(+a: H.Q4<H.Difference<Nat>>) -> H.Difference<Nat>:
  H.q4_dot(~H.Difference<Nat>,~z_plus,~z_times,a,a)

def z_add(a: H.Q4<H.Difference<Nat>>,b: H.Q4<H.Difference<Nat>>) -> H.Q4<H.Difference<Nat>>:
  H.q4_zip(~H.Difference<Nat>,~z_plus,a,b)

def z_sub(a: H.Q4<H.Difference<Nat>>,b: H.Q4<H.Difference<Nat>>) -> H.Q4<H.Difference<Nat>>:
  H.q4_zip(~H.Difference<Nat>,~z_minus,a,b)

def z_scale(b: H.Difference<Nat>,a: H.Q4<H.Difference<Nat>>) -> H.Q4<H.Difference<Nat>>:
  H.q4_scale(~H.Difference<Nat>,~z_times,b,a)

def z_correct(old: H.Q4<H.Difference<Nat>>,key: H.Q4<H.Difference<Nat>>,residual: H.Q4<H.Difference<Nat>>,beta: H.Difference<Nat>) -> H.Q4<H.Difference<Nat>>:
  H.correction(~H.Q4<H.Difference<Nat>>,~H.Difference<Nat>,~z_add,~z_product,~z_conj,~z_scale,old,key,residual,beta)

def z_frame(r: H.Q4<H.Difference<Nat>>,a: H.Q4<H.Difference<Nat>>) -> H.Q4<H.Difference<Nat>>:
  H.transport(~H.Q4<H.Difference<Nat>>,~z_product,~z_conj,r,a)

def e_plus(a: H.Difference<Exp>,b: H.Difference<Exp>) -> H.Difference<Exp>:
  H.dplus(~Exp,~esum,a,b)

def e_minus(a: H.Difference<Exp>,b: H.Difference<Exp>) -> H.Difference<Exp>:
  H.dminus(~Exp,~esum,a,b)

def e_times(a: H.Difference<Exp>,b: H.Difference<Exp>) -> H.Difference<Exp>:
  H.dtimes(~Exp,~esum,~etimes,a,b)

def e_negative(a: H.Difference<Exp>) -> H.Difference<Exp>:
  H.dneg(~Exp,a)

def e_product(a: H.Q4<H.Difference<Exp>>,b: H.Q4<H.Difference<Exp>>) -> H.Q4<H.Difference<Exp>>:
  H.q4_mul(~H.Difference<Exp>,~e_plus,~e_minus,~e_times,a,b)

def e_conj(a: H.Q4<H.Difference<Exp>>) -> H.Q4<H.Difference<Exp>>:
  H.q4_conj(~H.Difference<Exp>,~e_negative,a)

def e_norm(+a: H.Q4<H.Difference<Exp>>) -> H.Difference<Exp>:
  H.q4_dot(~H.Difference<Exp>,~e_plus,~e_times,a,a)

def e_add(a: H.Q4<H.Difference<Exp>>,b: H.Q4<H.Difference<Exp>>) -> H.Q4<H.Difference<Exp>>:
  H.q4_zip(~H.Difference<Exp>,~e_plus,a,b)

def e_sub(a: H.Q4<H.Difference<Exp>>,b: H.Q4<H.Difference<Exp>>) -> H.Q4<H.Difference<Exp>>:
  H.q4_zip(~H.Difference<Exp>,~e_minus,a,b)

def e_scale(b: H.Difference<Exp>,a: H.Q4<H.Difference<Exp>>) -> H.Q4<H.Difference<Exp>>:
  H.q4_scale(~H.Difference<Exp>,~e_times,b,a)

def e_correct(old: H.Q4<H.Difference<Exp>>,key: H.Q4<H.Difference<Exp>>,residual: H.Q4<H.Difference<Exp>>,beta: H.Difference<Exp>) -> H.Q4<H.Difference<Exp>>:
  H.correction(~H.Q4<H.Difference<Exp>>,~H.Difference<Exp>,~e_add,~e_product,~e_conj,~e_scale,old,key,residual,beta)

def e_frame(r: H.Q4<H.Difference<Exp>>,a: H.Q4<H.Difference<Exp>>) -> H.Q4<H.Difference<Exp>>:
  H.transport(~H.Q4<H.Difference<Exp>>,~e_product,~e_conj,r,a)

def integer_input(i: Nat,env: List<&2,Nat>) -> H.Q4<H.Difference<Nat>>:
  subst_q(unknown_q(i),env)

# Each pair of environment entries denotes an arbitrary integer by difference.
# Eight entries provide four independent signed coordinates per operand.
law integer_associativity:
  for +env: List<&2,Nat>
  q_equal(z_product(z_product(integer_input(0n,env),integer_input(8n,env)),integer_input(16n,env)),
          z_product(integer_input(0n,env),z_product(integer_input(8n,env),integer_input(16n,env))))

def integer_associativity(env):
  reflect_quaternion(e_product(e_product(unknown_q(0n),unknown_q(8n)),unknown_q(16n)),
    e_product(unknown_q(0n),e_product(unknown_q(8n),unknown_q(16n))),env,({==},({==},({==},{==}))))

def e_zero() -> H.Difference<Exp>:
  H.Diff{EZero{},EZero{}}

def e_one() -> H.Difference<Exp>:
  H.Diff{EOne{},EZero{}}

def z_zero() -> H.Difference<Nat>:
  H.Diff{0n,0n}

def z_one() -> H.Difference<Nat>:
  H.Diff{1n,0n}

def integer_parameter(i: Nat,env: List<&2,Nat>) -> H.Difference<Nat>:
  subst(unknown(i),env)

def e_stereo() -> H.Stereo<H.Difference<Exp>>:
  H.stereographic(~H.Difference<Exp>,~e_plus,~e_minus,~e_times,e_zero(),e_one(),
                  unknown(0n),unknown(2n),unknown(4n))

def z_stereo(+env: List<&2,Nat>) -> H.Stereo<H.Difference<Nat>>:
  H.stereographic(~H.Difference<Nat>,~z_plus,~z_minus,~z_times,z_zero(),z_one(),
                  integer_parameter(0n,env),integer_parameter(2n,env),integer_parameter(4n,env))

def stereo_n(~T: Data,s: H.Stereo<T>) -> H.Q4<T>:
  H.Stereo{n,d} = s
  n

def stereo_d(~T: Data,s: H.Stereo<T>) -> T:
  H.Stereo{n,d} = s
  d

law integer_stereographic:
  for +env: List<&2,Nat>
  integer_equal(z_norm(stereo_n(~H.Difference<Nat>,z_stereo(env))),
    z_times(stereo_d(~H.Difference<Nat>,z_stereo(env)),stereo_d(~H.Difference<Nat>,z_stereo(env))))

def integer_stereographic(env):
  +s = e_stereo()
  reflect_integer(e_norm(stereo_n(~H.Difference<Exp>,s)),
    e_times(stereo_d(~H.Difference<Exp>,s),stereo_d(~H.Difference<Exp>,s)),env,{==})

law integer_conjugate_product:
  for +env: List<&2,Nat>
  q_equal(z_conj(z_product(integer_input(0n,env),integer_input(8n,env))),
    z_product(z_conj(integer_input(8n,env)),z_conj(integer_input(0n,env))))

def integer_conjugate_product(env):
  reflect_quaternion(e_conj(e_product(unknown_q(0n),unknown_q(8n))),
    e_product(e_conj(unknown_q(8n)),e_conj(unknown_q(0n))),env,({==},({==},({==},{==}))))

# r = target - state*key. Written without division, the new residual equals
# (1 - beta*norm_sq(key))*r even before imposing the unit-key premise.
law integer_residual:
  for +env: List<&2,Nat>
  q_equal(z_sub(z_add(z_product(integer_input(0n,env),integer_input(8n,env)),integer_input(16n,env)),
                z_product(z_correct(integer_input(0n,env),integer_input(8n,env),integer_input(16n,env),integer_parameter(24n,env)),
                          integer_input(8n,env))),
          z_scale(z_minus(z_one(),z_times(integer_parameter(24n,env),z_norm(integer_input(8n,env)))),integer_input(16n,env)))

def integer_residual(env):
  +s = unknown_q(0n)
  +k = unknown_q(8n)
  +r = unknown_q(16n)
  +b = unknown(24n)
  reflect_quaternion(e_sub(e_add(e_product(s,k),r),e_product(e_correct(s,k,r,b),k)),
    e_scale(e_minus(e_one(),e_times(b,e_norm(k))),r),env,({==},({==},({==},{==}))))

law integer_energy_drop:
  for +env: List<&2,Nat>
  integer_equal(z_minus(z_norm(integer_input(0n,env)),
    z_norm(z_scale(z_minus(z_one(),integer_parameter(8n,env)),integer_input(0n,env)))),
    z_times(z_times(integer_parameter(8n,env),z_minus(z_plus(z_one(),z_one()),integer_parameter(8n,env))),
      z_norm(integer_input(0n,env))))

def integer_energy_drop(env):
  +r = unknown_q(0n)
  +b = unknown(8n)
  reflect_integer(e_minus(e_norm(r),e_norm(e_scale(e_minus(e_one(),b),r))),
    e_times(e_times(b,e_minus(e_plus(e_one(),e_one()),b)),e_norm(r)),env,{==})


def nat_pred(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+p: p

def cancel_sum(a: Nat,+b: Nat,+c: Nat,e: {Nat.add(a,b) == Nat.add(a,c) : Nat}) -> {b == c : Nat}:
  match a:
    case 0n: e
    case 1n+p: cancel_sum(p,b,c,Equal.cong(Nat,Nat,nat_pred,Nat.add(1n+p,b),Nat.add(1n+p,c),e))

def sum_cong(+x: Nat,+y: Nat,+u: Nat,+v: Nat,h: {x == y : Nat},k: {u == v : Nat}) ->
  {Nat.add(x,u) == Nat.add(y,v) : Nat}:
  %h : {Nat.add(x,u) == Nat.add(_,v) : Nat}
  Equal.cong(Nat,Nat,t => Nat.add(x,t),u,v,k)

def nat_times_cong(+x: Nat,+y: Nat,+u: Nat,+v: Nat,h: {x == y : Nat},k: {u == v : Nat}) ->
  {Nat.mul(x,u) == Nat.mul(y,v) : Nat}:
  %h : {Nat.mul(x,u) == Nat.mul(_,v) : Nat}
  Equal.cong(Nat,Nat,t => Nat.mul(x,t),u,v,k)

def integer_refl(a: H.Difference<Nat>) -> integer_equal(a,a):
  H.Diff{p,n} = a
  {==}

def integer_sym(a: H.Difference<Nat>,b: H.Difference<Nat>,h: integer_equal(a,b)) -> integer_equal(b,a):
  H.Diff{p,n} = a
  H.Diff{q,m} = b
  backwards(Nat.add(p,m),Nat.add(q,n),h)

def integer_trans(a: H.Difference<Nat>,b: H.Difference<Nat>,c: H.Difference<Nat>,
                  h: integer_equal(a,b),k: integer_equal(b,c)) -> integer_equal(a,c):
  H.Diff{+p,+n} = a
  H.Diff{+q,+m} = b
  H.Diff{+r,+l} = c
  +env = {[p,n,q,m,r,l] : List<&2,Nat>}
  # m+(p+l) = (p+m)+l = (q+n)+l = n+(q+l) = n+(r+m) = m+(r+n)
  start = reflect(Sum{Input{3n},Sum{Input{0n},Input{5n}}},Sum{Sum{Input{0n},Input{3n}},Input{5n}},env,{==})
  h1 = sum_cong(Nat.add(p,m),Nat.add(q,n),l,l,h,{==})
  mid = reflect(Sum{Sum{Input{2n},Input{1n}},Input{5n}},Sum{Input{1n},Sum{Input{2n},Input{5n}}},env,{==})
  h2 = sum_cong(n,n,Nat.add(q,l),Nat.add(r,m),{==},k)
  end = reflect(Sum{Input{1n},Sum{Input{4n},Input{3n}}},Sum{Input{3n},Sum{Input{4n},Input{1n}}},env,{==})
  cancel_sum(m,Nat.add(p,l),Nat.add(r,n),
    Equal.trans(Nat,Nat.add(m,Nat.add(p,l)),Nat.add(Nat.add(p,m),l),Nat.add(m,Nat.add(r,n)),start,
      Equal.trans(Nat,Nat.add(Nat.add(p,m),l),Nat.add(Nat.add(q,n),l),Nat.add(m,Nat.add(r,n)),h1,
        Equal.trans(Nat,Nat.add(Nat.add(q,n),l),Nat.add(n,Nat.add(q,l)),Nat.add(m,Nat.add(r,n)),mid,
          Equal.trans(Nat,Nat.add(n,Nat.add(q,l)),Nat.add(n,Nat.add(r,m)),Nat.add(m,Nat.add(r,n)),h2,end)))))

def negative_cong(a: H.Difference<Nat>,b: H.Difference<Nat>,h: integer_equal(a,b)) ->
  integer_equal(z_negative(a),z_negative(b)):
  H.Diff{+p,+n} = a
  H.Diff{+q,+m} = b
  Equal.trans(Nat,Nat.add(n,q),Nat.add(q,n),Nat.add(m,p),sum_comm(n,q),
    Equal.trans(Nat,Nat.add(q,n),Nat.add(p,m),Nat.add(m,p),backwards(Nat.add(p,m),Nat.add(q,n),h),sum_comm(p,m)))

def plus_right(a: H.Difference<Nat>,b: H.Difference<Nat>,c: H.Difference<Nat>,+h: integer_equal(a,b)) ->
  integer_equal(z_plus(a,c),z_plus(b,c)):
  H.Diff{+p,+n} = a
  H.Diff{+q,+m} = b
  H.Diff{+u,+v} = c
  +env = {[p,n,q,m,u,v] : List<&2,Nat>}
  start = reflect(Sum{Sum{Input{0n},Input{4n}},Sum{Input{3n},Input{5n}}},
    Sum{Sum{Input{0n},Input{3n}},Sum{Input{4n},Input{5n}}},env,{==})
  mid = sum_cong(Nat.add(p,m),Nat.add(q,n),Nat.add(u,v),Nat.add(u,v),h,{==})
  end = reflect(Sum{Sum{Input{2n},Input{1n}},Sum{Input{4n},Input{5n}}},
    Sum{Sum{Input{2n},Input{4n}},Sum{Input{1n},Input{5n}}},env,{==})
  Equal.trans(Nat,Nat.add(Nat.add(p,u),Nat.add(m,v)),
    Nat.add(Nat.add(p,m),Nat.add(u,v)),Nat.add(Nat.add(q,u),Nat.add(n,v)),start,
    Equal.trans(Nat,Nat.add(Nat.add(p,m),Nat.add(u,v)),
      Nat.add(Nat.add(q,n),Nat.add(u,v)),Nat.add(Nat.add(q,u),Nat.add(n,v)),mid,end))

def times_right(a: H.Difference<Nat>,b: H.Difference<Nat>,c: H.Difference<Nat>,+h: integer_equal(a,b)) ->
  integer_equal(z_times(a,c),z_times(b,c)):
  H.Diff{+p,+n} = a
  H.Diff{+q,+m} = b
  H.Diff{+u,+v} = c
  +env = {[p,n,q,m,u,v] : List<&2,Nat>}
  start = reflect(Sum{Sum{Times{Input{0n},Input{4n}},Times{Input{1n},Input{5n}}},Sum{Times{Input{2n},Input{5n}},Times{Input{3n},Input{4n}}}},
    Sum{Times{Sum{Input{0n},Input{3n}},Input{4n}},Times{Sum{Input{2n},Input{1n}},Input{5n}}},env,{==})
  mid = sum_cong(Nat.mul(Nat.add(p,m),u),Nat.mul(Nat.add(q,n),u),
    Nat.mul(Nat.add(q,n),v),Nat.mul(Nat.add(p,m),v),
    nat_times_cong(Nat.add(p,m),Nat.add(q,n),u,u,h,{==}),
    nat_times_cong(Nat.add(q,n),Nat.add(p,m),v,v,backwards(Nat.add(p,m),Nat.add(q,n),h),{==}))
  end = reflect(Sum{Times{Sum{Input{2n},Input{1n}},Input{4n}},Times{Sum{Input{0n},Input{3n}},Input{5n}}},
    Sum{Sum{Times{Input{2n},Input{4n}},Times{Input{3n},Input{5n}}},Sum{Times{Input{0n},Input{5n}},Times{Input{1n},Input{4n}}}},env,{==})
  Equal.trans(Nat,Nat.add(Nat.add(Nat.mul(p,u),Nat.mul(n,v)),Nat.add(Nat.mul(q,v),Nat.mul(m,u))),
    Nat.add(Nat.mul(Nat.add(p,m),u),Nat.mul(Nat.add(q,n),v)),Nat.add(Nat.add(Nat.mul(q,u),Nat.mul(m,v)),Nat.add(Nat.mul(p,v),Nat.mul(n,u))),start,
    Equal.trans(Nat,Nat.add(Nat.mul(Nat.add(p,m),u),Nat.mul(Nat.add(q,n),v)),
      Nat.add(Nat.mul(Nat.add(q,n),u),Nat.mul(Nat.add(p,m),v)),Nat.add(Nat.add(Nat.mul(q,u),Nat.mul(m,v)),Nat.add(Nat.mul(p,v),Nat.mul(n,u))),mid,end))

def plus_commutes(a: H.Difference<Nat>,b: H.Difference<Nat>) -> integer_equal(z_plus(a,b),z_plus(b,a)):
  match a b:
    case H.Diff{p,n} H.Diff{q,m}:
      reflect_integer(e_plus(unknown(0n),unknown(2n)),e_plus(unknown(2n),unknown(0n)),[p,n,q,m],{==})

def times_commutes(a: H.Difference<Nat>,b: H.Difference<Nat>) -> integer_equal(z_times(a,b),z_times(b,a)):
  match a b:
    case H.Diff{p,n} H.Diff{q,m}:
      reflect_integer(e_times(unknown(0n),unknown(2n)),e_times(unknown(2n),unknown(0n)),[p,n,q,m],{==})

def plus_cong(+a: H.Difference<Nat>,+b: H.Difference<Nat>,+c: H.Difference<Nat>,+d: H.Difference<Nat>,
              h: integer_equal(a,b),k: integer_equal(c,d)) -> integer_equal(z_plus(a,c),z_plus(b,d)):
  integer_trans(z_plus(a,c),z_plus(b,c),z_plus(b,d),plus_right(a,b,c,h),
    integer_trans(z_plus(b,c),z_plus(c,b),z_plus(b,d),plus_commutes(b,c),
      integer_trans(z_plus(c,b),z_plus(d,b),z_plus(b,d),plus_right(c,d,b,k),plus_commutes(d,b))))

def times_cong(+a: H.Difference<Nat>,+b: H.Difference<Nat>,+c: H.Difference<Nat>,+d: H.Difference<Nat>,
              h: integer_equal(a,b),k: integer_equal(c,d)) -> integer_equal(z_times(a,c),z_times(b,d)):
  integer_trans(z_times(a,c),z_times(b,c),z_times(b,d),times_right(a,b,c,h),
    integer_trans(z_times(b,c),z_times(c,b),z_times(b,d),times_commutes(b,c),
      integer_trans(z_times(c,b),z_times(d,b),z_times(b,d),times_right(c,d,b,k),times_commutes(d,b))))

type Related is Data:
  Related{lhs: H.Difference<Nat>,rhs: H.Difference<Nat>,lawful: integer_equal(lhs,rhs)}

def related_add(a: Related,b: Related) -> Related:
  Related{+p,+q,h} = a
  Related{+r,+s,k} = b
  Related{z_plus(p,r),z_plus(q,s),plus_cong(p,q,r,s,h,k)}

def related_neg(a: Related) -> Related:
  Related{+p,+q,h} = a
  Related{z_negative(p),z_negative(q),negative_cong(p,q,h)}

def related_sub(a: Related,b: Related) -> Related:
  related_add(a,related_neg(b))

def related_mul(a: Related,b: Related) -> Related:
  Related{+p,+q,h} = a
  Related{+r,+s,k} = b
  Related{z_times(p,r),z_times(q,s),times_cong(p,q,r,s,h,k)}

def relation_tuple(q: H.Q4<Related>) -> Type:
  H.Q4{Related{a,b,_},Related{c,d,_},Related{e,f,_},Related{g,h,_}} = q
  integer_equal(a,b) & (integer_equal(c,d) & (integer_equal(e,f) & integer_equal(g,h)))

def take_related(q: H.Q4<Related>) -> relation_tuple(q):
  H.Q4{Related{_,_,h1},Related{_,_,h2},Related{_,_,h3},Related{_,_,h4}} = q
  (h1,(h2,(h3,h4)))

def q_refl(a: H.Q4<H.Difference<Nat>>) -> q_equal(a,a):
  H.Q4{w,x,y,z} = a
  (integer_refl(w),(integer_refl(x),(integer_refl(y),integer_refl(z))))

def q_sym(a: H.Q4<H.Difference<Nat>>,b: H.Q4<H.Difference<Nat>>,h: q_equal(a,b)) -> q_equal(b,a):
  H.Q4{w,x,y,z} = a
  H.Q4{i,j,k,l} = b
  (h1,(h2,(h3,h4))) = h
  (integer_sym(w,i,h1),(integer_sym(x,j,h2),(integer_sym(y,k,h3),integer_sym(z,l,h4))))

def q_trans(a: H.Q4<H.Difference<Nat>>,b: H.Q4<H.Difference<Nat>>,c: H.Q4<H.Difference<Nat>>,
            ab: q_equal(a,b),bc: q_equal(b,c)) -> q_equal(a,c):
  H.Q4{w,x,y,z} = a
  H.Q4{i,j,k,l} = b
  H.Q4{m,n,o,p} = c
  (h1,(h2,(h3,h4))) = ab
  (k1,(k2,(k3,k4))) = bc
  (integer_trans(w,i,m,h1,k1),(integer_trans(x,j,n,h2,k2),
    (integer_trans(y,k,o,h3,k3),integer_trans(z,l,p,h4,k4))))

def q_product_cong(a: H.Q4<H.Difference<Nat>>,b: H.Q4<H.Difference<Nat>>,
                   c: H.Q4<H.Difference<Nat>>,d: H.Q4<H.Difference<Nat>>,
                   ab: q_equal(a,b),cd: q_equal(c,d)) -> q_equal(z_product(a,c),z_product(b,d)):
  H.Q4{w,x,y,z} = a
  H.Q4{i,j,k,l} = b
  H.Q4{m,n,o,p} = c
  H.Q4{s,t,u,v} = d
  (h1,(h2,(h3,h4))) = ab
  (k1,(k2,(k3,k4))) = cd
  take_related(H.q4_mul(~Related,~related_add,~related_sub,~related_mul,
    H.Q4{Related{w,i,h1},Related{x,j,h2},Related{y,k,h3},Related{z,l,h4}},
    H.Q4{Related{m,s,k1},Related{n,t,k2},Related{o,u,k3},Related{p,v,k4}}))

def real_q(~T: Data,value: T,+zero: T) -> H.Q4<T>:
  H.Q4{value,zero,zero,zero}

def z_real(a: H.Difference<Nat>) -> H.Q4<H.Difference<Nat>>:
  real_q(~H.Difference<Nat>,a,z_zero())

def e_real(a: H.Difference<Exp>) -> H.Q4<H.Difference<Exp>>:
  real_q(~H.Difference<Exp>,a,e_zero())

def scalar(q: H.Q4<H.Difference<Nat>>) -> H.Difference<Nat>:
  H.Q4{w,x,y,z} = q
  w

def scalar_eq(a: H.Q4<H.Difference<Nat>>,b: H.Q4<H.Difference<Nat>>,h: q_equal(a,b)) -> integer_equal(scalar(a),scalar(b)):
  H.Q4{w,x,y,z} = a
  H.Q4{i,j,k,l} = b
  (h1,rest) = h
  h1

def associates(+a: H.Q4<H.Difference<Nat>>,+b: H.Q4<H.Difference<Nat>>,+c: H.Q4<H.Difference<Nat>>) ->
  q_equal(z_product(z_product(a,b),c),z_product(a,z_product(b,c))):
  H.Q4{H.Diff{awp,awn},H.Diff{axp,axn},H.Diff{ayp,ayn},H.Diff{azp,azn}} = a
  H.Q4{H.Diff{bwp,bwn},H.Diff{bxp,bxn},H.Diff{byp,byn},H.Diff{bzp,bzn}} = b
  H.Q4{H.Diff{cwp,cwn},H.Diff{cxp,cxn},H.Diff{cyp,cyn},H.Diff{czp,czn}} = c
  integer_associativity([awp,awn,axp,axn,ayp,ayn,azp,azn,bwp,bwn,bxp,bxn,byp,byn,bzp,bzn,cwp,cwn,cxp,cxn,cyp,cyn,czp,czn])

def conjugates(+a: H.Q4<H.Difference<Nat>>,+b: H.Q4<H.Difference<Nat>>) ->
  q_equal(z_conj(z_product(a,b)),z_product(z_conj(b),z_conj(a))):
  H.Q4{H.Diff{awp,awn},H.Diff{axp,axn},H.Diff{ayp,ayn},H.Diff{azp,azn}} = a
  H.Q4{H.Diff{bwp,bwn},H.Diff{bxp,bxn},H.Diff{byp,byn},H.Diff{bzp,bzn}} = b
  integer_conjugate_product([awp,awn,axp,axn,ayp,ayn,azp,azn,bwp,bwn,bxp,bxn,byp,byn,bzp,bzn])

def square_right(+a: H.Q4<H.Difference<Nat>>) ->
  q_equal(z_product(a,z_conj(a)),z_real(z_norm(a))):
  H.Q4{H.Diff{awp,awn},H.Diff{axp,axn},H.Diff{ayp,ayn},H.Diff{azp,azn}} = a
  +q = unknown_q(0n)
  reflect_quaternion(e_product(q,e_conj(q)),e_real(e_norm(q)),[awp,awn,axp,axn,ayp,ayn,azp,azn],({==},({==},({==},{==}))))

def square_left(+a: H.Q4<H.Difference<Nat>>) ->
  q_equal(z_product(z_conj(a),a),z_real(z_norm(a))):
  H.Q4{H.Diff{awp,awn},H.Diff{axp,axn},H.Diff{ayp,ayn},H.Diff{azp,azn}} = a
  +q = unknown_q(0n)
  reflect_quaternion(e_product(e_conj(q),q),e_real(e_norm(q)),[awp,awn,axp,axn,ayp,ayn,azp,azn],({==},({==},({==},{==}))))

def unit_action(+a: H.Q4<H.Difference<Nat>>) ->
  q_equal(z_product(z_real(z_one()),a),a):
  H.Q4{H.Diff{awp,awn},H.Diff{axp,axn},H.Diff{ayp,ayn},H.Diff{azp,azn}} = a
  +q = unknown_q(0n)
  reflect_quaternion(e_product(e_real(e_one()),q),q,[awp,awn,axp,axn,ayp,ayn,azp,azn],({==},({==},({==},{==}))))

def weighted_square(+a: H.Q4<H.Difference<Nat>>,+t: H.Difference<Nat>) ->
  q_equal(z_product(a,z_product(z_real(t),z_conj(a))),z_real(z_times(z_norm(a),t))):
  H.Q4{H.Diff{awp,awn},H.Diff{axp,axn},H.Diff{ayp,ayn},H.Diff{azp,azn}} = a
  H.Diff{twp,twn} = t
  +q = unknown_q(0n)
  +u = unknown(8n)
  reflect_quaternion(e_product(q,e_product(e_real(u),e_conj(q))),e_real(e_times(e_norm(q),u)),[awp,awn,axp,axn,ayp,ayn,azp,azn,twp,twn],({==},({==},({==},{==}))))

def on_left(+fixed: H.Q4<H.Difference<Nat>>,a: H.Q4<H.Difference<Nat>>,b: H.Q4<H.Difference<Nat>>,h: q_equal(a,b)) ->
  q_equal(z_product(fixed,a),z_product(fixed,b)):
  q_product_cong(fixed,fixed,a,b,q_refl(fixed),h)

def on_right(a: H.Q4<H.Difference<Nat>>,b: H.Q4<H.Difference<Nat>>,+fixed: H.Q4<H.Difference<Nat>>,h: q_equal(a,b)) ->
  q_equal(z_product(a,fixed),z_product(b,fixed)):
  q_product_cong(a,b,fixed,fixed,h,q_refl(fixed))

# Factor the four-square identity through q*conj(q). This keeps every
# conversion inside the frozen checker's reduction budget.
law integer_norm_product:
  for +p: H.Q4<H.Difference<Nat>>
  for +q: H.Q4<H.Difference<Nat>>
  integer_equal(z_norm(z_product(p,q)),z_times(z_norm(p),z_norm(q)))

def integer_norm_product(p,q):
  +pq = z_product(p,q)
  +pc = z_conj(p)
  +qc = z_conj(q)
  +real_norm = z_real(z_norm(pq))
  +first = z_product(pq,z_conj(pq))
  +reverse = z_product(qc,pc)
  +second = z_product(pq,reverse)
  +middle = z_product(p,z_product(q,reverse))
  +qq = z_product(q,qc)
  +third = z_product(p,z_product(qq,pc))
  +n = z_norm(q)
  +fourth = z_product(p,z_product(z_real(n),pc))
  +last = z_real(z_times(z_norm(p),n))
  h1 = q_sym(first,real_norm,square_right(pq))
  h2 = on_left(pq,z_conj(pq),reverse,conjugates(p,q))
  h3 = associates(p,q,reverse)
  h4 = on_left(p,z_product(q,reverse),z_product(qq,pc),
    q_sym(z_product(qq,pc),z_product(q,reverse),associates(q,qc,pc)))
  h5 = on_left(p,z_product(qq,pc),z_product(z_real(n),pc),on_right(qq,z_real(n),pc,square_right(q)))
  scalar_eq(real_norm,last,q_trans(real_norm,first,last,h1,
    q_trans(first,second,last,h2,q_trans(second,middle,last,h3,
      q_trans(middle,third,last,h4,q_trans(third,fourth,last,h5,weighted_square(p,n)))))))

def real_cong(a: H.Difference<Nat>,b: H.Difference<Nat>,h: integer_equal(a,b)) -> q_equal(z_real(a),z_real(b)):
  (h,({==},({==},{==})))

law unit_frame_equivariance:
  for +r: H.Q4<H.Difference<Nat>>
  for +p: H.Q4<H.Difference<Nat>>
  for +q: H.Q4<H.Difference<Nat>>
  for unit: integer_equal(z_norm(r),z_one())
  q_equal(z_product(z_frame(r,p),z_frame(r,q)),z_frame(r,z_product(p,q)))

def unit_frame_equivariance(r,p,q,unit):
  +rc = z_conj(r)
  +rp = z_product(r,p)
  +y = z_product(q,rc)
  +a = z_product(rp,rc)
  +b = z_product(r,y)
  +start = z_product(a,z_frame(r,q))
  +s1 = z_product(a,b)
  +s2 = z_product(rp,z_product(rc,b))
  +rr = z_product(rc,r)
  +s3 = z_product(rp,z_product(rr,y))
  +s4 = z_product(rp,y)
  +s5 = z_product(z_product(rp,q),rc)
  +end = z_frame(r,z_product(p,q))
  h1 = on_left(a,z_frame(r,q),b,associates(r,q,rc))
  h2 = associates(rp,rc,b)
  h3 = on_left(rp,z_product(rc,b),z_product(rr,y),
    q_sym(z_product(rr,y),z_product(rc,b),associates(rc,r,y)))
  norm_unit = q_trans(rr,z_real(z_norm(r)),z_real(z_one()),square_left(r),real_cong(z_norm(r),z_one(),unit))
  cancel = q_trans(z_product(rr,y),z_product(z_real(z_one()),y),y,on_right(rr,z_real(z_one()),y,norm_unit),unit_action(y))
  h4 = on_left(rp,z_product(rr,y),y,cancel)
  h5 = q_sym(s5,s4,associates(rp,q,rc))
  h6 = on_right(z_product(rp,q),z_product(r,z_product(p,q)),rc,associates(r,p,q))
  q_trans(start,s1,end,h1,q_trans(s1,s2,end,h2,q_trans(s2,s3,end,h3,
    q_trans(s3,s4,end,h4,q_trans(s4,s5,end,h5,h6)))))

# Interpret shipping binary magnitudes in the kernel's constructor model of
# Nat. No conversion to a host integer participates in this interpretation.
def digit(b: Bool) -> Nat:
  match b:
    case False{}: 0n
    case True{}: 1n

def extend(b: Bool,+n: Nat) -> Nat:
  Nat.add(digit(b),Nat.add(n,n))

def magnitude(m: H.Mag) -> Nat:
  match m:
    case H.End{}: 0n
    case H.Bit{b,t}: extend(b,magnitude(t))

def bit_value(b: Bool,m: H.Mag) -> {magnitude(H.bit(b,m)) == extend(b,magnitude(m)) : Nat}:
  match b m:
    case False{} H.End{}: {==}
    case False{} H.Bit{_,_}: {==}
    case True{} _: {==}

def inc_value(m: H.Mag) -> {magnitude(H.mag_inc(m)) == 1n+magnitude(m) : Nat}:
  match m:
    case H.End{}: {==}
    case H.Bit{False{},_}: {==}
    case H.Bit{True{},+t}:
      %backwards(magnitude(H.mag_inc(t)),1n+magnitude(t),inc_value(t)) :
        {extend(False{},_) == 1n+magnitude(H.Bit{True{},t}) : Nat}
      Equal.cong(Nat,Nat,x => 1n+x,Nat.add(magnitude(t),1n+magnitude(t)),
        1n+Nat.add(magnitude(t),magnitude(t)),add_right_succ(magnitude(t),magnitude(t)))

def carry_value(b: Bool,+m: H.Mag) ->
  {magnitude(H.carry_inc(b,m)) == Nat.add(magnitude(m),digit(b)) : Nat}:
  match b:
    case False{}: backwards(Nat.add(magnitude(m),0n),magnitude(m),add_right_zero(magnitude(m)))
    case True{}:
      Equal.trans(Nat,magnitude(H.mag_inc(m)),1n+magnitude(m),Nat.add(magnitude(m),1n),inc_value(m),
        backwards(Nat.add(magnitude(m),1n),1n+magnitude(m),
          Equal.trans(Nat,Nat.add(magnitude(m),1n),1n+Nat.add(magnitude(m),0n),1n+magnitude(m),
            add_right_succ(magnitude(m),0n),
            Equal.cong(Nat,Nat,x => 1n+x,Nat.add(magnitude(m),0n),magnitude(m),add_right_zero(magnitude(m))))))

def carry_bit(+a: Bool,+b: Bool,+c: Bool) -> Bool:
  (a && b) || (c && (a || b))

def sum_bit(a: Bool,b: Bool,c: Bool) -> Bool:
  Bool.xor(Bool.xor(a,b),c)

def plus_bit_values(a: Bool,b: Bool,c: Bool,+x: Nat,+y: Nat) ->
  {extend(sum_bit(a,b,c),Nat.add(x,Nat.add(y,digit(carry_bit(a,b,c))))) ==
   Nat.add(extend(a,x),Nat.add(extend(b,y),digit(c))) : Nat}:
  match a b c:
    case False{} False{} False{}:
      reflect(Sum{EZero{},Sum{Sum{Input{0n},Sum{Input{1n},EZero{}}},Sum{Input{0n},Sum{Input{1n},EZero{}}}}},
        Sum{Sum{EZero{},Sum{Input{0n},Input{0n}}},Sum{Sum{EZero{},Sum{Input{1n},Input{1n}}},EZero{}}},[x,y],{==})
    case False{} False{} True{}:
      reflect(Sum{EOne{},Sum{Sum{Input{0n},Sum{Input{1n},EZero{}}},Sum{Input{0n},Sum{Input{1n},EZero{}}}}},
        Sum{Sum{EZero{},Sum{Input{0n},Input{0n}}},Sum{Sum{EZero{},Sum{Input{1n},Input{1n}}},EOne{}}},[x,y],{==})
    case False{} True{} False{}:
      reflect(Sum{EOne{},Sum{Sum{Input{0n},Sum{Input{1n},EZero{}}},Sum{Input{0n},Sum{Input{1n},EZero{}}}}},
        Sum{Sum{EZero{},Sum{Input{0n},Input{0n}}},Sum{Sum{EOne{},Sum{Input{1n},Input{1n}}},EZero{}}},[x,y],{==})
    case False{} True{} True{}:
      reflect(Sum{EZero{},Sum{Sum{Input{0n},Sum{Input{1n},EOne{}}},Sum{Input{0n},Sum{Input{1n},EOne{}}}}},
        Sum{Sum{EZero{},Sum{Input{0n},Input{0n}}},Sum{Sum{EOne{},Sum{Input{1n},Input{1n}}},EOne{}}},[x,y],{==})
    case True{} False{} False{}:
      reflect(Sum{EOne{},Sum{Sum{Input{0n},Sum{Input{1n},EZero{}}},Sum{Input{0n},Sum{Input{1n},EZero{}}}}},
        Sum{Sum{EOne{},Sum{Input{0n},Input{0n}}},Sum{Sum{EZero{},Sum{Input{1n},Input{1n}}},EZero{}}},[x,y],{==})
    case True{} False{} True{}:
      reflect(Sum{EZero{},Sum{Sum{Input{0n},Sum{Input{1n},EOne{}}},Sum{Input{0n},Sum{Input{1n},EOne{}}}}},
        Sum{Sum{EOne{},Sum{Input{0n},Input{0n}}},Sum{Sum{EZero{},Sum{Input{1n},Input{1n}}},EOne{}}},[x,y],{==})
    case True{} True{} False{}:
      reflect(Sum{EZero{},Sum{Sum{Input{0n},Sum{Input{1n},EOne{}}},Sum{Input{0n},Sum{Input{1n},EOne{}}}}},
        Sum{Sum{EOne{},Sum{Input{0n},Input{0n}}},Sum{Sum{EOne{},Sum{Input{1n},Input{1n}}},EZero{}}},[x,y],{==})
    case True{} True{} True{}:
      reflect(Sum{EOne{},Sum{Sum{Input{0n},Sum{Input{1n},EOne{}}},Sum{Input{0n},Sum{Input{1n},EOne{}}}}},
        Sum{Sum{EOne{},Sum{Input{0n},Input{0n}}},Sum{Sum{EOne{},Sum{Input{1n},Input{1n}}},EOne{}}},[x,y],{==})

def adc_value(a: H.Mag,+b: H.Mag,+c: Bool) ->
  {magnitude(H.adc(a,b,c)) == Nat.add(magnitude(a),Nat.add(magnitude(b),digit(c))) : Nat}:
  match a b:
    case H.End{} H.End{}: carry_value(c,H.End{})
    case H.End{} H.Bit{l,t}: carry_value(c,H.Bit{l,t})
    case H.Bit{l,t} H.End{}: carry_value(c,H.Bit{l,t})
    case H.Bit{+l,+x} H.Bit{+r,+y}:
      +lo = sum_bit(l,r,c)
      +carry = carry_bit(l,r,c)
      +rest = H.adc(x,y,carry)
      %backwards(magnitude(H.bit(lo,rest)),extend(lo,magnitude(rest)),bit_value(lo,rest)) :
        {_ == Nat.add(magnitude(H.Bit{l,x}),Nat.add(magnitude(H.Bit{r,y}),digit(c))) : Nat}
      %backwards(magnitude(rest),Nat.add(magnitude(x),Nat.add(magnitude(y),digit(carry))),adc_value(x,y,carry)) :
        {extend(lo,_) == Nat.add(magnitude(H.Bit{l,x}),Nat.add(magnitude(H.Bit{r,y}),digit(c))) : Nat}
      plus_bit_values(l,r,c,magnitude(x),magnitude(y))

def mag_plus_value(+a: H.Mag,+b: H.Mag) ->
  {magnitude(H.mag_plus(a,b)) == Nat.add(magnitude(a),magnitude(b)) : Nat}:
  %backwards(magnitude(H.adc(a,b,False{})),Nat.add(magnitude(a),Nat.add(magnitude(b),0n)),adc_value(a,b,False{})) :
    {_ == Nat.add(magnitude(a),magnitude(b)) : Nat}
  Equal.cong(Nat,Nat,n => Nat.add(magnitude(a),n),Nat.add(magnitude(b),0n),magnitude(b),add_right_zero(magnitude(b)))

def mul_digit_value(l: Bool,+a: Nat,+b: H.Mag,+t: H.Mag,h: {magnitude(t) == Nat.mul(a,magnitude(b)) : Nat}) ->
  {magnitude(H.mul_bit(l,b,t)) == Nat.mul(extend(l,a),magnitude(b)) : Nat}:
  match l:
    case False{}:
      %backwards(magnitude(H.bit(False{},t)),extend(False{},magnitude(t)),bit_value(False{},t)) :
        {_ == Nat.mul(extend(False{},a),magnitude(b)) : Nat}
      %backwards(magnitude(t),Nat.mul(a,magnitude(b)),h) :
        {extend(False{},_) == Nat.mul(extend(False{},a),magnitude(b)) : Nat}
      backwards(Nat.mul(Nat.add(a,a),magnitude(b)),Nat.add(Nat.mul(a,magnitude(b)),Nat.mul(a,magnitude(b))),
        distribute_left(a,a,magnitude(b)))
    case True{}:
      %backwards(magnitude(H.mag_plus(b,H.bit(False{},t))),Nat.add(magnitude(b),magnitude(H.bit(False{},t))),
        mag_plus_value(b,H.bit(False{},t))) : {_ == Nat.mul(extend(True{},a),magnitude(b)) : Nat}
      %backwards(magnitude(H.bit(False{},t)),extend(False{},magnitude(t)),bit_value(False{},t)) :
        {Nat.add(magnitude(b),_) == Nat.mul(extend(True{},a),magnitude(b)) : Nat}
      %backwards(magnitude(t),Nat.mul(a,magnitude(b)),h) :
        {Nat.add(magnitude(b),extend(False{},_)) == Nat.mul(extend(True{},a),magnitude(b)) : Nat}
      Equal.cong(Nat,Nat,n => Nat.add(magnitude(b),n),
        Nat.add(Nat.mul(a,magnitude(b)),Nat.mul(a,magnitude(b))),Nat.mul(Nat.add(a,a),magnitude(b)),
        backwards(Nat.mul(Nat.add(a,a),magnitude(b)),Nat.add(Nat.mul(a,magnitude(b)),Nat.mul(a,magnitude(b))),
          distribute_left(a,a,magnitude(b))))

def mag_product_value(a: H.Mag,+b: H.Mag) ->
  {magnitude(H.mag_mul(a,b)) == Nat.mul(magnitude(a),magnitude(b)) : Nat}:
  match a:
    case H.End{}: {==}
    case H.Bit{l,+t}: mul_digit_value(l,magnitude(t),b,H.mag_mul(t,b),mag_product_value(t,b))

type Counted is Data:
  Counted{raw: H.Mag,value: Nat,agrees: {magnitude(raw) == value : Nat}}

def counted(x: H.Mag) -> Counted:
  +m = x
  Counted{m,magnitude(m),{==}}

def counted_plus(a: Counted,b: Counted) -> Counted:
  Counted{+p,+x,h} = a
  Counted{+q,+y,k} = b
  Counted{H.mag_plus(p,q),Nat.add(x,y),
    Equal.trans(Nat,magnitude(H.mag_plus(p,q)),Nat.add(magnitude(p),magnitude(q)),Nat.add(x,y),
      mag_plus_value(p,q),sum_cong(magnitude(p),x,magnitude(q),y,h,k))}

def counted_times(a: Counted,b: Counted) -> Counted:
  Counted{+p,+x,h} = a
  Counted{+q,+y,k} = b
  Counted{H.mag_mul(p,q),Nat.mul(x,y),
    Equal.trans(Nat,magnitude(H.mag_mul(p,q)),Nat.mul(magnitude(p),magnitude(q)),Nat.mul(x,y),
      mag_product_value(p,q),nat_times_cong(magnitude(p),x,magnitude(q),y,h,k))}

def counted_zplus(a: H.Difference<Counted>,b: H.Difference<Counted>) -> H.Difference<Counted>:
  H.dplus(~Counted,~counted_plus,a,b)

def counted_zminus(a: H.Difference<Counted>,b: H.Difference<Counted>) -> H.Difference<Counted>:
  H.dminus(~Counted,~counted_plus,a,b)

def counted_ztimes(a: H.Difference<Counted>,b: H.Difference<Counted>) -> H.Difference<Counted>:
  H.dtimes(~Counted,~counted_plus,~counted_times,a,b)

def int_value(z: H.Difference<H.Mag>) -> H.Difference<Nat>:
  H.Diff{a,b} = z
  H.Diff{magnitude(a),magnitude(b)}

def quat_value(q: H.Q4<H.Difference<H.Mag>>) -> H.Q4<H.Difference<Nat>>:
  H.Q4{w,x,y,z} = q
  H.Q4{int_value(w),int_value(x),int_value(y),int_value(z)}

def int_counted(z: H.Difference<H.Mag>) -> H.Difference<Counted>:
  H.Diff{a,b} = z
  H.Diff{counted(a),counted(b)}

def quat_counted(q: H.Q4<H.Difference<H.Mag>>) -> H.Q4<H.Difference<Counted>>:
  H.Q4{w,x,y,z} = q
  H.Q4{int_counted(w),int_counted(x),int_counted(y),int_counted(z)}

def counts(a: H.Difference<Counted>) -> H.Difference<Nat>:
  H.Diff{Counted{_,p,_},Counted{_,n,_}} = a
  H.Diff{p,n}

def raws(a: H.Difference<Counted>) -> H.Difference<H.Mag>:
  H.Diff{Counted{p,_,_},Counted{n,_,_}} = a
  H.Diff{p,n}

def measured(a: H.Difference<Counted>) -> {int_value(raws(a)) == counts(a) : H.Difference<Nat>}:
  H.Diff{Counted{p,u,h},Counted{n,v,k}} = a
  %h : {H.Diff{magnitude(p),magnitude(n)} == H.Diff{_,v} : H.Difference<Nat>}
  %k : {H.Diff{magnitude(p),magnitude(n)} == H.Diff{magnitude(p),_} : H.Difference<Nat>}
  {==}

def match_measure(q: H.Q4<H.Difference<Counted>>) -> Data:
  H.Q4{+w,+x,+y,+z} = q
  {H.Q4{int_value(raws(w)),int_value(raws(x)),int_value(raws(y)),int_value(raws(z))} ==
    H.Q4{counts(w),counts(x),counts(y),counts(z)} : H.Q4<H.Difference<Nat>>}

def q_measured(q: H.Q4<H.Difference<Counted>>) ->
  match_measure(q):
  H.Q4{+w,+x,+y,+z} = q
  %measured(w) : {H.Q4{int_value(raws(w)),int_value(raws(x)),int_value(raws(y)),int_value(raws(z))} ==
    H.Q4{_,counts(x),counts(y),counts(z)} : H.Q4<H.Difference<Nat>>}
  %measured(x) : {H.Q4{int_value(raws(w)),int_value(raws(x)),int_value(raws(y)),int_value(raws(z))} ==
    H.Q4{int_value(raws(w)),_,counts(y),counts(z)} : H.Q4<H.Difference<Nat>>}
  %measured(y) : {H.Q4{int_value(raws(w)),int_value(raws(x)),int_value(raws(y)),int_value(raws(z))} ==
    H.Q4{int_value(raws(w)),int_value(raws(x)),_,counts(z)} : H.Q4<H.Difference<Nat>>}
  %measured(z) : {H.Q4{int_value(raws(w)),int_value(raws(x)),int_value(raws(y)),int_value(raws(z))} ==
    H.Q4{int_value(raws(w)),int_value(raws(x)),int_value(raws(y)),_} : H.Q4<H.Difference<Nat>>}
  {==}


def product_denotation(a: H.Q4<H.Difference<H.Mag>>,b: H.Q4<H.Difference<H.Mag>>) ->
  {quat_value(H.integer_product(a,b)) == z_product(quat_value(a),quat_value(b)) : H.Q4<H.Difference<Nat>>}:
  H.Q4{H.Diff{pa,na},H.Diff{qa,ma},H.Diff{ra,la},H.Diff{sa,ua}} = a
  H.Q4{H.Diff{pb,nb},H.Diff{qb,mb},H.Diff{rb,lb},H.Diff{sb,ub}} = b
  q_measured(H.q4_mul(~H.Difference<Counted>,~counted_zplus,~counted_zminus,~counted_ztimes,quat_counted(H.Q4{H.Diff{pa,na},H.Diff{qa,ma},H.Diff{ra,la},H.Diff{sa,ua}}),quat_counted(H.Q4{H.Diff{pb,nb},H.Diff{qb,mb},H.Diff{rb,lb},H.Diff{sb,ub}})))

def dot_denotation(a: H.Q4<H.Difference<H.Mag>>,b: H.Q4<H.Difference<H.Mag>>) ->
  {int_value(H.integer_dot(a,b)) == H.q4_dot(~H.Difference<Nat>,~z_plus,~z_times,quat_value(a),quat_value(b)) : H.Difference<Nat>}:
  H.Q4{H.Diff{pa,na},H.Diff{qa,ma},H.Diff{ra,la},H.Diff{sa,ua}} = a
  H.Q4{H.Diff{pb,nb},H.Diff{qb,mb},H.Diff{rb,lb},H.Diff{sb,ub}} = b
  measured(H.q4_dot(~H.Difference<Counted>,~counted_zplus,~counted_ztimes,quat_counted(H.Q4{H.Diff{pa,na},H.Diff{qa,ma},H.Diff{ra,la},H.Diff{sa,ua}}),quat_counted(H.Q4{H.Diff{pb,nb},H.Diff{qb,mb},H.Diff{rb,lb},H.Diff{sb,ub}})))

def scalar_denotation(a: H.Difference<H.Mag>,b: H.Difference<H.Mag>) ->
  {int_value(H.integer_times(a,b)) == z_times(int_value(a),int_value(b)) : H.Difference<Nat>}:
  H.Diff{pa,na} = a
  H.Diff{pb,nb} = b
  measured(counted_ztimes(int_counted(H.Diff{pa,na}),int_counted(H.Diff{pb,nb})))

law exact_numerator_associativity:
  for +a: H.Q4<H.Difference<H.Mag>>
  for +b: H.Q4<H.Difference<H.Mag>>
  for +c: H.Q4<H.Difference<H.Mag>>
  q_equal(quat_value(H.integer_product(H.integer_product(a,b),c)),
          quat_value(H.integer_product(a,H.integer_product(b,c))))

def exact_numerator_associativity(a,b,c):
  +ab = H.integer_product(a,b)
  +bc = H.integer_product(b,c)
  +x = quat_value(a)
  +y = quat_value(b)
  +z = quat_value(c)
  %Equal.sym(H.Q4<H.Difference<Nat>>,quat_value(H.integer_product(ab,c)),z_product(quat_value(ab),z),product_denotation(ab,c)) :
    q_equal(_,quat_value(H.integer_product(a,bc)))
  %Equal.sym(H.Q4<H.Difference<Nat>>,quat_value(H.integer_product(a,bc)),z_product(x,quat_value(bc)),product_denotation(a,bc)) :
    q_equal(z_product(quat_value(ab),z),_)
  %Equal.sym(H.Q4<H.Difference<Nat>>,quat_value(ab),z_product(x,y),product_denotation(a,b)) :
    q_equal(z_product(_,z),z_product(x,quat_value(bc)))
  %Equal.sym(H.Q4<H.Difference<Nat>>,quat_value(bc),z_product(y,z),product_denotation(b,c)) :
    q_equal(z_product(z_product(x,y),z),z_product(x,_))
  associates(x,y,z)

law exact_numerator_norm:
  for +a: H.Q4<H.Difference<H.Mag>>
  for +b: H.Q4<H.Difference<H.Mag>>
  integer_equal(int_value(H.integer_dot(H.integer_product(a,b),H.integer_product(a,b))),
                int_value(H.integer_times(H.integer_dot(a,a),H.integer_dot(b,b))))

def exact_numerator_norm(a,b):
  +ab = H.integer_product(a,b)
  +aa = H.integer_dot(a,a)
  +bb = H.integer_dot(b,b)
  +x = quat_value(a)
  +y = quat_value(b)
  %Equal.sym(H.Difference<Nat>,int_value(H.integer_dot(ab,ab)),z_norm(quat_value(ab)),dot_denotation(ab,ab)) :
    integer_equal(_,int_value(H.integer_times(aa,bb)))
  %Equal.sym(H.Difference<Nat>,int_value(H.integer_times(aa,bb)),z_times(int_value(aa),int_value(bb)),scalar_denotation(aa,bb)) :
    integer_equal(z_norm(quat_value(ab)),_)
  %Equal.sym(H.Q4<H.Difference<Nat>>,quat_value(ab),z_product(x,y),product_denotation(a,b)) :
    integer_equal(z_norm(_),z_times(int_value(aa),int_value(bb)))
  %Equal.sym(H.Difference<Nat>,int_value(aa),z_norm(x),dot_denotation(a,a)) :
    integer_equal(z_norm(z_product(x,y)),z_times(_,int_value(bb)))
  %Equal.sym(H.Difference<Nat>,int_value(bb),z_norm(y),dot_denotation(b,b)) :
    integer_equal(z_norm(z_product(x,y)),z_times(z_norm(x),_))
  integer_norm_product(x,y)

law cut_keeps_cell:
  for old: H.HQ
  for candidate: H.HQ
  for reason: H.Cut
  {H.commit_cell(Some{reason},old,candidate) == H.Refused{old,reason} : H.CellUpdate}

def cut_keeps_cell(old,candidate,reason):
  {==}

def current_residual(+state: H.HQ,+k: H.HQ,v: H.HQ) -> H.Homogeneous:
  H.homogeneous_residual(H.lift_coordinates(H.hq_admit(state)),H.lift_coordinates(H.hq_admit(k)),H.lift_coordinates(H.hq_admit(v)))

def zero_residual_branch(+state: H.HQ,+k: H.HQ,+v: H.HQ,+beta: H.Rat,
  unit: {H.norm_sq(k) == H.rat_one() : H.Rat},
  exact: {H.homogeneous_error(current_residual(state,k,v)) == None{} : Maybe<&2,H.Cut>},
  zero: {H.homogeneous_zero(current_residual(state,k,v)) == True{} : Bool}) ->
  {H.delta(state,k,v,beta,True{}) == H.Kept{state} : H.CellUpdate}:
  +key = H.hq_admit(k)
  +target = H.hq_admit(v)
  +old = H.lift_coordinates(H.hq_admit(state))
  +r = current_residual(state,k,v)
  %Equal.sym(H.Rat,H.norm_sq(k),H.rat_one(),unit) :
    {H.unit_step(_,state,key,target,beta) == H.Kept{state} : H.CellUpdate}
  %Equal.sym(Maybe<&2,H.Cut>,H.homogeneous_error(r),None{},exact) :
    {H.residual_step(_,H.homogeneous_zero(r),H.allowed_rate(beta),state,old,H.lift_coordinates(key),r,beta) == H.Kept{state} : H.CellUpdate}
  %Equal.sym(Bool,H.homogeneous_zero(r),True{},zero) :
    {H.residual_step(None{},_,H.allowed_rate(beta),state,old,H.lift_coordinates(key),r,beta) == H.Kept{state} : H.CellUpdate}
  {==}

def stale_rebind_preserves_bank(+bank: H.HQBank,+index: U32,+owner: U32,+actual_owner: U32,+generation: U32,+presented: U32,
  +length: U32,+key: H.HQ,+lanes: H.Lanes,+fresh: H.HQ,+xs: List<&2,U32>,
  protected: {H.is_protected(H.slot_kind(index)) == True{} : Bool},
  resident: {H.slot_at(H.path_bits(6n,index),bank) == Some{H.Resident{actual_owner,generation,length,key,lanes}} : Maybe<&2,H.Slot>},
  owns: {U32.is_eq(actual_owner,owner) == True{} : Bool},
  stale: {U32.is_eq(generation,presented) == False{} : Bool}) ->
  {H.rebind_protected(bank,H.Cap{index,owner,presented},fresh,xs,True{}) ==
   (bank,Fail{H.Stale{}}) : H.HQBank & Result<&2,&2,H.Cut,H.Capability>}:
  +cap = {H.Cap{index,owner,presented} : H.Capability}
  +slot = {H.Resident{actual_owner,generation,length,key,lanes} : H.Slot}
  after = {(bank,Fail{H.Stale{}}) : H.HQBank & Result<&2,&2,H.Cut,H.Capability>}
  %Equal.sym(Bool,H.is_protected(H.slot_kind(index)),True{},protected) :
    {H.protected_write(H.access_port(_,True{},bank,index,owner,presented),bank,cap,fresh,xs) == after : H.HQBank & Result<&2,&2,H.Cut,H.Capability>}
  %Equal.sym(Maybe<&2,H.Slot>,H.slot_at(H.path_bits(6n,index),bank),Some{slot},resident) :
    {H.protected_write(H.authorize_slot(_,owner,presented),bank,cap,fresh,xs) == after : H.HQBank & Result<&2,&2,H.Cut,H.Capability>}
  %Equal.sym(Bool,U32.is_eq(actual_owner,owner),True{},owns) :
    {H.protected_write(H.match_owner(_,U32.is_eq(generation,presented),slot),bank,cap,fresh,xs) == after : H.HQBank & Result<&2,&2,H.Cut,H.Capability>}
  %Equal.sym(Bool,U32.is_eq(generation,presented),False{},stale) :
    {H.protected_write(H.match_owner(True{},_,slot),bank,cap,fresh,xs) == after : H.HQBank & Result<&2,&2,H.Cut,H.Capability>}
  {==}

def bank_of(result: H.HQBank & Result<&2,&2,H.Cut,H.AmbientReport>) -> H.HQBank:
  Pair.fst(H.HQBank,Result<&2,&2,H.Cut,H.AmbientReport>,result)

def ambient_commit_independent(changed: Bool,p: H.Path,q: H.Path,bank: H.HQBank,r: H.AmbientReport) ->
  {H.slot_at(p,bank_of(H.ambient_commit(changed,q,bank,r))) == H.slot_at(p,bank) : Maybe<&2,H.Slot>}:
  match changed bank:
    case False{} H.Bank{_,_,_}: {==}
    case True{} H.Bank{_,_,_}: {==}

def ambient_port_independent(ok: Bool,p: H.Path,+q: H.Path,bank: H.HQBank,k: H.HQ,v: H.HQ,a: Bool) ->
  {H.slot_at(p,bank_of(H.ambient_port(ok,q,bank,k,v,a))) == H.slot_at(p,bank) : Maybe<&2,H.Slot>}:
  match ok bank:
    case False{} H.Bank{_,_,_}: {==}
    case True{} H.Bank{+roles,slots,t}:
      +changes = H.advance_rates(H.ambient_at(q,roles),k,v,a)
      ambient_commit_independent(H.some_write(changes),p,q,H.Bank{roles,slots,t},changes)

def ambient_persistence(events: List<&2,H.AmbientOffer>,+p: H.Path,+bank: H.HQBank) ->
  {H.slot_at(p,H.observe_ambient(events,bank)) == H.slot_at(p,bank) : Maybe<&2,H.Slot>}:
  match events:
    case Nil{}: {==}
    case Con{H.AmbientOffer{+role,+k,+v,+a},+tail}:
      +next = bank_of(H.update_ambient(bank,role,k,v,a))
      Equal.trans(Maybe<&2,H.Slot>,H.slot_at(p,H.observe_ambient(tail,next)),H.slot_at(p,next),H.slot_at(p,bank),
        ambient_persistence(tail,p,next),ambient_port_independent(U32.is_lt(role,64),p,H.path_bits(6n,role),bank,k,v,a))

# Concrete boundary witnesses exercise checked fractions, admission and
# publication in addition to the universal numerator laws.
law recall_at_i:
  {H.read(H.updated(H.delta(axis_j(),axis_i(),axis_k(),H.rat_one(),True{})),axis_i()) == axis_k() : H.HQ}

def recall_at_i():
  {==}

law half_residual_at_i:
  {H.sub(axis_k(),H.read(H.updated(H.delta(axis_j(),axis_i(),axis_k(),H.rate(2),True{})),axis_i())) ==
   H.scale(H.rate(2),H.sub(axis_k(),H.read(axis_j(),axis_i()))) : H.HQ}

def half_residual_at_i():
  {==}

def stereographic_example() -> H.HQ:
  H.unit_key_from_z(H.rat_one(),H.rat_one(),H.rat_zero())

law checked_stereographic_example:
  {H.norm_sq(stereographic_example()) == H.rat_one() : H.Rat}

def checked_stereographic_example():
  {==}

def counted_star(a: H.Difference<Counted>) -> H.Difference<Counted>:
  H.dneg(~Counted,a)

def sum_denotation(a: H.Q4<H.Difference<H.Mag>>,b: H.Q4<H.Difference<H.Mag>>) ->
  {quat_value(H.integer_sum(a,b)) == z_add(quat_value(a),quat_value(b)) : H.Q4<H.Difference<Nat>>}:
  H.Q4{H.Diff{pa,na},H.Diff{qa,ma},H.Diff{ra,la},H.Diff{ta,ua}} = a
  H.Q4{H.Diff{pb,nb},H.Diff{qb,mb},H.Diff{rb,lb},H.Diff{tb,ub}} = b
  q_measured(H.q4_zip(~H.Difference<Counted>,~counted_zplus,quat_counted(H.Q4{H.Diff{pa,na},H.Diff{qa,ma},H.Diff{ra,la},H.Diff{ta,ua}}),quat_counted(H.Q4{H.Diff{pb,nb},H.Diff{qb,mb},H.Diff{rb,lb},H.Diff{tb,ub}})))

def scale_denotation(s: H.Difference<H.Mag>,a: H.Q4<H.Difference<H.Mag>>) ->
  {quat_value(H.integer_scale(s,a)) == z_scale(int_value(s),quat_value(a)) : H.Q4<H.Difference<Nat>>}:
  H.Diff{ps,ns} = s
  H.Q4{H.Diff{pa,na},H.Diff{qa,ma},H.Diff{ra,la},H.Diff{ta,ua}} = a
  q_measured(H.q4_scale(~H.Difference<Counted>,~counted_ztimes,int_counted(H.Diff{ps,ns}),quat_counted(H.Q4{H.Diff{pa,na},H.Diff{qa,ma},H.Diff{ra,la},H.Diff{ta,ua}})))

def star_denotation(a: H.Q4<H.Difference<H.Mag>>) ->
  {quat_value(H.integer_star(a)) == z_conj(quat_value(a)) : H.Q4<H.Difference<Nat>>}:
  H.Q4{H.Diff{pa,na},H.Diff{qa,ma},H.Diff{ra,la},H.Diff{ta,ua}} = a
  q_measured(H.q4_conj(~H.Difference<Counted>,~counted_star,quat_counted(H.Q4{H.Diff{pa,na},H.Diff{qa,ma},H.Diff{ra,la},H.Diff{ta,ua}})))

def frame_denotation(+r: H.Q4<H.Difference<H.Mag>>,+p: H.Q4<H.Difference<H.Mag>>) ->
  {quat_value(H.integer_frame(r,p)) == z_frame(quat_value(r),quat_value(p)) : H.Q4<H.Difference<Nat>>}:
  +rp = H.integer_product(r,p)
  +c = H.integer_star(r)
  +rhs = z_frame(quat_value(r),quat_value(p))
  %Equal.sym(H.Q4<H.Difference<Nat>>,quat_value(H.integer_product(rp,c)),
    z_product(quat_value(rp),quat_value(c)),product_denotation(rp,c)) : {_ == rhs : H.Q4<H.Difference<Nat>>}
  %Equal.sym(H.Q4<H.Difference<Nat>>,quat_value(rp),z_product(quat_value(r),quat_value(p)),product_denotation(r,p)) :
    {z_product(_,quat_value(c)) == rhs : H.Q4<H.Difference<Nat>>}
  %Equal.sym(H.Q4<H.Difference<Nat>>,quat_value(c),z_conj(quat_value(r)),star_denotation(r)) :
    {z_product(z_product(quat_value(r),quat_value(p)),_) == rhs : H.Q4<H.Difference<Nat>>}
  {==}

def correction_denotation(+s: H.Q4<H.Difference<H.Mag>>,+k: H.Q4<H.Difference<H.Mag>>,
  +r: H.Q4<H.Difference<H.Mag>>,+b: H.Difference<H.Mag>) ->
  {quat_value(H.integer_correction(s,k,r,b)) == z_correct(quat_value(s),quat_value(k),quat_value(r),int_value(b)) : H.Q4<H.Difference<Nat>>}:
  +c = H.integer_star(k)
  +rk = H.integer_product(r,c)
  +dr = H.integer_scale(b,rk)
  +rhs = z_correct(quat_value(s),quat_value(k),quat_value(r),int_value(b))
  %Equal.sym(H.Q4<H.Difference<Nat>>,quat_value(H.integer_sum(s,dr)),z_add(quat_value(s),quat_value(dr)),sum_denotation(s,dr)) :
    {_ == rhs : H.Q4<H.Difference<Nat>>}
  %Equal.sym(H.Q4<H.Difference<Nat>>,quat_value(dr),z_scale(int_value(b),quat_value(rk)),scale_denotation(b,rk)) :
    {z_add(quat_value(s),_) == rhs : H.Q4<H.Difference<Nat>>}
  %Equal.sym(H.Q4<H.Difference<Nat>>,quat_value(rk),z_product(quat_value(r),quat_value(c)),product_denotation(r,c)) :
    {z_add(quat_value(s),z_scale(int_value(b),_)) == rhs : H.Q4<H.Difference<Nat>>}
  %Equal.sym(H.Q4<H.Difference<Nat>>,quat_value(c),z_conj(quat_value(k)),star_denotation(k)) :
    {z_add(quat_value(s),z_scale(int_value(b),z_product(quat_value(r),_))) == rhs : H.Q4<H.Difference<Nat>>}
  {==}

law exact_unit_frame:
  for +r: H.Q4<H.Difference<H.Mag>>
  for +p: H.Q4<H.Difference<H.Mag>>
  for +q: H.Q4<H.Difference<H.Mag>>
  for unit: integer_equal(int_value(H.integer_dot(r,r)),z_one())
  q_equal(quat_value(H.integer_product(H.integer_frame(r,p),H.integer_frame(r,q))),
          quat_value(H.integer_frame(r,H.integer_product(p,q))))

def exact_unit_frame(r,p,q,unit):
  +rp = H.integer_frame(r,p)
  +rq = H.integer_frame(r,q)
  +pq = H.integer_product(p,q)
  +rv = quat_value(r)
  +pv = quat_value(p)
  +qv = quat_value(q)
  %Equal.sym(H.Q4<H.Difference<Nat>>,quat_value(H.integer_product(rp,rq)),z_product(quat_value(rp),quat_value(rq)),product_denotation(rp,rq)) :
    q_equal(_,quat_value(H.integer_frame(r,pq)))
  %Equal.sym(H.Q4<H.Difference<Nat>>,quat_value(H.integer_frame(r,pq)),z_frame(rv,quat_value(pq)),frame_denotation(r,pq)) :
    q_equal(z_product(quat_value(rp),quat_value(rq)),_)
  %Equal.sym(H.Q4<H.Difference<Nat>>,quat_value(rp),z_frame(rv,pv),frame_denotation(r,p)) :
    q_equal(z_product(_,quat_value(rq)),z_frame(rv,quat_value(pq)))
  %Equal.sym(H.Q4<H.Difference<Nat>>,quat_value(rq),z_frame(rv,qv),frame_denotation(r,q)) :
    q_equal(z_product(z_frame(rv,pv),_),z_frame(rv,quat_value(pq)))
  %Equal.sym(H.Q4<H.Difference<Nat>>,quat_value(pq),z_product(pv,qv),product_denotation(p,q)) :
    q_equal(z_product(z_frame(rv,pv),z_frame(rv,qv)),z_frame(rv,_))
  unit_frame_equivariance(rv,pv,qv,(%dot_denotation(r,r) : integer_equal(_,z_one())
    unit))

def residual_identity(+s: H.Q4<H.Difference<Nat>>,+k: H.Q4<H.Difference<Nat>>,+r: H.Q4<H.Difference<Nat>>,+b: H.Difference<Nat>) ->
  q_equal(z_sub(z_add(z_product(s,k),r),z_product(z_correct(s,k,r,b),k)),z_scale(z_minus(z_one(),z_times(b,z_norm(k))),r)):
  H.Q4{H.Diff{sp,sn},H.Diff{sq,sm},H.Diff{sd,sl},H.Diff{sg,sh}} = s
  H.Q4{H.Diff{kp,kn},H.Diff{kq,km},H.Diff{kd,kl},H.Diff{kg,kh}} = k
  H.Q4{H.Diff{rp,rn},H.Diff{rq,rm},H.Diff{rd,rl},H.Diff{rg,rh}} = r
  H.Diff{bp,bn} = b
  integer_residual([sp,sn,sq,sm,sd,sl,sg,sh,kp,kn,kq,km,kd,kl,kg,kh,rp,rn,rq,rm,rd,rl,rg,rh,bp,bn])

def energy_identity(+r: H.Q4<H.Difference<Nat>>,+b: H.Difference<Nat>) ->
  integer_equal(z_minus(z_norm(r),z_norm(z_scale(z_minus(z_one(),b),r))),
    z_times(z_times(b,z_minus(z_plus(z_one(),z_one()),b)),z_norm(r))):
  H.Q4{H.Diff{rp,rn},H.Diff{rq,rm},H.Diff{rd,rl},H.Diff{rg,rh}} = r
  H.Diff{bp,bn} = b
  integer_energy_drop([rp,rn,rq,rm,rd,rl,rg,rh,bp,bn])

def times_identity(+a: H.Difference<Nat>) ->
  integer_equal(z_times(a,z_one()),a):
  H.Diff{ap,an} = a
  reflect_integer(e_times(unknown(0n),e_one()),unknown(0n),[ap,an],{==})

def vanishing_scale(+r: H.Q4<H.Difference<Nat>>) ->
  q_equal(z_scale(z_minus(z_one(),z_one()),r),z_real(z_zero())):
  H.Q4{H.Diff{rp,rn},H.Diff{rq,rm},H.Diff{rd,rl},H.Diff{rg,rh}} = r
  reflect_quaternion(e_scale(e_minus(e_one(),e_one()),unknown_q(0n)),e_real(e_zero()),[rp,rn,rq,rm,rd,rl,rg,rh],({==},({==},({==},{==}))))

def restore_target(+p: H.Q4<H.Difference<Nat>>,+v: H.Q4<H.Difference<Nat>>) ->
  q_equal(z_add(p,z_sub(v,p)),v):
  H.Q4{H.Diff{pp,pn},H.Diff{pq,pm},H.Diff{pd,pl},H.Diff{pg,ph}} = p
  H.Q4{H.Diff{vp,vn},H.Diff{vq,vm},H.Diff{vd,vl},H.Diff{vg,vh}} = v
  reflect_quaternion(e_add(unknown_q(0n),e_sub(unknown_q(8n),unknown_q(0n))),unknown_q(8n),[pp,pn,pq,pm,pd,pl,pg,ph,vp,vn,vq,vm,vd,vl,vg,vh],({==},({==},({==},{==}))))

def minus_cong(+a: H.Difference<Nat>,+b: H.Difference<Nat>,+c: H.Difference<Nat>,+d: H.Difference<Nat>,
               h: integer_equal(a,b),k: integer_equal(c,d)) -> integer_equal(z_minus(a,c),z_minus(b,d)):
  plus_cong(a,b,z_negative(c),z_negative(d),h,negative_cong(c,d,k))

def scale_cong(+a: H.Difference<Nat>,+b: H.Difference<Nat>,r: H.Q4<H.Difference<Nat>>,+h: integer_equal(a,b)) ->
  q_equal(z_scale(a,r),z_scale(b,r)):
  H.Q4{+w,+x,+y,+z} = r
  (times_cong(a,b,w,w,h,integer_refl(w)),(times_cong(a,b,x,x,h,integer_refl(x)),
   (times_cong(a,b,y,y,h,integer_refl(y)),times_cong(a,b,z,z,h,integer_refl(z)))))

def actual_residual(+s: H.Q4<H.Difference<Nat>>,+k: H.Q4<H.Difference<Nat>>,+r: H.Q4<H.Difference<Nat>>,b: H.Difference<Nat>) ->
  H.Q4<H.Difference<Nat>>:
  z_sub(z_add(z_product(s,k),r),z_product(z_correct(s,k,r,b),k))

law unit_residual:
  for +s: H.Q4<H.Difference<Nat>>
  for +k: H.Q4<H.Difference<Nat>>
  for +r: H.Q4<H.Difference<Nat>>
  for +b: H.Difference<Nat>
  for unit: integer_equal(z_norm(k),z_one())
  q_equal(actual_residual(s,k,r,b),z_scale(z_minus(z_one(),b),r))

def unit_residual(s,k,r,b,unit):
  +beta_n = z_times(b,z_norm(k))
  +coef = z_minus(z_one(),beta_n)
  +admitted = z_minus(z_one(),b)
  one = integer_trans(beta_n,z_times(b,z_one()),b,
    times_cong(b,b,z_norm(k),z_one(),integer_refl(b),unit),times_identity(b))
  coef_eq = minus_cong(z_one(),z_one(),beta_n,b,integer_refl(z_one()),one)
  q_trans(actual_residual(s,k,r,b),z_scale(coef,r),z_scale(admitted,r),
    residual_identity(s,k,r,b),scale_cong(coef,admitted,r,coef_eq))

def scalar_difference_zero(a: H.Difference<Nat>,b: H.Difference<Nat>,h: integer_equal(z_minus(a,b),z_zero())) ->
  integer_equal(a,b):
  H.Diff{+p,+n} = a
  H.Diff{+q,+m} = b
  Equal.trans(Nat,Nat.add(p,m),Nat.add(Nat.add(p,m),0n),Nat.add(q,n),
    backwards(Nat.add(Nat.add(p,m),0n),Nat.add(p,m),add_right_zero(Nat.add(p,m))),
    Equal.trans(Nat,Nat.add(Nat.add(p,m),0n),Nat.add(n,q),Nat.add(q,n),h,sum_comm(n,q)))

def q_difference_zero(a: H.Q4<H.Difference<Nat>>,b: H.Q4<H.Difference<Nat>>,
                      h: q_equal(z_sub(a,b),z_real(z_zero()))) -> q_equal(a,b):
  H.Q4{w,x,y,z} = a
  H.Q4{i,j,k,l} = b
  (h1,(h2,(h3,h4))) = h
  (scalar_difference_zero(w,i,h1),(scalar_difference_zero(x,j,h2),
    (scalar_difference_zero(y,k,h3),scalar_difference_zero(z,l,h4))))

law unit_recall:
  for +s: H.Q4<H.Difference<Nat>>
  for +k: H.Q4<H.Difference<Nat>>
  for +v: H.Q4<H.Difference<Nat>>
  for unit: integer_equal(z_norm(k),z_one())
  q_equal(z_product(z_correct(s,k,z_sub(v,z_product(s,k)),z_one()),k),v)

def unit_recall(s,k,v,unit):
  +pred = z_product(s,k)
  +r = z_sub(v,pred)
  +target = z_add(pred,r)
  +answer = z_product(z_correct(s,k,r,z_one()),k)
  +expected = z_scale(z_minus(z_one(),z_one()),r)
  residual_zero = q_trans(z_sub(target,answer),expected,z_real(z_zero()),unit_residual(s,k,r,z_one(),unit),vanishing_scale(r))
  q_trans(answer,target,v,q_sym(target,answer,q_difference_zero(target,answer,residual_zero)),restore_target(pred,v))

def square_cong(+a: H.Difference<Nat>,+b: H.Difference<Nat>,+h: integer_equal(a,b)) ->
  integer_equal(z_times(a,a),z_times(b,b)):
  times_cong(a,b,a,b,h,h)

def norm_cong(a: H.Q4<H.Difference<Nat>>,b: H.Q4<H.Difference<Nat>>,h: q_equal(a,b)) ->
  integer_equal(z_norm(a),z_norm(b)):
  H.Q4{+w,+x,+y,+z} = a
  H.Q4{+i,+j,+k,+l} = b
  (h1,(h2,(h3,h4))) = h
  r1 = square_cong(w,i,h1)
  r2 = square_cong(x,j,h2)
  r3 = square_cong(y,k,h3)
  r4 = square_cong(z,l,h4)
  +a1 = z_times(w,w)
  +b1 = z_times(i,i)
  +a2 = z_times(x,x)
  +b2 = z_times(j,j)
  +a3 = z_times(y,y)
  +b3 = z_times(k,k)
  e12 = plus_cong(a1,b1,a2,b2,r1,r2)
  e123 = plus_cong(z_plus(a1,a2),z_plus(b1,b2),a3,b3,e12,r3)
  plus_cong(z_plus(z_plus(a1,a2),a3),z_plus(z_plus(b1,b2),b3),z_times(z,z),z_times(l,l),e123,r4)

law unit_energy_descent:
  for +s: H.Q4<H.Difference<Nat>>
  for +k: H.Q4<H.Difference<Nat>>
  for +r: H.Q4<H.Difference<Nat>>
  for +b: H.Difference<Nat>
  for unit: integer_equal(z_norm(k),z_one())
  integer_equal(z_minus(z_norm(r),z_norm(actual_residual(s,k,r,b))),
    z_times(z_times(b,z_minus(z_plus(z_one(),z_one()),b)),z_norm(r)))

def unit_energy_descent(s,k,r,b,unit):
  +actual = actual_residual(s,k,r,b)
  +expected = z_scale(z_minus(z_one(),b),r)
  h = norm_cong(actual,expected,unit_residual(s,k,r,b,unit))
  +n = z_norm(r)
  integer_trans(z_minus(n,z_norm(actual)),z_minus(n,z_norm(expected)),z_times(z_times(b,z_minus(z_plus(z_one(),z_one()),b)),n),
    minus_cong(n,n,z_norm(actual),z_norm(expected),integer_refl(n),h),energy_identity(r,b))

def stereo_polynomial(h: H.Difference<Exp>,x: H.Difference<Exp>,y: H.Difference<Exp>,z: H.Difference<Exp>) -> H.Stereo<H.Difference<Exp>>:
  H.stereographic(~H.Difference<Exp>,~e_plus,~e_minus,~e_times,e_zero(),h,x,y,z)

def stereo_integer(h: H.Difference<Nat>,x: H.Difference<Nat>,y: H.Difference<Nat>,z: H.Difference<Nat>) -> H.Stereo<H.Difference<Nat>>:
  H.stereographic(~H.Difference<Nat>,~z_plus,~z_minus,~z_times,z_zero(),h,x,y,z)

def stereo_unit(s: H.Stereo<H.Difference<Nat>>) -> Type:
  H.Stereo{q,+d} = s
  integer_equal(z_norm(q),z_times(d,d))

law homogeneous_unit_length:
  for h: H.Difference<Nat>
  for x: H.Difference<Nat>
  for y: H.Difference<Nat>
  for z: H.Difference<Nat>
  stereo_unit(stereo_integer(h,x,y,z))

def homogeneous_unit_length(h,x,y,z):
  H.Diff{hp,hn} = h
  H.Diff{xp,xn} = x
  H.Diff{yp,yn} = y
  H.Diff{zp,zn} = z
  +s = stereo_polynomial(unknown(0n),unknown(2n),unknown(4n),unknown(6n))
  +d = stereo_d(~H.Difference<Exp>,s)
  reflect_integer(e_norm(stereo_n(~H.Difference<Exp>,s)),e_times(d,d),[hp,hn,xp,xn,yp,yn,zp,zn],{==})

def counted_stereo(h: H.Difference<Counted>,x: H.Difference<Counted>,y: H.Difference<Counted>,z: H.Difference<Counted>) ->
  H.Stereo<H.Difference<Counted>>:
  H.stereographic(~H.Difference<Counted>,~counted_zplus,~counted_zminus,~counted_ztimes,
    H.Diff{counted(H.End{}),counted(H.End{})},h,x,y,z)

def stereo_n_denotation(h: H.Difference<H.Mag>,x: H.Difference<H.Mag>,y: H.Difference<H.Mag>,z: H.Difference<H.Mag>) ->
  {quat_value(stereo_n(~H.Difference<H.Mag>,H.integer_stereo(h,x,y,z))) ==
    stereo_n(~H.Difference<Nat>,stereo_integer(int_value(h),int_value(x),int_value(y),int_value(z))) : H.Q4<H.Difference<Nat>>}:
  H.Diff{hp,hn} = h
  H.Diff{xp,xn} = x
  H.Diff{yp,yn} = y
  H.Diff{zp,zn} = z
  q_measured(stereo_n(~H.Difference<Counted>,counted_stereo(int_counted(H.Diff{hp,hn}),int_counted(H.Diff{xp,xn}),int_counted(H.Diff{yp,yn}),int_counted(H.Diff{zp,zn}))))

def stereo_d_denotation(h: H.Difference<H.Mag>,x: H.Difference<H.Mag>,y: H.Difference<H.Mag>,z: H.Difference<H.Mag>) ->
  {int_value(stereo_d(~H.Difference<H.Mag>,H.integer_stereo(h,x,y,z))) ==
    stereo_d(~H.Difference<Nat>,stereo_integer(int_value(h),int_value(x),int_value(y),int_value(z))) : H.Difference<Nat>}:
  H.Diff{hp,hn} = h
  H.Diff{xp,xn} = x
  H.Diff{yp,yn} = y
  H.Diff{zp,zn} = z
  measured(stereo_d(~H.Difference<Counted>,counted_stereo(int_counted(H.Diff{hp,hn}),int_counted(H.Diff{xp,xn}),int_counted(H.Diff{yp,yn}),int_counted(H.Diff{zp,zn}))))

def subtract_denotation(a: H.Q4<H.Difference<H.Mag>>,b: H.Q4<H.Difference<H.Mag>>) ->
  {quat_value(H.integer_subtract(a,b)) == z_sub(quat_value(a),quat_value(b)) : H.Q4<H.Difference<Nat>>}:
  H.Q4{H.Diff{ap,an},H.Diff{aq,am},H.Diff{ar,al},H.Diff{as,au}} = a
  H.Q4{H.Diff{bp,bn},H.Diff{bq,bm},H.Diff{br,bl},H.Diff{bs,bu}} = b
  q_measured(H.q4_zip(~H.Difference<Counted>,~counted_zminus,quat_counted(H.Q4{H.Diff{ap,an},H.Diff{aq,am},H.Diff{ar,al},H.Diff{as,au}}),quat_counted(H.Q4{H.Diff{bp,bn},H.Diff{bq,bm},H.Diff{br,bl},H.Diff{bs,bu}})))

law exact_stereographic_unit:
  for +h: H.Difference<H.Mag>
  for +x: H.Difference<H.Mag>
  for +y: H.Difference<H.Mag>
  for +z: H.Difference<H.Mag>
  integer_equal(int_value(H.integer_dot(stereo_n(~H.Difference<H.Mag>,H.integer_stereo(h,x,y,z)),
                                        stereo_n(~H.Difference<H.Mag>,H.integer_stereo(h,x,y,z)))),
                int_value(H.integer_times(stereo_d(~H.Difference<H.Mag>,H.integer_stereo(h,x,y,z)),
                                          stereo_d(~H.Difference<H.Mag>,H.integer_stereo(h,x,y,z)))))

def exact_stereographic_unit(h,x,y,z):
  +s = H.integer_stereo(h,x,y,z)
  +n = stereo_n(~H.Difference<H.Mag>,s)
  +d = stereo_d(~H.Difference<H.Mag>,s)
  +denoted = stereo_integer(int_value(h),int_value(x),int_value(y),int_value(z))
  +q = stereo_n(~H.Difference<Nat>,denoted)
  +t = stereo_d(~H.Difference<Nat>,denoted)
  %Equal.sym(H.Difference<Nat>,int_value(H.integer_dot(n,n)),z_norm(quat_value(n)),dot_denotation(n,n)) :
    integer_equal(_,int_value(H.integer_times(d,d)))
  %Equal.sym(H.Difference<Nat>,int_value(H.integer_times(d,d)),z_times(int_value(d),int_value(d)),scalar_denotation(d,d)) :
    integer_equal(z_norm(quat_value(n)),_)
  %Equal.sym(H.Q4<H.Difference<Nat>>,quat_value(n),q,stereo_n_denotation(h,x,y,z)) :
    integer_equal(z_norm(_),z_times(int_value(d),int_value(d)))
  %Equal.sym(H.Difference<Nat>,int_value(d),t,stereo_d_denotation(h,x,y,z)) :
    integer_equal(z_norm(q),z_times(_,_))
  homogeneous_unit_length(int_value(h),int_value(x),int_value(y),int_value(z))

def residual_denotation(+s: H.Q4<H.Difference<H.Mag>>,+k: H.Q4<H.Difference<H.Mag>>,+v: H.Q4<H.Difference<H.Mag>>) ->
  {quat_value(H.integer_residual(s,k,v)) == z_sub(quat_value(v),z_product(quat_value(s),quat_value(k))) : H.Q4<H.Difference<Nat>>}:
  +sk = H.integer_product(s,k)
  +rhs = z_sub(quat_value(v),z_product(quat_value(s),quat_value(k)))
  %Equal.sym(H.Q4<H.Difference<Nat>>,quat_value(H.integer_subtract(v,sk)),z_sub(quat_value(v),quat_value(sk)),subtract_denotation(v,sk)) :
    {_ == rhs : H.Q4<H.Difference<Nat>>}
  %Equal.sym(H.Q4<H.Difference<Nat>>,quat_value(sk),z_product(quat_value(s),quat_value(k)),product_denotation(s,k)) :
    {z_sub(quat_value(v),_) == rhs : H.Q4<H.Difference<Nat>>}
  {==}

def corrected_read(+s: H.Q4<H.Difference<H.Mag>>,+k: H.Q4<H.Difference<H.Mag>>,r: H.Q4<H.Difference<H.Mag>>,b: H.Difference<H.Mag>) ->
  H.Q4<H.Difference<H.Mag>>:
  H.integer_product(H.integer_correction(s,k,r,b),k)

def corrected_read_value(+s: H.Q4<H.Difference<H.Mag>>,+k: H.Q4<H.Difference<H.Mag>>,
                         +r: H.Q4<H.Difference<H.Mag>>,+b: H.Difference<H.Mag>) ->
  {quat_value(corrected_read(s,k,r,b)) == z_product(z_correct(quat_value(s),quat_value(k),quat_value(r),int_value(b)),quat_value(k)) :
   H.Q4<H.Difference<Nat>>}:
  +candidate = H.integer_correction(s,k,r,b)
  +pred = z_correct(quat_value(s),quat_value(k),quat_value(r),int_value(b))
  Equal.trans(H.Q4<H.Difference<Nat>>,quat_value(H.integer_product(candidate,k)),z_product(quat_value(candidate),quat_value(k)),
    z_product(pred,quat_value(k)),product_denotation(candidate,k),
    Equal.cong(H.Q4<H.Difference<Nat>>,H.Q4<H.Difference<Nat>>,a => z_product(a,quat_value(k)),
      quat_value(candidate),pred,correction_denotation(s,k,r,b)))

def one_binary() -> H.Difference<H.Mag>:
  H.Diff{H.one_mag(),H.End{}}

law exact_unit_recall:
  for +s: H.Q4<H.Difference<H.Mag>>
  for +k: H.Q4<H.Difference<H.Mag>>
  for +v: H.Q4<H.Difference<H.Mag>>
  for unit: integer_equal(int_value(H.integer_dot(k,k)),z_one())
  q_equal(quat_value(corrected_read(s,k,H.integer_residual(s,k,v),one_binary())),quat_value(v))

def exact_unit_recall(s,k,v,unit):
  +r = H.integer_residual(s,k,v)
  +sv = quat_value(s)
  +kv = quat_value(k)
  +vv = quat_value(v)
  +expected = z_sub(vv,z_product(sv,kv))
  %Equal.sym(H.Q4<H.Difference<Nat>>,quat_value(corrected_read(s,k,r,one_binary())),
    z_product(z_correct(sv,kv,quat_value(r),z_one()),kv),corrected_read_value(s,k,r,one_binary())) :
    q_equal(_,vv)
  %Equal.sym(H.Q4<H.Difference<Nat>>,quat_value(r),expected,residual_denotation(s,k,v)) :
    q_equal(z_product(z_correct(sv,kv,_,z_one()),kv),vv)
  unit_recall(sv,kv,vv,(%dot_denotation(k,k) : integer_equal(_,z_one())
    unit))

def observed_residual(+s: H.Q4<H.Difference<H.Mag>>,+k: H.Q4<H.Difference<H.Mag>>,+r: H.Q4<H.Difference<H.Mag>>,b: H.Difference<H.Mag>) ->
  H.Q4<H.Difference<Nat>>:
  z_sub(z_add(quat_value(H.integer_product(s,k)),quat_value(r)),quat_value(corrected_read(s,k,r,b)))

def observed_residual_value(+s: H.Q4<H.Difference<H.Mag>>,+k: H.Q4<H.Difference<H.Mag>>,+r: H.Q4<H.Difference<H.Mag>>,+b: H.Difference<H.Mag>) ->
  {observed_residual(s,k,r,b) == actual_residual(quat_value(s),quat_value(k),quat_value(r),int_value(b)) : H.Q4<H.Difference<Nat>>}:
  +v = quat_value(r)
  +answer = quat_value(corrected_read(s,k,r,b))
  +rhs = actual_residual(quat_value(s),quat_value(k),v,int_value(b))
  +pred = z_product(quat_value(s),quat_value(k))
  %Equal.sym(H.Q4<H.Difference<Nat>>,quat_value(H.integer_product(s,k)),pred,product_denotation(s,k)) :
    {z_sub(z_add(_,v),answer) == rhs : H.Q4<H.Difference<Nat>>}
  %Equal.sym(H.Q4<H.Difference<Nat>>,answer,z_product(z_correct(quat_value(s),quat_value(k),v,int_value(b)),quat_value(k)),corrected_read_value(s,k,r,b)) :
    {z_sub(z_add(pred,v),_) == rhs : H.Q4<H.Difference<Nat>>}
  {==}

law exact_residual_factor:
  for +s: H.Q4<H.Difference<H.Mag>>
  for +k: H.Q4<H.Difference<H.Mag>>
  for +r: H.Q4<H.Difference<H.Mag>>
  for +b: H.Difference<H.Mag>
  q_equal(observed_residual(s,k,r,b),
    z_scale(z_minus(z_one(),z_times(int_value(b),int_value(H.integer_dot(k,k)))),quat_value(r)))

def exact_residual_factor(s,k,r,b):
  +sv = quat_value(s)
  +kv = quat_value(k)
  +rv = quat_value(r)
  +bv = int_value(b)
  +a = actual_residual(sv,kv,rv,bv)
  %Equal.sym(H.Q4<H.Difference<Nat>>,observed_residual(s,k,r,b),a,observed_residual_value(s,k,r,b)) :
    q_equal(_,z_scale(z_minus(z_one(),z_times(bv,int_value(H.integer_dot(k,k)))),rv))
  %Equal.sym(H.Difference<Nat>,int_value(H.integer_dot(k,k)),z_norm(kv),dot_denotation(k,k)) :
    q_equal(a,z_scale(z_minus(z_one(),z_times(bv,_)),rv))
  residual_identity(sv,kv,rv,bv)

law exact_descent:
  for +s: H.Q4<H.Difference<H.Mag>>
  for +k: H.Q4<H.Difference<H.Mag>>
  for +r: H.Q4<H.Difference<H.Mag>>
  for +b: H.Difference<H.Mag>
  for unit: integer_equal(int_value(H.integer_dot(k,k)),z_one())
  integer_equal(z_minus(int_value(H.integer_dot(r,r)),z_norm(observed_residual(s,k,r,b))),
    z_times(z_times(int_value(b),z_minus(z_plus(z_one(),z_one()),int_value(b))),int_value(H.integer_dot(r,r))))

def exact_descent(s,k,r,b,unit):
  +sv = quat_value(s)
  +kv = quat_value(k)
  +rv = quat_value(r)
  +bv = int_value(b)
  +coef = z_times(bv,z_minus(z_plus(z_one(),z_one()),bv))
  %Equal.sym(H.Difference<Nat>,int_value(H.integer_dot(r,r)),z_norm(rv),dot_denotation(r,r)) :
    integer_equal(z_minus(_,z_norm(observed_residual(s,k,r,b))),z_times(coef,_))
  %Equal.sym(H.Q4<H.Difference<Nat>>,observed_residual(s,k,r,b),actual_residual(sv,kv,rv,bv),observed_residual_value(s,k,r,b)) :
    integer_equal(z_minus(z_norm(rv),z_norm(_)),z_times(coef,z_norm(rv)))
  unit_energy_descent(sv,kv,rv,bv,(%dot_denotation(k,k) : integer_equal(_,z_one())
    unit))

# Clearing nonunit denominators changes both the target scale and the write
# scale. This identity covers that case, including fractional admitted beta.
def weighted_residual(+s: H.Q4<H.Difference<Nat>>,+k: H.Q4<H.Difference<Nat>>,+r: H.Q4<H.Difference<Nat>>,
                      +b: H.Difference<Nat>,+c: H.Difference<Nat>) ->
  q_equal(z_sub(z_add(z_product(s,k),z_scale(c,r)),z_product(z_correct(s,k,r,b),k)),
    z_scale(z_minus(c,z_times(b,z_norm(k))),r)):
  H.Q4{H.Diff{sp,sn},H.Diff{sq,sm},H.Diff{sd,sl},H.Diff{sg,sh}} = s
  H.Q4{H.Diff{kp,kn},H.Diff{kq,km},H.Diff{kd,kl},H.Diff{kg,kh}} = k
  H.Q4{H.Diff{rp,rn},H.Diff{rq,rm},H.Diff{rd,rl},H.Diff{rg,rh}} = r
  H.Diff{bp,bn} = b
  H.Diff{cp,cn} = c
  +a = unknown_q(0n)
  +key = unknown_q(8n)
  +res = unknown_q(16n)
  +rate = unknown(24n)
  +factor = unknown(26n)
  reflect_quaternion(e_sub(e_add(e_product(a,key),e_scale(factor,res)),e_product(e_correct(a,key,res,rate),key)),
    e_scale(e_minus(factor,e_times(rate,e_norm(key))),res),
    [sp,sn,sq,sm,sd,sl,sg,sh,kp,kn,kq,km,kd,kl,kg,kh,rp,rn,rq,rm,rd,rl,rg,rh,bp,bn,cp,cn],
    ({==},({==},({==},{==}))))

def scalar_inside(+a: H.Q4<H.Difference<Nat>>,+t: H.Difference<Nat>,+b: H.Q4<H.Difference<Nat>>) ->
  q_equal(z_product(a,z_product(z_real(t),b)),z_scale(t,z_product(a,b))):
  H.Q4{H.Diff{ap,an},H.Diff{aq,am},H.Diff{ad,al},H.Diff{ag,ah}} = a
  H.Diff{tp,tn} = t
  H.Q4{H.Diff{bp,bn},H.Diff{bq,bm},H.Diff{bd,bl},H.Diff{bg,bh}} = b
  +x = unknown_q(0n)
  +u = unknown(8n)
  +y = unknown_q(10n)
  reflect_quaternion(e_product(x,e_product(e_real(u),y)),e_scale(u,e_product(x,y)),
    [ap,an,aq,am,ad,al,ag,ah,tp,tn,bp,bn,bq,bm,bd,bl,bg,bh],({==},({==},({==},{==}))))

def scale_values(+a: H.Difference<Nat>,p: H.Q4<H.Difference<Nat>>,q: H.Q4<H.Difference<Nat>>,h: q_equal(p,q)) ->
  q_equal(z_scale(a,p),z_scale(a,q)):
  H.Q4{+w,+x,+y,+z} = p
  H.Q4{+i,+j,+k,+l} = q
  (h1,(h2,(h3,h4))) = h
  (times_cong(a,a,w,i,integer_refl(a),h1),(times_cong(a,a,x,j,integer_refl(a),h2),
    (times_cong(a,a,y,k,integer_refl(a),h3),times_cong(a,a,z,l,integer_refl(a),h4))))

law homogeneous_frame_identity:
  for +r: H.Q4<H.Difference<Nat>>
  for +p: H.Q4<H.Difference<Nat>>
  for +q: H.Q4<H.Difference<Nat>>
  q_equal(z_product(z_frame(r,p),z_frame(r,q)),z_scale(z_norm(r),z_frame(r,z_product(p,q))))

def homogeneous_frame_identity(r,p,q):
  +rc = z_conj(r)
  +rp = z_product(r,p)
  +y = z_product(q,rc)
  +a = z_product(rp,rc)
  +b = z_product(r,y)
  +start = z_product(a,z_frame(r,q))
  +s1 = z_product(a,b)
  +s2 = z_product(rp,z_product(rc,b))
  +rr = z_product(rc,r)
  +s3 = z_product(rp,z_product(rr,y))
  +norm = z_norm(r)
  +s4 = z_product(rp,z_product(z_real(norm),y))
  +s5 = z_scale(norm,z_product(rp,y))
  +end = z_scale(norm,z_frame(r,z_product(p,q)))
  h1 = on_left(a,z_frame(r,q),b,associates(r,q,rc))
  h2 = associates(rp,rc,b)
  h3 = on_left(rp,z_product(rc,b),z_product(rr,y),q_sym(z_product(rr,y),z_product(rc,b),associates(rc,r,y)))
  h4 = on_left(rp,z_product(rr,y),z_product(z_real(norm),y),on_right(rr,z_real(norm),y,square_left(r)))
  h5 = scalar_inside(rp,norm,y)
  +tail = z_product(z_product(rp,q),rc)
  h6 = q_trans(z_product(rp,y),tail,z_frame(r,z_product(p,q)),
    q_sym(tail,z_product(rp,y),associates(rp,q,rc)),on_right(z_product(rp,q),z_product(r,z_product(p,q)),rc,associates(r,p,q)))
  q_trans(start,s1,end,h1,q_trans(s1,s2,end,h2,q_trans(s2,s3,end,h3,
    q_trans(s3,s4,end,h4,q_trans(s4,s5,end,h5,scale_values(norm,z_product(rp,y),z_frame(r,z_product(p,q)),h6))))))

# Soundness of the scalar reduction boundary. A rejected proposal is a cut.
# For any accepted fraction, cross multiplication preserves the signed value.
def oriented(s: Bool,n: Nat) -> H.Difference<Nat>:
  match s:
    case False{}: H.Diff{n,0n}
    case True{}: H.Diff{0n,n}

def reduction_agrees(s: Bool,n: H.Mag,d: H.Mag,out: H.Rat) -> Type:
  match out:
    case H.Invalid{_}: Unit
    case H.Frac{t,m,e}: integer_equal(oriented(s,Nat.mul(magnitude(n),magnitude(e))),oriented(t,Nat.mul(magnitude(m),magnitude(d))))

def oriented_cong(s: Bool,+x: Nat,+y: Nat,h: {x == y : Nat}) -> integer_equal(oriented(s,x),oriented(s,y)):
  %h : integer_equal(oriented(s,x),oriented(s,_))
  integer_refl(oriented(s,x))

def factor_products(+n: H.Mag,+d: H.Mag,+g: H.Mag,+qn: H.Mag,+qd: H.Mag,
                    a: {H.mag_mul(qn,g) == n : H.Mag},b: {H.mag_mul(qd,g) == d : H.Mag}) ->
  {Nat.mul(magnitude(n),magnitude(qd)) == Nat.mul(magnitude(qn),magnitude(d)) : Nat}:
  +x = magnitude(qn)
  +y = magnitude(qd)
  +f = magnitude(g)
  %a : {Nat.mul(magnitude(_),y) == Nat.mul(x,magnitude(d)) : Nat}
  %b : {Nat.mul(magnitude(H.mag_mul(qn,g)),y) == Nat.mul(x,magnitude(_)) : Nat}
  %backwards(magnitude(H.mag_mul(qn,g)),Nat.mul(x,f),mag_product_value(qn,g)) :
    {Nat.mul(_,y) == Nat.mul(x,magnitude(H.mag_mul(qd,g))) : Nat}
  %backwards(magnitude(H.mag_mul(qd,g)),Nat.mul(y,f),mag_product_value(qd,g)) :
    {Nat.mul(Nat.mul(x,f),y) == Nat.mul(x,_) : Nat}
  reflect(Times{Times{Input{0n},Input{2n}},Input{1n}},Times{Input{0n},Times{Input{1n},Input{2n}}},[x,y,f],{==})

def checked_factors_sound(+n: H.Mag,+d: H.Mag,+g: H.Mag,+s: Bool,+qn: H.Mag,+qd: H.Mag,
  a: Maybe<&2,{H.mag_mul(qn,g) == n : H.Mag}>,b: Maybe<&2,{H.mag_mul(qd,g) == d : H.Mag}>) ->
  reduction_agrees(s,n,d,H.exact_factors(n,d,g,s,qn,qd,a,b)):
  match a b:
    case Some{u} Some{v}:
      oriented_cong(s,Nat.mul(magnitude(n),magnitude(qd)),Nat.mul(magnitude(qn),magnitude(d)),factor_products(n,d,g,qn,qd,u,v))
    case None{} None{}: Unit{}
    case None{} Some{_}: Unit{}
    case Some{_} None{}: Unit{}

def quotient_certificate(+s: Bool,+n: H.Mag,+d: H.Mag,+g: H.Mag) ->
  reduction_agrees(s,n,d,H.exact_factors(n,d,g,s,H.quotient(n,g),H.quotient(d,g),
    H.same_mag(H.mag_mul(H.quotient(n,g),g),n),H.same_mag(H.mag_mul(H.quotient(d,g),g),d))):
  +qn = H.quotient(n,g)
  +qd = H.quotient(d,g)
  checked_factors_sound(n,d,g,s,qn,qd,H.same_mag(H.mag_mul(qn,g),n),H.same_mag(H.mag_mul(qd,g),d))

def divide_common_sound(g: Maybe<&2,H.Mag>,+s: Bool,+n: H.Mag,+d: H.Mag) ->
  reduction_agrees(s,n,d,H.divide_common(g,s,n,d)):
  match g:
    case None{}: Unit{}
    case Some{H.Bit{True{},H.End{}}}: integer_refl(oriented(s,Nat.mul(magnitude(n),magnitude(d))))
    case Some{H.End{}}: quotient_certificate(s,n,d,H.End{})
    case Some{H.Bit{False{},t}}: quotient_certificate(s,n,d,H.Bit{False{},t})
    case Some{H.Bit{True{},H.Bit{l,t}}}: quotient_certificate(s,n,d,H.Bit{True{},H.Bit{l,t}})

def zero_sign(s: Bool) -> integer_equal(oriented(s,0n),oriented(False{},0n)):
  match s:
    case False{}: {==}
    case True{}: {==}

law reduced_value:
  for +s: Bool
  for +n: H.Mag
  for +d: H.Mag
  reduction_agrees(s,n,d,H.reduce(s,n,d))

def reduced_value(s,n,d):
  match n d:
    case H.End{} H.End{}: Unit{}
    case H.Bit{_,_} H.End{}: Unit{}
    case H.End{} H.Bit{False{},_}: zero_sign(s)
    case H.End{} H.Bit{True{},H.End{}}: zero_sign(s)
    case H.End{} H.Bit{True{},H.Bit{_,_}}: zero_sign(s)
    case H.Bit{l,t} H.Bit{True{},H.End{}}:
      integer_refl(oriented(s,Nat.mul(magnitude(H.Bit{l,t}),magnitude(H.one_mag()))))
    case H.Bit{l,t} H.Bit{False{},u}:
      +a = {H.Bit{l,t} : H.Mag}
      +b = {H.Bit{False{},u} : H.Mag}
      divide_common_sound(H.gcd(2n+Nat.double(H.width(b)),a,b),s,a,b)
    case H.Bit{l,t} H.Bit{True{},H.Bit{v,u}}:
      +a = {H.Bit{l,t} : H.Mag}
      +b = {H.Bit{True{},H.Bit{v,u}} : H.Mag}
      divide_common_sound(H.gcd(2n+Nat.double(H.width(b)),a,b),s,a,b)

def positive_mag(m: H.Mag) -> H.Difference<Nat>:
  H.Diff{magnitude(m),0n}

def squared_den(+d: H.Mag) -> H.Difference<Nat>:
  H.Diff{Nat.mul(magnitude(d),magnitude(d)),0n}

# In the common denominator of the updated read, the old residual is
# multiplied by state_den * beta_den * key_den^2.
def old_factor(a: H.Mag,u: H.Mag,+d: H.Mag) -> H.Difference<Nat>:
  H.Diff{Nat.mul(magnitude(a),Nat.mul(magnitude(u),Nat.mul(magnitude(d),magnitude(d)))),0n}

def new_factor(a: H.Mag,u: H.Mag,t: H.Mag,+d: H.Mag) -> H.Difference<Nat>:
  z_times(z_times(positive_mag(a),squared_den(d)),z_minus(positive_mag(u),positive_mag(t)))

def positive_input(i: Nat) -> H.Difference<Exp>:
  H.Diff{Input{i},EZero{}}

def factor_identity(+a: H.Mag,+u: H.Mag,+t: H.Mag,+d: H.Mag) ->
  integer_equal(z_minus(old_factor(a,u,d),z_times(positive_mag(H.mag_mul(t,a)),squared_den(d))),new_factor(a,u,t,d)):
  %backwards(magnitude(H.mag_mul(t,a)),Nat.mul(magnitude(t),magnitude(a)),mag_product_value(t,a)) :
    integer_equal(z_minus(old_factor(a,u,d),z_times(H.Diff{_,0n},squared_den(d))),new_factor(a,u,t,d))
  +dd = {Times{Input{3n},Input{3n}} : Exp}
  +squared = {H.Diff{dd,EZero{}} : H.Difference<Exp>}
  +rate = {H.Diff{Times{Input{2n},Input{0n}},EZero{}} : H.Difference<Exp>}
  +old = {H.Diff{Times{Input{0n},Times{Input{1n},dd}},EZero{}} : H.Difference<Exp>}
  reflect_integer(e_minus(old,e_times(rate,squared)),
    e_times(e_times(positive_input(0n),squared),e_minus(positive_input(1n),positive_input(2n))),
    [magnitude(a),magnitude(u),magnitude(t),magnitude(d)],{==})

def unit_factor(+a: H.Mag,+u: H.Mag,+t: H.Mag,+d: H.Mag,+n: H.Difference<Nat>,unit: integer_equal(n,squared_den(d))) ->
  integer_equal(z_minus(old_factor(a,u,d),z_times(positive_mag(H.mag_mul(t,a)),n)),new_factor(a,u,t,d)):
  +old = old_factor(a,u,d)
  +b = positive_mag(H.mag_mul(t,a))
  +square = squared_den(d)
  h = times_cong(b,b,n,square,integer_refl(b),unit)
  integer_trans(z_minus(old,z_times(b,n)),z_minus(old,z_times(b,square)),new_factor(a,u,t,d),
    minus_cong(old,old,z_times(b,n),z_times(b,square),integer_refl(old),h),factor_identity(a,u,t,d))

# This observation reads the actual staged numerator with the offered key.
# The NoCoordinates case is excluded constructively for the admitted inputs.
def staged_residual_law(candidate: H.Homogeneous,+s: H.Q4<H.Difference<H.Mag>>,+k: H.Q4<H.Difference<H.Mag>>,
                        +r: H.Q4<H.Difference<H.Mag>>,+a: H.Mag,+d: H.Mag,+f: H.Mag,+t: H.Mag,+u: H.Mag) -> Type:
  match candidate:
    case H.NoCoordinates{_}: Empty
    case H.Numerators{next,den}:
      old = quat_value(H.integer_scale(H.Diff{H.mag_mul(u,H.mag_mul(f,d)),H.End{}},s))
      +key = quat_value(k)
      +res = quat_value(r)
      target = z_add(z_product(old,key),z_scale(old_factor(a,u,d),res))
      q_equal(z_sub(target,quat_value(H.integer_product(next,k))),z_scale(new_factor(a,u,t,d),res))

law rational_staged_residual:
  for +s: H.Q4<H.Difference<H.Mag>>
  for +k: H.Q4<H.Difference<H.Mag>>
  for +r: H.Q4<H.Difference<H.Mag>>
  for +a: H.Mag
  for +d: H.Mag
  for +f: H.Mag
  for +t: H.Mag
  for +u: H.Mag
  for unit: integer_equal(int_value(H.integer_dot(k,k)),squared_den(d))
  staged_residual_law(H.staged_correction(H.Numerators{s,a},H.Numerators{k,d},H.Numerators{r,f},H.Frac{False{},t,u}),s,k,r,a,d,f,t,u)

def rational_staged_residual(s,k,r,a,d,f,t,u,unit):
  +old = H.integer_scale(H.Diff{H.mag_mul(u,H.mag_mul(f,d)),H.End{}},s)
  +b = {H.Diff{H.mag_mul(t,a),H.End{}} : H.Difference<H.Mag>}
  +sv = quat_value(old)
  +kv = quat_value(k)
  +rv = quat_value(r)
  +bv = int_value(b)
  +c = old_factor(a,u,d)
  +coef = z_minus(c,z_times(bv,z_norm(kv)))
  +target = z_add(z_product(sv,kv),z_scale(c,rv))
  +expected_read = z_product(z_correct(sv,kv,rv,bv),kv)
  %Equal.sym(H.Q4<H.Difference<Nat>>,quat_value(corrected_read(old,k,r,b)),expected_read,corrected_read_value(old,k,r,b)) :
    q_equal(z_sub(target,_),z_scale(new_factor(a,u,t,d),rv))
  coef_eq = unit_factor(a,u,t,d,z_norm(kv),(%dot_denotation(k,k) : integer_equal(_,squared_den(d))
    unit))
  q_trans(z_sub(target,expected_read),z_scale(coef,rv),z_scale(new_factor(a,u,t,d),rv),
    weighted_residual(sv,kv,rv,bv,c),scale_cong(coef,new_factor(a,u,t,d),rv,coef_eq))

# With beta=t/u, clearing u^2 from the energy difference gives t*(2u-t).
law rational_energy_identity:
  for +r: H.Q4<H.Difference<Nat>>
  for +t: Nat
  for +u: Nat
  integer_equal(z_minus(z_times(z_times(H.Diff{u,0n},H.Diff{u,0n}),z_norm(r)),
    z_norm(z_scale(z_minus(H.Diff{u,0n},H.Diff{t,0n}),r))),
    z_times(z_times(H.Diff{t,0n},z_minus(z_plus(H.Diff{u,0n},H.Diff{u,0n}),H.Diff{t,0n})),z_norm(r)))

def rational_energy_identity(r,t,u):
  H.Q4{H.Diff{a,b},H.Diff{c,d},H.Diff{e,f},H.Diff{g,h}} = r
  +q = unknown_q(0n)
  +num = positive_input(8n)
  +den = positive_input(9n)
  reflect_integer(e_minus(e_times(e_times(den,den),e_norm(q)),e_norm(e_scale(e_minus(den,num),q))),
    e_times(e_times(num,e_minus(e_plus(den,den),num)),e_norm(q)),[a,b,c,d,e,f,g,h,t,u],{==})

# Link the numeric laws to all three outcomes of the public delta. A changed
# cell contains precisely the normalized staged candidate. Every other result
# carries the original state, including admission and limb failures.
def cell_contract(-old: H.HQ,-candidate: H.HQ,result: H.CellUpdate) -> Data:
  match result:
    case H.Kept{s}: {s == old : H.HQ}
    case H.Refused{s,_}: {s == old : H.HQ}
    case H.Written{s}: {s == candidate : H.HQ}

def commit_contract(c: Maybe<&2,H.Cut>,old: H.HQ,candidate: H.HQ) ->
  cell_contract(old,candidate,H.commit_cell(c,old,candidate)):
  match c:
    case Some{_}: {==}
    case None{}: {==}

def residual_contract(c: Maybe<&2,H.Cut>,zero: Bool,allowed: Bool,old: H.HQ,
                      s: H.Homogeneous,k: H.Homogeneous,r: H.Homogeneous,b: H.Rat) ->
  cell_contract(old,H.commit_coordinates(H.staged_correction(s,k,r,b)),H.residual_step(c,zero,allowed,old,s,k,r,b)):
  match c zero allowed:
    case Some{_} _ _: {==}
    case None{} True{} _: {==}
    case None{} False{} False{}: {==}
    case None{} False{} True{}:
      +candidate = H.commit_coordinates(H.staged_correction(s,k,r,b))
      commit_contract(H.failure(candidate),old,candidate)

def proposed(+s: H.Homogeneous,+k: H.Homogeneous,v: H.Homogeneous,b: H.Rat) -> H.HQ:
  H.commit_coordinates(H.staged_correction(s,k,H.homogeneous_residual(s,k,v),b))

def unit_write_contract(unit: Bool,+old: H.HQ,+k: H.HQ,+v: H.HQ,+b: H.Rat) ->
  cell_contract(old,proposed(H.lift_coordinates(H.hq_admit(old)),H.lift_coordinates(k),H.lift_coordinates(v),b),
    H.unit_write(unit,old,k,v,b)):
  match unit:
    case False{}: {==}
    case True{}:
      +s = H.lift_coordinates(H.hq_admit(old))
      +key = H.lift_coordinates(k)
      +r = H.homogeneous_residual(s,key,H.lift_coordinates(v))
      residual_contract(H.homogeneous_error(r),H.homogeneous_zero(r),H.allowed_rate(b),old,s,key,r,b)

def unit_step_contract(length: H.Rat,+old: H.HQ,+k: H.HQ,+v: H.HQ,+b: H.Rat) ->
  cell_contract(old,proposed(H.lift_coordinates(H.hq_admit(old)),H.lift_coordinates(k),H.lift_coordinates(v),b),
    H.unit_step(length,old,k,v,b)):
  match length:
    case H.Invalid{_}: {==}
    case H.Frac{s,n,d}: unit_write_contract(H.wide_eq(H.Frac{s,n,d},H.rat_one()),old,k,v,b)

law delta_publication:
  for +s: H.HQ
  for +k: H.HQ
  for +v: H.HQ
  for +b: H.Rat
  for authorized: Bool
  cell_contract(s,proposed(H.lift_coordinates(H.hq_admit(s)),H.lift_coordinates(H.hq_admit(k)),H.lift_coordinates(H.hq_admit(v)),b),
    H.delta(s,k,v,b,authorized))

def delta_publication(s,k,v,b,authorized):
  match authorized:
    case False{}: {==}
    case True{}:
      +key = H.hq_admit(k)
      unit_step_contract(H.limit(H.work_dot4(key,key)),s,key,H.hq_admit(v),b)

# r=R/d is an arbitrary rational unit frame. Clearing d^4 from the two
# transported products leaves precisely d^2 on the single-frame side.
law rational_frame:
  for +r: H.Q4<H.Difference<H.Mag>>
  for +p: H.Q4<H.Difference<H.Mag>>
  for +q: H.Q4<H.Difference<H.Mag>>
  for +d: H.Mag
  for unit: integer_equal(int_value(H.integer_dot(r,r)),squared_den(d))
  q_equal(quat_value(H.integer_product(H.integer_frame(r,p),H.integer_frame(r,q))),
          z_scale(squared_den(d),quat_value(H.integer_frame(r,H.integer_product(p,q)))))

def rational_frame(r,p,q,d,unit):
  +rp = H.integer_frame(r,p)
  +rq = H.integer_frame(r,q)
  +pq = H.integer_product(p,q)
  +rv = quat_value(r)
  +pv = quat_value(p)
  +qv = quat_value(q)
  +n = squared_den(d)
  +rotated = z_frame(rv,z_product(pv,qv))
  +left = z_product(z_frame(rv,pv),z_frame(rv,qv))
  %Equal.sym(H.Q4<H.Difference<Nat>>,quat_value(H.integer_product(rp,rq)),z_product(quat_value(rp),quat_value(rq)),product_denotation(rp,rq)) :
    q_equal(_,z_scale(n,quat_value(H.integer_frame(r,pq))))
  %Equal.sym(H.Q4<H.Difference<Nat>>,quat_value(H.integer_frame(r,pq)),z_frame(rv,quat_value(pq)),frame_denotation(r,pq)) :
    q_equal(z_product(quat_value(rp),quat_value(rq)),z_scale(n,_))
  %Equal.sym(H.Q4<H.Difference<Nat>>,quat_value(rp),z_frame(rv,pv),frame_denotation(r,p)) :
    q_equal(z_product(_,quat_value(rq)),z_scale(n,z_frame(rv,quat_value(pq))))
  %Equal.sym(H.Q4<H.Difference<Nat>>,quat_value(rq),z_frame(rv,qv),frame_denotation(r,q)) :
    q_equal(z_product(z_frame(rv,pv),_),z_scale(n,z_frame(rv,quat_value(pq))))
  %Equal.sym(H.Q4<H.Difference<Nat>>,quat_value(pq),z_product(pv,qv),product_denotation(p,q)) :
    q_equal(left,z_scale(n,z_frame(rv,_)))
  q_trans(left,z_scale(z_norm(rv),rotated),z_scale(n,rotated),homogeneous_frame_identity(rv,pv,qv),
    scale_cong(z_norm(rv),n,rotated,(%dot_denotation(r,r) : integer_equal(_,n)
      unit)))

def offset_value(d: H.Offset) -> H.Difference<Nat>:
  match d:
    case H.Balanced{}: z_zero()
    case H.Above{p}: H.Diff{1n+magnitude(p),0n}
    case H.Below{p}: H.Diff{0n,1n+magnitude(p)}

def lifted_digit(l: Bool,r: Bool,hi: H.Difference<Nat>) -> H.Difference<Nat>:
  z_plus(z_times(H.Diff{2n,0n},hi),H.Diff{digit(l),digit(r)})

def e_two() -> H.Difference<Exp>:
  H.Diff{Sum{EOne{},EOne{}},EZero{}}

def offset_digit_sound(l: Bool,r: Bool,hi: H.Offset) ->
  integer_equal(offset_value(H.differential_digit(l,r,hi)),lifted_digit(l,r,offset_value(hi))):
  match l r hi:
    case False{} False{} H.Balanced{}:
      {==}
    case False{} False{} H.Above{+p}:
      %backwards(magnitude(H.bit(True{},p)),extend(True{},magnitude(p)),bit_value(True{},p)) :
        integer_equal(H.Diff{1n+_,0n},lifted_digit(False{},False{},offset_value(H.Above{p})))
      reflect_integer({H.Diff{Sum{EOne{},Sum{EOne{},Sum{Input{0n},Input{0n}}}},EZero{}} : H.Difference<Exp>},
        e_plus(e_times(e_two(),{H.Diff{Sum{EOne{},Input{0n}},EZero{}} : H.Difference<Exp>}),{H.Diff{EZero{},EZero{}} : H.Difference<Exp>}),[magnitude(p)],{==})
    case False{} False{} H.Below{+p}:
      %backwards(magnitude(H.bit(True{},p)),extend(True{},magnitude(p)),bit_value(True{},p)) :
        integer_equal(H.Diff{0n,1n+_},lifted_digit(False{},False{},offset_value(H.Below{p})))
      reflect_integer({H.Diff{EZero{},Sum{EOne{},Sum{EOne{},Sum{Input{0n},Input{0n}}}}} : H.Difference<Exp>},
        e_plus(e_times(e_two(),{H.Diff{EZero{},Sum{EOne{},Input{0n}}} : H.Difference<Exp>}),{H.Diff{EZero{},EZero{}} : H.Difference<Exp>}),[magnitude(p)],{==})
    case False{} True{} H.Balanced{}:
      {==}
    case False{} True{} H.Above{+p}:
      %backwards(magnitude(H.bit(False{},p)),extend(False{},magnitude(p)),bit_value(False{},p)) :
        integer_equal(H.Diff{1n+_,0n},lifted_digit(False{},True{},offset_value(H.Above{p})))
      reflect_integer({H.Diff{Sum{EOne{},Sum{EZero{},Sum{Input{0n},Input{0n}}}},EZero{}} : H.Difference<Exp>},
        e_plus(e_times(e_two(),{H.Diff{Sum{EOne{},Input{0n}},EZero{}} : H.Difference<Exp>}),{H.Diff{EZero{},EOne{}} : H.Difference<Exp>}),[magnitude(p)],{==})
    case False{} True{} H.Below{+p}:
      %backwards(magnitude(H.bit(False{},H.mag_inc(p))),extend(False{},magnitude(H.mag_inc(p))),bit_value(False{},H.mag_inc(p))) :
        integer_equal(H.Diff{0n,1n+_},lifted_digit(False{},True{},offset_value(H.Below{p})))
      %backwards(magnitude(H.mag_inc(p)),1n+magnitude(p),inc_value(p)) :
        integer_equal(H.Diff{0n,1n+extend(False{},_)},lifted_digit(False{},True{},offset_value(H.Below{p})))
      reflect_integer({H.Diff{EZero{},Sum{EOne{},Sum{EZero{},Sum{Sum{EOne{},Input{0n}},Sum{EOne{},Input{0n}}}}}} : H.Difference<Exp>},
        e_plus(e_times(e_two(),{H.Diff{EZero{},Sum{EOne{},Input{0n}}} : H.Difference<Exp>}),{H.Diff{EZero{},EOne{}} : H.Difference<Exp>}),[magnitude(p)],{==})
    case True{} False{} H.Balanced{}:
      {==}
    case True{} False{} H.Above{+p}:
      %backwards(magnitude(H.bit(False{},H.mag_inc(p))),extend(False{},magnitude(H.mag_inc(p))),bit_value(False{},H.mag_inc(p))) :
        integer_equal(H.Diff{1n+_,0n},lifted_digit(True{},False{},offset_value(H.Above{p})))
      %backwards(magnitude(H.mag_inc(p)),1n+magnitude(p),inc_value(p)) :
        integer_equal(H.Diff{1n+extend(False{},_),0n},lifted_digit(True{},False{},offset_value(H.Above{p})))
      reflect_integer({H.Diff{Sum{EOne{},Sum{EZero{},Sum{Sum{EOne{},Input{0n}},Sum{EOne{},Input{0n}}}}},EZero{}} : H.Difference<Exp>},
        e_plus(e_times(e_two(),{H.Diff{Sum{EOne{},Input{0n}},EZero{}} : H.Difference<Exp>}),{H.Diff{EOne{},EZero{}} : H.Difference<Exp>}),[magnitude(p)],{==})
    case True{} False{} H.Below{+p}:
      %backwards(magnitude(H.bit(False{},p)),extend(False{},magnitude(p)),bit_value(False{},p)) :
        integer_equal(H.Diff{0n,1n+_},lifted_digit(True{},False{},offset_value(H.Below{p})))
      reflect_integer({H.Diff{EZero{},Sum{EOne{},Sum{EZero{},Sum{Input{0n},Input{0n}}}}} : H.Difference<Exp>},
        e_plus(e_times(e_two(),{H.Diff{EZero{},Sum{EOne{},Input{0n}}} : H.Difference<Exp>}),{H.Diff{EOne{},EZero{}} : H.Difference<Exp>}),[magnitude(p)],{==})
    case True{} True{} H.Balanced{}:
      {==}
    case True{} True{} H.Above{+p}:
      %backwards(magnitude(H.bit(True{},p)),extend(True{},magnitude(p)),bit_value(True{},p)) :
        integer_equal(H.Diff{1n+_,0n},lifted_digit(True{},True{},offset_value(H.Above{p})))
      reflect_integer({H.Diff{Sum{EOne{},Sum{EOne{},Sum{Input{0n},Input{0n}}}},EZero{}} : H.Difference<Exp>},
        e_plus(e_times(e_two(),{H.Diff{Sum{EOne{},Input{0n}},EZero{}} : H.Difference<Exp>}),{H.Diff{EOne{},EOne{}} : H.Difference<Exp>}),[magnitude(p)],{==})
    case True{} True{} H.Below{+p}:
      %backwards(magnitude(H.bit(True{},p)),extend(True{},magnitude(p)),bit_value(True{},p)) :
        integer_equal(H.Diff{0n,1n+_},lifted_digit(True{},True{},offset_value(H.Below{p})))
      reflect_integer({H.Diff{EZero{},Sum{EOne{},Sum{EOne{},Sum{Input{0n},Input{0n}}}}} : H.Difference<Exp>},
        e_plus(e_times(e_two(),{H.Diff{EZero{},Sum{EOne{},Input{0n}}} : H.Difference<Exp>}),{H.Diff{EOne{},EOne{}} : H.Difference<Exp>}),[magnitude(p)],{==})

def lift_difference(l: Bool,r: Bool,+a: Nat,+b: Nat) ->
  integer_equal(lifted_digit(l,r,H.Diff{a,b}),H.Diff{extend(l,a),extend(r,b)}):
  reflect_integer(e_plus(e_times(e_two(),unknown(0n)),unknown(2n)),
    H.Diff{Sum{Input{2n},Sum{Input{0n},Input{0n}}},Sum{Input{3n},Sum{Input{1n},Input{1n}}}},
    [a,b,digit(l),digit(r)],{==})

def differential_sound(+l: Bool,+r: Bool,+hi: H.Offset,+a: Nat,+b: Nat,
                       ih: integer_equal(offset_value(hi),H.Diff{a,b})) ->
  integer_equal(offset_value(H.differential_digit(l,r,hi)),H.Diff{extend(l,a),extend(r,b)}):
  +old = offset_value(hi)
  +z = {H.Diff{a,b} : H.Difference<Nat>}
  +two = {H.Diff{2n,0n} : H.Difference<Nat>}
  +ones = {H.Diff{digit(l),digit(r)} : H.Difference<Nat>}
  +expected = {H.Diff{extend(l,a),extend(r,b)} : H.Difference<Nat>}
  h = plus_cong(z_times(two,old),z_times(two,z),ones,ones,times_cong(two,two,old,z,integer_refl(two),ih),integer_refl(ones))
  integer_trans(offset_value(H.differential_digit(l,r,hi)),lifted_digit(l,r,old),expected,offset_digit_sound(l,r,hi),
    integer_trans(lifted_digit(l,r,old),lifted_digit(l,r,z),expected,h,lift_difference(l,r,a,b)))

def difference_sound(a: H.Mag,+b: H.Mag) ->
  integer_equal(offset_value(H.signed_difference(a,b)),H.Diff{magnitude(a),magnitude(b)}):
  match a b:
    case H.End{} H.End{}: {==}
    case H.End{} H.Bit{+r,+y}:
      differential_sound(False{},r,H.signed_difference(H.End{},y),0n,magnitude(y),difference_sound(H.End{},y))
    case H.Bit{+l,+x} H.End{}:
      differential_sound(l,False{},H.signed_difference(x,H.End{}),magnitude(x),0n,difference_sound(x,H.End{}))
    case H.Bit{+l,+x} H.Bit{+r,+y}:
      differential_sound(l,r,H.signed_difference(x,y),magnitude(x),magnitude(y),difference_sound(x,y))

def fraction_agrees(n: H.Difference<Nat>,d: H.Mag,out: H.Rat) -> Type:
  match out:
    case H.Invalid{_}: Unit
    case H.Frac{s,m,e}: integer_equal(z_times(n,positive_mag(e)),oriented(s,Nat.mul(magnitude(m),magnitude(d))))

def oriented_times(s: Bool,+n: Nat,+d: Nat) ->
  integer_equal(z_times(oriented(s,n),H.Diff{d,0n}),oriented(s,Nat.mul(n,d))):
  match s:
    case False{}:
      reflect_integer(e_times(positive_input(0n),positive_input(1n)),
        H.Diff{Times{Input{0n},Input{1n}},EZero{}},[n,d],{==})
    case True{}:
      reflect_integer(e_times(H.Diff{EZero{},Input{0n}},positive_input(1n)),
        H.Diff{EZero{},Times{Input{0n},Input{1n}}},[n,d],{==})

def oriented_reduction(+s: Bool,+n: H.Mag,+d: H.Mag,out: H.Rat,ok: reduction_agrees(s,n,d,out)) ->
  fraction_agrees(oriented(s,magnitude(n)),d,out):
  match out:
    case H.Invalid{_}: Unit{}
    case H.Frac{t,m,+e}:
      integer_trans(z_times(oriented(s,magnitude(n)),positive_mag(e)),oriented(s,Nat.mul(magnitude(n),magnitude(e))),
        oriented(t,Nat.mul(magnitude(m),magnitude(d))),oriented_times(s,magnitude(n),magnitude(e)),ok)

def offset_fraction_sound(off: H.Offset,+d: H.Mag) ->
  fraction_agrees(offset_value(off),d,H.offset_fraction(off,d)):
  match off:
    case H.Balanced{}:
      oriented_reduction(False{},H.End{},d,H.reduce(False{},H.End{},d),reduced_value(False{},H.End{},d))
    case H.Above{+p}:
      %inc_value(p) : fraction_agrees(oriented(False{},_),d,H.reduce(False{},H.mag_inc(p),d))
      oriented_reduction(False{},H.mag_inc(p),d,H.reduce(False{},H.mag_inc(p),d),reduced_value(False{},H.mag_inc(p),d))
    case H.Below{+p}:
      %inc_value(p) : fraction_agrees(oriented(True{},_),d,H.reduce(True{},H.mag_inc(p),d))
      oriented_reduction(True{},H.mag_inc(p),d,H.reduce(True{},H.mag_inc(p),d),reduced_value(True{},H.mag_inc(p),d))

def fraction_transport(+a: H.Difference<Nat>,+b: H.Difference<Nat>,d: H.Mag,out: H.Rat,
                       h: integer_equal(a,b),ok: fraction_agrees(b,d,out)) -> fraction_agrees(a,d,out):
  match out:
    case H.Invalid{_}: Unit{}
    case H.Frac{s,m,+e}:
      integer_trans(z_times(a,positive_mag(e)),z_times(b,positive_mag(e)),oriented(s,Nat.mul(magnitude(m),magnitude(d))),
        times_right(a,b,positive_mag(e),h),ok)

law exact_fraction_conversion:
  for z: H.Difference<H.Mag>
  for +d: H.Mag
  fraction_agrees(int_value(z),d,H.fraction(z,d))

def exact_fraction_conversion(z,d):
  H.Diff{+p,+n} = z
  +offset = H.signed_difference(p,n)
  +raw = {H.Diff{magnitude(p),magnitude(n)} : H.Difference<Nat>}
  fraction_transport(raw,offset_value(offset),d,H.offset_fraction(offset,d),
    integer_sym(offset_value(offset),raw,difference_sound(p,n)),offset_fraction_sound(offset,d))

def hq_fraction(q: H.Q4<H.Difference<H.Mag>>,+d: H.Mag,out: H.HQ) -> Type:
  H.Q4{a,b,c,e} = q
  H.HQ{w,x,y,z} = out
  fraction_agrees(int_value(a),d,w) & (fraction_agrees(int_value(b),d,x) &
    (fraction_agrees(int_value(c),d,y) & fraction_agrees(int_value(e),d,z)))

def representation(h: H.Homogeneous,q: H.HQ) -> Type:
  match h:
    case H.NoCoordinates{_}: Unit
    case H.Numerators{n,d}: hq_fraction(n,d,q)

def width_contract(ok: Bool,n: H.Difference<Nat>,d: H.Mag,s: Bool,m: H.Mag,e: H.Mag,h: fraction_agrees(n,d,H.Frac{s,m,e})) ->
  fraction_agrees(n,d,H.admit_size(ok,s,m,e)):
  match ok:
    case False{}: Unit{}
    case True{}: h

def normalized_value(ok: Bool,n: H.Difference<Nat>,d: H.Mag,s: Bool,m: H.Mag,e: H.Mag,h: fraction_agrees(n,d,H.Frac{s,m,e})) ->
  fraction_agrees(n,d,H.normalized_size(ok,s,m,e)):
  match ok:
    case True{}: h
    case False{}: Unit{}

def storage_value(fits: Bool,n: H.Difference<Nat>,d: H.Mag,+s: Bool,+m: H.Mag,+e: H.Mag,h: fraction_agrees(n,d,H.Frac{s,m,e})) ->
  fraction_agrees(n,d,H.storage_size(fits,s,m,e)):
  match fits:
    case True{}: normalized_value(H.storage_form(s,m,e),n,d,s,m,e,h)
    case False{}: Unit{}

def limit_contract(n: H.Difference<Nat>,d: H.Mag,r: H.Rat,h: fraction_agrees(n,d,r)) -> fraction_agrees(n,d,H.limit(r)):
  match r:
    case H.Invalid{_}: Unit{}
    case H.Frac{s,+m,+e}: storage_value(H.mag_valid(256n,m) && H.mag_valid(256n,e),n,d,s,m,e,h)

def stored_fraction(+a: H.Difference<H.Mag>,+d: H.Mag) -> fraction_agrees(int_value(a),d,H.limit(H.fraction(a,d))):
  limit_contract(int_value(a),d,H.fraction(a,d),exact_fraction_conversion(a,d))

law committed_coordinates:
  for raw: H.Homogeneous
  representation(raw,H.commit_coordinates(raw))

def committed_coordinates(raw):
  match raw:
    case H.NoCoordinates{_}: Unit{}
    case H.Numerators{H.Q4{a,b,c,e},+d}:
      (stored_fraction(a,d),(stored_fraction(b,d),(stored_fraction(c,d),stored_fraction(e,d))))

def balanced_product(+a: H.Mag,+b: H.Mag,+c: H.Mag,+d: H.Mag) ->
  {magnitude(H.mag_mul(H.mag_mul(a,b),H.mag_mul(c,d))) ==
    Nat.mul(Nat.mul(magnitude(a),magnitude(b)),Nat.mul(magnitude(c),magnitude(d))) : Nat}:
  +ab = H.mag_mul(a,b)
  +cd = H.mag_mul(c,d)
  Equal.trans(Nat,magnitude(H.mag_mul(ab,cd)),Nat.mul(magnitude(ab),magnitude(cd)),
    Nat.mul(Nat.mul(magnitude(a),magnitude(b)),Nat.mul(magnitude(c),magnitude(d))),mag_product_value(ab,cd),
    nat_times_cong(magnitude(ab),Nat.mul(magnitude(a),magnitude(b)),magnitude(cd),Nat.mul(magnitude(c),magnitude(d)),
      mag_product_value(a,b),mag_product_value(c,d)))

def polarity(s: Bool,+m: H.Mag) -> {int_value(H.mag_difference(s,m)) == oriented(s,magnitude(m)) : H.Difference<Nat>}:
  match s:
    case True{}: {==}
    case False{}: {==}

def lifted_fraction(+s: Bool,+scaled: H.Mag,+m: H.Mag,+d: H.Mag,+den: H.Mag,
  h: {Nat.mul(magnitude(scaled),magnitude(d)) == Nat.mul(magnitude(m),magnitude(den)) : Nat}) ->
  fraction_agrees(int_value(H.mag_difference(s,scaled)),den,H.Frac{s,m,d}):
  %Equal.sym(H.Difference<Nat>,int_value(H.mag_difference(s,scaled)),oriented(s,magnitude(scaled)),polarity(s,scaled)) :
    integer_equal(z_times(_,positive_mag(d)),oriented(s,Nat.mul(magnitude(m),magnitude(den))))
  integer_trans(z_times(oriented(s,magnitude(scaled)),positive_mag(d)),oriented(s,Nat.mul(magnitude(scaled),magnitude(d))),
    oriented(s,Nat.mul(magnitude(m),magnitude(den))),oriented_times(s,magnitude(scaled),magnitude(d)),
    oriented_cong(s,Nat.mul(magnitude(scaled),magnitude(d)),Nat.mul(magnitude(m),magnitude(den)),h))

def lift_a(+s: Bool,+m: H.Mag,+a: H.Mag,+b: H.Mag,+c: H.Mag,+d: H.Mag) ->
  fraction_agrees(int_value(H.mag_difference(s,H.mag_mul(H.mag_mul(m,b),H.mag_mul(c,d)))),H.mag_mul(H.mag_mul(a,b),H.mag_mul(c,d)),H.Frac{s,m,a}):
  +num = H.mag_mul(H.mag_mul(m,b),H.mag_mul(c,d))
  +den = H.mag_mul(H.mag_mul(a,b),H.mag_mul(c,d))
  +n = Nat.mul(Nat.mul(magnitude(m),magnitude(b)),Nat.mul(magnitude(c),magnitude(d)))
  +e = Nat.mul(Nat.mul(magnitude(a),magnitude(b)),Nat.mul(magnitude(c),magnitude(d)))
  lifted_fraction(s,num,m,a,den,(
    %backwards(magnitude(num),n,balanced_product(m,b,c,d)) :
      {Nat.mul(_,magnitude(a)) == Nat.mul(magnitude(m),magnitude(den)) : Nat}
    %backwards(magnitude(den),e,balanced_product(a,b,c,d)) :
      {Nat.mul(n,magnitude(a)) == Nat.mul(magnitude(m),_) : Nat}
    reflect(Times{Times{Times{Input{0n},Input{2n}},Times{Input{3n},Input{4n}}},Input{1n}},Times{Input{0n},Times{Times{Input{1n},Input{2n}},Times{Input{3n},Input{4n}}}},
      [magnitude(m),magnitude(a),magnitude(b),magnitude(c),magnitude(d)],{==})))

def lift_b(+s: Bool,+m: H.Mag,+a: H.Mag,+b: H.Mag,+c: H.Mag,+d: H.Mag) ->
  fraction_agrees(int_value(H.mag_difference(s,H.mag_mul(H.mag_mul(m,a),H.mag_mul(c,d)))),H.mag_mul(H.mag_mul(a,b),H.mag_mul(c,d)),H.Frac{s,m,b}):
  +num = H.mag_mul(H.mag_mul(m,a),H.mag_mul(c,d))
  +den = H.mag_mul(H.mag_mul(a,b),H.mag_mul(c,d))
  +n = Nat.mul(Nat.mul(magnitude(m),magnitude(a)),Nat.mul(magnitude(c),magnitude(d)))
  +e = Nat.mul(Nat.mul(magnitude(a),magnitude(b)),Nat.mul(magnitude(c),magnitude(d)))
  lifted_fraction(s,num,m,b,den,(
    %backwards(magnitude(num),n,balanced_product(m,a,c,d)) :
      {Nat.mul(_,magnitude(b)) == Nat.mul(magnitude(m),magnitude(den)) : Nat}
    %backwards(magnitude(den),e,balanced_product(a,b,c,d)) :
      {Nat.mul(n,magnitude(b)) == Nat.mul(magnitude(m),_) : Nat}
    reflect(Times{Times{Times{Input{0n},Input{1n}},Times{Input{3n},Input{4n}}},Input{2n}},Times{Input{0n},Times{Times{Input{1n},Input{2n}},Times{Input{3n},Input{4n}}}},
      [magnitude(m),magnitude(a),magnitude(b),magnitude(c),magnitude(d)],{==})))

def lift_c(+s: Bool,+m: H.Mag,+a: H.Mag,+b: H.Mag,+c: H.Mag,+d: H.Mag) ->
  fraction_agrees(int_value(H.mag_difference(s,H.mag_mul(H.mag_mul(m,d),H.mag_mul(a,b)))),H.mag_mul(H.mag_mul(a,b),H.mag_mul(c,d)),H.Frac{s,m,c}):
  +num = H.mag_mul(H.mag_mul(m,d),H.mag_mul(a,b))
  +den = H.mag_mul(H.mag_mul(a,b),H.mag_mul(c,d))
  +n = Nat.mul(Nat.mul(magnitude(m),magnitude(d)),Nat.mul(magnitude(a),magnitude(b)))
  +e = Nat.mul(Nat.mul(magnitude(a),magnitude(b)),Nat.mul(magnitude(c),magnitude(d)))
  lifted_fraction(s,num,m,c,den,(
    %backwards(magnitude(num),n,balanced_product(m,d,a,b)) :
      {Nat.mul(_,magnitude(c)) == Nat.mul(magnitude(m),magnitude(den)) : Nat}
    %backwards(magnitude(den),e,balanced_product(a,b,c,d)) :
      {Nat.mul(n,magnitude(c)) == Nat.mul(magnitude(m),_) : Nat}
    reflect(Times{Times{Times{Input{0n},Input{4n}},Times{Input{1n},Input{2n}}},Input{3n}},Times{Input{0n},Times{Times{Input{1n},Input{2n}},Times{Input{3n},Input{4n}}}},
      [magnitude(m),magnitude(a),magnitude(b),magnitude(c),magnitude(d)],{==})))

def lift_d(+s: Bool,+m: H.Mag,+a: H.Mag,+b: H.Mag,+c: H.Mag,+d: H.Mag) ->
  fraction_agrees(int_value(H.mag_difference(s,H.mag_mul(H.mag_mul(m,c),H.mag_mul(a,b)))),H.mag_mul(H.mag_mul(a,b),H.mag_mul(c,d)),H.Frac{s,m,d}):
  +num = H.mag_mul(H.mag_mul(m,c),H.mag_mul(a,b))
  +den = H.mag_mul(H.mag_mul(a,b),H.mag_mul(c,d))
  +n = Nat.mul(Nat.mul(magnitude(m),magnitude(c)),Nat.mul(magnitude(a),magnitude(b)))
  +e = Nat.mul(Nat.mul(magnitude(a),magnitude(b)),Nat.mul(magnitude(c),magnitude(d)))
  lifted_fraction(s,num,m,d,den,(
    %backwards(magnitude(num),n,balanced_product(m,c,a,b)) :
      {Nat.mul(_,magnitude(d)) == Nat.mul(magnitude(m),magnitude(den)) : Nat}
    %backwards(magnitude(den),e,balanced_product(a,b,c,d)) :
      {Nat.mul(n,magnitude(d)) == Nat.mul(magnitude(m),_) : Nat}
    reflect(Times{Times{Times{Input{0n},Input{3n}},Times{Input{1n},Input{2n}}},Input{4n}},Times{Input{0n},Times{Times{Input{1n},Input{2n}},Times{Input{3n},Input{4n}}}},
      [magnitude(m),magnitude(a),magnitude(b),magnitude(c),magnitude(d)],{==})))

law lifted_coordinates:
  for q: H.HQ
  representation(H.lift_coordinates(q),q)

def lifted_coordinates(q):
  match q:
    case H.HQ{H.Invalid{_},H.Invalid{_},H.Invalid{_},H.Invalid{_}}: Unit{}
    case H.HQ{H.Invalid{_},H.Invalid{_},H.Invalid{_},H.Frac{_,_,_}}: Unit{}
    case H.HQ{H.Invalid{_},H.Invalid{_},H.Frac{_,_,_},H.Invalid{_}}: Unit{}
    case H.HQ{H.Invalid{_},H.Invalid{_},H.Frac{_,_,_},H.Frac{_,_,_}}: Unit{}
    case H.HQ{H.Invalid{_},H.Frac{_,_,_},H.Invalid{_},H.Invalid{_}}: Unit{}
    case H.HQ{H.Invalid{_},H.Frac{_,_,_},H.Invalid{_},H.Frac{_,_,_}}: Unit{}
    case H.HQ{H.Invalid{_},H.Frac{_,_,_},H.Frac{_,_,_},H.Invalid{_}}: Unit{}
    case H.HQ{H.Invalid{_},H.Frac{_,_,_},H.Frac{_,_,_},H.Frac{_,_,_}}: Unit{}
    case H.HQ{H.Frac{_,_,_},H.Invalid{_},H.Invalid{_},H.Invalid{_}}: Unit{}
    case H.HQ{H.Frac{_,_,_},H.Invalid{_},H.Invalid{_},H.Frac{_,_,_}}: Unit{}
    case H.HQ{H.Frac{_,_,_},H.Invalid{_},H.Frac{_,_,_},H.Invalid{_}}: Unit{}
    case H.HQ{H.Frac{_,_,_},H.Invalid{_},H.Frac{_,_,_},H.Frac{_,_,_}}: Unit{}
    case H.HQ{H.Frac{_,_,_},H.Frac{_,_,_},H.Invalid{_},H.Invalid{_}}: Unit{}
    case H.HQ{H.Frac{_,_,_},H.Frac{_,_,_},H.Invalid{_},H.Frac{_,_,_}}: Unit{}
    case H.HQ{H.Frac{_,_,_},H.Frac{_,_,_},H.Frac{_,_,_},H.Invalid{_}}: Unit{}
    case H.HQ{H.Frac{s,w,+a},H.Frac{t,x,+b},H.Frac{u,y,+c},H.Frac{v,z,+d}}:
      (lift_a(s,w,a,b,c,d),(lift_b(t,x,a,b,c,d),(lift_c(u,y,a,b,c,d),lift_d(v,z,a,b,c,d))))

def staged_from_inputs(+s: H.HQ,+k: H.HQ,v: H.HQ,b: H.Rat) -> H.Homogeneous:
  +old = H.lift_coordinates(H.hq_admit(s))
  +key = H.lift_coordinates(H.hq_admit(k))
  raw = H.homogeneous_residual(old,key,H.lift_coordinates(H.hq_admit(v)))
  H.staged_correction(old,key,raw,b)

def write_contract(-s: H.HQ,raw: H.Homogeneous,out: H.CellUpdate) -> Type:
  match out:
    case H.Kept{x}: {x == s : H.HQ}
    case H.Refused{x,_}: {x == s : H.HQ}
    case H.Written{x}: representation(raw,x)

def conserve_write(-s: H.HQ,+raw: H.Homogeneous,out: H.CellUpdate,h: cell_contract(s,H.commit_coordinates(raw),out)) ->
  write_contract(s,raw,out):
  match out:
    case H.Kept{_}: h
    case H.Refused{_,_}: h
    case H.Written{x}:
      %Equal.sym(H.HQ,x,H.commit_coordinates(raw),h) : representation(raw,_)
      committed_coordinates(raw)

law delta_stored_value:
  for +s: H.HQ
  for +k: H.HQ
  for +v: H.HQ
  for +b: H.Rat
  for +auth: Bool
  write_contract(s,staged_from_inputs(s,k,v,b),H.delta(s,k,v,b,auth))

def delta_stored_value(s,k,v,b,auth):
  conserve_write(s,staged_from_inputs(s,k,v,b),H.delta(s,k,v,b,auth),delta_publication(s,k,v,b,auth))

def read_representation(s: H.Homogeneous,k: H.Homogeneous,q: H.HQ) -> Type:
  match s k:
    case H.Numerators{a,d} H.Numerators{b,e}: hq_fraction(H.integer_product(a,b),H.mag_mul(d,e),q)
    case _ _: Unit

def read_conversion(s: H.Homogeneous,k: H.Homogeneous) ->
  read_representation(s,k,H.finish_hq(H.homogeneous_product(s,k))):
  match s k:
    case H.NoCoordinates{_} H.NoCoordinates{_}: Unit{}
    case H.NoCoordinates{_} H.Numerators{_,_}: Unit{}
    case H.Numerators{_,_} H.NoCoordinates{_}: Unit{}
    case H.Numerators{a,d} H.Numerators{b,e}: committed_coordinates(H.Numerators{H.integer_product(a,b),H.mag_mul(d,e)})

law exact_read_value:
  for +s: H.HQ
  for +k: H.HQ
  read_representation(H.lift_coordinates(H.hq_admit(s)),H.lift_coordinates(H.hq_admit(k)),H.read(s,k))

def exact_read_value(s,k):
  read_conversion(H.lift_coordinates(H.hq_admit(s)),H.lift_coordinates(H.hq_admit(k)))

def norm_representation(q: H.Homogeneous,norm: H.Rat) -> Type:
  match q:
    case H.NoCoordinates{_}: Unit
    case H.Numerators{+n,+d}: fraction_agrees(int_value(H.integer_dot(n,n)),H.mag_mul(d,d),norm)

def norm_conversion(+q: H.Homogeneous) -> norm_representation(q,H.limit(H.homogeneous_dot(q,q))):
  match q:
    case H.NoCoordinates{_}: Unit{}
    case H.Numerators{+n,+d}: stored_fraction(H.integer_dot(n,n),H.mag_mul(d,d))

law exact_norm_value:
  for +q: H.HQ
  norm_representation(H.lift_coordinates(H.hq_admit(q)),H.norm_sq(q))

def exact_norm_value(q):
  norm_conversion(H.lift_coordinates(H.hq_admit(q)))

def full_rate_zero(+a: H.Mag,+u: H.Mag,+d: H.Mag,r: H.Q4<H.Difference<Nat>>) ->
  q_equal(z_scale(new_factor(a,u,u,d),r),z_real(z_zero())):
  H.Q4{H.Diff{p,n},H.Diff{q,m},H.Diff{i,j},H.Diff{k,l}} = r
  +square = {H.Diff{Times{Input{10n},Input{10n}},EZero{}} : H.Difference<Exp>}
  c = e_times(e_times(positive_input(8n),square),e_minus(positive_input(9n),positive_input(9n)))
  reflect_quaternion(e_scale(c,unknown_q(0n)),e_real(e_zero()),
    [p,n,q,m,i,j,k,l,magnitude(a),magnitude(u),magnitude(d)],({==},({==},({==},{==}))))

def staged_recall_law(candidate: H.Homogeneous,+s: H.Q4<H.Difference<H.Mag>>,+k: H.Q4<H.Difference<H.Mag>>,
                      r: H.Q4<H.Difference<H.Mag>>,a: H.Mag,+d: H.Mag,f: H.Mag,+u: H.Mag) -> Type:
  match candidate:
    case H.NoCoordinates{_}: Empty
    case H.Numerators{next,_}:
      old = quat_value(H.integer_scale(H.Diff{H.mag_mul(u,H.mag_mul(f,d)),H.End{}},s))
      target = z_add(z_product(old,quat_value(k)),z_scale(old_factor(a,u,d),quat_value(r)))
      q_equal(quat_value(H.integer_product(next,k)),target)

def recall_from_residual(candidate: H.Homogeneous,+s: H.Q4<H.Difference<H.Mag>>,+k: H.Q4<H.Difference<H.Mag>>,
                         +r: H.Q4<H.Difference<H.Mag>>,+a: H.Mag,+d: H.Mag,+f: H.Mag,+u: H.Mag,
                         h: staged_residual_law(candidate,s,k,r,a,d,f,u,u)) -> staged_recall_law(candidate,s,k,r,a,d,f,u):
  match candidate:
    case H.NoCoordinates{_}: h
    case H.Numerators{next,_}:
      old = quat_value(H.integer_scale(H.Diff{H.mag_mul(u,H.mag_mul(f,d)),H.End{}},s))
      +target = z_add(z_product(old,quat_value(k)),z_scale(old_factor(a,u,d),quat_value(r)))
      +answer = quat_value(H.integer_product(next,k))
      zero = q_trans(z_sub(target,answer),z_scale(new_factor(a,u,u,d),quat_value(r)),z_real(z_zero()),
        h,full_rate_zero(a,u,d,quat_value(r)))
      q_sym(target,answer,q_difference_zero(target,answer,zero))

law rational_staged_recall:
  for +s: H.Q4<H.Difference<H.Mag>>
  for +k: H.Q4<H.Difference<H.Mag>>
  for +r: H.Q4<H.Difference<H.Mag>>
  for +a: H.Mag
  for +d: H.Mag
  for +f: H.Mag
  for unit: integer_equal(int_value(H.integer_dot(k,k)),squared_den(d))
  staged_recall_law(H.staged_correction(H.Numerators{s,a},H.Numerators{k,d},H.Numerators{r,f},H.rat_one()),s,k,r,a,d,f,H.one_mag())

def rational_staged_recall(s,k,r,a,d,f,unit):
  +one = H.one_mag()
  c = H.staged_correction(H.Numerators{s,a},H.Numerators{k,d},H.Numerators{r,f},H.rat_one())
  recall_from_residual(c,s,k,r,a,d,f,one,rational_staged_residual(s,k,r,a,d,f,one,one,unit))

def joint_boundary(a: Maybe<&2,H.Cut>,b: Maybe<&2,H.Cut>,mapped: Maybe<&2,H.Cut>,+p: H.HQ,+q: H.HQ,
   hp: {H.failure(p) == a : Maybe<&2,H.Cut>},hq: {H.failure(q) == b : Maybe<&2,H.Cut>}) ->
  {H.failure(H.frame_operand(True{},H.admit_frame_products(H.first_cut(a,H.first_cut(b,mapped)),p,q))) ==
   H.failure(H.frame_operand(False{},H.admit_frame_products(H.first_cut(a,H.first_cut(b,mapped)),p,q))) : Maybe<&2,H.Cut>}:
  match a b mapped:
    case Some{_} _ _: {==}
    case None{} Some{_} _: {==}
    case None{} None{} Some{_}: {==}
    case None{} None{} None{}: Equal.trans(Maybe<&2,H.Cut>,H.failure(p),None{},H.failure(q),hp,Equal.sym(Maybe<&2,H.Cut>,H.failure(q),None{},hq))

def paired_frame_boundary(+r: H.HQ,+p: H.HQ,+q: H.HQ) ->
  {H.failure(H.mul_in_frame(r,p,q)) == H.failure(H.rotated_mul(r,p,q)) : Maybe<&2,H.Cut>}:
  +a = H.mul(p,q)
  +b = H.mul(H.rotate_frame(r,p),H.rotate_frame(r,q))
  joint_boundary(H.failure(a),H.failure(b),H.failure(H.rotate_frame(r,a)),a,b,{==},{==})

def power_mag(bits: Nat) -> H.Mag:
  match bits:
    case 0n: H.one_mag()
    case 1n+p: H.Bit{False{},power_mag(p)}

def fifth(n: U32) -> H.Rat:
  H.rat_from_parts(False{},H.mag_word(32n,n),H.mag_word(32n,5))

def audit_frame() -> H.HQ:
  H.HQ{fifth(3),H.rat_zero(),H.rat_zero(),fifth(4)}

def audit_vector() -> H.HQ:
  H.HQ{H.rat_zero(),H.Frac{False{},power_mag(250n),H.one_mag()},H.rat_zero(),H.rat_zero()}

def frame_limb_boundary() ->
  {H.paired_mul(audit_frame(),H.HQ{H.rat_from_int(False{},4),H.rat_zero(),H.rat_zero(),H.rat_zero()},audit_vector()) ==
   Fail{H.Overflow{}} : Result<&2,&2,H.Cut,H.FrameProducts>}:
  {==}

def frame_inputs_fit() ->
  {H.failure(H.mul(H.HQ{H.rat_from_int(False{},4),H.rat_zero(),H.rat_zero(),H.rat_zero()},audit_vector())) == None{} : Maybe<&2,H.Cut>} &
  ({H.failure(H.rotate_frame(audit_frame(),audit_vector())) == None{} : Maybe<&2,H.Cut>} &
    ({H.failure(H.rotate_frame(audit_frame(),H.HQ{H.rat_from_int(False{},4),H.rat_zero(),H.rat_zero(),H.rat_zero()})) == None{} : Maybe<&2,H.Cut>} &
      {H.failure(H.mul(H.rotate_frame(audit_frame(),H.HQ{H.rat_from_int(False{},4),H.rat_zero(),H.rat_zero(),H.rat_zero()}),
        H.rotate_frame(audit_frame(),audit_vector()))) == Some{H.Overflow{}} : Maybe<&2,H.Cut>})):
  ({==},({==},({==},{==})))

# A canonical stored coordinate x/m is lifted by multiplying x and m by
# exactly the same three other denominators. This transports the reduction
# certificate from the staged numerator to the numerator used on a later read.
def signed_multiple(+s: Bool,+n: Nat,+a: Nat,+b: Nat) ->
  integer_equal(z_times(oriented(s,Nat.mul(n,a)),H.Diff{b,0n}),
                z_times(H.Diff{a,0n},oriented(s,Nat.mul(n,b)))):
  match s:
    case False{}:
      reflect_integer(e_times(H.Diff{Times{Input{0n},Input{1n}},EZero{}},positive_input(2n)),
        e_times(positive_input(1n),H.Diff{Times{Input{0n},Input{2n}},EZero{}}),[n,a,b],{==})
    case True{}:
      reflect_integer(e_times(H.Diff{EZero{},Times{Input{0n},Input{1n}}},positive_input(2n)),
        e_times(positive_input(1n),H.Diff{EZero{},Times{Input{0n},Input{2n}}}),[n,a,b],{==})

def scale_order(+x: H.Difference<Nat>,+a: Nat,+b: Nat) ->
  integer_equal(z_times(H.Diff{Nat.mul(a,b),0n},x),z_times(z_times(x,H.Diff{a,0n}),H.Diff{b,0n})):
  H.Diff{xp,xn} = x
  reflect_integer(e_times(H.Diff{Times{Input{2n},Input{3n}},EZero{}},unknown(0n)),
    e_times(e_times(unknown(0n),positive_input(2n)),positive_input(3n)),[xp,xn,a,b],{==})

def lift_stored_scalar(+x: H.Difference<Nat>,+den: H.Mag,+sign: Bool,+n: H.Mag,+d: H.Mag,
                       +other: Nat,+lifted: H.Mag,+common: H.Mag,
  raw: fraction_agrees(x,den,H.Frac{sign,n,d}),
  lm: {magnitude(lifted) == Nat.mul(magnitude(n),other) : Nat},
  ld: {magnitude(common) == Nat.mul(magnitude(d),other) : Nat}) ->
  integer_equal(z_times(positive_mag(common),x),z_times(positive_mag(den),int_value(H.mag_difference(sign,lifted)))):
  +a = magnitude(den)
  +b = magnitude(d)
  +v = magnitude(n)
  +k = {H.Diff{other,0n} : H.Difference<Nat>}
  +prev = z_times(x,positive_mag(d))
  +value = oriented(sign,Nat.mul(v,a))
  %Equal.sym(H.Difference<Nat>,int_value(H.mag_difference(sign,lifted)),oriented(sign,magnitude(lifted)),polarity(sign,lifted)) :
    integer_equal(z_times(positive_mag(common),x),z_times(positive_mag(den),_))
  %backwards(magnitude(lifted),Nat.mul(v,other),lm) :
    integer_equal(z_times(positive_mag(common),x),z_times(positive_mag(den),oriented(sign,_)))
  %backwards(magnitude(common),Nat.mul(b,other),ld) :
    integer_equal(z_times(H.Diff{_,0n},x),z_times(positive_mag(den),oriented(sign,Nat.mul(v,other))))
  +start = z_times(H.Diff{Nat.mul(b,other),0n},x)
  +goal = z_times(positive_mag(den),oriented(sign,Nat.mul(v,other)))
  integer_trans(start,z_times(prev,k),goal,scale_order(x,b,other),
    integer_trans(z_times(prev,k),z_times(value,k),goal,times_cong(prev,value,k,k,raw,integer_refl(k)),
      signed_multiple(sign,v,a,other)))

def three_factors(+n: H.Mag,+a: H.Mag,+b: H.Mag,+c: H.Mag) ->
  {magnitude(H.mag_mul(H.mag_mul(n,a),H.mag_mul(b,c))) ==
   Nat.mul(magnitude(n),Nat.mul(magnitude(a),Nat.mul(magnitude(b),magnitude(c)))) : Nat}:
  Equal.trans(Nat,magnitude(H.mag_mul(H.mag_mul(n,a),H.mag_mul(b,c))),
    Nat.mul(Nat.mul(magnitude(n),magnitude(a)),Nat.mul(magnitude(b),magnitude(c))),
    Nat.mul(magnitude(n),Nat.mul(magnitude(a),Nat.mul(magnitude(b),magnitude(c)))),
    balanced_product(n,a,b,c),times_assoc(magnitude(n),magnitude(a),Nat.mul(magnitude(b),magnitude(c))))

def common_factor_b(+a: H.Mag,+b: H.Mag,+c: H.Mag,+d: H.Mag) ->
  {magnitude(H.mag_mul(H.mag_mul(a,b),H.mag_mul(c,d))) ==
   Nat.mul(magnitude(b),Nat.mul(magnitude(a),Nat.mul(magnitude(c),magnitude(d)))) : Nat}:
  %backwards(magnitude(H.mag_mul(H.mag_mul(a,b),H.mag_mul(c,d))),
    Nat.mul(magnitude(a),Nat.mul(magnitude(b),Nat.mul(magnitude(c),magnitude(d)))),three_factors(a,b,c,d)) :
    {_ == Nat.mul(magnitude(b),Nat.mul(magnitude(a),Nat.mul(magnitude(c),magnitude(d)))) : Nat}
  times_swap(magnitude(a),magnitude(b),Nat.mul(magnitude(c),magnitude(d)))

def common_factor_c(+a: H.Mag,+b: H.Mag,+c: H.Mag,+d: H.Mag) ->
  {magnitude(H.mag_mul(H.mag_mul(a,b),H.mag_mul(c,d))) ==
   Nat.mul(magnitude(c),Nat.mul(magnitude(d),Nat.mul(magnitude(a),magnitude(b)))) : Nat}:
  %backwards(magnitude(H.mag_mul(H.mag_mul(a,b),H.mag_mul(c,d))),
    Nat.mul(Nat.mul(magnitude(a),magnitude(b)),Nat.mul(magnitude(c),magnitude(d))),balanced_product(a,b,c,d)) :
    {_ == Nat.mul(magnitude(c),Nat.mul(magnitude(d),Nat.mul(magnitude(a),magnitude(b)))) : Nat}
  reflect(Times{Times{Input{0n},Input{1n}},Times{Input{2n},Input{3n}}},
    Times{Input{2n},Times{Input{3n},Times{Input{0n},Input{1n}}}},[magnitude(a),magnitude(b),magnitude(c),magnitude(d)],{==})

def common_factor_d(+a: H.Mag,+b: H.Mag,+c: H.Mag,+d: H.Mag) ->
  {magnitude(H.mag_mul(H.mag_mul(a,b),H.mag_mul(c,d))) ==
   Nat.mul(magnitude(d),Nat.mul(magnitude(c),Nat.mul(magnitude(a),magnitude(b)))) : Nat}:
  %backwards(magnitude(H.mag_mul(H.mag_mul(a,b),H.mag_mul(c,d))),
    Nat.mul(magnitude(c),Nat.mul(magnitude(d),Nat.mul(magnitude(a),magnitude(b)))),common_factor_c(a,b,c,d)) :
    {_ == Nat.mul(magnitude(d),Nat.mul(magnitude(c),Nat.mul(magnitude(a),magnitude(b)))) : Nat}
  times_swap(magnitude(c),magnitude(d),Nat.mul(magnitude(a),magnitude(b)))

def lifted_agreement(raw: H.Homogeneous,actual: H.Homogeneous) -> Type:
  match raw actual:
    case H.Numerators{n,d} H.Numerators{m,e}:
      q_equal(z_scale(positive_mag(e),quat_value(n)),z_scale(positive_mag(d),quat_value(m)))
    case _ _: Unit

def relift_representation(raw: H.Homogeneous,out: H.HQ,proof: representation(raw,out)) ->
  lifted_agreement(raw,H.lift_coordinates(out)):
  match raw out:
    case H.NoCoordinates{_} _: Unit{}
    case H.Numerators{_,_} H.HQ{H.Invalid{_},H.Invalid{_},H.Invalid{_},H.Invalid{_}}: Unit{}
    case H.Numerators{_,_} H.HQ{H.Invalid{_},H.Invalid{_},H.Invalid{_},H.Frac{_,_,_}}: Unit{}
    case H.Numerators{_,_} H.HQ{H.Invalid{_},H.Invalid{_},H.Frac{_,_,_},H.Invalid{_}}: Unit{}
    case H.Numerators{_,_} H.HQ{H.Invalid{_},H.Invalid{_},H.Frac{_,_,_},H.Frac{_,_,_}}: Unit{}
    case H.Numerators{_,_} H.HQ{H.Invalid{_},H.Frac{_,_,_},H.Invalid{_},H.Invalid{_}}: Unit{}
    case H.Numerators{_,_} H.HQ{H.Invalid{_},H.Frac{_,_,_},H.Invalid{_},H.Frac{_,_,_}}: Unit{}
    case H.Numerators{_,_} H.HQ{H.Invalid{_},H.Frac{_,_,_},H.Frac{_,_,_},H.Invalid{_}}: Unit{}
    case H.Numerators{_,_} H.HQ{H.Invalid{_},H.Frac{_,_,_},H.Frac{_,_,_},H.Frac{_,_,_}}: Unit{}
    case H.Numerators{_,_} H.HQ{H.Frac{_,_,_},H.Invalid{_},H.Invalid{_},H.Invalid{_}}: Unit{}
    case H.Numerators{_,_} H.HQ{H.Frac{_,_,_},H.Invalid{_},H.Invalid{_},H.Frac{_,_,_}}: Unit{}
    case H.Numerators{_,_} H.HQ{H.Frac{_,_,_},H.Invalid{_},H.Frac{_,_,_},H.Invalid{_}}: Unit{}
    case H.Numerators{_,_} H.HQ{H.Frac{_,_,_},H.Invalid{_},H.Frac{_,_,_},H.Frac{_,_,_}}: Unit{}
    case H.Numerators{_,_} H.HQ{H.Frac{_,_,_},H.Frac{_,_,_},H.Invalid{_},H.Invalid{_}}: Unit{}
    case H.Numerators{_,_} H.HQ{H.Frac{_,_,_},H.Frac{_,_,_},H.Invalid{_},H.Frac{_,_,_}}: Unit{}
    case H.Numerators{_,_} H.HQ{H.Frac{_,_,_},H.Frac{_,_,_},H.Frac{_,_,_},H.Invalid{_}}: Unit{}
    case H.Numerators{H.Q4{i,j,k,l},+den} H.HQ{H.Frac{s,+w,+a},H.Frac{t,+x,+b},H.Frac{u,+y,+c},H.Frac{v,+z,+d}}:
      (pw,(px,(py,pz))) = proof
      +lo = H.mag_mul(a,b)
      +hi = H.mag_mul(c,d)
      +common = H.mag_mul(lo,hi)
      ww = lift_stored_scalar(int_value(i),den,s,w,a,Nat.mul(magnitude(b),Nat.mul(magnitude(c),magnitude(d))),
        H.mag_mul(H.mag_mul(w,b),hi),common,pw,three_factors(w,b,c,d),three_factors(a,b,c,d))
      xx = lift_stored_scalar(int_value(j),den,t,x,b,Nat.mul(magnitude(a),Nat.mul(magnitude(c),magnitude(d))),
        H.mag_mul(H.mag_mul(x,a),hi),common,px,three_factors(x,a,c,d),common_factor_b(a,b,c,d))
      yy = lift_stored_scalar(int_value(k),den,u,y,c,Nat.mul(magnitude(d),Nat.mul(magnitude(a),magnitude(b))),
        H.mag_mul(H.mag_mul(y,d),lo),common,py,three_factors(y,d,a,b),common_factor_c(a,b,c,d))
      zz = lift_stored_scalar(int_value(l),den,v,z,d,Nat.mul(magnitude(c),Nat.mul(magnitude(a),magnitude(b))),
        H.mag_mul(H.mag_mul(z,c),lo),common,pz,three_factors(z,c,a,b),common_factor_d(a,b,c,d))
      (ww,(xx,(yy,zz)))

def raw_product(p: H.Homogeneous,q: H.Homogeneous) -> H.Homogeneous:
  match p q:
    case H.NoCoordinates{c} _: H.NoCoordinates{c}
    case _ H.NoCoordinates{c}: H.NoCoordinates{c}
    case H.Numerators{a,d} H.Numerators{b,e}: H.Numerators{H.integer_product(a,b),H.mag_mul(d,e)}

def scale_left_product(+a: H.Q4<H.Difference<Nat>>,+b: H.Q4<H.Difference<Nat>>,+s: Nat) ->
  q_equal(z_scale(H.Diff{s,0n},z_product(a,b)),z_product(z_scale(H.Diff{s,0n},a),b)):
  H.Q4{H.Diff{aw,an},H.Diff{ax,am},H.Diff{ay,al},H.Diff{az,ak}} = a
  H.Q4{H.Diff{bw,bn},H.Diff{bx,bm},H.Diff{by,bl},H.Diff{bz,bk}} = b
  +x = unknown_q(0n)
  +y = unknown_q(8n)
  +c = positive_input(16n)
  reflect_quaternion(e_scale(c,e_product(x,y)),e_product(e_scale(c,x),y),
    [aw,an,ax,am,ay,al,az,ak,bw,bn,bx,bm,by,bl,bz,bk,s],({==},({==},({==},{==}))))

def compose_scales(+a: Nat,+b: Nat,+x: H.Q4<H.Difference<Nat>>) ->
  q_equal(z_scale(H.Diff{Nat.mul(a,b),0n},x),z_scale(H.Diff{b,0n},z_scale(H.Diff{a,0n},x))):
  H.Q4{H.Diff{w,n},H.Diff{i,m},H.Diff{j,l},H.Diff{k,h}} = x
  +q = unknown_q(0n)
  reflect_quaternion(e_scale(H.Diff{Times{Input{8n},Input{9n}},EZero{}},q),
    e_scale(positive_input(9n),e_scale(positive_input(8n),q)),[w,n,i,m,j,l,k,h,a,b],({==},({==},({==},{==}))))

def product_agrees(+a: H.Q4<H.Difference<Nat>>,+b: H.Q4<H.Difference<Nat>>,+key: H.Q4<H.Difference<Nat>>,+da: Nat,+db: Nat,+dk: Nat,
  same: q_equal(z_scale(H.Diff{db,0n},a),z_scale(H.Diff{da,0n},b))) ->
  q_equal(z_scale(H.Diff{Nat.mul(db,dk),0n},z_product(a,key)),z_scale(H.Diff{Nat.mul(da,dk),0n},z_product(b,key))):
  +ak = z_product(a,key)
  +bk = z_product(b,key)
  +lhs = z_scale(H.Diff{db,0n},ak)
  +rhs = z_scale(H.Diff{da,0n},bk)
  +inside_a = z_scale(H.Diff{db,0n},a)
  +inside_b = z_scale(H.Diff{da,0n},b)
  left = scale_left_product(a,key,db)
  mid = on_right(inside_a,inside_b,key,same)
  right = scale_left_product(b,key,da)
  h = q_trans(lhs,z_product(inside_a,key),rhs,left,
    q_trans(z_product(inside_a,key),z_product(inside_b,key),rhs,mid,q_sym(rhs,z_product(inside_b,key),right)))
  +l = z_scale(H.Diff{Nat.mul(db,dk),0n},ak)
  +r = z_scale(H.Diff{Nat.mul(da,dk),0n},bk)
  +k = {H.Diff{dk,0n} : H.Difference<Nat>}
  q_trans(l,z_scale(k,lhs),r,compose_scales(db,dk,ak),q_trans(z_scale(k,lhs),z_scale(k,rhs),r,
    scale_values(k,lhs,rhs,h),q_sym(r,z_scale(k,rhs),compose_scales(da,dk,bk))))

def product_transport(+a: H.Homogeneous,+b: H.Homogeneous,+key: H.Homogeneous,same: lifted_agreement(a,b)) ->
  lifted_agreement(raw_product(a,key),raw_product(b,key)):
  match a b key:
    case H.NoCoordinates{_} H.NoCoordinates{_} H.NoCoordinates{_}: Unit{}
    case H.NoCoordinates{_} H.Numerators{_,_} H.NoCoordinates{_}: Unit{}
    case H.Numerators{_,_} H.NoCoordinates{_} H.NoCoordinates{_}: Unit{}
    case H.Numerators{_,_} H.Numerators{_,_} H.NoCoordinates{_}: Unit{}
    case H.NoCoordinates{_} H.NoCoordinates{_} H.Numerators{_,_}: Unit{}
    case H.NoCoordinates{_} H.Numerators{_,_} H.Numerators{_,_}: Unit{}
    case H.Numerators{_,_} H.NoCoordinates{_} H.Numerators{_,_}: Unit{}
    case H.Numerators{+x,+d} H.Numerators{+y,+e} H.Numerators{+k,+f}:
      +xk = z_product(quat_value(x),quat_value(k))
      +yk = z_product(quat_value(y),quat_value(k))
      %Equal.sym(H.Q4<H.Difference<Nat>>,quat_value(H.integer_product(x,k)),xk,product_denotation(x,k)) :
        q_equal(z_scale(positive_mag(H.mag_mul(e,f)),_),z_scale(positive_mag(H.mag_mul(d,f)),quat_value(H.integer_product(y,k))))
      %Equal.sym(H.Q4<H.Difference<Nat>>,quat_value(H.integer_product(y,k)),yk,product_denotation(y,k)) :
        q_equal(z_scale(positive_mag(H.mag_mul(e,f)),xk),z_scale(positive_mag(H.mag_mul(d,f)),_))
      %backwards(magnitude(H.mag_mul(e,f)),Nat.mul(magnitude(e),magnitude(f)),mag_product_value(e,f)) :
        q_equal(z_scale(H.Diff{_,0n},xk),z_scale(positive_mag(H.mag_mul(d,f)),yk))
      %backwards(magnitude(H.mag_mul(d,f)),Nat.mul(magnitude(d),magnitude(f)),mag_product_value(d,f)) :
        q_equal(z_scale(H.Diff{Nat.mul(magnitude(e),magnitude(f)),0n},xk),z_scale(H.Diff{_,0n},yk))
      product_agrees(quat_value(x),quat_value(y),quat_value(k),magnitude(d),magnitude(e),magnitude(f),same)

def written_binding(-old: H.HQ,+raw: H.Homogeneous,+k: H.HQ,out: H.CellUpdate) -> Type:
  match out:
    case H.Kept{s}: {s == old : H.HQ}
    case H.Refused{s,_}: {s == old : H.HQ}
    case H.Written{+s}:
      +key = H.lift_coordinates(H.hq_admit(k))
      lifted_agreement(raw_product(raw,key),raw_product(H.lift_coordinates(s),key)) &
        read_representation(H.lift_coordinates(H.hq_admit(s)),key,H.read(s,k))

def written_conversion(-old: H.HQ,+raw: H.Homogeneous,+k: H.HQ,out: H.CellUpdate,h: write_contract(old,raw,out)) ->
  written_binding(old,raw,k,out):
  match out:
    case H.Kept{_}: h
    case H.Refused{_,_}: h
    case H.Written{+s}:
      (product_transport(raw,H.lift_coordinates(s),H.lift_coordinates(H.hq_admit(k)),relift_representation(raw,s,h)),
       exact_read_value(s,k))

def public_written_binding(+s: H.HQ,+k: H.HQ,+v: H.HQ,+b: H.Rat,+auth: Bool) ->
  written_binding(s,staged_from_inputs(s,k,v,b),k,H.delta(s,k,v,b,auth)):
  written_conversion(s,staged_from_inputs(s,k,v,b),k,H.delta(s,k,v,b,auth),delta_stored_value(s,k,v,b,auth))

def scaled_magnitude(+c: H.Mag,+q: H.Q4<H.Difference<H.Mag>>) ->
  {quat_value(H.integer_scale(H.Diff{c,H.End{}},q)) == z_scale(positive_mag(c),quat_value(q)) : H.Q4<H.Difference<Nat>>}:
  scale_denotation(H.Diff{c,H.End{}},q)

def prepared_residual(+s: H.Q4<H.Difference<H.Mag>>,+k: H.Q4<H.Difference<H.Mag>>,+v: H.Q4<H.Difference<H.Mag>>,
                      +a: H.Mag,+d: H.Mag,+c: H.Mag) -> H.Q4<H.Difference<H.Mag>>:
  H.integer_residual(H.integer_scale(H.Diff{c,H.End{}},s),k,H.integer_scale(H.Diff{H.mag_mul(a,d),H.End{}},v))

def prepared_value(+s: H.Q4<H.Difference<H.Mag>>,+k: H.Q4<H.Difference<H.Mag>>,+v: H.Q4<H.Difference<H.Mag>>,
                   +a: H.Mag,+d: H.Mag,+c: H.Mag) ->
  {quat_value(prepared_residual(s,k,v,a,d,c)) ==
   z_sub(z_scale(H.Diff{Nat.mul(magnitude(a),magnitude(d)),0n},quat_value(v)),
     z_product(z_scale(positive_mag(c),quat_value(s)),quat_value(k))) : H.Q4<H.Difference<Nat>>}:
  +ad = H.mag_mul(a,d)
  +cs = H.integer_scale(H.Diff{c,H.End{}},s)
  +adv = H.integer_scale(H.Diff{ad,H.End{}},v)
  +rhs = z_sub(z_scale(H.Diff{Nat.mul(magnitude(a),magnitude(d)),0n},quat_value(v)),z_product(z_scale(positive_mag(c),quat_value(s)),quat_value(k)))
  %Equal.sym(H.Q4<H.Difference<Nat>>,quat_value(prepared_residual(s,k,v,a,d,c)),z_sub(quat_value(adv),z_product(quat_value(cs),quat_value(k))),
    residual_denotation(cs,k,adv)) : {_ == rhs : H.Q4<H.Difference<Nat>>}
  %Equal.sym(H.Q4<H.Difference<Nat>>,quat_value(adv),z_scale(positive_mag(ad),quat_value(v)),scaled_magnitude(ad,v)) :
    {z_sub(_,z_product(quat_value(cs),quat_value(k))) == rhs : H.Q4<H.Difference<Nat>>}
  %Equal.sym(H.Q4<H.Difference<Nat>>,quat_value(cs),z_scale(positive_mag(c),quat_value(s)),scaled_magnitude(c,s)) :
    {z_sub(z_scale(positive_mag(ad),quat_value(v)),z_product(_,quat_value(k))) == rhs : H.Q4<H.Difference<Nat>>}
  %backwards(magnitude(ad),Nat.mul(magnitude(a),magnitude(d)),mag_product_value(a,d)) :
    {z_sub(z_scale(H.Diff{_,0n},quat_value(v)),z_product(z_scale(positive_mag(c),quat_value(s)),quat_value(k))) == rhs : H.Q4<H.Difference<Nat>>}
  {==}

def staging_weight(a: H.Mag,+d: H.Mag,c: H.Mag,u: H.Mag) -> H.Mag:
  H.mag_mul(u,H.mag_mul(H.mag_mul(H.mag_mul(a,d),c),d))

def stage_weight_nat(+a: Nat,+d: Nat,+c: Nat,u: Nat) -> Nat:
  Nat.mul(u,Nat.mul(Nat.mul(Nat.mul(a,d),c),d))

def stage_weight_value(+a: H.Mag,+d: H.Mag,+c: H.Mag,+u: H.Mag) ->
  {magnitude(staging_weight(a,d,c,u)) == stage_weight_nat(magnitude(a),magnitude(d),magnitude(c),magnitude(u)) : Nat}:
  +ad = H.mag_mul(a,d)
  +f = H.mag_mul(ad,c)
  +fd = H.mag_mul(f,d)
  +want = stage_weight_nat(magnitude(a),magnitude(d),magnitude(c),magnitude(u))
  %backwards(magnitude(H.mag_mul(u,fd)),Nat.mul(magnitude(u),magnitude(fd)),mag_product_value(u,fd)) : {_ == want : Nat}
  %backwards(magnitude(fd),Nat.mul(magnitude(f),magnitude(d)),mag_product_value(f,d)) : {Nat.mul(magnitude(u),_) == want : Nat}
  %backwards(magnitude(f),Nat.mul(magnitude(ad),magnitude(c)),mag_product_value(ad,c)) : {Nat.mul(magnitude(u),Nat.mul(_,magnitude(d))) == want : Nat}
  %backwards(magnitude(ad),Nat.mul(magnitude(a),magnitude(d)),mag_product_value(a,d)) :
    {Nat.mul(magnitude(u),Nat.mul(Nat.mul(_,magnitude(c)),magnitude(d))) == want : Nat}
  {==}

def stage_read_den(+a: H.Mag,+d: H.Mag,c: H.Mag,u: H.Mag) -> H.Mag:
  H.mag_mul(H.mag_mul(a,staging_weight(a,d,c,u)),d)

def stage_read_den_value(+a: H.Mag,+d: H.Mag,+c: H.Mag,+u: H.Mag) ->
  {magnitude(stage_read_den(a,d,c,u)) ==
   Nat.mul(Nat.mul(magnitude(a),stage_weight_nat(magnitude(a),magnitude(d),magnitude(c),magnitude(u))),magnitude(d)) : Nat}:
  +w = staging_weight(a,d,c,u)
  +aw = H.mag_mul(a,w)
  +want = Nat.mul(Nat.mul(magnitude(a),stage_weight_nat(magnitude(a),magnitude(d),magnitude(c),magnitude(u))),magnitude(d))
  %backwards(magnitude(H.mag_mul(aw,d)),Nat.mul(magnitude(aw),magnitude(d)),mag_product_value(aw,d)) : {_ == want : Nat}
  %backwards(magnitude(aw),Nat.mul(magnitude(a),magnitude(w)),mag_product_value(a,w)) : {Nat.mul(_,magnitude(d)) == want : Nat}
  %backwards(magnitude(w),stage_weight_nat(magnitude(a),magnitude(d),magnitude(c),magnitude(u)),stage_weight_value(a,d,c,u)) :
    {Nat.mul(Nat.mul(magnitude(a),_),magnitude(d)) == want : Nat}
  {==}

def aligned_target(+s: H.Q4<H.Difference<Nat>>,+k: H.Q4<H.Difference<Nat>>,+v: H.Q4<H.Difference<Nat>>,
                   +a: Nat,+d: Nat,+c: Nat,+u: Nat) ->
  q_equal(z_scale(H.Diff{c,0n},z_add(z_product(z_scale(H.Diff{stage_weight_nat(a,d,c,u),0n},s),k),
    z_scale(H.Diff{Nat.mul(a,Nat.mul(u,Nat.mul(d,d))),0n},
      z_sub(z_scale(H.Diff{Nat.mul(a,d),0n},v),z_product(z_scale(H.Diff{c,0n},s),k))))),
    z_scale(H.Diff{Nat.mul(Nat.mul(a,stage_weight_nat(a,d,c,u)),d),0n},v)):
  H.Q4{H.Diff{s0p,s0n},H.Diff{s1p,s1n},H.Diff{s2p,s2n},H.Diff{s3p,s3n}} = s
  H.Q4{H.Diff{k0p,k0n},H.Diff{k1p,k1n},H.Diff{k2p,k2n},H.Diff{k3p,k3n}} = k
  H.Q4{H.Diff{v0p,v0n},H.Diff{v1p,v1n},H.Diff{v2p,v2n},H.Diff{v3p,v3n}} = v
  +old = unknown_q(0n)
  +key = unknown_q(8n)
  +target = unknown_q(16n)
  +ad = {Times{Input{24n},Input{25n}} : Exp}
  +w = {Times{Input{27n},Times{Times{ad,Input{26n}},Input{25n}}} : Exp}
  +factor = {Times{Input{24n},Times{Input{27n},Times{Input{25n},Input{25n}}}} : Exp}
  +r = e_sub(e_scale(H.Diff{ad,EZero{}},target),e_product(e_scale(positive_input(26n),old),key))
  reflect_quaternion(e_scale(positive_input(26n),e_add(e_product(e_scale(H.Diff{w,EZero{}},old),key),e_scale(H.Diff{factor,EZero{}},r))),
    e_scale(H.Diff{Times{Times{Input{24n},w},Input{25n}},EZero{}},target),
    [s0p,s0n,s1p,s1n,s2p,s2n,s3p,s3n,k0p,k0n,k1p,k1n,k2p,k2n,k3p,k3n,v0p,v0n,v1p,v1n,v2p,v2n,v3p,v3n,a,d,c,u],({==},({==},({==},{==}))))

def target_before_reduction(+s: H.Q4<H.Difference<H.Mag>>,+k: H.Q4<H.Difference<H.Mag>>,+v: H.Q4<H.Difference<H.Mag>>,
  +a: H.Mag,+d: H.Mag,+c: H.Mag,+u: H.Mag) -> H.Q4<H.Difference<Nat>>:
  old = H.integer_scale(H.Diff{staging_weight(a,d,c,u),H.End{}},s)
  z_add(z_product(quat_value(old),quat_value(k)),z_scale(old_factor(a,u,d),quat_value(prepared_residual(s,k,v,a,d,c))))

def align_reduced_target(+s: H.Q4<H.Difference<H.Mag>>,+k: H.Q4<H.Difference<H.Mag>>,+v: H.Q4<H.Difference<H.Mag>>,
  +a: H.Mag,+d: H.Mag,+c: H.Mag,+u: H.Mag) ->
  q_equal(z_scale(positive_mag(c),target_before_reduction(s,k,v,a,d,c,u)),
          z_scale(positive_mag(stage_read_den(a,d,c,u)),quat_value(v))):
  +w = staging_weight(a,d,c,u)
  +wn = stage_weight_nat(magnitude(a),magnitude(d),magnitude(c),magnitude(u))
  +sv = quat_value(s)
  +kv = quat_value(k)
  +vv = quat_value(v)
  +old = H.integer_scale(H.Diff{w,H.End{}},s)
  +res = quat_value(prepared_residual(s,k,v,a,d,c))
  +aligned = z_sub(z_scale(H.Diff{Nat.mul(magnitude(a),magnitude(d)),0n},vv),z_product(z_scale(positive_mag(c),sv),kv))
  +factor = old_factor(a,u,d)
  +read_den = stage_read_den(a,d,c,u)
  +goal = z_scale(positive_mag(read_den),vv)
  %Equal.sym(H.Q4<H.Difference<Nat>>,quat_value(old),z_scale(positive_mag(w),sv),scaled_magnitude(w,s)) :
    q_equal(z_scale(positive_mag(c),z_add(z_product(_,kv),z_scale(factor,res))),goal)
  %Equal.sym(H.Q4<H.Difference<Nat>>,res,aligned,prepared_value(s,k,v,a,d,c)) :
    q_equal(z_scale(positive_mag(c),z_add(z_product(z_scale(positive_mag(w),sv),kv),z_scale(factor,_))),goal)
  %backwards(magnitude(w),wn,stage_weight_value(a,d,c,u)) :
    q_equal(z_scale(positive_mag(c),z_add(z_product(z_scale(H.Diff{_,0n},sv),kv),z_scale(factor,aligned))),goal)
  %backwards(magnitude(read_den),Nat.mul(Nat.mul(magnitude(a),wn),magnitude(d)),stage_read_den_value(a,d,c,u)) :
    q_equal(z_scale(positive_mag(c),z_add(z_product(z_scale(H.Diff{wn,0n},sv),kv),z_scale(factor,aligned))),z_scale(H.Diff{_,0n},vv))
  aligned_target(sv,kv,vv,magnitude(a),magnitude(d),magnitude(c),magnitude(u))

def full_rate_candidate(+s: H.Homogeneous,+k: H.Homogeneous,+v: H.Homogeneous) -> H.Homogeneous:
  H.staged_correction(s,k,H.homogeneous_residual(s,k,v),H.rat_one())

def staged_target_recall(+s: H.Q4<H.Difference<H.Mag>>,+k: H.Q4<H.Difference<H.Mag>>,+v: H.Q4<H.Difference<H.Mag>>,
  +a: H.Mag,+d: H.Mag,+c: H.Mag,unit: integer_equal(int_value(H.integer_dot(k,k)),squared_den(d))) ->
  lifted_agreement(raw_product(full_rate_candidate(H.Numerators{s,a},H.Numerators{k,d},H.Numerators{v,c}),H.Numerators{k,d}),H.Numerators{v,c}):
  +one = H.one_mag()
  +res = prepared_residual(s,k,v,a,d,c)
  +f = H.mag_mul(H.mag_mul(a,d),c)
  +old = H.integer_scale(H.Diff{staging_weight(a,d,c,one),H.End{}},s)
  +new = H.integer_correction(old,k,res,H.mag_difference(False{},H.mag_mul(one,a)))
  +answer = quat_value(H.integer_product(new,k))
  +target = target_before_reduction(s,k,v,a,d,c,one)
  +factor = positive_mag(c)
  h = rational_staged_recall(s,k,res,a,d,f,unit)
  q_trans(z_scale(factor,answer),z_scale(factor,target),z_scale(positive_mag(stage_read_den(a,d,c,one)),quat_value(v)),
    scale_values(factor,answer,target,h),align_reduced_target(s,k,v,a,d,c,one))

def positive(n: Nat) -> Data:
  match n:
    case 0n: Empty
    case 1n+_: Unit

def zero_succ_empty(n: Nat,h: {0n == 1n+n : Nat}) -> Empty:
  %Equal.sym(Nat,0n,1n+n,h) : positive(_)
  Unit{}

def cancel_times(a: Nat,b: Nat,+k: Nat,h: {Nat.mul(a,1n+k) == Nat.mul(b,1n+k) : Nat}) -> {a == b : Nat}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n++p: Empty.absurd({0n == 1n+p : Nat},zero_succ_empty(Nat.add(k,Nat.mul(p,1n+k)),h))
    case 1n++p 0n: Empty.absurd({1n+p == 0n : Nat},zero_succ_empty(Nat.add(k,Nat.mul(p,1n+k)),Equal.sym(Nat,1n+Nat.add(k,Nat.mul(p,1n+k)),0n,h)))
    case 1n++p 1n++q:
      Equal.cong(Nat,Nat,x => 1n+x,p,q,cancel_times(p,q,k,cancel_sum(1n+k,Nat.mul(p,1n+k),Nat.mul(q,1n+k),h)))

def scale_and_sum(+k: Nat,+p: Nat,+n: Nat,+q: Nat,+m: Nat) ->
  {Nat.mul(Nat.add(p,m),k) == Nat.add(Nat.add(Nat.mul(k,p),0n),Nat.add(Nat.mul(k,m),0n)) : Nat}:
  reflect(Times{Sum{Input{0n},Input{1n}},Input{2n}},
    Sum{Sum{Times{Input{2n},Input{0n}},EZero{}},Sum{Times{Input{2n},Input{1n}},EZero{}}},[p,m,k],{==})

def unscale_scalar(+k: Nat,a: H.Difference<Nat>,b: H.Difference<Nat>,pos: positive(k),
  h: integer_equal(z_times(H.Diff{k,0n},a),z_times(H.Diff{k,0n},b))) -> integer_equal(a,b):
  match k a b:
    case 0n _ _: match pos:
    case 1n++j H.Diff{+p,+n} H.Diff{+q,+m}:
      +s = {1n+j : Nat}
      +l = Nat.add(p,m)
      +r = Nat.add(q,n)
      +left = Nat.add(Nat.add(Nat.mul(s,p),0n),Nat.add(Nat.mul(s,m),0n))
      +right = Nat.add(Nat.add(Nat.mul(s,q),0n),Nat.add(Nat.mul(s,n),0n))
      eq = Equal.trans(Nat,Nat.mul(l,s),left,Nat.mul(r,s),scale_and_sum(s,p,n,q,m),
        Equal.trans(Nat,left,right,Nat.mul(r,s),h,backwards(Nat.mul(r,s),right,scale_and_sum(s,q,m,p,n))))
      cancel_times(l,r,j,eq)

def unscale_vector(+k: Nat,a: H.Q4<H.Difference<Nat>>,b: H.Q4<H.Difference<Nat>>,pos: positive(k),
  h: q_equal(z_scale(H.Diff{k,0n},a),z_scale(H.Diff{k,0n},b))) -> q_equal(a,b):
  match k:
    case 0n: match pos:
    case 1n++j:
      H.Q4{w,x,y,z} = a
      H.Q4{i,l,m,n} = b
      (hw,(hx,(hy,hz))) = h
      (unscale_scalar(1n+j,w,i,Unit{},hw),(unscale_scalar(1n+j,x,l,Unit{},hx),
       (unscale_scalar(1n+j,y,m,Unit{},hy),unscale_scalar(1n+j,z,n,Unit{},hz))))

def swap_scales(+a: Nat,+b: Nat,+x: H.Q4<H.Difference<Nat>>) ->
  q_equal(z_scale(H.Diff{a,0n},z_scale(H.Diff{b,0n},x)),z_scale(H.Diff{b,0n},z_scale(H.Diff{a,0n},x))):
  H.Q4{H.Diff{w,n},H.Diff{i,m},H.Diff{j,l},H.Diff{k,h}} = x
  +q = unknown_q(0n)
  reflect_quaternion(e_scale(positive_input(8n),e_scale(positive_input(9n),q)),
    e_scale(positive_input(9n),e_scale(positive_input(8n),q)),[w,n,i,m,j,l,k,h,a,b],({==},({==},({==},{==}))))

def fraction_trans(+a: H.Q4<H.Difference<Nat>>,+b: H.Q4<H.Difference<Nat>>,+c: H.Q4<H.Difference<Nat>>,
  +x: Nat,+y: Nat,+z: Nat,pos: positive(y),
  ab: q_equal(z_scale(H.Diff{y,0n},a),z_scale(H.Diff{x,0n},b)),
  bc: q_equal(z_scale(H.Diff{z,0n},b),z_scale(H.Diff{y,0n},c))) ->
  q_equal(z_scale(H.Diff{z,0n},a),z_scale(H.Diff{x,0n},c)):
  +ax = {H.Diff{x,0n} : H.Difference<Nat>}
  +by = {H.Diff{y,0n} : H.Difference<Nat>}
  +cz = {H.Diff{z,0n} : H.Difference<Nat>}
  +l = z_scale(by,z_scale(cz,a))
  +m = z_scale(cz,z_scale(by,a))
  +n = z_scale(cz,z_scale(ax,b))
  +p = z_scale(ax,z_scale(cz,b))
  +q = z_scale(ax,z_scale(by,c))
  +r = z_scale(by,z_scale(ax,c))
  unscale_vector(y,z_scale(cz,a),z_scale(ax,c),pos,q_trans(l,m,r,swap_scales(y,z,a),
    q_trans(m,n,r,scale_values(cz,z_scale(by,a),z_scale(ax,b),ab),
    q_trans(n,p,r,swap_scales(z,x,b),
    q_trans(p,q,r,scale_values(ax,z_scale(cz,b),z_scale(by,c),bc),swap_scales(x,y,c))))))

def lifted_sym(a: H.Homogeneous,b: H.Homogeneous,h: lifted_agreement(a,b)) -> lifted_agreement(b,a):
  match a b:
    case H.Numerators{x,d} H.Numerators{y,e}: q_sym(z_scale(positive_mag(e),quat_value(x)),z_scale(positive_mag(d),quat_value(y)),h)
    case H.NoCoordinates{_} H.NoCoordinates{_}: Unit{}
    case H.NoCoordinates{_} H.Numerators{_,_}: Unit{}
    case H.Numerators{_,_} H.NoCoordinates{_}: Unit{}

def positive_den(h: H.Homogeneous) -> Data:
  match h:
    case H.NoCoordinates{_}: Empty
    case H.Numerators{_,d}: positive(magnitude(d))

def lifted_trans(a: H.Homogeneous,b: H.Homogeneous,c: H.Homogeneous,pos: positive_den(b),
  ab: lifted_agreement(a,b),bc: lifted_agreement(b,c)) -> lifted_agreement(a,c):
  match a b c:
    case _ H.NoCoordinates{_} _: match pos:
    case H.Numerators{x,d} H.Numerators{y,e} H.Numerators{z,f}:
      fraction_trans(quat_value(x),quat_value(y),quat_value(z),magnitude(d),magnitude(e),magnitude(f),pos,ab,bc)
    case H.NoCoordinates{_} H.Numerators{_,_} H.NoCoordinates{_}: Unit{}
    case H.NoCoordinates{_} H.Numerators{_,_} H.Numerators{_,_}: Unit{}
    case H.Numerators{_,_} H.Numerators{_,_} H.NoCoordinates{_}: Unit{}

def unit_numerators(k: H.Homogeneous) -> Type:
  match k:
    case H.NoCoordinates{_}: Empty
    case H.Numerators{+n,d}: integer_equal(int_value(H.integer_dot(n,n)),squared_den(d))

def strip_one(+n: H.Difference<Nat>) -> integer_equal(z_times(n,H.Diff{1n,0n}),n):
  H.Diff{p,m} = n
  reflect_integer(e_times(unknown(0n),e_one()),unknown(0n),[p,m],{==})

def norm_unit_conversion(k: H.Homogeneous,valid: positive_den(k),unit: norm_representation(k,H.rat_one())) -> unit_numerators(k):
  match k:
    case H.NoCoordinates{_}: match valid:
    case H.Numerators{+n,+d}:
      +norm = int_value(H.integer_dot(n,n))
      +den = magnitude(H.mag_mul(d,d))
      +right = oriented(False{},Nat.mul(1n,den))
      %mag_product_value(d,d) :
        integer_equal(norm,H.Diff{_,0n})
      h = integer_trans(norm,z_times(norm,H.Diff{1n,0n}),right,
        integer_sym(z_times(norm,H.Diff{1n,0n}),norm,strip_one(norm)),unit)
      %add_right_zero(den) : integer_equal(norm,H.Diff{_,0n})
      h

def unit_at_key(+k: H.HQ,valid: positive_den(H.lift_coordinates(H.hq_admit(k))),unit: {H.norm_sq(k) == H.rat_one() : H.Rat}) ->
  unit_numerators(H.lift_coordinates(H.hq_admit(k))):
  +key = H.lift_coordinates(H.hq_admit(k))
  norm_unit_conversion(key,valid,(%unit : norm_representation(key,_)
    exact_norm_value(k)))

def homogeneous_recall(s: H.Homogeneous,+k: H.Homogeneous,+v: H.Homogeneous,
                       vs: positive_den(s),vk: unit_numerators(k),vv: positive_den(v)) ->
  lifted_agreement(raw_product(full_rate_candidate(s,k,v),k),v):
  match s k v:
    case H.NoCoordinates{_} _ _: match vs:
    case H.Numerators{_,_} H.NoCoordinates{_} _: match vk:
    case H.Numerators{_,_} H.Numerators{_,_} H.NoCoordinates{_}: match vv:
    case H.Numerators{x,a} H.Numerators{y,d} H.Numerators{z,c}: staged_target_recall(x,y,z,a,d,c,vk)

def convert_read(s: H.Homogeneous,k: H.Homogeneous,out: H.HQ,h: read_representation(s,k,out)) ->
  lifted_agreement(raw_product(s,k),H.lift_coordinates(out)):
  match s k:
    case H.NoCoordinates{_} H.NoCoordinates{_}: Unit{}
    case H.NoCoordinates{_} H.Numerators{_,_}: Unit{}
    case H.Numerators{_,_} H.NoCoordinates{_}: Unit{}
    case H.Numerators{n,d} H.Numerators{m,e}:
      relift_representation(H.Numerators{H.integer_product(n,m),H.mag_mul(d,e)},out,h)

def recall_composition(+raw: H.Homogeneous,+k: H.HQ,+written: H.HQ,+target: H.Homogeneous,
  evidence: written_binding(written,raw,k,H.Written{written}),
  h: lifted_agreement(raw_product(raw,H.lift_coordinates(H.hq_admit(k))),target),
  output_admitted: {H.hq_admit(written) == written : H.HQ},
  raw_den: positive_den(raw_product(raw,H.lift_coordinates(H.hq_admit(k)))),
  stored_den: positive_den(raw_product(H.lift_coordinates(written),H.lift_coordinates(H.hq_admit(k))))) ->
  lifted_agreement(H.lift_coordinates(H.read(written,k)),target):
  (transport,output) = evidence
  +key = H.lift_coordinates(H.hq_admit(k))
  +before = raw_product(raw,key)
  +stored = raw_product(H.lift_coordinates(written),key)
  +answer = H.lift_coordinates(H.read(written,k))
  readback = convert_read(H.lift_coordinates(written),key,H.read(written,k),
    (%output_admitted : read_representation(H.lift_coordinates(_),key,H.read(written,k))
      output))
  lifted_trans(answer,stored,target,stored_den,lifted_sym(stored,answer,readback),
    lifted_trans(stored,before,target,raw_den,lifted_sym(before,stored,transport),h))

def write_recall(+s: H.HQ,+k: H.HQ,+v: H.HQ,+written: H.HQ,
  +publication: {H.delta(s,k,v,H.rat_one(),True{}) == H.Written{written} : H.CellUpdate},
  state_ok: positive_den(H.lift_coordinates(H.hq_admit(s))),
  key_ok: positive_den(H.lift_coordinates(H.hq_admit(k))),
  target_ok: positive_den(H.lift_coordinates(H.hq_admit(v))),
  unit: {H.norm_sq(k) == H.rat_one() : H.Rat},
  output_admitted: {H.hq_admit(written) == written : H.HQ},
  raw_den: positive_den(raw_product(staged_from_inputs(s,k,v,H.rat_one()),H.lift_coordinates(H.hq_admit(k)))),
  stored_den: positive_den(raw_product(H.lift_coordinates(written),H.lift_coordinates(H.hq_admit(k))))) ->
  lifted_agreement(H.lift_coordinates(H.read(H.updated(H.delta(s,k,v,H.rat_one(),True{})),k)),H.lift_coordinates(H.hq_admit(v))):
  +key = H.lift_coordinates(H.hq_admit(k))
  +target = H.lift_coordinates(H.hq_admit(v))
  +raw = staged_from_inputs(s,k,v,H.rat_one())
  +event = H.delta(s,k,v,H.rat_one(),True{})
  evidence = {(%publication : written_binding(s,raw,k,_)
    public_written_binding(s,k,v,H.rat_one(),True{})) : written_binding(s,raw,k,H.Written{written})}
  h = homogeneous_recall(H.lift_coordinates(H.hq_admit(s)),key,target,state_ok,unit_at_key(k,key_ok,unit),target_ok)
  %Equal.sym(H.CellUpdate,event,H.Written{written},publication) :
    lifted_agreement(H.lift_coordinates(H.read(H.updated(_),k)),target)
  recall_composition(raw,k,written,target,evidence,h,output_admitted,raw_den,stored_den)

def nat_product_positive(a: Nat,b: Nat,ha: positive(a),hb: positive(b)) -> positive(Nat.mul(a,b)):
  match a b:
    case 0n _: match ha:
    case 1n+_ 0n: match hb:
    case 1n+_ 1n+_: Unit{}

def mag_product_positive(+a: H.Mag,+b: H.Mag,ha: positive(magnitude(a)),hb: positive(magnitude(b))) ->
  positive(magnitude(H.mag_mul(a,b))):
  %backwards(magnitude(H.mag_mul(a,b)),Nat.mul(magnitude(a),magnitude(b)),mag_product_value(a,b)) : positive(_)
  nat_product_positive(magnitude(a),magnitude(b),ha,hb)

def product_den_positive(a: H.Homogeneous,b: H.Homogeneous,ha: positive_den(a),hb: positive_den(b)) ->
  positive_den(raw_product(a,b)):
  match a b:
    case H.NoCoordinates{_} _: match ha:
    case H.Numerators{_,_} H.NoCoordinates{_}: match hb:
    case H.Numerators{_,d} H.Numerators{_,e}: mag_product_positive(d,e,ha,hb)

def full_den_positive(s: H.Homogeneous,k: H.Homogeneous,v: H.Homogeneous,+hs: positive_den(s),+hk: positive_den(k),hv: positive_den(v)) ->
  positive_den(raw_product(full_rate_candidate(s,k,v),k)):
  match s k v:
    case H.NoCoordinates{_} _ _: match hs:
    case H.Numerators{_,_} H.NoCoordinates{_} _: match hk:
    case H.Numerators{_,_} H.Numerators{_,_} H.NoCoordinates{_}: match hv:
    case H.Numerators{_,+a} H.Numerators{_,+d} H.Numerators{_,+c}:
      +ad = H.mag_mul(a,d)
      +f = H.mag_mul(ad,c)
      +fd = H.mag_mul(f,d)
      +w = H.mag_mul(H.one_mag(),fd)
      # Positivity is multiplicative, including all repeated key factors.
      ad_pos = mag_product_positive(a,d,hs,hk)
      f_pos = mag_product_positive(ad,c,ad_pos,hv)
      fd_pos = mag_product_positive(f,d,f_pos,hk)
      w_pos = mag_product_positive(H.one_mag(),fd,Unit{},fd_pos)
      mag_product_positive(H.mag_mul(a,w),d,mag_product_positive(a,w,hs,w_pos),hk)

def vector_sub_cong(+a: H.Q4<H.Difference<Nat>>,+b: H.Q4<H.Difference<Nat>>,+c: H.Q4<H.Difference<Nat>>,+d: H.Q4<H.Difference<Nat>>,
  ab: q_equal(a,b),cd: q_equal(c,d)) -> q_equal(z_sub(a,c),z_sub(b,d)):
  H.Q4{w,x,y,z} = a
  H.Q4{i,j,k,l} = b
  H.Q4{m,n,o,p} = c
  H.Q4{q,r,s,t} = d
  (hw,(hx,(hy,hz))) = ab
  (hm,(hn,(ho,hp))) = cd
  (minus_cong(w,i,m,q,hw,hm),(minus_cong(x,j,n,r,hx,hn),(minus_cong(y,k,o,s,hy,ho),minus_cong(z,l,p,t,hz,hp))))

def scale_difference(+a: H.Q4<H.Difference<Nat>>,+b: H.Q4<H.Difference<Nat>>,+c: Nat) ->
  q_equal(z_sub(z_scale(H.Diff{c,0n},a),z_scale(H.Diff{c,0n},b)),z_scale(H.Diff{c,0n},z_sub(a,b))):
  H.Q4{H.Diff{w,n},H.Diff{x,m},H.Diff{y,l},H.Diff{z,h}} = a
  H.Q4{H.Diff{i,p},H.Diff{j,q},H.Diff{k,r},H.Diff{t,s}} = b
  +f = positive_input(16n)
  +old = unknown_q(0n)
  +next = unknown_q(8n)
  reflect_quaternion(e_sub(e_scale(f,old),e_scale(f,next)),e_scale(f,e_sub(old,next)),
    [w,n,x,m,y,l,z,h,i,p,j,q,k,r,t,s,c],({==},({==},({==},{==}))))

# After clearing the denominators, residual equality is
# u*f*(e*V-c*Y) = e*c*(u-t)*R, for read Y/e, target V/c, old residual R/f.
def residual_equation(+y: H.Q4<H.Difference<Nat>>,+e: Nat,+v: H.Q4<H.Difference<Nat>>,+c: Nat,
                      +r: H.Q4<H.Difference<Nat>>,f: Nat,t: Nat,+u: Nat) -> Type:
  residual = z_sub(z_scale(H.Diff{e,0n},v),z_scale(H.Diff{c,0n},y))
  q_equal(z_scale(H.Diff{Nat.mul(u,f),0n},residual),
    z_scale(H.Diff{Nat.mul(e,c),0n},z_scale(z_minus(H.Diff{u,0n},H.Diff{t,0n}),r)))

def residual_den_value(+a: H.Mag,+d: H.Mag,+c: H.Mag) ->
  {magnitude(H.mag_mul(H.mag_mul(a,d),c)) == Nat.mul(Nat.mul(magnitude(a),magnitude(d)),magnitude(c)) : Nat}:
  +ad = H.mag_mul(a,d)
  %backwards(magnitude(H.mag_mul(ad,c)),Nat.mul(magnitude(ad),magnitude(c)),mag_product_value(ad,c)) :
    {_ == Nat.mul(Nat.mul(magnitude(a),magnitude(d)),magnitude(c)) : Nat}
  Equal.cong(Nat,Nat,x => Nat.mul(x,magnitude(c)),magnitude(ad),Nat.mul(magnitude(a),magnitude(d)),mag_product_value(a,d))

def contraction_factors(+r: H.Q4<H.Difference<Nat>>,+a: Nat,+d: Nat,+c: Nat,+t: Nat,+u: Nat) ->
  q_equal(z_scale(H.Diff{Nat.mul(u,Nat.mul(Nat.mul(a,d),c)),0n},z_scale(H.Diff{c,0n},
    z_scale(z_times(z_times(H.Diff{a,0n},H.Diff{Nat.mul(d,d),0n}),z_minus(H.Diff{u,0n},H.Diff{t,0n})),r))),
    z_scale(H.Diff{Nat.mul(Nat.mul(Nat.mul(a,stage_weight_nat(a,d,c,u)),d),c),0n},z_scale(z_minus(H.Diff{u,0n},H.Diff{t,0n}),r))):
  H.Q4{H.Diff{w,n},H.Diff{x,m},H.Diff{y,l},H.Diff{z,h}} = r
  +raw = unknown_q(0n)
  +ad = {Times{Input{8n},Input{9n}} : Exp}
  +f = {Times{ad,Input{10n}} : Exp}
  +weight = {Times{Input{12n},Times{f,Input{9n}}} : Exp}
  +factor = e_times(e_times(positive_input(8n),H.Diff{Times{Input{9n},Input{9n}},EZero{}}),e_minus(positive_input(12n),positive_input(11n)))
  +ed = {Times{Times{Input{8n},weight},Input{9n}} : Exp}
  reflect_quaternion(e_scale(H.Diff{Times{Input{12n},f},EZero{}},e_scale(positive_input(10n),e_scale(factor,raw))),
    e_scale(H.Diff{Times{ed,Input{10n}},EZero{}},e_scale(e_minus(positive_input(12n),positive_input(11n)),raw)),
    [w,n,x,m,y,l,z,h,a,d,c,t,u],({==},({==},({==},{==}))))

def stage_factors(+r: H.Q4<H.Difference<Nat>>,+a: H.Mag,+d: H.Mag,+c: H.Mag,+t: H.Mag,+u: H.Mag) ->
  q_equal(z_scale(H.Diff{Nat.mul(magnitude(u),magnitude(H.mag_mul(H.mag_mul(a,d),c))),0n},
    z_scale(positive_mag(c),z_scale(new_factor(a,u,t,d),r))),
    z_scale(H.Diff{Nat.mul(magnitude(stage_read_den(a,d,c,u)),magnitude(c)),0n},z_scale(z_minus(positive_mag(u),positive_mag(t)),r))):
  +f = H.mag_mul(H.mag_mul(a,d),c)
  +lhs = z_scale(positive_mag(c),z_scale(new_factor(a,u,t,d),r))
  +rhs = z_scale(z_minus(positive_mag(u),positive_mag(t)),r)
  +e = stage_read_den(a,d,c,u)
  %backwards(magnitude(f),Nat.mul(Nat.mul(magnitude(a),magnitude(d)),magnitude(c)),residual_den_value(a,d,c)) :
    q_equal(z_scale(H.Diff{Nat.mul(magnitude(u),_),0n},lhs),z_scale(H.Diff{Nat.mul(magnitude(e),magnitude(c)),0n},rhs))
  %backwards(magnitude(e),Nat.mul(Nat.mul(magnitude(a),stage_weight_nat(magnitude(a),magnitude(d),magnitude(c),magnitude(u))),magnitude(d)),stage_read_den_value(a,d,c,u)) :
    q_equal(z_scale(H.Diff{Nat.mul(magnitude(u),Nat.mul(Nat.mul(magnitude(a),magnitude(d)),magnitude(c))),0n},lhs),z_scale(H.Diff{Nat.mul(_,magnitude(c)),0n},rhs))
  contraction_factors(r,magnitude(a),magnitude(d),magnitude(c),magnitude(t),magnitude(u))

def staged_observation(y: H.Homogeneous,v: H.Homogeneous,r: H.Homogeneous,t: H.Mag,u: H.Mag) -> Type:
  match y v r:
    case H.Numerators{a,e} H.Numerators{b,c} H.Numerators{x,f}:
      residual_equation(quat_value(a),magnitude(e),quat_value(b),magnitude(c),quat_value(x),magnitude(f),magnitude(t),magnitude(u))
    case _ _ _: Unit

def staged_contraction(+s: H.Q4<H.Difference<H.Mag>>,+k: H.Q4<H.Difference<H.Mag>>,+v: H.Q4<H.Difference<H.Mag>>,
  +a: H.Mag,+d: H.Mag,+c: H.Mag,+t: H.Mag,+u: H.Mag,unit: integer_equal(int_value(H.integer_dot(k,k)),squared_den(d))) ->
  staged_observation(raw_product(H.staged_correction(H.Numerators{s,a},H.Numerators{k,d},
    H.homogeneous_residual(H.Numerators{s,a},H.Numerators{k,d},H.Numerators{v,c}),H.Frac{False{},t,u}),H.Numerators{k,d}),
    H.Numerators{v,c},H.homogeneous_residual(H.Numerators{s,a},H.Numerators{k,d},H.Numerators{v,c}),t,u):
  +res = prepared_residual(s,k,v,a,d,c)
  +f = H.mag_mul(H.mag_mul(a,d),c)
  +w = staging_weight(a,d,c,u)
  +old = H.integer_scale(H.Diff{w,H.End{}},s)
  +next = H.integer_correction(old,k,res,H.mag_difference(False{},H.mag_mul(t,a)))
  +answer = quat_value(H.integer_product(next,k))
  +target = target_before_reduction(s,k,v,a,d,c,u)
  +e = stage_read_den(a,d,c,u)
  +fitted = z_scale(positive_mag(e),quat_value(v))
  +unfitted = z_scale(positive_mag(c),answer)
  +aligned = z_scale(positive_mag(c),target)
  +before = z_sub(target,answer)
  +after = z_sub(fitted,unfitted)
  +reduced = z_scale(new_factor(a,u,t,d),quat_value(res))
  +coef = {H.Diff{Nat.mul(magnitude(u),magnitude(f)),0n} : H.Difference<Nat>}
  +want = z_scale(H.Diff{Nat.mul(magnitude(e),magnitude(c)),0n},z_scale(z_minus(positive_mag(u),positive_mag(t)),quat_value(res)))
  a1 = align_reduced_target(s,k,v,a,d,c,u)
  a2 = vector_sub_cong(fitted,aligned,unfitted,unfitted,q_sym(aligned,fitted,a1),q_refl(unfitted))
  a3 = rational_staged_residual(s,k,res,a,d,f,t,u,unit)
  a4 = scale_values(positive_mag(c),before,reduced,a3)
  +smaller = z_scale(positive_mag(c),reduced)
  h = q_trans(after,z_sub(aligned,unfitted),smaller,a2,
    q_trans(z_sub(aligned,unfitted),z_scale(positive_mag(c),before),smaller,scale_difference(target,answer,magnitude(c)),a4))
  q_trans(z_scale(coef,after),z_scale(coef,smaller),want,scale_values(coef,after,smaller,h),stage_factors(quat_value(res),a,d,c,t,u))


def weighted_residual_read(+y: H.Q4<H.Difference<Nat>>,+e: Nat,+v: H.Q4<H.Difference<Nat>>,+c: Nat) -> H.Q4<H.Difference<Nat>>:
  z_sub(z_scale(H.Diff{e,0n},v),z_scale(H.Diff{c,0n},y))

def transfer_residual(+y: H.Q4<H.Difference<Nat>>,+e: Nat,+z: H.Q4<H.Difference<Nat>>,+g: Nat,+v: H.Q4<H.Difference<Nat>>,+c: Nat,
  ratio: q_equal(z_scale(H.Diff{g,0n},y),z_scale(H.Diff{e,0n},z))) ->
  q_equal(z_scale(H.Diff{g,0n},weighted_residual_read(y,e,v,c)),z_scale(H.Diff{e,0n},weighted_residual_read(z,g,v,c))):
  +ee = {H.Diff{e,0n} : H.Difference<Nat>}
  +gg = {H.Diff{g,0n} : H.Difference<Nat>}
  +cc = {H.Diff{c,0n} : H.Difference<Nat>}
  +ev = z_scale(ee,v)
  +gv = z_scale(gg,v)
  +cy = z_scale(cc,y)
  +cz = z_scale(cc,z)
  +ly = z_scale(gg,cy)
  +rz = z_scale(ee,cz)
  k = q_trans(ly,z_scale(cc,z_scale(gg,y)),rz,swap_scales(g,c,y),
    q_trans(z_scale(cc,z_scale(gg,y)),z_scale(cc,z_scale(ee,z)),rz,
      scale_values(cc,z_scale(gg,y),z_scale(ee,z),ratio),swap_scales(c,e,z)))
  +left = z_sub(z_scale(gg,ev),ly)
  +right = z_sub(z_scale(ee,gv),rz)
  +old = z_scale(gg,z_sub(ev,cy))
  +next = z_scale(ee,z_sub(gv,cz))
  q_trans(old,left,next,q_sym(left,old,scale_difference(ev,cy,g)),
    q_trans(left,right,next,vector_sub_cong(z_scale(gg,ev),z_scale(ee,gv),ly,rz,swap_scales(g,e,v),k),scale_difference(gv,cz,e)))

def exchange_factors(+g: Nat,+e: Nat,+c: Nat,+x: H.Q4<H.Difference<Nat>>) ->
  q_equal(z_scale(H.Diff{g,0n},z_scale(H.Diff{Nat.mul(e,c),0n},x)),z_scale(H.Diff{e,0n},z_scale(H.Diff{Nat.mul(g,c),0n},x))):
  H.Q4{H.Diff{w,n},H.Diff{i,m},H.Diff{j,l},H.Diff{k,h}} = x
  +q = unknown_q(0n)
  reflect_quaternion(e_scale(positive_input(8n),e_scale(H.Diff{Times{Input{9n},Input{10n}},EZero{}},q)),
    e_scale(positive_input(9n),e_scale(H.Diff{Times{Input{8n},Input{10n}},EZero{}},q)),[w,n,i,m,j,l,k,h,g,e,c],({==},({==},({==},{==}))))

def contraction_transport(+y: H.Q4<H.Difference<Nat>>,+e: Nat,+z: H.Q4<H.Difference<Nat>>,+g: Nat,+v: H.Q4<H.Difference<Nat>>,+c: Nat,
  +r: H.Q4<H.Difference<Nat>>,+f: Nat,+t: Nat,+u: Nat,ep: positive(e),
  same: q_equal(z_scale(H.Diff{g,0n},y),z_scale(H.Diff{e,0n},z)),previous: residual_equation(y,e,v,c,r,f,t,u)) ->
  residual_equation(z,g,v,c,r,f,t,u):
  +coef = Nat.mul(u,f)
  +k = {H.Diff{coef,0n} : H.Difference<Nat>}
  +ee = {H.Diff{e,0n} : H.Difference<Nat>}
  +gg = {H.Diff{g,0n} : H.Difference<Nat>}
  +a = weighted_residual_read(y,e,v,c)
  +b = weighted_residual_read(z,g,v,c)
  +delta = z_scale(z_minus(H.Diff{u,0n},H.Diff{t,0n}),r)
  +old = z_scale(H.Diff{Nat.mul(e,c),0n},delta)
  +new = z_scale(H.Diff{Nat.mul(g,c),0n},delta)
  +start = z_scale(ee,z_scale(k,b))
  +end = z_scale(ee,new)
  h = transfer_residual(y,e,z,g,v,c,same)
  unscale_vector(e,z_scale(k,b),new,ep,
    q_trans(start,z_scale(k,z_scale(ee,b)),end,swap_scales(e,coef,b),
    q_trans(z_scale(k,z_scale(ee,b)),z_scale(k,z_scale(gg,a)),end,scale_values(k,z_scale(ee,b),z_scale(gg,a),q_sym(z_scale(gg,a),z_scale(ee,b),h)),
    q_trans(z_scale(k,z_scale(gg,a)),z_scale(gg,z_scale(k,a)),end,swap_scales(coef,g,a),
    q_trans(z_scale(gg,z_scale(k,a)),z_scale(gg,old),end,scale_values(gg,z_scale(k,a),old,previous),exchange_factors(g,e,c,delta))))))

def transfer_observation(y: H.Homogeneous,z: H.Homogeneous,v: H.Homogeneous,r: H.Homogeneous,t: H.Mag,u: H.Mag,
  ep: positive_den(y),vp: positive_den(v),rp: positive_den(r),same: lifted_agreement(y,z),previous: staged_observation(y,v,r,t,u)) ->
  staged_observation(z,v,r,t,u):
  match y z v r:
    case H.NoCoordinates{_} _ _ _: match ep:
    case H.Numerators{_,_} H.NoCoordinates{_} _ _: Unit{}
    case H.Numerators{_,_} H.Numerators{_,_} H.NoCoordinates{_} _: match vp:
    case H.Numerators{_,_} H.Numerators{_,_} H.Numerators{_,_} H.NoCoordinates{_}: match rp:
    case H.Numerators{p,e} H.Numerators{q,g} H.Numerators{target,c} H.Numerators{res,f}:
      contraction_transport(quat_value(p),magnitude(e),quat_value(q),magnitude(g),quat_value(target),magnitude(c),
        quat_value(res),magnitude(f),magnitude(t),magnitude(u),ep,same,previous)

def homogeneous_contraction(+s: H.Homogeneous,+k: H.Homogeneous,+v: H.Homogeneous,+t: H.Mag,+u: H.Mag,
  vs: positive_den(s),vk: unit_numerators(k),vv: positive_den(v)) ->
  staged_observation(raw_product(H.staged_correction(s,k,H.homogeneous_residual(s,k,v),H.Frac{False{},t,u}),k),v,H.homogeneous_residual(s,k,v),t,u):
  match s k v:
    case H.NoCoordinates{_} _ _: match vs:
    case H.Numerators{_,_} H.NoCoordinates{_} _: match vk:
    case H.Numerators{_,_} H.Numerators{_,_} H.NoCoordinates{_}: match vv:
    case H.Numerators{x,a} H.Numerators{y,d} H.Numerators{z,c}: staged_contraction(x,y,z,a,d,c,t,u,vk)

def observation_den(s: H.Homogeneous,k: H.Homogeneous,v: H.Homogeneous,hs: positive_den(s),hk: positive_den(k),hv: positive_den(v)) ->
  positive_den(H.homogeneous_residual(s,k,v)):
  match s k v:
    case H.NoCoordinates{_} _ _: match hs:
    case H.Numerators{_,_} H.NoCoordinates{_} _: match hk:
    case H.Numerators{_,_} H.Numerators{_,_} H.NoCoordinates{_}: match hv:
    case H.Numerators{_,+a} H.Numerators{_,+d} H.Numerators{_,c}:
      mag_product_positive(H.mag_mul(a,d),c,mag_product_positive(a,d,hs,hk),hv)

def write_output_transport(+raw: H.Homogeneous,+k: H.HQ,+written: H.HQ,
  evidence: written_binding(written,raw,k,H.Written{written}),
  admitted: {H.hq_admit(written) == written : H.HQ},
  positive_stored: positive_den(raw_product(H.lift_coordinates(written),H.lift_coordinates(H.hq_admit(k))))) ->
  lifted_agreement(raw_product(raw,H.lift_coordinates(H.hq_admit(k))),H.lift_coordinates(H.read(written,k))):
  (transport,output) = evidence
  +key = H.lift_coordinates(H.hq_admit(k))
  h = convert_read(H.lift_coordinates(written),key,H.read(written,k),
    (%admitted : read_representation(H.lift_coordinates(_),key,H.read(written,k))
      output))
  lifted_trans(raw_product(raw,key),raw_product(H.lift_coordinates(written),key),H.lift_coordinates(H.read(written,k)),positive_stored,transport,h)

def written_residual(+s: H.HQ,+k: H.HQ,+v: H.HQ,+t: H.Mag,+u: H.Mag,+written: H.HQ,
  +publication: {H.delta(s,k,v,H.Frac{False{},t,u},True{}) == H.Written{written} : H.CellUpdate},
  +state_ok: positive_den(H.lift_coordinates(H.hq_admit(s))),
  +key_ok: positive_den(H.lift_coordinates(H.hq_admit(k))),
  +target_ok: positive_den(H.lift_coordinates(H.hq_admit(v))),
  unit: {H.norm_sq(k) == H.rat_one() : H.Rat},
  output_admitted: {H.hq_admit(written) == written : H.HQ},
  raw_den: positive_den(raw_product(staged_from_inputs(s,k,v,H.Frac{False{},t,u}),H.lift_coordinates(H.hq_admit(k)))),
  stored_den: positive_den(H.lift_coordinates(written))) ->
  staged_observation(H.lift_coordinates(H.read(H.updated(H.delta(s,k,v,H.Frac{False{},t,u},True{})),k)),
    H.lift_coordinates(H.hq_admit(v)),current_residual(s,k,v),t,u):
  +b = {H.Frac{False{},t,u} : H.Rat}
  +key = H.lift_coordinates(H.hq_admit(k))
  +old = H.lift_coordinates(H.hq_admit(s))
  +target = H.lift_coordinates(H.hq_admit(v))
  +res = current_residual(s,k,v)
  +raw = staged_from_inputs(s,k,v,b)
  +before = raw_product(raw,key)
  +answer = H.lift_coordinates(H.read(written,k))
  +event = H.delta(s,k,v,b,True{})
  evidence = {(%publication : written_binding(s,raw,k,_)
    public_written_binding(s,k,v,b,True{})) : written_binding(s,raw,k,H.Written{written})}
  readback = write_output_transport(raw,k,written,evidence,output_admitted,product_den_positive(H.lift_coordinates(written),key,stored_den,key_ok))
  h = homogeneous_contraction(old,key,target,t,u,state_ok,unit_at_key(k,key_ok,unit),target_ok)
  %Equal.sym(H.CellUpdate,event,H.Written{written},publication) :
    staged_observation(H.lift_coordinates(H.read(H.updated(_),k)),target,res,t,u)
  transfer_observation(before,answer,target,res,t,u,raw_den,target_ok,observation_den(old,key,target,state_ok,key_ok,target_ok),readback,h)

def square(+s: H.Difference<Nat>) -> H.Difference<Nat>:
  z_times(s,s)

def norm_scaled(+s: H.Difference<Nat>,+r: H.Q4<H.Difference<Nat>>) ->
  integer_equal(z_norm(z_scale(s,r)),z_times(square(s),z_norm(r))):
  H.Diff{p,n} = s
  H.Q4{H.Diff{w,h},H.Diff{x,m},H.Diff{y,l},H.Diff{z,k}} = r
  +raw = unknown_q(0n)
  +coef = unknown(8n)
  reflect_integer(e_norm(e_scale(coef,raw)),e_times(e_times(coef,coef),e_norm(raw)),[w,h,x,m,y,l,z,k,p,n],{==})

def energy_drop(+old: H.Difference<Nat>,+after: H.Difference<Nat>,+scale: Nat,+f: Nat,+t: Nat,+u: Nat) -> Type:
  +total = z_times(square(H.Diff{scale,0n}),z_times(square(H.Diff{u,0n}),old))
  +residual = z_times(square(H.Diff{Nat.mul(u,f),0n}),after)
  +earned = z_times(H.Diff{t,0n},z_minus(z_plus(H.Diff{u,0n},H.Diff{u,0n}),H.Diff{t,0n}))
  integer_equal(z_minus(total,residual),z_times(square(H.Diff{scale,0n}),z_times(earned,old)))

def energy_factor(+r: H.Difference<Nat>,+s: Nat,+t: Nat,+u: Nat) ->
  integer_equal(z_minus(z_times(square(H.Diff{s,0n}),z_times(square(H.Diff{u,0n}),r)),
    z_times(square(H.Diff{s,0n}),z_times(square(z_minus(H.Diff{u,0n},H.Diff{t,0n})),r))),
    z_times(square(H.Diff{s,0n}),z_times(z_times(H.Diff{t,0n},z_minus(z_plus(H.Diff{u,0n},H.Diff{u,0n}),H.Diff{t,0n})),r))):
  H.Diff{p,n} = r
  +old = unknown(0n)
  +weight = e_times(positive_input(2n),positive_input(2n))
  +rate = positive_input(3n)
  +den = positive_input(4n)
  +difference = e_minus(den,rate)
  reflect_integer(e_minus(e_times(weight,e_times(e_times(den,den),old)),e_times(weight,e_times(e_times(difference,difference),old))),
    e_times(weight,e_times(e_times(rate,e_minus(e_plus(den,den),rate)),old)),[p,n,s,t,u],{==})

def contraction_energy(+y: H.Q4<H.Difference<Nat>>,+e: Nat,+v: H.Q4<H.Difference<Nat>>,+c: Nat,+r: H.Q4<H.Difference<Nat>>,+f: Nat,+t: Nat,+u: Nat,
  residual: residual_equation(y,e,v,c,r,f,t,u)) ->
  energy_drop(z_norm(r),z_norm(weighted_residual_read(y,e,v,c)),Nat.mul(e,c),f,t,u):
  +old = z_norm(r)
  +next = weighted_residual_read(y,e,v,c)
  +a = {H.Diff{Nat.mul(u,f),0n} : H.Difference<Nat>}
  +b = {H.Diff{Nat.mul(e,c),0n} : H.Difference<Nat>}
  +coef = z_minus(H.Diff{u,0n},H.Diff{t,0n})
  +left = z_times(square(a),z_norm(next))
  +base = z_scale(coef,r)
  +right = z_times(square(b),z_times(square(coef),old))
  +total = z_times(square(b),z_times(square(H.Diff{u,0n}),old))
  +reward = z_times(square(b),z_times(z_times(H.Diff{t,0n},z_minus(z_plus(H.Diff{u,0n},H.Diff{u,0n}),H.Diff{t,0n})),old))
  eq = norm_cong(z_scale(a,next),z_scale(b,base),residual)
  +lv = z_norm(z_scale(a,next))
  +rv = z_norm(z_scale(b,base))
  +rr = z_times(square(b),z_norm(base))
  same = integer_trans(left,lv,right,integer_sym(lv,left,norm_scaled(a,next)),
    integer_trans(lv,rv,right,eq,integer_trans(rv,rr,right,norm_scaled(b,base),
      times_cong(square(b),square(b),z_norm(base),z_times(square(coef),old),integer_refl(square(b)),norm_scaled(coef,r)))))
  integer_trans(z_minus(total,left),z_minus(total,right),reward,
    minus_cong(total,total,left,right,integer_refl(total),same),energy_factor(old,Nat.mul(e,c),t,u))

def energy_observation(y: H.Homogeneous,v: H.Homogeneous,r: H.Homogeneous,t: H.Mag,u: H.Mag) -> Type:
  match y v r:
    case H.Numerators{p,+e} H.Numerators{target,+c} H.Numerators{res,f}:
      energy_drop(z_norm(quat_value(res)),z_norm(weighted_residual_read(quat_value(p),magnitude(e),quat_value(target),magnitude(c))),
        Nat.mul(magnitude(e),magnitude(c)),magnitude(f),magnitude(t),magnitude(u))
    case _ _ _: Unit

def residual_implies_descent(y: H.Homogeneous,v: H.Homogeneous,r: H.Homogeneous,+t: H.Mag,+u: H.Mag,
  h: staged_observation(y,v,r,t,u)) -> energy_observation(y,v,r,t,u):
  match y v r:
    case H.Numerators{p,+e} H.Numerators{target,+c} H.Numerators{res,f}:
      contraction_energy(quat_value(p),magnitude(e),quat_value(target),magnitude(c),quat_value(res),magnitude(f),magnitude(t),magnitude(u),h)
    case H.NoCoordinates{_} H.NoCoordinates{_} H.NoCoordinates{_}: Unit{}
    case H.NoCoordinates{_} H.NoCoordinates{_} H.Numerators{_,_}: Unit{}
    case H.NoCoordinates{_} H.Numerators{_,_} H.NoCoordinates{_}: Unit{}
    case H.NoCoordinates{_} H.Numerators{_,_} H.Numerators{_,_}: Unit{}
    case H.Numerators{_,_} H.NoCoordinates{_} H.NoCoordinates{_}: Unit{}
    case H.Numerators{_,_} H.NoCoordinates{_} H.Numerators{_,_}: Unit{}
    case H.Numerators{_,_} H.Numerators{_,_} H.NoCoordinates{_}: Unit{}


def written_energy_descent(+s: H.HQ,+k: H.HQ,+v: H.HQ,+t: H.Mag,+u: H.Mag,+written: H.HQ,
  publication: {H.delta(s,k,v,H.Frac{False{},t,u},True{}) == H.Written{written} : H.CellUpdate},
  state_ok: positive_den(H.lift_coordinates(H.hq_admit(s))),
  key_ok: positive_den(H.lift_coordinates(H.hq_admit(k))),
  target_ok: positive_den(H.lift_coordinates(H.hq_admit(v))),
  unit: {H.norm_sq(k) == H.rat_one() : H.Rat},
  output_admitted: {H.hq_admit(written) == written : H.HQ},
  raw_den: positive_den(raw_product(staged_from_inputs(s,k,v,H.Frac{False{},t,u}),H.lift_coordinates(H.hq_admit(k)))),
  stored_den: positive_den(H.lift_coordinates(written))) ->
  energy_observation(H.lift_coordinates(H.read(H.updated(H.delta(s,k,v,H.Frac{False{},t,u},True{})),k)),
    H.lift_coordinates(H.hq_admit(v)),current_residual(s,k,v),t,u):
  +y = H.lift_coordinates(H.read(H.updated(H.delta(s,k,v,H.Frac{False{},t,u},True{})),k))
  +target = H.lift_coordinates(H.hq_admit(v))
  +r = current_residual(s,k,v)
  h = written_residual(s,k,v,t,u,written,publication,state_ok,key_ok,target_ok,unit,output_admitted,raw_den,stored_den)
  residual_implies_descent(y,target,r,t,u,h)

def finite_mag(m: H.Mag) -> Data:
  match m:
    case H.End{}: Unit
    case H.Bit{False{},H.End{}}: Empty
    case H.Bit{_,t}: finite_mag(t)

def positive_sum(n: Nat,m: Nat,h: positive(n)) -> positive(Nat.add(n,m)):
  match n:
    case 0n: match h:
    case 1n+_: Unit{}

def magnitude_nonempty(t: H.Mag,b: Bool,ok: finite_mag(H.Bit{b,t})) -> positive(magnitude(H.Bit{b,t})):
  match t b:
    case _ True{}: Unit{}
    case H.End{} False{}: match ok:
    case H.Bit{+low,+tail} False{}:
      positive_sum(magnitude(H.Bit{low,tail}),magnitude(H.Bit{low,tail}),magnitude_nonempty(tail,low,ok))

def parity(n: Nat) -> Bool:
  match n:
    case 0n: False{}
    case 1n+0n: True{}
    case 2n+p: parity(p)

def halve(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+0n: 0n
    case 2n+p: 1n+halve(p)

def extend_next(b: Bool,+n: Nat) -> {extend(b,1n+n) == 2n+extend(b,n) : Nat}:
  match b:
    case False{}: Equal.cong(Nat,Nat,x => 1n+x,Nat.add(n,1n+n),1n+Nat.add(n,n),add_right_succ(n,n))
    case True{}: Equal.cong(Nat,Nat,x => 2n+x,Nat.add(n,1n+n),1n+Nat.add(n,n),add_right_succ(n,n))

def parity_zero(b: Bool) -> {parity(extend(b,0n)) == b : Bool}:
  match b:
    case False{}: {==}
    case True{}: {==}

def parity_digit(+b: Bool,n: Nat) -> {parity(extend(b,n)) == b : Bool}:
  match n:
    case 0n: parity_zero(b)
    case 1n++p:
      %backwards(extend(b,1n+p),2n+extend(b,p),extend_next(b,p)) : {parity(_) == b : Bool}
      parity_digit(b,p)

def halve_zero(b: Bool) -> {halve(extend(b,0n)) == 0n : Nat}:
  match b:
    case False{}: {==}
    case True{}: {==}

def halve_digit(+b: Bool,n: Nat) -> {halve(extend(b,n)) == n : Nat}:
  match n:
    case 0n: halve_zero(b)
    case 1n++p:
      %backwards(extend(b,1n+p),2n+extend(b,p),extend_next(b,p)) : {halve(_) == 1n+p : Nat}
      Equal.cong(Nat,Nat,x => 1n+x,halve(extend(b,p)),p,halve_digit(b,p))

def mag_tail_ok(b: Bool,t: H.Mag,h: finite_mag(H.Bit{b,t})) -> finite_mag(t):
  match b t:
    case False{} H.End{}: match h:
    case True{} H.End{}: Unit{}
    case False{} H.Bit{_,_}: h
    case True{} H.Bit{_,_}: h

def mag_injective(a: H.Mag,b: H.Mag,ha: finite_mag(a),hb: finite_mag(b),+same: {magnitude(a) == magnitude(b) : Nat}) ->
  {a == b : H.Mag}:
  match a b:
    case H.End{} H.End{}: {==}
    case H.End{} H.Bit{+y,+q}:
      Empty.absurd({H.End{} == H.Bit{y,q} : H.Mag},(%backwards(0n,magnitude(H.Bit{y,q}),same) : positive(_)
        magnitude_nonempty(q,y,hb)))
    case H.Bit{+x,+p} H.End{}:
      Empty.absurd({H.Bit{x,p} == H.End{} : H.Mag},(%same : positive(_)
        magnitude_nonempty(p,x,ha)))
    case H.Bit{+x,+p} H.Bit{+y,+q}:
      +vp = magnitude(p)
      +vq = magnitude(q)
      +left = extend(x,vp)
      +right = extend(y,vq)
      bit_eq = Equal.trans(Bool,x,parity(left),y,Equal.sym(Bool,parity(left),x,parity_digit(x,vp)),
        Equal.trans(Bool,parity(left),parity(right),y,Equal.cong(Nat,Bool,parity,left,right,same),parity_digit(y,vq)))
      tail_eq = Equal.trans(Nat,vp,halve(left),vq,backwards(halve(left),vp,halve_digit(x,vp)),
        Equal.trans(Nat,halve(left),halve(right),vq,Equal.cong(Nat,Nat,halve,left,right,same),halve_digit(y,vq)))
      %bit_eq : {H.Bit{x,p} == H.Bit{_,q} : H.Mag}
      Equal.cong(H.Mag,H.Mag,z => {H.Bit{x,z} : H.Mag},p,q,mag_injective(p,q,mag_tail_ok(x,p,ha),mag_tail_ok(y,q,hb),tail_eq))

def canonical_zero(s: Bool,n: Nat) -> Data:
  match s n:
    case True{} 0n: Empty
    case _ _: Unit

def opposite_sign(p: Nat,n: Nat,eq: {Nat.add(p,n) == 0n : Nat},nz: positive(n)) -> Empty:
  match p n:
    case 0n 0n: nz
    case 0n 1n+q: zero_succ_empty(q,backwards(1n+q,0n,eq))
    case 1n++k q: zero_succ_empty(Nat.add(k,q),backwards(1n+Nat.add(k,q),0n,eq))

def orientation_unique(a: Bool,b: Bool,+n: Nat,+m: Nat,ha: canonical_zero(a,n),hb: canonical_zero(b,m),
  h: integer_equal(oriented(a,n),oriented(b,m))) -> {a == b : Bool} & {n == m : Nat}:
  match a b:
    case False{} False{}:
      ({==},Equal.trans(Nat,n,Nat.add(n,0n),m,backwards(Nat.add(n,0n),n,add_right_zero(n)),
        Equal.trans(Nat,Nat.add(n,0n),Nat.add(m,0n),m,h,add_right_zero(m))))
    case True{} True{}: ({==},backwards(m,n,h))
    case False{} True{}:
      match m:
        case 0n: match hb:
        case 1n++p: Empty.absurd({False{} == True{} : Bool} & {n == 1n+p : Nat},opposite_sign(n,1n+p,h,Unit{}))
    case True{} False{}:
      match n:
        case 0n: match ha:
        case 1n++p: Empty.absurd({True{} == False{} : Bool} & {1n+p == m : Nat},opposite_sign(m,1n+p,backwards(0n,Nat.add(m,1n+p),h),Unit{}))

type Ratio is Data:
  Ratio{sign: Bool,num: H.Mag,den: H.Mag}

def encoded(r: Ratio) -> H.Rat:
  Ratio{s,n,d} = r
  H.Frac{s,n,d}

def encoded_quat(q: H.Q4<Ratio>) -> H.HQ:
  H.Q4{a,b,c,d} = q
  H.HQ{encoded(a),encoded(b),encoded(c),encoded(d)}

def ratio_value(r: Ratio) -> H.Difference<Nat>:
  Ratio{s,n,_} = r
  oriented(s,magnitude(n))

def denominator(r: Ratio) -> Nat:
  Ratio{_,_,d} = r
  magnitude(d)

def scalar_ratio(+a: Ratio,+b: Ratio) -> Data:
  integer_equal(z_times(H.Diff{denominator(b),0n},ratio_value(a)),z_times(H.Diff{denominator(a),0n},ratio_value(b)))

# Reducedness means the denominator is least among positive integral
# denominators expressing the same signed fraction.
def least_den(+a: Ratio) -> Type:
  @b: Ratio -> positive(denominator(b)) -> scalar_ratio(a,b) -> {Nat.is_le(denominator(a),denominator(b)) == True{} : Bool}

def normalized_ratio(+a: Ratio) -> Type:
  Ratio{s,n,d} = a
  finite_mag(n) & (finite_mag(d) & (positive(magnitude(d)) & (canonical_zero(s,magnitude(n)) & least_den(a))))

def normalized_quat(q: H.Q4<Ratio>) -> Type:
  H.Q4{a,b,c,d} = q
  normalized_ratio(a) & (normalized_ratio(b) & (normalized_ratio(c) & normalized_ratio(d)))

def false_family(b: Bool) -> Type:
  match b:
    case True{}: Empty
    case False{}: Unit

def false_proof(h: {False{} == True{} : Bool}) -> Empty:
  %h : false_family(_)
  Unit{}

def le_antisym(a: Nat,b: Nat,ab: {Nat.is_le(a,b) == True{} : Bool},ba: {Nat.is_le(b,a) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n: {==}
    case 1n+p 0n: Empty.absurd({1n+p == 0n : Nat},false_proof(ab))
    case 0n 1n+q: Empty.absurd({0n == 1n+q : Nat},false_proof(ba))
    case 1n++p 1n++q: Equal.cong(Nat,Nat,x => 1n+x,p,q,le_antisym(p,q,ab,ba))

def assemble_ratio(+s: Bool,+t: Bool,+n: H.Mag,+m: H.Mag,+d: H.Mag,+e: H.Mag,field_eq: {s == t : Bool} & {magnitude(n) == magnitude(m) : Nat},
  den_eq: {magnitude(d) == magnitude(e) : Nat},hn: finite_mag(n),hm: finite_mag(m),hd: finite_mag(d),he: finite_mag(e)) ->
  {encoded(Ratio{s,n,d}) == encoded(Ratio{t,m,e}) : H.Rat}:
  (st,nm) = field_eq
  %st : {H.Frac{s,n,d} == H.Frac{_,m,e} : H.Rat}
  %mag_injective(n,m,hn,hm,nm) : {H.Frac{s,n,d} == H.Frac{s,_,e} : H.Rat}
  Equal.cong(H.Mag,H.Rat,x => {H.Frac{s,n,x} : H.Rat},d,e,mag_injective(d,e,hd,he,den_eq))

def canonical_ratio_unique(+a: Ratio,+b: Ratio,ha: normalized_ratio(a),hb: normalized_ratio(b),+same: scalar_ratio(a,b)) ->
  {encoded(a) == encoded(b) : H.Rat}:
  match a b:
    case Ratio{+s,+n,+d} Ratio{+t,+m,+e}:
      (hn,(hd,(+dp,(sz,least_a)))) = ha
      (hm,(he,(+ep,(tz,least_b)))) = hb
      +va = oriented(s,magnitude(n))
      +vb = oriented(t,magnitude(m))
      +dd = positive_mag(d)
      +ee = positive_mag(e)
      ba = integer_sym(z_times(ee,va),z_times(dd,vb),same)
      +de = le_antisym(magnitude(d),magnitude(e),least_a(Ratio{t,m,e},ep,same),least_b(Ratio{s,n,d},dp,ba))
      eq = unscale_scalar(magnitude(d),va,vb,dp,(%backwards(magnitude(d),magnitude(e),de) :
        integer_equal(z_times(H.Diff{_,0n},va),z_times(dd,vb))
        same))
      assemble_ratio(s,t,n,m,d,e,orientation_unique(s,t,magnitude(n),magnitude(m),sz,tz,eq),de,hn,hm,hd,he)

def peel_factor(s: Bool,+n: Nat,+e: Nat,+mine: Nat,+other: Nat) ->
  integer_equal(z_times(H.Diff{Nat.mul(mine,other),0n},z_times(H.Diff{e,0n},oriented(s,n))),
    z_times(H.Diff{Nat.mul(e,other),0n},oriented(s,Nat.mul(n,mine)))):
  match s:
    case False{}:
      reflect_integer(e_times(H.Diff{Times{Input{2n},Input{3n}},EZero{}},e_times(positive_input(1n),positive_input(0n))),
        e_times(H.Diff{Times{Input{1n},Input{3n}},EZero{}},H.Diff{Times{Input{0n},Input{2n}},EZero{}}),[n,e,mine,other],{==})
    case True{}:
      reflect_integer(e_times(H.Diff{Times{Input{2n},Input{3n}},EZero{}},e_times(positive_input(1n),H.Diff{EZero{},Input{0n}})),
        e_times(H.Diff{Times{Input{1n},Input{3n}},EZero{}},H.Diff{EZero{},Times{Input{0n},Input{2n}}}),[n,e,mine,other],{==})

def cancel_lift(+s: Bool,+t: Bool,+n: Nat,+m: Nat,+d: Nat,+e: Nat,+p: Nat,+q: Nat,
  hp: positive(p),hq: positive(q),
  eq: integer_equal(z_times(H.Diff{Nat.mul(e,q),0n},oriented(s,Nat.mul(n,p))),z_times(H.Diff{Nat.mul(d,p),0n},oriented(t,Nat.mul(m,q))))) ->
  integer_equal(z_times(H.Diff{e,0n},oriented(s,n)),z_times(H.Diff{d,0n},oriented(t,m))):
  +a = z_times(H.Diff{e,0n},oriented(s,n))
  +b = z_times(H.Diff{d,0n},oriented(t,m))
  +scale = {H.Diff{Nat.mul(p,q),0n} : H.Difference<Nat>}
  +l = z_times(H.Diff{Nat.mul(e,q),0n},oriented(s,Nat.mul(n,p)))
  +r = z_times(H.Diff{Nat.mul(d,p),0n},oriented(t,Nat.mul(m,q)))
  right = {(%times_comm(q,p) : integer_equal(z_times(H.Diff{_,0n},b),r)
    peel_factor(t,m,d,q,p)) : integer_equal(z_times(scale,b),r)}
  unscale_scalar(Nat.mul(p,q),a,b,nat_product_positive(p,q,hp,hq),
    integer_trans(z_times(scale,a),l,z_times(scale,b),peel_factor(s,n,e,p,q),
    integer_trans(l,r,z_times(scale,b),eq,integer_sym(z_times(scale,b),r,right))))

def strip_lifted_limb(+s: Bool,+n: H.Mag,+d: H.Mag,+t: Bool,+m: H.Mag,+e: H.Mag,
  +ln: H.Mag,+lm: H.Mag,+ld: H.Mag,+le: H.Mag,+p: Nat,+q: Nat,hp: positive(p),hq: positive(q),
  pn: {magnitude(ln) == Nat.mul(magnitude(n),p) : Nat},pm: {magnitude(lm) == Nat.mul(magnitude(m),q) : Nat},
  pd: {magnitude(ld) == Nat.mul(magnitude(d),p) : Nat},pe: {magnitude(le) == Nat.mul(magnitude(e),q) : Nat},
  h: integer_equal(z_times(positive_mag(le),int_value(H.mag_difference(s,ln))),z_times(positive_mag(ld),int_value(H.mag_difference(t,lm))))) ->
  scalar_ratio(Ratio{s,n,d},Ratio{t,m,e}):
  +a = oriented(s,Nat.mul(magnitude(n),p))
  +b = oriented(t,Nat.mul(magnitude(m),q))
  +x = {H.Diff{Nat.mul(magnitude(e),q),0n} : H.Difference<Nat>}
  +y = {H.Diff{Nat.mul(magnitude(d),p),0n} : H.Difference<Nat>}
  cancel_lift(s,t,magnitude(n),magnitude(m),magnitude(d),magnitude(e),p,q,hp,hq,
    (%pe : integer_equal(z_times(H.Diff{_,0n},a),z_times(y,b))
     %pd : integer_equal(z_times(positive_mag(le),a),z_times(H.Diff{_,0n},b))
     %pn : integer_equal(z_times(positive_mag(le),oriented(s,_)),z_times(positive_mag(ld),b))
     %pm : integer_equal(z_times(positive_mag(le),oriented(s,magnitude(ln))),z_times(positive_mag(ld),oriented(t,_)))
     %polarity(s,ln) : integer_equal(z_times(positive_mag(le),_),z_times(positive_mag(ld),oriented(t,magnitude(lm))))
     %polarity(t,lm) : integer_equal(z_times(positive_mag(le),int_value(H.mag_difference(s,ln))),z_times(positive_mag(ld),_))
     h))

def join_quat(+a: H.Rat,+b: H.Rat,+c: H.Rat,+d: H.Rat,+i: H.Rat,+j: H.Rat,+k: H.Rat,+l: H.Rat,
  ai: {a == i : H.Rat},bj: {b == j : H.Rat},ck: {c == k : H.Rat},dl: {d == l : H.Rat}) ->
  {H.HQ{a,b,c,d} == H.HQ{i,j,k,l} : H.HQ}:
  %ai : {H.HQ{a,b,c,d} == H.HQ{_,j,k,l} : H.HQ}
  %bj : {H.HQ{a,b,c,d} == H.HQ{a,_,k,l} : H.HQ}
  %ck : {H.HQ{a,b,c,d} == H.HQ{a,b,_,l} : H.HQ}
  Equal.cong(H.Rat,H.HQ,z => {H.HQ{a,b,c,z} : H.HQ},d,l,dl)

def triple_pos(+a: H.Mag,+b: H.Mag,+c: H.Mag,ha: positive(magnitude(a)),hb: positive(magnitude(b)),hc: positive(magnitude(c))) ->
  positive(Nat.mul(magnitude(a),Nat.mul(magnitude(b),magnitude(c)))):
  nat_product_positive(magnitude(a),Nat.mul(magnitude(b),magnitude(c)),ha,nat_product_positive(magnitude(b),magnitude(c),hb,hc))


def quat_positive(q: H.Q4<Ratio>) -> Type:
  H.Q4{a,b,c,d} = q
  positive(denominator(a)) & (positive(denominator(b)) & (positive(denominator(c)) & positive(denominator(d))))

def coordinates_unique(+a: H.Q4<Ratio>,+b: H.Q4<Ratio>,aa: normalized_quat(a),bb: normalized_quat(b),ap: quat_positive(a),bp: quat_positive(b),
  eq: lifted_agreement(H.lift_coordinates(encoded_quat(a)),H.lift_coordinates(encoded_quat(b)))) ->
  {encoded_quat(a) == encoded_quat(b) : H.HQ}:
  H.Q4{Ratio{+as0,+an0,+ad0},Ratio{+as1,+an1,+ad1},Ratio{+as2,+an2,+ad2},Ratio{+as3,+an3,+ad3}} = a
  H.Q4{Ratio{+bs0,+bn0,+bd0},Ratio{+bs1,+bn1,+bd1},Ratio{+bs2,+bn2,+bd2},Ratio{+bs3,+bn3,+bd3}} = b
  (a0,(a1,(a2,a3))) = aa
  (b0,(b1,(b2,b3))) = bb
  (apos0,(apos1,(apos2,apos3))) = ap
  (bpos0,(bpos1,(bpos2,bpos3))) = bp
  (e0,(e1,(e2,e3))) = eq
  +ap0 = {apos0 : positive(magnitude(ad0))}
  +ap1 = {apos1 : positive(magnitude(ad1))}
  +ap2 = {apos2 : positive(magnitude(ad2))}
  +ap3 = {apos3 : positive(magnitude(ad3))}
  +bp0 = {bpos0 : positive(magnitude(bd0))}
  +bp1 = {bpos1 : positive(magnitude(bd1))}
  +bp2 = {bpos2 : positive(magnitude(bd2))}
  +bp3 = {bpos3 : positive(magnitude(bd3))}
  +alo = H.mag_mul(ad0,ad1)
  +ahi = H.mag_mul(ad2,ad3)
  +aden = H.mag_mul(alo,ahi)
  +ar0 = {Ratio{as0,an0,ad0} : Ratio}
  +ar1 = {Ratio{as1,an1,ad1} : Ratio}
  +ar2 = {Ratio{as2,an2,ad2} : Ratio}
  +ar3 = {Ratio{as3,an3,ad3} : Ratio}
  +blo = H.mag_mul(bd0,bd1)
  +bhi = H.mag_mul(bd2,bd3)
  +bden = H.mag_mul(blo,bhi)
  +br0 = {Ratio{bs0,bn0,bd0} : Ratio}
  +br1 = {Ratio{bs1,bn1,bd1} : Ratio}
  +br2 = {Ratio{bs2,bn2,bd2} : Ratio}
  +br3 = {Ratio{bs3,bn3,bd3} : Ratio}
  h0 = strip_lifted_limb(as0,an0,ad0,bs0,bn0,bd0,
    H.mag_mul(H.mag_mul(an0,ad1),ahi),H.mag_mul(H.mag_mul(bn0,bd1),bhi),aden,bden,
    Nat.mul(magnitude(ad1),Nat.mul(magnitude(ad2),magnitude(ad3))),Nat.mul(magnitude(bd1),Nat.mul(magnitude(bd2),magnitude(bd3))),
    triple_pos(ad1,ad2,ad3,ap1,ap2,ap3),triple_pos(bd1,bd2,bd3,bp1,bp2,bp3),
    three_factors(an0,ad1,ad2,ad3),three_factors(bn0,bd1,bd2,bd3),three_factors(ad0,ad1,ad2,ad3),three_factors(bd0,bd1,bd2,bd3),e0)
  h1 = strip_lifted_limb(as1,an1,ad1,bs1,bn1,bd1,
    H.mag_mul(H.mag_mul(an1,ad0),ahi),H.mag_mul(H.mag_mul(bn1,bd0),bhi),aden,bden,
    Nat.mul(magnitude(ad0),Nat.mul(magnitude(ad2),magnitude(ad3))),Nat.mul(magnitude(bd0),Nat.mul(magnitude(bd2),magnitude(bd3))),
    triple_pos(ad0,ad2,ad3,ap0,ap2,ap3),triple_pos(bd0,bd2,bd3,bp0,bp2,bp3),
    three_factors(an1,ad0,ad2,ad3),three_factors(bn1,bd0,bd2,bd3),common_factor_b(ad0,ad1,ad2,ad3),common_factor_b(bd0,bd1,bd2,bd3),e1)
  h2 = strip_lifted_limb(as2,an2,ad2,bs2,bn2,bd2,
    H.mag_mul(H.mag_mul(an2,ad3),alo),H.mag_mul(H.mag_mul(bn2,bd3),blo),aden,bden,
    Nat.mul(magnitude(ad3),Nat.mul(magnitude(ad0),magnitude(ad1))),Nat.mul(magnitude(bd3),Nat.mul(magnitude(bd0),magnitude(bd1))),
    triple_pos(ad3,ad0,ad1,ap3,ap0,ap1),triple_pos(bd3,bd0,bd1,bp3,bp0,bp1),
    three_factors(an2,ad3,ad0,ad1),three_factors(bn2,bd3,bd0,bd1),common_factor_c(ad0,ad1,ad2,ad3),common_factor_c(bd0,bd1,bd2,bd3),e2)
  h3 = strip_lifted_limb(as3,an3,ad3,bs3,bn3,bd3,
    H.mag_mul(H.mag_mul(an3,ad2),alo),H.mag_mul(H.mag_mul(bn3,bd2),blo),aden,bden,
    Nat.mul(magnitude(ad2),Nat.mul(magnitude(ad0),magnitude(ad1))),Nat.mul(magnitude(bd2),Nat.mul(magnitude(bd0),magnitude(bd1))),
    triple_pos(ad2,ad0,ad1,ap2,ap0,ap1),triple_pos(bd2,bd0,bd1,bp2,bp0,bp1),
    three_factors(an3,ad2,ad0,ad1),three_factors(bn3,bd2,bd0,bd1),common_factor_d(ad0,ad1,ad2,ad3),common_factor_d(bd0,bd1,bd2,bd3),e3)
  join_quat(encoded(ar0),encoded(ar1),encoded(ar2),encoded(ar3),encoded(br0),encoded(br1),encoded(br2),encoded(br3),
    canonical_ratio_unique(ar0,br0,a0,b0,h0),
    canonical_ratio_unique(ar1,br1,a1,b1,h1),
    canonical_ratio_unique(ar2,br2,a2,b2,h2),
    canonical_ratio_unique(ar3,br3,a3,b3,h3))

def combination(n: Nat,d: Nat,x: H.Difference<Nat>,y: H.Difference<Nat>) -> H.Difference<Nat>:
  z_plus(z_times(H.Diff{n,0n},x),z_times(H.Diff{d,0n},y))

def bezout(+n: Nat,+d: Nat) -> Data:
  Sigma<&2,&2,H.Difference<Nat>,x => Sigma<&2,&2,H.Difference<Nat>,y => integer_equal(combination(n,d,x,y),z_one())>>

def bezout_one_den(+n: Nat) -> bezout(n,1n):
  Tuple{z_zero(),Tuple{z_one(),
    reflect_integer(e_plus(e_times(positive_input(0n),e_zero()),e_times(e_one(),e_one())),e_one(),[n],{==})}}

def bezout_one_num(+d: Nat) -> bezout(1n,d):
  Tuple{z_one(),Tuple{z_zero(),
    reflect_integer(e_plus(e_times(e_one(),e_one()),e_times(positive_input(0n),e_zero())),e_one(),[d],{==})}}

def euclid_combination(+d: Nat,+r: Nat,+q: Nat,+x: H.Difference<Nat>,+y: H.Difference<Nat>) ->
  integer_equal(combination(Nat.add(Nat.mul(q,d),r),d,y,z_minus(x,z_times(H.Diff{q,0n},y))),combination(d,r,x,y)):
  H.Diff{a,b} = x
  H.Diff{c,e} = y
  +i = unknown(3n)
  +j = unknown(5n)
  +den = positive_input(0n)
  +rem = positive_input(1n)
  +quot = positive_input(2n)
  reflect_integer(e_plus(e_times(H.Diff{Sum{Times{Input{2n},Input{0n}},Input{1n}},EZero{}},j),e_times(den,e_minus(i,e_times(quot,j)))),
    e_plus(e_times(den,i),e_times(rem,j)),[d,r,q,a,b,c,e],{==})

def bezout_step(+d: Nat,+r: Nat,+q: Nat,ih: bezout(d,r)) -> bezout(Nat.add(Nat.mul(q,d),r),d):
  Tuple{+x,Tuple{+y,h}} = ih
  +next = z_minus(x,z_times(H.Diff{q,0n},y))
  Tuple{y,Tuple{next,integer_trans(combination(Nat.add(Nat.mul(q,d),r),d,y,next),combination(d,r,x,y),z_one(),
    euclid_combination(d,r,q,x,y),h)}}

def euclid_sum(+q: H.Mag,+b: H.Mag,+r: H.Mag) ->
  {magnitude(H.adc(H.mag_mul(q,b),r,False{})) == Nat.add(Nat.mul(magnitude(q),magnitude(b)),magnitude(r)) : Nat}:
  +v = H.mag_mul(q,b)
  %backwards(magnitude(H.adc(v,r,False{})),Nat.add(magnitude(v),Nat.add(magnitude(r),0n)),adc_value(v,r,False{})) :
    {_ == Nat.add(Nat.mul(magnitude(q),magnitude(b)),magnitude(r)) : Nat}
  sum_cong(magnitude(v),Nat.mul(magnitude(q),magnitude(b)),Nat.add(magnitude(r),0n),magnitude(r),mag_product_value(q,b),add_right_zero(magnitude(r)))

def certified_bezout(+q: H.Mag,+r: H.Mag,+a: H.Mag,+b: H.Mag,
  certificate: Maybe<&2,{H.adc(H.mag_mul(q,b),r,False{}) == a : H.Mag}>,+fuel: Nat,
  ih: {H.coprime(fuel,b,r) == True{} : Bool} -> bezout(magnitude(b),magnitude(r)),
  ok: {H.euclid_continue(a,H.adc(H.mag_mul(q,b),r,False{}),certificate,r,z => H.coprime(fuel,b,z)) == True{} : Bool}) ->
  bezout(magnitude(a),magnitude(b)):
  match certificate:
    case None{}: Empty.absurd(bezout(magnitude(a),magnitude(b)),false_proof(ok))
    case Some{eq}:
      +built = H.adc(H.mag_mul(q,b),r,False{})
      %Equal.cong(H.Mag,Nat,magnitude,built,a,eq) : bezout(_,magnitude(b))
      %backwards(magnitude(built),Nat.add(Nat.mul(magnitude(q),magnitude(b)),magnitude(r)),euclid_sum(q,b,r)) : bezout(_,magnitude(b))
      bezout_step(magnitude(b),magnitude(r),magnitude(q),ih(ok))

def euclid_bezout(pair: H.Mag & H.Mag,+a: H.Mag,+b: H.Mag,+fuel: Nat,
  ih: @r:H.Mag -> {H.coprime(fuel,b,r) == True{} : Bool} -> bezout(magnitude(b),magnitude(r)),
  ok: {H.euclid_descent(pair,a,b,z => H.coprime(fuel,b,z)) == True{} : Bool}) -> bezout(magnitude(a),magnitude(b)):
  (+q,+r) = pair
  certified_bezout(q,r,a,b,H.same_mag(H.adc(H.mag_mul(q,b),r,False{}),a),fuel,ih(r),ok)

def one_numerator(a: H.Mag,h: {H.is_one_mag(a) == True{} : Bool}) -> bezout(magnitude(a),0n):
  match a:
    case H.Bit{True{},H.End{}}: bezout_one_num(0n)
    case H.End{}: Empty.absurd(bezout(0n,0n),false_proof(h))
    case H.Bit{False{},t}: Empty.absurd(bezout(magnitude(H.Bit{False{},t}),0n),false_proof(h))
    case H.Bit{True{},H.Bit{b,t}}: Empty.absurd(bezout(magnitude(H.Bit{True{},H.Bit{b,t}}),0n),false_proof(h))

def certified_primitive(fuel: Nat,+a: H.Mag,b: H.Mag,h: {H.coprime(fuel,a,b) == True{} : Bool}) ->
  bezout(magnitude(a),magnitude(b)):
  match fuel b:
    case _ H.End{}: one_numerator(a,h)
    case _ H.Bit{True{},H.End{}}: bezout_one_den(magnitude(a))
    case 0n H.Bit{False{},t}: Empty.absurd(bezout(magnitude(a),magnitude(H.Bit{False{},t})),false_proof(h))
    case 0n H.Bit{True{},H.Bit{l,t}}: Empty.absurd(bezout(magnitude(a),magnitude(H.Bit{True{},H.Bit{l,t}})),false_proof(h))
    case 1n++p H.Bit{False{},t}:
      +d = {H.Bit{False{},t} : H.Mag}
      euclid_bezout(H.mag_divmod(a,d),a,d,p,r => ok => certified_primitive(p,d,r,ok),h)
    case 1n++p H.Bit{True{},H.Bit{l,t}}:
      +d = {H.Bit{True{},H.Bit{l,t}} : H.Mag}
      euclid_bezout(H.mag_divmod(a,d),a,d,p,r => ok => certified_primitive(p,d,r,ok),h)

def le_from_zero(n: Nat) -> {Nat.is_le(0n,n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+_: {==}

def le_plus_right(n: Nat,+m: Nat) -> {Nat.is_le(n,Nat.add(n,m)) == True{} : Bool}:
  match n:
    case 0n: le_from_zero(m)
    case 1n+p: le_plus_right(p,m)

def swap_front_nat(+a: Nat,+b: Nat,+c: Nat) -> {Nat.add(a,Nat.add(b,c)) == Nat.add(b,Nat.add(a,c)) : Nat}:
  reflect(Sum{Input{0n},Sum{Input{1n},Input{2n}}},Sum{Input{1n},Sum{Input{0n},Input{2n}}},[a,b,c],{==})

def positive_multiple_le(p: Nat,n: Nat,+d: Nat,+e: Nat,ep: positive(e),h: {Nat.mul(p,d) == Nat.add(e,Nat.mul(n,d)) : Nat}) ->
  {Nat.is_le(d,e) == True{} : Bool}:
  match p n:
    case 0n m:
      Empty.absurd({Nat.is_le(d,e) == True{} : Bool},(%backwards(0n,Nat.add(e,Nat.mul(m,d)),h) : positive(_)
        positive_sum(e,Nat.mul(m,d),ep)))
    case 1n++q 0n:
      eq = Equal.trans(Nat,Nat.add(d,Nat.mul(q,d)),Nat.add(e,0n),e,h,add_right_zero(e))
      %eq : {Nat.is_le(d,_) == True{} : Bool}
      le_plus_right(d,Nat.mul(q,d))
    case 1n++q 1n++m:
      eq = Equal.trans(Nat,Nat.add(d,Nat.mul(q,d)),Nat.add(e,Nat.add(d,Nat.mul(m,d))),Nat.add(d,Nat.add(e,Nat.mul(m,d))),h,
        swap_front_nat(e,d,Nat.mul(m,d)))
      positive_multiple_le(q,m,d,e,ep,cancel_sum(d,Nat.mul(q,d),Nat.add(e,Nat.mul(m,d)),eq))

def denominator_divides(+d: Nat,+e: Nat,x: H.Difference<Nat>,ep: positive(e),
  h: integer_equal(z_times(H.Diff{d,0n},x),H.Diff{e,0n})) -> {Nat.is_le(d,e) == True{} : Bool}:
  H.Diff{+p,+n} = x
  +left = Nat.add(Nat.add(Nat.mul(d,p),0n),0n)
  +right = Nat.add(e,Nat.add(Nat.mul(d,n),0n))
  a = reflect(Times{Input{1n},Input{0n}},Sum{Sum{Times{Input{0n},Input{1n}},EZero{}},EZero{}},[d,p],{==})
  b = reflect(Sum{Input{1n},Sum{Times{Input{0n},Input{2n}},EZero{}}},Sum{Input{1n},Times{Input{2n},Input{0n}}},[d,e,n],{==})
  positive_multiple_le(p,n,d,e,ep,Equal.trans(Nat,Nat.mul(p,d),left,Nat.add(e,Nat.mul(n,d)),a,
    Equal.trans(Nat,left,right,Nat.add(e,Nat.mul(n,d)),h,b)))

def signed_coefficient(s: Bool,x: H.Difference<Nat>) -> H.Difference<Nat>:
  match s:
    case False{}: x
    case True{}: z_negative(x)

def signed_bezout_term(s: Bool,+n: Nat,+x: H.Difference<Nat>) ->
  integer_equal(z_times(oriented(s,n),signed_coefficient(s,x)),z_times(H.Diff{n,0n},x)):
  match s x:
    case False{} H.Diff{p,m}: integer_refl(z_times(H.Diff{n,0n},H.Diff{p,m}))
    case True{} H.Diff{p,m}:
      reflect_integer(e_times(H.Diff{EZero{},Input{2n}},e_negative(unknown(0n))),e_times(positive_input(2n),unknown(0n)),[p,m,n],{==})

def multiply_combination(+a: H.Difference<Nat>,+x: H.Difference<Nat>,+b: H.Difference<Nat>,+y: H.Difference<Nat>,+k: Nat) ->
  integer_equal(z_times(H.Diff{k,0n},z_plus(z_times(a,x),z_times(b,y))),
    z_plus(z_times(z_times(H.Diff{k,0n},a),x),z_times(z_times(H.Diff{k,0n},b),y))):
  H.Diff{ap,an} = a
  H.Diff{xp,xn} = x
  H.Diff{bp,bn} = b
  H.Diff{yp,yn} = y
  +c = positive_input(8n)
  +i = unknown(0n)
  +j = unknown(2n)
  +l = unknown(4n)
  +m = unknown(6n)
  reflect_integer(e_times(c,e_plus(e_times(i,j),e_times(l,m))),
    e_plus(e_times(e_times(c,i),j),e_times(e_times(c,l),m)),[ap,an,xp,xn,bp,bn,yp,yn,k],{==})

def least_from_identity(+n: H.Difference<Nat>,+d: Nat,+x: H.Difference<Nat>,+y: H.Difference<Nat>,+m: H.Difference<Nat>,+e: Nat,ep: positive(e),
  identity: integer_equal(z_plus(z_times(n,x),z_times(H.Diff{d,0n},y)),z_one()),
  same: integer_equal(z_times(H.Diff{e,0n},n),z_times(H.Diff{d,0n},m))) -> {Nat.is_le(d,e) == True{} : Bool}:
  +dd = {H.Diff{d,0n} : H.Difference<Nat>}
  +ee = {H.Diff{e,0n} : H.Difference<Nat>}
  +coefficient = z_plus(z_times(m,x),z_times(ee,y))
  +l = z_times(dd,coefficient)
  +inner = z_plus(z_times(n,x),z_times(dd,y))
  +r = z_times(ee,inner)
  +left = z_plus(z_times(z_times(dd,m),x),z_times(z_times(dd,ee),y))
  +right = z_plus(z_times(z_times(ee,n),x),z_times(z_times(ee,dd),y))
  h = plus_cong(z_times(z_times(dd,m),x),z_times(z_times(ee,n),x),z_times(z_times(dd,ee),y),z_times(z_times(ee,dd),y),
    times_cong(z_times(dd,m),z_times(ee,n),x,x,integer_sym(z_times(ee,n),z_times(dd,m),same),integer_refl(x)),
    times_cong(z_times(dd,ee),z_times(ee,dd),y,y,times_commutes(dd,ee),integer_refl(y)))
  denominator_divides(d,e,coefficient,ep,integer_trans(l,left,ee,multiply_combination(m,x,ee,y,d),
    integer_trans(left,right,ee,h,integer_trans(right,r,ee,integer_sym(r,right,multiply_combination(n,x,dd,y,e)),
    integer_trans(r,z_times(ee,z_one()),ee,times_cong(ee,ee,inner,z_one(),integer_refl(ee),identity),strip_one(ee))))))

def least_other(+v: H.Difference<Nat>,+d: Nat,+x: H.Difference<Nat>,+y: H.Difference<Nat>,+b: Ratio,ep: positive(denominator(b)),
  identity: integer_equal(z_plus(z_times(v,x),z_times(H.Diff{d,0n},y)),z_one()),
  same: integer_equal(z_times(H.Diff{denominator(b),0n},v),z_times(H.Diff{d,0n},ratio_value(b)))) -> {Nat.is_le(d,denominator(b)) == True{} : Bool}:
  least_from_identity(v,d,x,y,ratio_value(b),denominator(b),ep,identity,same)

def least_from_bezout(+s: Bool,+n: H.Mag,+d: H.Mag,primitive: bezout(magnitude(n),magnitude(d))) -> least_den(Ratio{s,n,d}):
  Tuple{+x,Tuple{+y,h}} = primitive
  +v = oriented(s,magnitude(n))
  +dd = positive_mag(d)
  +signed_x = signed_coefficient(s,x)
  +tail = z_times(dd,y)
  +lhs = z_plus(z_times(v,signed_x),tail)
  +rhs = combination(magnitude(n),magnitude(d),x,y)
  proof = integer_trans(lhs,rhs,z_one(),plus_cong(z_times(v,signed_x),z_times(positive_mag(n),x),tail,tail,
    signed_bezout_term(s,magnitude(n),x),integer_refl(tail)),h)
  b => ep => same => least_other(v,magnitude(d),signed_x,y,b,ep,proof,same)

def both_left(a: Bool,b: Bool,h: {a && b == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case False{}: h
    case True{}: {==}

def both_right(a: Bool,b: Bool,h: {a && b == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case False{}: Empty.absurd({b == True{} : Bool},false_proof(h))
    case True{}: h

def width_is_finite(fuel: Nat,m: H.Mag,h: {H.mag_valid(fuel,m) == True{} : Bool}) -> finite_mag(m):
  match fuel m:
    case _ H.End{}: Unit{}
    case 0n H.Bit{+b,+t}: Empty.absurd(finite_mag(H.Bit{b,t}),false_proof(h))
    case 1n+_ H.Bit{False{},H.End{}}: false_proof(h)
    case 1n+_ H.Bit{True{},H.End{}}: Unit{}
    case 1n+p H.Bit{False{},H.Bit{b,t}}: width_is_finite(p,H.Bit{b,t},h)
    case 1n+p H.Bit{True{},H.Bit{b,t}}: width_is_finite(p,H.Bit{b,t},h)

def impossible_neg_zero(d: H.Mag,h: {H.signed_den_ok(True{},H.End{},d) == True{} : Bool}) -> Empty:
  match d:
    case H.End{}: false_proof(h)
    case H.Bit{_,_}: false_proof(h)

def positive_zero_rule(n: Nat,h: positive(n)) -> canonical_zero(True{},n):
  match n:
    case 0n: h
    case 1n+_: Unit{}

def normal_sign(s: Bool,n: H.Mag,d: H.Mag,hn: finite_mag(n),h: {H.signed_den_ok(s,n,d) == True{} : Bool}) -> canonical_zero(s,magnitude(n)):
  match s n:
    case False{} _: Unit{}
    case True{} H.End{}: impossible_neg_zero(d,h)
    case True{} H.Bit{+b,+t}: positive_zero_rule(magnitude(H.Bit{b,t}),magnitude_nonempty(t,b,hn))

def den_not_empty(s: Bool,n: H.Mag,h: {H.signed_den_ok(s,n,H.End{}) == True{} : Bool}) -> Empty:
  match s n:
    case False{} H.End{}: false_proof(h)
    case True{} H.End{}: false_proof(h)
    case False{} H.Bit{_,_}: false_proof(h)
    case True{} H.Bit{_,_}: false_proof(h)

def normal_den(s: Bool,n: H.Mag,d: H.Mag,hd: finite_mag(d),h: {H.signed_den_ok(s,n,d) == True{} : Bool}) -> positive(magnitude(d)):
  match d:
    case H.End{}: den_not_empty(s,n,h)
    case H.Bit{+b,+t}: magnitude_nonempty(t,b,hd)

def wire_idempotent(+s: Bool,+n: H.Mag,d: H.Mag,
  fits: {H.mag_valid(256n,n) && H.mag_valid(256n,d) == True{} : Bool},
  +ok: {H.storage_form(s,n,d) == True{} : Bool}) -> {H.rat_admit(H.Frac{s,n,d}) == H.Frac{s,n,d} : H.Rat}:
  match d:
    case H.End{}:
      Empty.absurd({H.rat_admit(H.Frac{s,n,H.End{}}) == H.Frac{s,n,H.End{}} : H.Rat},
        den_not_empty(s,n,both_left(H.signed_den_ok(s,n,H.End{}),H.coprime(2n,n,H.End{}),ok)))
    case H.Bit{+b,+t}:
      +den = {H.Bit{b,t} : H.Mag}
      %Equal.sym(Bool,H.mag_valid(256n,n) && H.mag_valid(256n,den),True{},fits) :
        {H.wire_fraction(_,s,n,den) == H.Frac{s,n,den} : H.Rat}
      %Equal.sym(Bool,H.storage_form(s,n,den),True{},ok) :
        {H.normalized_size(_,s,n,den) == H.Frac{s,n,den} : H.Rat}
      {==}

def scalar_certificate(q: H.Rat) -> Type:
  match q:
    case H.Invalid{_}: Unit
    case H.Frac{+s,+n,+d}: normalized_ratio(Ratio{s,n,d}) & (positive(magnitude(d)) & {H.rat_admit(H.Frac{s,n,d}) == H.Frac{s,n,d} : H.Rat})

def form_certificate(+s: Bool,+n: H.Mag,+d: H.Mag,
  +fits: {H.mag_valid(256n,n) && H.mag_valid(256n,d) == True{} : Bool},
  +ok: {H.storage_form(s,n,d) == True{} : Bool}) -> scalar_certificate(H.Frac{s,n,d}):
  +bn = H.mag_valid(256n,n)
  +bd = H.mag_valid(256n,d)
  +sign = H.signed_den_ok(s,n,d)
  +fuel = {2n+Nat.double(H.width(d)) : Nat}
  +rel = H.coprime(fuel,n,d)
  +hn = width_is_finite(256n,n,both_left(bn,bd,fits))
  +hd = width_is_finite(256n,d,both_right(bn,bd,fits))
  +signed = both_left(sign,rel,ok)
  +pos = normal_den(s,n,d,hd,signed)
  minimal = least_from_bezout(s,n,d,certified_primitive(fuel,n,d,both_right(sign,rel,ok)))
  ((hn,(hd,(pos,(normal_sign(s,n,d,hn,signed),minimal)))),(pos,wire_idempotent(s,n,d,fits,ok)))

def normalized_certificate(ok: Bool,+s: Bool,+n: H.Mag,+d: H.Mag,
  fits: {H.mag_valid(256n,n) && H.mag_valid(256n,d) == True{} : Bool},eq: {H.storage_form(s,n,d) == ok : Bool}) ->
  scalar_certificate(H.normalized_size(ok,s,n,d)):
  match ok:
    case False{}: Unit{}
    case True{}: form_certificate(s,n,d,fits,eq)

def size_certificate(fits: Bool,+s: Bool,+n: H.Mag,+d: H.Mag,
  eq: {H.mag_valid(256n,n) && H.mag_valid(256n,d) == fits : Bool}) ->
  scalar_certificate(H.storage_size(fits,s,n,d)):
  match fits:
    case False{}: Unit{}
    case True{}: normalized_certificate(H.storage_form(s,n,d),s,n,d,eq,{==})

def public_limit_certificate(q: H.Rat) -> scalar_certificate(H.limit(q)):
  match q:
    case H.Invalid{_}: Unit{}
    case H.Frac{s,+n,+d}: size_certificate(H.mag_valid(256n,n) && H.mag_valid(256n,d),s,n,d,{==})

def wire_certificate(fits: Bool,+s: Bool,+n: H.Mag,d: H.Mag,
  eq: {H.mag_valid(256n,n) && H.mag_valid(256n,d) == fits : Bool}) ->
  scalar_certificate(H.wire_fraction(fits,s,n,d)):
  match fits d:
    case False{} H.End{}: Unit{}
    case False{} H.Bit{_,_}: Unit{}
    case True{} H.End{}: Unit{}
    case True{} H.Bit{+b,+t}:
      +den = {H.Bit{b,t} : H.Mag}
      normalized_certificate(H.storage_form(s,n,den),s,n,den,eq,{==})

def public_admission_certificate(q: H.Rat) -> scalar_certificate(H.rat_admit(q)):
  match q:
    case H.Invalid{_}: Unit{}
    case H.Frac{s,+n,+d}: wire_certificate(H.mag_valid(256n,n) && H.mag_valid(256n,d),s,n,d,{==})

def complete_certificate(q: H.HQ) -> Type:
  H.HQ{a,b,c,d} = q
  scalar_certificate(a) & (scalar_certificate(b) & (scalar_certificate(c) & scalar_certificate(d)))

def read_size_certificate(q: H.HQ) -> complete_certificate(H.finish_hq(q)):
  H.HQ{a,b,c,d} = q
  (public_limit_certificate(a),(public_limit_certificate(b),(public_limit_certificate(c),public_limit_certificate(d))))

def read_certificate(+s: H.HQ,+k: H.HQ) -> complete_certificate(H.read(s,k)):
  read_size_certificate(H.work_mul(H.hq_admit(s),H.hq_admit(k)))

def admit_certificate(q: H.HQ) -> complete_certificate(H.hq_admit(q)):
  H.HQ{a,b,c,d} = q
  (public_admission_certificate(a),(public_admission_certificate(b),(public_admission_certificate(c),public_admission_certificate(d))))

def unpack_ratio(q: H.Rat) -> Ratio:
  match q:
    case H.Frac{s,n,d}: Ratio{s,n,d}
    case H.Invalid{_}: Ratio{False{},H.End{},H.one_mag()}

def unpack_quat(q: H.HQ) -> H.Q4<Ratio>:
  H.HQ{a,b,c,d} = q
  H.Q4{unpack_ratio(a),unpack_ratio(b),unpack_ratio(c),unpack_ratio(d)}

def no_cut_family(c: Maybe<&2,H.Cut>) -> Data:
  match c:
    case None{}: Empty
    case Some{_}: Unit

def no_cut_contradiction(c: H.Cut,h: {Some{c} == None{} : Maybe<&2,H.Cut>}) -> Empty:
  %h : no_cut_family(_)
  Unit{}

def field_evidence(q: H.HQ) -> Type:
  +parts = unpack_quat(q)
  {q == encoded_quat(parts) : H.HQ} & (normalized_quat(parts) & (quat_positive(parts) &
    ({H.hq_admit(q) == q : H.HQ} & positive_den(H.lift_coordinates(q)))))

def pack_certificates(+a: Ratio,+b: Ratio,+c: Ratio,+d: Ratio,
  ca: normalized_ratio(a) & (positive(denominator(a)) & {H.rat_admit(encoded(a)) == encoded(a) : H.Rat}),
  cb: normalized_ratio(b) & (positive(denominator(b)) & {H.rat_admit(encoded(b)) == encoded(b) : H.Rat}),
  cc: normalized_ratio(c) & (positive(denominator(c)) & {H.rat_admit(encoded(c)) == encoded(c) : H.Rat}),
  cd: normalized_ratio(d) & (positive(denominator(d)) & {H.rat_admit(encoded(d)) == encoded(d) : H.Rat})) ->
  field_evidence(encoded_quat(H.Q4{a,b,c,d})):
  Ratio{+sa,+na,+da} = a
  Ratio{+sb,+nb,+db} = b
  Ratio{+sc,+nc,+dc} = c
  Ratio{+sd,+nd,+dd} = d
  (ra,(+pa,ea)) = ca
  (rb,(+pb,eb)) = cb
  (rc,(+pc,ec)) = cc
  (rd,(+pd,ed)) = cd
  +qa = {H.Frac{sa,na,da} : H.Rat}
  +qb = {H.Frac{sb,nb,db} : H.Rat}
  +qc = {H.Frac{sc,nc,dc} : H.Rat}
  +qd = {H.Frac{sd,nd,dd} : H.Rat}
  canonical = join_quat(H.rat_admit(qa),H.rat_admit(qb),H.rat_admit(qc),H.rat_admit(qd),qa,qb,qc,qd,ea,eb,ec,ed)
  positive_d = mag_product_positive(H.mag_mul(da,db),H.mag_mul(dc,dd),mag_product_positive(da,db,pa,pb),mag_product_positive(dc,dd,pc,pd))
  ({==},((ra,(rb,(rc,rd))),((pa,(pb,(pc,pd))),(canonical,positive_d))))

def extract_fields(q: H.HQ,h: complete_certificate(q),ok: {H.failure(q) == None{} : Maybe<&2,H.Cut>}) -> field_evidence(q):
  match q:
    case H.HQ{H.Invalid{c0},H.Invalid{c1},H.Invalid{c2},H.Invalid{c3}}: Empty.absurd(field_evidence(H.HQ{H.Invalid{c0},H.Invalid{c1},H.Invalid{c2},H.Invalid{c3}}),no_cut_contradiction(c0,ok))
    case H.HQ{H.Invalid{c0},H.Invalid{c1},H.Invalid{c2},H.Frac{s3,n3,d3}}: Empty.absurd(field_evidence(H.HQ{H.Invalid{c0},H.Invalid{c1},H.Invalid{c2},H.Frac{s3,n3,d3}}),no_cut_contradiction(c0,ok))
    case H.HQ{H.Invalid{c0},H.Invalid{c1},H.Frac{s2,n2,d2},H.Invalid{c3}}: Empty.absurd(field_evidence(H.HQ{H.Invalid{c0},H.Invalid{c1},H.Frac{s2,n2,d2},H.Invalid{c3}}),no_cut_contradiction(c0,ok))
    case H.HQ{H.Invalid{c0},H.Invalid{c1},H.Frac{s2,n2,d2},H.Frac{s3,n3,d3}}: Empty.absurd(field_evidence(H.HQ{H.Invalid{c0},H.Invalid{c1},H.Frac{s2,n2,d2},H.Frac{s3,n3,d3}}),no_cut_contradiction(c0,ok))
    case H.HQ{H.Invalid{c0},H.Frac{s1,n1,d1},H.Invalid{c2},H.Invalid{c3}}: Empty.absurd(field_evidence(H.HQ{H.Invalid{c0},H.Frac{s1,n1,d1},H.Invalid{c2},H.Invalid{c3}}),no_cut_contradiction(c0,ok))
    case H.HQ{H.Invalid{c0},H.Frac{s1,n1,d1},H.Invalid{c2},H.Frac{s3,n3,d3}}: Empty.absurd(field_evidence(H.HQ{H.Invalid{c0},H.Frac{s1,n1,d1},H.Invalid{c2},H.Frac{s3,n3,d3}}),no_cut_contradiction(c0,ok))
    case H.HQ{H.Invalid{c0},H.Frac{s1,n1,d1},H.Frac{s2,n2,d2},H.Invalid{c3}}: Empty.absurd(field_evidence(H.HQ{H.Invalid{c0},H.Frac{s1,n1,d1},H.Frac{s2,n2,d2},H.Invalid{c3}}),no_cut_contradiction(c0,ok))
    case H.HQ{H.Invalid{c0},H.Frac{s1,n1,d1},H.Frac{s2,n2,d2},H.Frac{s3,n3,d3}}: Empty.absurd(field_evidence(H.HQ{H.Invalid{c0},H.Frac{s1,n1,d1},H.Frac{s2,n2,d2},H.Frac{s3,n3,d3}}),no_cut_contradiction(c0,ok))
    case H.HQ{H.Frac{s0,n0,d0},H.Invalid{c1},H.Invalid{c2},H.Invalid{c3}}: Empty.absurd(field_evidence(H.HQ{H.Frac{s0,n0,d0},H.Invalid{c1},H.Invalid{c2},H.Invalid{c3}}),no_cut_contradiction(c1,ok))
    case H.HQ{H.Frac{s0,n0,d0},H.Invalid{c1},H.Invalid{c2},H.Frac{s3,n3,d3}}: Empty.absurd(field_evidence(H.HQ{H.Frac{s0,n0,d0},H.Invalid{c1},H.Invalid{c2},H.Frac{s3,n3,d3}}),no_cut_contradiction(c1,ok))
    case H.HQ{H.Frac{s0,n0,d0},H.Invalid{c1},H.Frac{s2,n2,d2},H.Invalid{c3}}: Empty.absurd(field_evidence(H.HQ{H.Frac{s0,n0,d0},H.Invalid{c1},H.Frac{s2,n2,d2},H.Invalid{c3}}),no_cut_contradiction(c1,ok))
    case H.HQ{H.Frac{s0,n0,d0},H.Invalid{c1},H.Frac{s2,n2,d2},H.Frac{s3,n3,d3}}: Empty.absurd(field_evidence(H.HQ{H.Frac{s0,n0,d0},H.Invalid{c1},H.Frac{s2,n2,d2},H.Frac{s3,n3,d3}}),no_cut_contradiction(c1,ok))
    case H.HQ{H.Frac{s0,n0,d0},H.Frac{s1,n1,d1},H.Invalid{c2},H.Invalid{c3}}: Empty.absurd(field_evidence(H.HQ{H.Frac{s0,n0,d0},H.Frac{s1,n1,d1},H.Invalid{c2},H.Invalid{c3}}),no_cut_contradiction(c2,ok))
    case H.HQ{H.Frac{s0,n0,d0},H.Frac{s1,n1,d1},H.Invalid{c2},H.Frac{s3,n3,d3}}: Empty.absurd(field_evidence(H.HQ{H.Frac{s0,n0,d0},H.Frac{s1,n1,d1},H.Invalid{c2},H.Frac{s3,n3,d3}}),no_cut_contradiction(c2,ok))
    case H.HQ{H.Frac{s0,n0,d0},H.Frac{s1,n1,d1},H.Frac{s2,n2,d2},H.Invalid{c3}}: Empty.absurd(field_evidence(H.HQ{H.Frac{s0,n0,d0},H.Frac{s1,n1,d1},H.Frac{s2,n2,d2},H.Invalid{c3}}),no_cut_contradiction(c3,ok))
    case H.HQ{H.Frac{s0,n0,d0},H.Frac{s1,n1,d1},H.Frac{s2,n2,d2},H.Frac{s3,n3,d3}}:
      (a,(b,(c,d))) = h
      pack_certificates(Ratio{s0,n0,d0},Ratio{s1,n1,d1},Ratio{s2,n2,d2},Ratio{s3,n3,d3},a,b,c,d)

def canonical_read_equality(+answer: H.HQ,+v: H.HQ,ca: field_evidence(answer),cv: field_evidence(v),
    same: lifted_agreement(H.lift_coordinates(answer),H.lift_coordinates(v))) -> {answer == v : H.HQ}:
  (+ea,(aa,(pa,unused_a))) = ca
  (+ev,(av,(pv,unused_v))) = cv
  +a = unpack_quat(answer)
  +b = unpack_quat(v)
  equal = coordinates_unique(a,b,aa,av,pa,pv,(%ea : lifted_agreement(H.lift_coordinates(_),H.lift_coordinates(encoded_quat(b)))
    %ev : lifted_agreement(H.lift_coordinates(answer),H.lift_coordinates(_))
    same))
  Equal.trans(H.HQ,answer,encoded_quat(a),v,ea,Equal.trans(H.HQ,encoded_quat(a),encoded_quat(b),v,equal,Equal.sym(H.HQ,v,encoded_quat(b),ev)))

def publication_certificate(raw: H.Homogeneous) -> complete_certificate(H.commit_coordinates(raw)):
  match raw:
    case H.NoCoordinates{_}: (Unit{},(Unit{},(Unit{},Unit{})))
    case H.Numerators{n,d}: read_size_certificate(H.lower_coordinates(n,d))

def checked_written(+s: H.HQ,+k: H.HQ,+v: H.HQ,+beta: H.Rat,+out: H.HQ,+h: {H.delta(s,k,v,beta,True{}) == H.Written{out} : H.CellUpdate}) ->
  complete_certificate(out):
  +raw = staged_from_inputs(s,k,v,beta)
  same = {(%h : cell_contract(s,H.commit_coordinates(raw),_)
    delta_publication(s,k,v,beta,True{})) : {out == H.commit_coordinates(raw) : H.HQ}}
  %Equal.sym(H.HQ,out,H.commit_coordinates(raw),same) : complete_certificate(_)
  publication_certificate(raw)

def recall_from_fields(+s: H.HQ,+k: H.HQ,+v: H.HQ,+out: H.HQ,+pub: {H.delta(s,k,v,H.rat_one(),True{}) == H.Written{out} : H.CellUpdate},
  +old_ok: positive_den(H.lift_coordinates(H.hq_admit(s))),+key_ok: positive_den(H.lift_coordinates(H.hq_admit(k))),
  +target_ok: positive_den(H.lift_coordinates(H.hq_admit(v))),unit: {H.norm_sq(k) == H.rat_one() : H.Rat},
  target_admitted: {H.hq_admit(v) == v : H.HQ},fields: field_evidence(out),answer_fields: field_evidence(H.read(out,k)),target_fields: field_evidence(v)) ->
  {H.read(out,k) == v : H.HQ}:
  (_ ,(_ ,(_ ,(canonical,stored_den)))) = fields
  +old = H.lift_coordinates(H.hq_admit(s))
  +key = H.lift_coordinates(H.hq_admit(k))
  +target = H.lift_coordinates(H.hq_admit(v))
  +event = H.delta(s,k,v,H.rat_one(),True{})
  same = write_recall(s,k,v,out,pub,old_ok,key_ok,target_ok,unit,canonical,
    full_den_positive(old,key,target,old_ok,key_ok,target_ok),product_den_positive(H.lift_coordinates(out),key,stored_den,key_ok))
  canonical_read_equality(H.read(out,k),v,answer_fields,target_fields,
    (%pub : lifted_agreement(H.lift_coordinates(H.read(H.updated(_),k)),H.lift_coordinates(v))
     %target_admitted : lifted_agreement(H.lift_coordinates(H.read(H.updated(event),k)),H.lift_coordinates(_))
     same))

def checked_written_recall(+s: H.HQ,+k: H.HQ,+v: H.HQ,+written: H.HQ,+publication: {H.delta(s,k,v,H.rat_one(),True{}) == H.Written{written} : H.CellUpdate},
  +old_ok: positive_den(H.lift_coordinates(H.hq_admit(s))),+key_ok: positive_den(H.lift_coordinates(H.hq_admit(k))),
  +target_ok: positive_den(H.lift_coordinates(H.hq_admit(v))),unit: {H.norm_sq(k) == H.rat_one() : H.Rat},
  +target_admitted: {H.hq_admit(v) == v : H.HQ},target_present: {H.failure(v) == None{} : Maybe<&2,H.Cut>},
  present: {H.failure(written) == None{} : Maybe<&2,H.Cut>},answer_present: {H.failure(H.read(written,k)) == None{} : Maybe<&2,H.Cut>}) ->
  {H.read(H.updated(H.delta(s,k,v,H.rat_one(),True{})),k) == v : H.HQ}:
  +old = H.lift_coordinates(H.hq_admit(s))
  +key = H.lift_coordinates(H.hq_admit(k))
  +target = H.lift_coordinates(H.hq_admit(v))
  +event = H.delta(s,k,v,H.rat_one(),True{})
  +answer = H.read(written,k)
  fields = extract_fields(written,checked_written(s,k,v,H.rat_one(),written,publication),present)
  target_fields = extract_fields(v,(%target_admitted : complete_certificate(_)
    admit_certificate(v)),target_present)
  answer_fields = extract_fields(answer,read_certificate(written,k),answer_present)
  %Equal.sym(H.CellUpdate,event,H.Written{written},publication) : {H.read(H.updated(_),k) == v : H.HQ}
  recall_from_fields(s,k,v,written,publication,old_ok,key_ok,target_ok,unit,target_admitted,fields,answer_fields,target_fields)


def kept_requires_zero(zero: Bool,out: H.CellUpdate) -> Data:
  match out:
    case H.Kept{_}: {zero == True{} : Bool}
    case _: Unit

def commit_not_kept(c: Maybe<&2,H.Cut>,old: H.HQ,new: H.HQ) ->
  kept_requires_zero(False{},H.commit_cell(c,old,new)):
  match c:
    case None{}: Unit{}
    case Some{_}: Unit{}

def delta_zero_reason(c: Maybe<&2,H.Cut>,z: Bool,ok: Bool,+old: H.HQ,s: H.Homogeneous,k: H.Homogeneous,r: H.Homogeneous,b: H.Rat) ->
  kept_requires_zero(z,H.residual_step(c,z,ok,old,s,k,r,b)):
  match c z ok:
    case Some{_} _ _: Unit{}
    case None{} True{} _: {==}
    case None{} False{} False{}: Unit{}
    case None{} False{} True{}:
      +new = H.commit_coordinates(H.staged_correction(s,k,r,b))
      commit_not_kept(H.failure(new),old,new)

def kept_delta_zero(+s: H.HQ,+k: H.HQ,+v: H.HQ,+b: H.Rat,+out: H.HQ,
  unit: {H.norm_sq(k) == H.rat_one() : H.Rat},pub: {H.delta(s,k,v,b,True{}) == H.Kept{out} : H.CellUpdate}) ->
  {H.homogeneous_zero(current_residual(s,k,v)) == True{} : Bool}:
  +key = H.hq_admit(k)
  +value = H.hq_admit(v)
  +res = current_residual(s,k,v)
  +zero = H.homogeneous_zero(res)
  %pub : kept_requires_zero(zero,_)
  %Equal.sym(H.Rat,H.norm_sq(k),H.rat_one(),unit) : kept_requires_zero(zero,H.unit_step(_,s,key,value,b))
  delta_zero_reason(H.homogeneous_error(res),zero,H.allowed_rate(b),s,H.lift_coordinates(H.hq_admit(s)),H.lift_coordinates(key),res,b)

def equal_difference(+p: H.Mag,+n: H.Mag,found: Maybe<&2,{p == n : H.Mag}>,yes: {H.equal_mag_found(p,n,found) == True{} : Bool}) ->
  integer_equal(int_value(H.Diff{p,n}),z_zero()):
  match found:
    case None{}: Empty.absurd(integer_equal(int_value(H.Diff{p,n}),z_zero()),false_proof(yes))
    case Some{eq}:
      Equal.trans(Nat,Nat.add(magnitude(p),0n),magnitude(p),magnitude(n),add_right_zero(magnitude(p)),Equal.cong(H.Mag,Nat,magnitude,p,n,eq))

def diff_zero_value(x: H.Difference<H.Mag>,h: {H.difference_zero(x) == True{} : Bool}) -> integer_equal(int_value(x),z_zero()):
  match x:
    case H.Diff{+p,+n}: equal_difference(p,n,H.same_mag(p,n),h)

def zero_numerators(r: H.Q4<H.Difference<H.Mag>>,+d: H.Mag,+h: {H.homogeneous_zero(H.Numerators{r,d}) == True{} : Bool}) ->
  q_equal(quat_value(r),z_real(z_zero())):
  H.Q4{+a,+b,+c,+v} = r
  +w = H.difference_zero(a)
  +x = H.difference_zero(b)
  +y = H.difference_zero(c)
  +z = H.difference_zero(v)
  +lo = both_left(w && x,y && z,h)
  +hi = both_right(w && x,y && z,h)
  (diff_zero_value(a,both_left(w,x,lo)),(diff_zero_value(b,both_right(w,x,lo)),
    (diff_zero_value(c,both_left(y,z,hi)),diff_zero_value(v,both_right(y,z,hi)))))

def zero_means_read(+s: H.Q4<H.Difference<H.Mag>>,+k: H.Q4<H.Difference<H.Mag>>,+v: H.Q4<H.Difference<H.Mag>>,+a: H.Mag,+d: H.Mag,+c: H.Mag,
  zero: {H.homogeneous_zero(H.homogeneous_residual(H.Numerators{s,a},H.Numerators{k,d},H.Numerators{v,c})) == True{} : Bool}) ->
  lifted_agreement(raw_product(H.Numerators{s,a},H.Numerators{k,d}),H.Numerators{v,c}):
  +res = prepared_residual(s,k,v,a,d,c)
  +sv = quat_value(s)
  +kv = quat_value(k)
  +vv = quat_value(v)
  +ad = H.mag_mul(a,d)
  +den = {H.Diff{Nat.mul(magnitude(a),magnitude(d)),0n} : H.Difference<Nat>}
  +left = z_scale(den,vv)
  +right = z_product(z_scale(positive_mag(c),sv),kv)
  +pred = z_product(sv,kv)
  +scaled = z_scale(positive_mag(c),pred)
  h = zero_numerators(res,H.mag_mul(ad,c),zero)
  both = q_difference_zero(left,right,(%prepared_value(s,k,v,a,d,c) : q_equal(_,z_real(z_zero()))
    h))
  %Equal.sym(H.Q4<H.Difference<Nat>>,quat_value(H.integer_product(s,k)),pred,product_denotation(s,k)) :
    q_equal(z_scale(positive_mag(c),_),z_scale(positive_mag(ad),vv))
  %backwards(magnitude(ad),Nat.mul(magnitude(a),magnitude(d)),mag_product_value(a,d)) :
    q_equal(scaled,z_scale(H.Diff{_,0n},vv))
  q_trans(scaled,right,left,scale_left_product(sv,kv,magnitude(c)),q_sym(left,right,both))

def zero_recall(s: H.Homogeneous,k: H.Homogeneous,v: H.Homogeneous,hs: positive_den(s),hk: positive_den(k),hv: positive_den(v),
  h: {H.homogeneous_zero(H.homogeneous_residual(s,k,v)) == True{} : Bool}) -> lifted_agreement(raw_product(s,k),v):
  match s k v:
    case H.NoCoordinates{_} _ _: match hs:
    case H.Numerators{_,_} H.NoCoordinates{_} _: match hk:
    case H.Numerators{_,_} H.Numerators{_,_} H.NoCoordinates{_}: match hv:
    case H.Numerators{x,a} H.Numerators{y,d} H.Numerators{z,c}: zero_means_read(x,y,z,a,d,c,h)

def checked_kept_recall(+s: H.HQ,+k: H.HQ,+v: H.HQ,+out: H.HQ,+pub: {H.delta(s,k,v,H.rat_one(),True{}) == H.Kept{out} : H.CellUpdate},
  +hs: positive_den(H.lift_coordinates(H.hq_admit(s))),+hk: positive_den(H.lift_coordinates(H.hq_admit(k))),+hv: positive_den(H.lift_coordinates(H.hq_admit(v))),
  unit: {H.norm_sq(k) == H.rat_one() : H.Rat},+target_admitted: {H.hq_admit(v) == v : H.HQ},
  target_present: {H.failure(v) == None{} : Maybe<&2,H.Cut>},present: {H.failure(H.read(s,k)) == None{} : Maybe<&2,H.Cut>}) ->
  {H.read(H.updated(H.delta(s,k,v,H.rat_one(),True{})),k) == v : H.HQ}:
  +event = H.delta(s,k,v,H.rat_one(),True{})
  +old = H.lift_coordinates(H.hq_admit(s))
  +key = H.lift_coordinates(H.hq_admit(k))
  +target = H.lift_coordinates(H.hq_admit(v))
  +pred = raw_product(old,key)
  +answer = H.read(s,k)
  +lift = H.lift_coordinates(answer)
  +same_cell = {(%pub : cell_contract(s,proposed(old,key,target,H.rat_one()),_)
    delta_publication(s,k,v,H.rat_one(),True{})) : {out == s : H.HQ}}
  zero = kept_delta_zero(s,k,v,H.rat_one(),out,unit,pub)
  value = lifted_trans(lift,pred,target,product_den_positive(old,key,hs,hk),lifted_sym(pred,lift,convert_read(old,key,answer,exact_read_value(s,k))),
    zero_recall(old,key,target,hs,hk,hv,zero))
  answer_fields = extract_fields(answer,read_certificate(s,k),present)
  target_fields = extract_fields(v,(%target_admitted : complete_certificate(_)
    admit_certificate(v)),target_present)
  %Equal.sym(H.CellUpdate,event,H.Kept{out},pub) : {H.read(H.updated(_),k) == v : H.HQ}
  %Equal.sym(H.HQ,out,s,same_cell) : {H.read(_,k) == v : H.HQ}
  canonical_read_equality(answer,v,answer_fields,target_fields,(%target_admitted : lifted_agreement(lift,H.lift_coordinates(_))
    value))

def write_has_no_error(out: H.CellUpdate) -> Data:
  match out:
    case H.Written{s}: {H.failure(s) == None{} : Maybe<&2,H.Cut>}
    case _: Unit

def committed_valid(error: Maybe<&2,H.Cut>,old: H.HQ,+candidate: H.HQ,eq: {H.failure(candidate) == error : Maybe<&2,H.Cut>}) ->
  write_has_no_error(H.commit_cell(error,old,candidate)):
  match error:
    case None{}: eq
    case Some{_}: Unit{}

def staged_valid(error: Maybe<&2,H.Cut>,zero: Bool,ok: Bool,old: H.HQ,s: H.Homogeneous,k: H.Homogeneous,r: H.Homogeneous,b: H.Rat) ->
  write_has_no_error(H.residual_step(error,zero,ok,old,s,k,r,b)):
  match error zero ok:
    case Some{_} _ _: Unit{}
    case None{} True{} _: Unit{}
    case None{} False{} False{}: Unit{}
    case None{} False{} True{}:
      +candidate = H.commit_coordinates(H.staged_correction(s,k,r,b))
      committed_valid(H.failure(candidate),old,candidate,{==})

def valid_unit_write(ok: Bool,+s: H.HQ,+k: H.HQ,v: H.HQ,+b: H.Rat) -> write_has_no_error(H.unit_write(ok,s,k,v,b)):
  match ok:
    case False{}: Unit{}
    case True{}:
      +old = H.lift_coordinates(H.hq_admit(s))
      +key = H.lift_coordinates(k)
      +r = H.homogeneous_residual(old,key,H.lift_coordinates(v))
      staged_valid(H.homogeneous_error(r),H.homogeneous_zero(r),H.allowed_rate(b),s,old,key,r,b)

def valid_unit_step(length: H.Rat,s: H.HQ,k: H.HQ,v: H.HQ,b: H.Rat) -> write_has_no_error(H.unit_step(length,s,k,v,b)):
  match length:
    case H.Invalid{_}: Unit{}
    case H.Frac{sg,n,d}: valid_unit_write(H.wide_eq(H.Frac{sg,n,d},H.rat_one()),s,k,v,b)

def valid_delta(+s: H.HQ,+k: H.HQ,v: H.HQ,b: H.Rat,auth: Bool) -> write_has_no_error(H.delta(s,k,v,b,auth)):
  match auth:
    case False{}: Unit{}
    case True{}:
      +key = H.hq_admit(k)
      valid_unit_step(H.limit(H.work_dot4(key,key)),s,key,H.hq_admit(v),b)

def recall_read_case(c: Maybe<&2,H.Cut>,+q: H.HQ,v: H.HQ) -> Type:
  match c:
    case None{}: {q == v : H.HQ}
    case Some{reason}: {H.read_checked(H.failure(q),q) == Fail{reason} : Result<&2,&2,H.Cut,H.HQ>}

def decide_read(c: Maybe<&2,H.Cut>,+q: H.HQ,v: H.HQ,+eq: {H.failure(q) == c : Maybe<&2,H.Cut>},
  good: {H.failure(q) == None{} : Maybe<&2,H.Cut>} -> {q == v : H.HQ}) -> recall_read_case(c,q,v):
  match c:
    case None{}: good(eq)
    case Some{reason}:
      %Equal.sym(Maybe<&2,H.Cut>,H.failure(q),Some{reason},eq) : {H.read_checked(_,q) == Fail{reason} : Result<&2,&2,H.Cut,H.HQ>}
      {==}

def full_rate_result(+s: H.HQ,+k: H.HQ,+v: H.HQ,out: H.CellUpdate) -> Type:
  match out:
    case H.Refused{old,_}: {old == s : H.HQ}
    case H.Written{new}:
      +q = H.read(new,k)
      recall_read_case(H.failure(q),q,v)
    case H.Kept{old}:
      +q = H.read(old,k)
      recall_read_case(H.failure(q),q,v)

def full_rate_cases(out: H.CellUpdate,+s: H.HQ,+k: H.HQ,+v: H.HQ,+h: {H.delta(s,k,v,H.rat_one(),True{}) == out : H.CellUpdate},
  hs: positive_den(H.lift_coordinates(H.hq_admit(s))),hk: positive_den(H.lift_coordinates(H.hq_admit(k))),hv: positive_den(H.lift_coordinates(H.hq_admit(v))),
  unit: {H.norm_sq(k) == H.rat_one() : H.Rat},admitted: {H.hq_admit(v) == v : H.HQ},present: {H.failure(v) == None{} : Maybe<&2,H.Cut>}) ->
  full_rate_result(s,k,v,out):
  match out:
    case H.Refused{old,reason}:
      %h : cell_contract(s,H.commit_coordinates(staged_from_inputs(s,k,v,H.rat_one())),_)
      delta_publication(s,k,v,H.rat_one(),True{})
    case H.Written{+new}:
      +q = H.read(new,k)
      valid = {(%h : write_has_no_error(_)
        valid_delta(s,k,v,H.rat_one(),True{})) : {H.failure(new) == None{} : Maybe<&2,H.Cut>}}
      decide_read(H.failure(q),q,v,{==},yes =>
        (%h : {H.read(H.updated(_),k) == v : H.HQ}
          checked_written_recall(s,k,v,new,h,hs,hk,hv,unit,admitted,present,valid,yes)))
    case H.Kept{+old}:
      +event = H.delta(s,k,v,H.rat_one(),True{})
      +old_is_s = {(%h : cell_contract(s,H.commit_coordinates(staged_from_inputs(s,k,v,H.rat_one())),_)
        delta_publication(s,k,v,H.rat_one(),True{})) : {old == s : H.HQ}}
      +q = H.read(old,k)
      decide_read(H.failure(q),q,v,{==},yes =>
        (%h : {H.read(H.updated(_),k) == v : H.HQ}
          checked_kept_recall(s,k,v,old,h,hs,hk,hv,unit,admitted,present,(%old_is_s : {H.failure(H.read(_,k)) == None{} : Maybe<&2,H.Cut>}
            yes))))

def public_recall(+s: H.HQ,+k: H.HQ,+v: H.HQ,hs: positive_den(H.lift_coordinates(H.hq_admit(s))),
  hk: positive_den(H.lift_coordinates(H.hq_admit(k))),hv: positive_den(H.lift_coordinates(H.hq_admit(v))),
  unit: {H.norm_sq(k) == H.rat_one() : H.Rat},admitted: {H.hq_admit(v) == v : H.HQ},present: {H.failure(v) == None{} : Maybe<&2,H.Cut>}) ->
  full_rate_result(s,k,v,H.delta(s,k,v,H.rat_one(),True{})):
  full_rate_cases(H.delta(s,k,v,H.rat_one(),True{}),s,k,v,{==},hs,hk,hv,unit,admitted,present)

def read_den_positive(s: H.Homogeneous,k: H.Homogeneous,v: H.Homogeneous,t: H.Mag,+u: H.Mag,
  +hs: positive_den(s),+hk: positive_den(k),hv: positive_den(v),hu: positive(magnitude(u))) ->
  positive_den(raw_product(H.staged_correction(s,k,H.homogeneous_residual(s,k,v),H.Frac{False{},t,u}),k)):
  match s k v:
    case H.NoCoordinates{_} _ _: match hs:
    case H.Numerators{_,_} H.NoCoordinates{_} _: match hk:
    case H.Numerators{_,_} H.Numerators{_,_} H.NoCoordinates{_}: match hv:
    case H.Numerators{_,+a} H.Numerators{_,+d} H.Numerators{_,+c}:
      +ad = H.mag_mul(a,d)
      +f = H.mag_mul(ad,c)
      +fd = H.mag_mul(f,d)
      +w = H.mag_mul(u,fd)
      f_pos = mag_product_positive(ad,c,mag_product_positive(a,d,hs,hk),hv)
      w_pos = mag_product_positive(u,fd,hu,mag_product_positive(f,d,f_pos,hk))
      mag_product_positive(H.mag_mul(a,w),d,mag_product_positive(a,w,hs,w_pos),hk)

def descent_claim(+s: H.HQ,+k: H.HQ,+v: H.HQ,+t: H.Mag,+u: H.Mag) -> Type:
  +q = H.lift_coordinates(H.read(H.updated(H.delta(s,k,v,H.Frac{False{},t,u},True{})),k))
  +target = H.lift_coordinates(H.hq_admit(v))
  +res = current_residual(s,k,v)
  staged_observation(q,target,res,t,u) & energy_observation(q,target,res,t,u)

def descent_from_fields(+s: H.HQ,+k: H.HQ,+v: H.HQ,+t: H.Mag,+u: H.Mag,+out: H.HQ,
  +pub: {H.delta(s,k,v,H.Frac{False{},t,u},True{}) == H.Written{out} : H.CellUpdate},fields: field_evidence(out),
  +hs: positive_den(H.lift_coordinates(H.hq_admit(s))),+hk: positive_den(H.lift_coordinates(H.hq_admit(k))),+hv: positive_den(H.lift_coordinates(H.hq_admit(v))),
  hu: positive(magnitude(u)),+unit: {H.norm_sq(k) == H.rat_one() : H.Rat}) -> descent_claim(s,k,v,t,u):
  (_ ,(_ ,(_ ,(+canonical,stored0)))) = fields
  +old = H.lift_coordinates(H.hq_admit(s))
  +key = H.lift_coordinates(H.hq_admit(k))
  +target = H.lift_coordinates(H.hq_admit(v))
  +stored_pos = {stored0 : positive_den(H.lift_coordinates(out))}
  +raw_pos = read_den_positive(old,key,target,t,u,hs,hk,hv,hu)
  lawful = written_residual(s,k,v,t,u,out,pub,hs,hk,hv,unit,canonical,raw_pos,stored_pos)
  (lawful,written_energy_descent(s,k,v,t,u,out,pub,hs,hk,hv,unit,canonical,raw_pos,stored_pos))

def checked_descent(+s: H.HQ,+k: H.HQ,+v: H.HQ,+t: H.Mag,+u: H.Mag,+out: H.HQ,
  +pub: {H.delta(s,k,v,H.Frac{False{},t,u},True{}) == H.Written{out} : H.CellUpdate},
  hs: positive_den(H.lift_coordinates(H.hq_admit(s))),hk: positive_den(H.lift_coordinates(H.hq_admit(k))),hv: positive_den(H.lift_coordinates(H.hq_admit(v))),
  hu: positive(magnitude(u)),unit: {H.norm_sq(k) == H.rat_one() : H.Rat}) -> descent_claim(s,k,v,t,u):
  +b = {H.Frac{False{},t,u} : H.Rat}
  valid = {(%pub : write_has_no_error(_)
    valid_delta(s,k,v,b,True{})) : {H.failure(out) == None{} : Maybe<&2,H.Cut>}}
  descent_from_fields(s,k,v,t,u,out,pub,extract_fields(out,checked_written(s,k,v,b,out,pub),valid),hs,hk,hv,hu,unit)

def checked_write_source(-original: H.CellUpdate,checked: H.CellUpdate) -> Data:
  match checked:
    case H.Written{s}: {original == H.Written{s} : H.CellUpdate}
    case _: Unit

def norm_source(length: H.Rat,old: H.HQ,+new: H.HQ) ->
  checked_write_source(H.Written{new},H.bounded_norm(length,old,H.Written{new})):
  match length:
    case H.Invalid{_}: Unit{}
    case H.Frac{_,_,_}: {==}

def bounded_source(+original: H.CellUpdate,old: H.HQ) -> checked_write_source(original,H.bounded_update(original,old)):
  match original:
    case H.Written{+s}: norm_source(H.norm_sq(s),old,s)
    case H.Kept{_}: Unit{}
    case H.Refused{_,_}: Unit{}

def rebase_source(+old: H.HQ,+k: H.HQ,+v: H.HQ,+offered: H.Rat,auth: Bool,r: H.RateReport) -> Type:
  match r:
    case H.Regular{_}: Unit
    case H.PrecisionRebase{b,failed,replacement}:
      {b == offered : H.Rat} & ({auth == True{} : Bool} & checked_write_source(H.delta(old,k,v,H.rat_one(),True{}),replacement))

def offer_rebase_source(previous: H.CellUpdate,+auth: Bool,+old: H.HQ,+k: H.HQ,+v: H.HQ,+b: H.Rat) ->
  rebase_source(old,k,v,b,auth,H.offer_rebase(previous,auth,old,k,v,b)):
  match previous auth:
    case H.Kept{_} _: Unit{}
    case H.Written{_} _: Unit{}
    case H.Refused{_,H.Overflow{}} True{}: ({==},({==},bounded_source(H.delta(old,k,v,H.rat_one(),True{}),old)))
    case H.Refused{_,H.Overflow{}} False{}: Unit{}
    case H.Refused{_,H.InvalidDenominator{}} _: Unit{}
    case H.Refused{_,H.InexactQuotient{}} _: Unit{}
    case H.Refused{_,H.Noncanonical{}} _: Unit{}
    case H.Refused{_,H.Nonunit{}} _: Unit{}
    case H.Refused{_,H.BadRate{}} _: Unit{}
    case H.Refused{_,H.BadIndex{}} _: Unit{}
    case H.Refused{_,H.Occupied{}} _: Unit{}
    case H.Refused{_,H.Missing{}} _: Unit{}
    case H.Refused{_,H.Denied{}} _: Unit{}
    case H.Refused{_,H.Stale{}} _: Unit{}
    case H.Refused{_,H.BadPayload{}} _: Unit{}
    case H.Refused{_,H.BadTree{}} _: Unit{}

def recorded_rebase(+old: H.HQ,+k: H.HQ,+v: H.HQ,+b: H.Rat,+auth: Bool) ->
  rebase_source(old,k,v,b,auth,H.advance_rate(old,k,v,b,auth)):
  offer_rebase_source(H.bounded_update(H.delta(old,k,v,b,auth),old),auth,old,k,v,b)

def source_written(old: H.HQ,k: H.HQ,v: H.HQ,b: H.Rat,auth: Bool,requested: H.Rat,failed: H.CellUpdate,out: H.HQ,
  source: rebase_source(old,k,v,b,auth,H.PrecisionRebase{requested,failed,H.Written{out}})) ->
  {H.delta(old,k,v,H.rat_one(),True{}) == H.Written{out} : H.CellUpdate}:
  (_ ,(_ ,h)) = source
  h

def precision_rebase_contraction(+old: H.HQ,+k: H.HQ,+v: H.HQ,+b: H.Rat,+auth: Bool,+requested: H.Rat,+failed: H.CellUpdate,+out: H.HQ,
  receipt: {H.advance_rate(old,k,v,b,auth) == H.PrecisionRebase{requested,failed,H.Written{out}} : H.RateReport},
  hs: positive_den(H.lift_coordinates(H.hq_admit(old))),hk: positive_den(H.lift_coordinates(H.hq_admit(k))),hv: positive_den(H.lift_coordinates(H.hq_admit(v))),
  unit: {H.norm_sq(k) == H.rat_one() : H.Rat}) -> descent_claim(old,k,v,H.one_mag(),H.one_mag()):
  h = source_written(old,k,v,b,auth,requested,failed,out,(%receipt : rebase_source(old,k,v,b,auth,_)
    recorded_rebase(old,k,v,b,auth)))
  checked_descent(old,k,v,H.one_mag(),H.one_mag(),out,h,hs,hk,hv,Unit{},unit)

# A bank trace dispatches to the same checked operations as a live caller.
type BankEvent is Data:
  Capture{index: U32,owner: U32,generation: U32,key: H.HQ,bytes: List<&2,U32>,authorized: Bool}
  Replace{index: U32,owner: U32,generation: U32,key: H.HQ,bytes: List<&2,U32>,authorized: Bool}
  Release{index: U32,owner: U32,generation: U32,authorized: Bool}
  Observe{role: U32,key: H.HQ,value: H.HQ,authorized: Bool}
  SetTree{tree: H.RouteTree}

def cap_bank(r: H.HQBank & Result<&2,&2,H.Cut,H.Capability>) -> H.HQBank:
  Pair.fst(H.HQBank,Result<&2,&2,H.Cut,H.Capability>,r)

def apply_event(e: BankEvent,b: H.HQBank) -> H.HQBank:
  match e:
    case Capture{i,o,g,k,xs,a}: cap_bank(H.bind_slot(b,H.Cap{i,o,g},k,xs,a))
    case Replace{i,o,g,k,xs,a}: cap_bank(H.rebind_protected(b,H.Cap{i,o,g},k,xs,a))
    case Release{i,o,g,a}: cap_bank(H.release_slot(b,H.Cap{i,o,g},a))
    case Observe{i,k,v,a}: bank_of(H.update_ambient(b,i,k,v,a))
    case SetTree{t}: Pair.fst(H.HQBank,Result<&2,&2,H.Cut,Unit>,H.install_route_tree(b,t))

def bank_trace(es: List<&2,BankEvent>,b: H.HQBank) -> H.HQBank:
  match es:
    case Nil{}: b
    case Con{e,t}: bank_trace(t,apply_event(e,b))

def other_slot(p: H.Path,i: U32) -> Type:
  apart(p,H.path_bits(6n,i))

def outside_slot(p: H.Path,e: BankEvent) -> Type:
  match e:
    case Capture{i,_,_,_,_,_}: other_slot(p,i)
    case Replace{i,_,_,_,_,_}: other_slot(p,i)
    case Release{i,_,_,_}: other_slot(p,i)
    case Observe{_,_,_,_}: Unit
    case SetTree{_}: Unit

def noninterfering(+p: H.Path,es: List<&2,BankEvent>) -> Type:
  match es:
    case Nil{}: Unit
    case Con{e,t}: outside_slot(p,e) & noninterfering(p,t)

def preserved(p: H.Path,after: H.HQBank,before: H.HQBank) -> Type:
  {H.slot_at(p,after) == H.slot_at(p,before) : Maybe<&2,H.Slot>}

def payload_frame(r: Result<&2,&2,H.Cut,H.Pack>,+p: H.Path,+b: H.HQBank,+i: U32,o: U32,g: U32,k: H.HQ,h: other_slot(p,i)) ->
  preserved(p,cap_bank(H.publish_payload(r,b,i,o,g,k)),b):
  match r:
    case Fail{_}: {==}
    case Done{H.Packed{n,ls}}: one_publication(p,H.Install{H.path_bits(6n,i),H.Resident{o,g,n,k,ls}},b,h)

def next_frame(too_old: Bool,+p: H.Path,+b: H.HQBank,+i: U32,o: U32,g: U32,k: H.HQ,xs: List<&2,U32>,h: other_slot(p,i)) ->
  preserved(p,cap_bank(H.next_generation(too_old,b,i,o,g,k,xs)),b):
  match too_old:
    case True{}: {==}
    case False{}:
      +key = H.hq_admit(k)
      payload_frame(H.stage_payload(H.norm_sq(key),xs,key),p,b,i,o,U32.inc(g),key,h)

def begin_frame(valid: Bool,+p: H.Path,+b: H.HQBank,+i: U32,o: U32,+g: U32,k: H.HQ,xs: List<&2,U32>,h: other_slot(p,i)) ->
  preserved(p,cap_bank(H.begin_write(valid,b,i,o,g,k,xs)),b):
  match valid:
    case False{}: {==}
    case True{}: next_frame(U32.is_eq(g,4294967295),p,b,i,o,g,k,xs,h)

def vacancy_frame(slot: Maybe<&2,H.Slot>,+p: H.Path,+b: H.HQBank,+i: U32,o: U32,+g: U32,k: H.HQ,xs: List<&2,U32>,h: other_slot(p,i)) ->
  preserved(p,cap_bank(H.vacant_write(slot,b,i,o,g,k,xs)),b):
  match slot:
    case None{}: begin_frame(U32.is_zero(g),p,b,i,o,g,k,xs,h)
    case Some{H.Vacant{v}}: begin_frame(U32.is_eq(v,g),p,b,i,o,g,k,xs,h)
    case Some{H.Resident{_,_,_,_,_}}: {==}

def bind_frame(valid: Bool,a: Bool,+p: H.Path,+b: H.HQBank,+i: U32,o: U32,g: U32,k: H.HQ,xs: List<&2,U32>,h: other_slot(p,i)) ->
  preserved(p,cap_bank(H.bind_port(valid,a,b,i,o,g,k,xs)),b):
  match valid a:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}: vacancy_frame(H.slot_at(H.path_bits(6n,i),b),p,b,i,o,g,k,xs,h)

def replace_frame(slot: Result<&2,&2,H.Cut,H.Slot>,+p: H.Path,+b: H.HQBank,+i: U32,o: U32,+g: U32,k: H.HQ,xs: List<&2,U32>,h: other_slot(p,i)) ->
  preserved(p,cap_bank(H.protected_write(slot,b,H.Cap{i,o,g},k,xs)),b):
  match slot:
    case Fail{_}: {==}
    case Done{H.Vacant{_}}: {==}
    case Done{H.Resident{_,_,_,_,_}}: next_frame(U32.is_eq(g,4294967295),p,b,i,o,g,k,xs,h)

def release_frame(slot: Result<&2,&2,H.Cut,H.Slot>,+p: H.Path,+b: H.HQBank,+i: U32,o: U32,+g: U32,h: other_slot(p,i)) ->
  preserved(p,cap_bank(H.release_result(slot,b,H.Cap{i,o,g})),b):
  match slot:
    case Fail{_}: {==}
    case Done{H.Vacant{_}}: {==}
    case Done{H.Resident{_,_,_,_,_}}: one_publication(p,H.Install{H.path_bits(6n,i),H.Vacant{U32.max(g,U32.inc(g))}},b,h)

def tree_frame(valid: Bool,+p: H.Path,+b: H.HQBank,t: H.RouteTree) ->
  preserved(p,Pair.fst(H.HQBank,Result<&2,&2,H.Cut,Unit>,H.tree_install(valid,b,t)),b):
  match valid b:
    case True{} H.Bank{_,_,_}: {==}
    case False{} H.Bank{_,_,_}: {==}

def event_frame(+e: BankEvent,+p: H.Path,+b: H.HQBank,h: outside_slot(p,e)) -> preserved(p,apply_event(e,b),b):
  match e:
    case Capture{+i,o,g,k,xs,a}: bind_frame(H.is_protected(H.slot_kind(i)),a,p,b,i,o,g,k,xs,h)
    case Replace{+i,+o,+g,k,xs,a}: replace_frame(H.access(b,H.Cap{i,o,g},a),p,b,i,o,g,k,xs,h)
    case Release{+i,+o,+g,a}: release_frame(H.access(b,H.Cap{i,o,g},a),p,b,i,o,g,h)
    case Observe{+i,k,v,a}: ambient_port_independent(U32.is_lt(i,64),p,H.path_bits(6n,i),b,k,v,a)
    case SetTree{+t}: tree_frame(H.tree_valid(6n,t),p,b,t)

def persistence(es: List<&2,BankEvent>,+p: H.Path,+bank: H.HQBank,hs: noninterfering(p,es)) ->
  {H.slot_at(p,bank_trace(es,bank)) == H.slot_at(p,bank) : Maybe<&2,H.Slot>}:
  match es:
    case Nil{}: {==}
    case Con{+e,+tail}:
      (h,rest) = hs
      +next = apply_event(e,bank)
      Equal.trans(Maybe<&2,H.Slot>,H.slot_at(p,bank_trace(tail,next)),H.slot_at(p,next),H.slot_at(p,bank),
        persistence(tail,p,next,rest),event_frame(e,p,bank,h))

def measured_read_case(c: Maybe<&2,H.Cut>,+q: H.HQ,lawful: Type) -> Type:
  match c:
    case None{}: lawful
    case Some{reason}: {H.read_checked(H.failure(q),q) == Fail{reason} : Result<&2,&2,H.Cut,H.HQ>}

def classify_measurement(c: Maybe<&2,H.Cut>,+q: H.HQ,lawful: Type,h: lawful,eq: {H.failure(q) == c : Maybe<&2,H.Cut>}) ->
  measured_read_case(c,q,lawful):
  match c:
    case None{}: h
    case Some{reason}:
      %Equal.sym(Maybe<&2,H.Cut>,H.failure(q),Some{reason},eq) : {H.read_checked(_,q) == Fail{reason} : Result<&2,&2,H.Cut,H.HQ>}
      {==}

def public_written_descent(+s: H.HQ,+k: H.HQ,+v: H.HQ,+t: H.Mag,+u: H.Mag,+out: H.HQ,
  pub: {H.delta(s,k,v,H.Frac{False{},t,u},True{}) == H.Written{out} : H.CellUpdate},
  hs: positive_den(H.lift_coordinates(H.hq_admit(s))),hk: positive_den(H.lift_coordinates(H.hq_admit(k))),hv: positive_den(H.lift_coordinates(H.hq_admit(v))),
  hu: positive(magnitude(u)),unit: {H.norm_sq(k) == H.rat_one() : H.Rat}) ->
  measured_read_case(H.failure(H.read(out,k)),H.read(out,k),descent_claim(s,k,v,t,u)):
  +q = H.read(out,k)
  classify_measurement(H.failure(q),q,descent_claim(s,k,v,t,u),checked_descent(s,k,v,t,u,out,pub,hs,hk,hv,hu,unit),{==})
