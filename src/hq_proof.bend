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

law persistence:
  for events: List<&2,H.Publication>
  for +p: H.Path
  for +bank: H.HQBank
  for hs: independent_list(p,events)
  {H.slot_at(p,H.publish_all(events,bank)) == H.slot_at(p,bank) : Maybe<&2,H.Slot>}

def persistence(events,p,bank,hs):
  match events:
    case Nil{}: {==}
    case Con{+e,t}:
      (h,rest) = hs
      Equal.trans(Maybe<&2,H.Slot>,H.slot_at(p,H.publish_all(t,H.publish(e,bank))),
        H.slot_at(p,H.publish(e,bank)),H.slot_at(p,bank),
        persistence(t,p,H.publish(e,bank),rest),one_publication(p,e,bank,h))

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

law zero_residual_branch:
  for state: H.HQ
  for key: H.HQ
  for beta: H.Rat
  {H.residual_step(None{},H.homogeneous_zero(H.lift_coordinates(H.hq_zero())),H.allowed_rate(beta),state,
     H.lift_coordinates(state),H.lift_coordinates(key),H.lift_coordinates(H.hq_zero()),beta) ==
   H.Kept{state} : H.CellUpdate}

def zero_residual_branch(state,key,beta):
  {==}

law stale_rebind_preserves_bank:
  for bank: H.HQBank
  for cap: H.Capability
  for k: H.HQ
  for xs: List<&2,U32>
  {H.protected_write(Fail{H.Stale{}},bank,cap,k,xs) ==
   (bank,Fail{H.Stale{}}) : H.HQBank & Result<&2,&2,H.Cut,H.Capability>}

def stale_rebind_preserves_bank(bank,cap,k,xs):
  match cap:
    case H.Cap{_,_,_}: {==}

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

def limit_contract(n: H.Difference<Nat>,d: H.Mag,r: H.Rat,h: fraction_agrees(n,d,r)) -> fraction_agrees(n,d,H.limit(r)):
  match r:
    case H.Invalid{_}: Unit{}
    case H.Frac{s,+m,+e}: width_contract(H.mag_valid(256n,m) && H.mag_valid(256n,e),n,d,s,m,e,h)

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
