# Native backward search over imported scopes. A branch carries all outstanding
# lines and their contexts so one substitution is shared across the whole rule.
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ./main.bend as CLI
import ./TypedSearch.bend as T
import ./CanonicalAmounts.bend as Amounts

type Goal is Data:
  Goal{slot: String, target: T.Term, context: List<&2, T.Term>}

def show(t: T.Term) -> String:
  match t:
    case T.Atom{x}: x
    case T.Application{f,x}: show(f) ++ " " ++ show(x) ++ " @"

def fresh(t: T.Term, +prefix: String) -> T.Term:
  match t:
    case T.Atom{SCon{Chr{118}, i}}: T.Atom{prefix ++ i}
    case T.Atom{x}: T.Atom{x}
    case T.Application{f,x}: T.Application{fresh(f,prefix),fresh(x,prefix)}

def lookup(bs: List<&2, T.Binding>, +name: String) -> Maybe<&2, T.Term>:
  match bs:
    case Nil{}: None{}
    case Con{T.Bound{key,t}, rest}: Bool.pick(Maybe<&2,T.Term>,String.eq(name,key),Some{t},lookup(rest,name))

def found_value(found: Maybe<&2,T.Term>, fallback: String) -> T.Term:
  match found:
    case Some{t}: t
    case None{}: T.Atom{fallback}

# Raise only bound references free in an argument that crosses a binder.
def lifted_index(n: Maybe<&2,Nat>, cutoff: Nat, amount: Nat, +original: String) -> T.Term:
  match n:
    case Some{+i}: T.Atom{Bool.pick(String,Nat.is_lt(i,cutoff),original,"b" ++ Nat.show(Nat.add(i,amount)))}
    case None{}: T.Atom{original}

def lift_refs(t: T.Term, +cutoff: Nat, +amount: Nat) -> T.Term:
  match t:
    case T.Atom{SCon{Chr{98},+i}}: lifted_index(Amounts.decimal(i,Some{0n}),cutoff,amount,"b" ++ i)
    case T.Application{T.Application{T.Atom{+tag},dom},body}:
      T.Application{T.Application{T.Atom{tag},lift_refs(dom,cutoff,amount)},
        lift_refs(body,Bool.pick(Nat,{String.eq(tag,"pi") || String.eq(tag,"lambda") : Bool},1n+cutoff,cutoff),amount)}
    case T.Application{f,x}: T.Application{lift_refs(f,cutoff,amount),lift_refs(x,cutoff,amount)}
    case x: x

def bound_index(index: Maybe<&2,Nat>, +depth: Nat, +local: T.Term, original: String) -> T.Term:
  match index:
    case Some{+n}: Bool.pick(T.Term,Nat.is_eq(n,depth),lift_refs(local,0n,depth),
      T.Atom{Bool.pick(String,Nat.is_lt(depth,n),"b" ++ Nat.show(Nat.sub(n,1n)),original)})
    case None{}: T.Atom{original}

def open_body(t: T.Term, +depth: Nat, +local: T.Term) -> T.Term:
  match t:
    case T.Atom{SCon{Chr{98},+i}}: bound_index(Amounts.decimal(i,Some{0n}),depth,local,"b" ++ i)
    case T.Application{T.Application{T.Atom{+tag},dom},body}:
      T.Application{T.Application{T.Atom{tag},open_body(dom,depth,local)},
        open_body(body,Bool.pick(Nat,{String.eq(tag,"pi") || String.eq(tag,"lambda") : Bool},1n+depth,depth),local)}
    case T.Application{f,x}: T.Application{open_body(f,depth,local),open_body(x,depth,local)}
    case x: x

def instantiate_application(fn: T.Term, arg: T.Term) -> T.Term:
  match fn:
    case T.Application{T.Application{T.Atom{"lambda"},_},body}: open_body(body,0n,arg)
    case f: T.Application{f,arg}

def sub_once(t: T.Term, +bs: List<&2,T.Binding>) -> T.Term:
  match t:
    case T.Atom{SCon{Chr{63},+i}}: found_value(lookup(bs,"?" ++ i),"?" ++ i)
    case T.Atom{x}: T.Atom{x}
    case T.Application{f,x}: instantiate_application(sub_once(f,bs),sub_once(x,bs))

def expand_vars(n: Nat, t: T.Term, +bs: List<&2,T.Binding>) -> T.Term:
  match n:
    case 0n: t
    case 1n+rest: expand_vars(rest,sub_once(t,bs),bs)

def subst(t: T.Term, +bs: List<&2,T.Binding>) -> T.Term:
  expand_vars(List.length(&2,T.Binding,bs),t,bs)

def contains(t: T.Term, +name: String) -> Bool:
  match t:
    case T.Atom{x}: String.eq(x,name)
    case T.Application{f,x}: {contains(f,name) || contains(x,name) : Bool}

def assign(+name: String, +t: T.Term, bs: List<&2,T.Binding>) -> T.Match:
  Bool.pick(T.Match,contains(t,name),T.Miss{},T.Fits{Con{T.Bound{name,t},bs}})

type Equation is Data:
  Equation{a: T.Term, b: T.Term}

type Problem is Data:
  Unified{state: T.Match}
  EliminateNext{todo: List<&2,Equation>, bindings: List<&2,T.Binding>}

def size(t: T.Term) -> Nat:
  match t:
    case T.Atom{_}: 1n
    case T.Application{f,x}: 1n+Nat.add(size(f),size(x))

def weight(eqs: List<&2,Equation>) -> Nat:
  match eqs:
    case Nil{}: 1n
    case Con{Equation{a,b},rest}: Nat.add(Nat.add(size(a),size(b)),weight(rest))

def substitute_equations(rest: List<&2,Equation>, +bs: List<&2,T.Binding>) -> List<&2,Equation>:
  match rest:
    case Nil{}: Nil{}
    case Con{Equation{a,b},xs}: Con{Equation{subst(a,bs),subst(b,bs)},substitute_equations(xs,bs)}

def elimination(m: T.Match, rest: List<&2,Equation>) -> Problem:
  match m:
    case T.Miss{}: Unified{T.Miss{}}
    case T.Fits{+bs}: EliminateNext{substitute_equations(rest,bs),bs}

def eliminate(name: String, value: T.Term, bs: List<&2,T.Binding>, rest: List<&2,Equation>) -> Problem:
  elimination(assign(name,value,bs),rest)

def decompose(fuel: Nat, rest: List<&2,Equation>, +bs: List<&2,T.Binding>) -> Problem:
  match fuel rest:
    case _ Nil{}: Unified{T.Fits{bs}}
    case 0n _: Unified{T.Miss{}}
    case 1n+left Con{Equation{T.Atom{SCon{Chr{63},+i}},+b},+tail}:
      Bool.pick(Problem,T.same(T.Atom{"?" ++ i},b),decompose(left,tail,bs),eliminate("?" ++ i,b,bs,tail))
    case 1n+_ Con{Equation{a,T.Atom{SCon{Chr{63},i}}},tail}: eliminate("?" ++ i,a,bs,tail)
    case 1n+left Con{Equation{T.Application{f,x},T.Application{g,y}},tail}:
      decompose(left,Con{Equation{f,g},Con{Equation{x,y},tail}},bs)
    case 1n+left Con{Equation{a,b},tail}:
      Bool.pick(Problem,T.same(a,b),decompose(left,tail,bs),Unified{T.Miss{}})

def rounds(variables: Nat, problem: Problem) -> T.Match:
  match variables problem:
    case _ Unified{m}: m
    case 0n _: T.Miss{}
    case 1n+remaining EliminateNext{+eqs,bs}: rounds(remaining,decompose(weight(eqs),eqs,bs))

def start_unify(+a: T.Term, +b: T.Term, bs: List<&2,T.Binding>) -> T.Match:
  rounds(1n+Nat.add(size(a),size(b)),EliminateNext{[Equation{a,b}],bs})

def unify(a: T.Term, b: T.Term, m: T.Match) -> T.Match:
  match m:
    case T.Miss{}: T.Miss{}
    case T.Fits{+bs}: start_unify(subst(a,bs),subst(b,bs),bs)

def strings(ts: List<&2,T.Term>) -> List<&2,String>:
  match ts:
    case Nil{}: Nil{}
    case Con{x,xs}: Con{show(x),strings(xs)}

def add_term(t: Maybe<&2,T.Term>, prefix: String, rest: List<&2,T.Term>) -> List<&2,T.Term>:
  match t:
    case Some{x}: Con{fresh(x,prefix),rest}
    case None{}: rest

def terms(xs: List<&2,String>, +prefix: String) -> List<&2,T.Term>:
  match xs:
    case Nil{}: Nil{}
    case Con{"",Nil{}}: Nil{}
    case Con{s,rest}: add_term(T.parse(s),prefix,terms(rest,prefix))

def changed(ts: List<&2,T.Term>, +bs: List<&2,T.Binding>) -> List<&2,T.Term>:
  match ts:
    case Nil{}: Nil{}
    case Con{t,rest}: Con{subst(t,bs),changed(rest,bs)}

def apply_args(ds: List<&2,T.Term>, t: T.Term, +prefix: String, +i: Nat) -> T.Term:
  match ds:
    case Nil{}: t
    case Con{_,rest}: apply_args(rest,T.Application{t,T.Atom{prefix ++ Nat.show(i)}},prefix,1n+i)

def requirements(ds: List<&2,T.Term>, +ctx: List<&2,T.Term>, +prefix: String, +i: Nat) -> List<&2,Goal>:
  match ds:
    case Nil{}: Nil{}
    case Con{t,rest}: Con{Goal{prefix ++ Nat.show(i),t,ctx},requirements(rest,ctx,prefix,1n+i)}

def slot_name(fields: List<&2,String>) -> String:
  match fields:
    case Con{name,_}: name
    case _: ""

def mark_slot(+slot: String, n: Nat) -> String:
  Bool.pick(String,Nat.is_lt(1n,List.length(&2,String,String.split(slot,'#'))),slot,slot ++ "#" ++ Nat.show(n))

def abstract_local(t: T.Term, +name: String, +depth: Nat) -> T.Term:
  match t:
    case T.Atom{+x}: T.Atom{Bool.pick(String,String.eq(x,name),"b" ++ Nat.show(depth),x)}
    case T.Application{T.Application{T.Atom{+tag},dom},body}:
      T.Application{T.Application{T.Atom{tag},abstract_local(dom,name,depth)},
        abstract_local(body,name,Bool.pick(Nat,{String.eq(tag,"pi") || String.eq(tag,"lambda") : Bool},1n+depth,depth))}
    case T.Application{f,x}: T.Application{abstract_local(f,name,depth),abstract_local(x,name,depth)}

def close_context(ctx: List<&2,T.Term>, +i: Nat, +anchor: Nat, value: T.Term) -> T.Term:
  match ctx:
    case Nil{}: value
    case Con{dom,rest}:
      +inner = close_context(rest,1n+i,anchor,value)
      Bool.pick(T.Term,Nat.is_lt(i,anchor),inner,T.Application{T.Application{T.Atom{"lambda"},dom},abstract_local(inner,"r" ++ Nat.show(i),0n)})

def close_at(anchor: Maybe<&2,Nat>, ctx: List<&2,T.Term>, value: T.Term) -> T.Term:
  match anchor:
    case Some{n}: close_context(ctx,0n,n,value)
    case None{}: value

def scoped_value(fields: List<&2,String>, ctx: List<&2,T.Term>, value: T.Term) -> T.Term:
  match fields:
    case Con{_,Con{n,Nil{}}}: close_at(Amounts.decimal(n,Some{0n}),ctx,value)
    case _: value

def opened_n(fuel: Nat, slot: String, t: T.Term, +ctx: List<&2,T.Term>) -> Goal:
  match fuel t:
    case 1n+rest T.Application{T.Application{T.Atom{"pi"},dom},body}:
      opened_n(rest,mark_slot(slot,List.length(&2,T.Term,ctx)),open_body(body,0n,T.Atom{"r" ++ Nat.show(List.length(&2,T.Term,ctx))}),
        List.append(&2,T.Term,ctx,[dom]))
    case _ x: Goal{slot,x,ctx}

def opened(slot: String, +t: T.Term, ctx: List<&2,T.Term>) -> Goal:
  opened_n(size(t),slot,t,ctx)

def pending(found: Maybe<&2,T.Term>, slot: String, t: T.Term, ctx: List<&2,T.Term>, +bs: List<&2,T.Binding>, rest: List<&2,Goal>) -> List<&2,Goal>:
  match found:
    case None{}: Con{opened(slot,subst(t,bs),changed(ctx,bs)),rest}
    case Some{_}: rest

def keep(g: Goal, +bs: List<&2,T.Binding>, rest: List<&2,Goal>) -> List<&2,Goal>:
  match g:
    case Goal{+slot,t,ctx}: pending(lookup(bs,slot_name(String.split(slot,'#'))),slot,t,ctx,bs,rest)

def update(gs: List<&2,Goal>, +bs: List<&2,T.Binding>) -> List<&2,Goal>:
  match gs:
    case Nil{}: Nil{}
    case Con{g,rest}: keep(g,bs,update(rest,bs))

def encode(gs: List<&2,Goal>) -> List<&2,String>:
  match gs:
    case Nil{}: Nil{}
    case Con{Goal{slot,t,ctx},rest}: Con{slot ++ ":" ++ show(t) ++ ":" ++ String.join(strings(ctx),";"),encode(rest)}

def output(m: T.Match, op: String, goals: List<&2,Goal>) -> String:
  match m:
    case T.Miss{}: ""
    case T.Fits{bs}: op ++ "\t" ++ String.join(encode(update(goals,bs)),"|") ++ "\n"

def apply_rule(m: T.Match, +slot: String, ctx: List<&2,T.Term>, proof: T.Term, op: String, goals: List<&2,Goal>) -> String:
  match m:
    case T.Miss{}: ""
    case T.Fits{bs}: output(unify(T.Atom{slot_name(String.split(slot,'#'))},scoped_value(String.split(slot,'#'),ctx,proof),T.Fits{bs}),op,goals)

def replace(+t: T.Term, +from: T.Term, +to: T.Term) -> T.Term:
  match t:
    case T.Application{+f,+x}: Bool.pick(T.Term,T.same(T.Application{f,x},from),to,T.Application{replace(f,from,to),replace(x,from,to)})
    case +x: Bool.pick(T.Term,T.same(x,from),to,x)

type Hit is Data:
  Hit{place: String, part: T.Term, bindings: List<&2,T.Binding>}

def collect_hit(m: T.Match, place: String, part: T.Term, rest: List<&2,Hit>) -> List<&2,Hit>:
  match m:
    case T.Fits{bs}: Con{Hit{place,part,bs},rest}
    case T.Miss{}: rest

def hits(part: T.Term, +from: T.Term, +place: String, rest: List<&2,Hit>) -> List<&2,Hit>:
  match part:
    case T.Application{+f,+x}:
      +p = {T.Application{f,x} : T.Term}
      collect_hit(unify(from,p,T.Fits{Nil{}}),place,p,hits(f,from,place ++ "l",hits(x,from,place ++ "r",rest)))
    case +p: collect_hit(unify(from,p,T.Fits{Nil{}}),place,p,rest)

def at_place(place: String, t: T.Term, value: T.Term) -> T.Term:
  match place t:
    case SNil{} _: value
    case SCon{Chr{108},rest} T.Application{f,x}: T.Application{at_place(rest,f,value),x}
    case SCon{Chr{114},rest} T.Application{f,x}: T.Application{f,at_place(rest,x,value)}
    case _ original: original

def uses(matches: List<&2,Hit>, +i: Nat, +to: T.Term, +op: String, +g: Goal, +tail: List<&2,Goal>) -> String:
  match matches g:
    case Nil{} _: ""
    case Con{Hit{place,part,+bs},rest} Goal{+slot,+target,+ctx}:
      +value = subst(to,bs)
      +all = output(T.Fits{bs},op,Con{Goal{slot,replace(target,part,value),ctx},tail})
      +one = output(T.Fits{bs},Nat.show(i) ++ ":" ++ op,Con{Goal{slot,at_place(place,target,value),ctx},tail})
      Bool.pick(String,Nat.is_eq(i,1n),all,"") ++ one ++ uses(rest,1n+i,to,op,Goal{slot,target,ctx},tail)

def rewrite_side(from: T.Term, to: T.Term, t: T.Term, op: String, g: Goal, tail: List<&2,Goal>) -> String:
  match from:
    case T.Atom{SCon{Chr{63},_}}: ""
    case x: uses(hits(t,x,"",Nil{}),1n,to,op,g,tail)

def comparison(rule: T.Term, +t: T.Term, fwd: String, rev: String, +g: Goal, +tail: List<&2,Goal>) -> String:
  match rule:
    case T.Application{T.Application{T.Application{T.Atom{"cEq"},_},+a},+b}:
      rewrite_side(a,b,t,fwd,g,tail) ++ rewrite_side(b,a,t,rev,g,tail)
    case T.Application{T.Application{T.Atom{"cIff"},+a},+b}:
      rewrite_side(a,b,t,fwd,g,tail) ++ rewrite_side(b,a,t,rev,g,tail)
    case _: ""

def scoped_rule(+concl: T.Term, +ds: List<&2,T.Term>, +prefix: String, value: T.Term, op: String,
                fwd: String, rev: String, g: Goal, +rest: List<&2,Goal>) -> String:
  match g:
    case Goal{+slot,+t,+ctx}:
      +tail = List.append(&2,Goal,requirements(ds,ctx,prefix,0n),rest)
      apply_rule(unify(concl,t,T.Fits{Nil{}}),slot,ctx,apply_args(ds,value,prefix,0n),op,tail) ++
        comparison(concl,t,fwd,rev,Goal{slot,t,ctx},tail)

def local_rule(fuel: Nat, t: T.Term, +prefix: String, +i: Nat, ds: List<&2,T.Term>, +index: String,
               g: Goal, rest: List<&2,Goal>) -> String:
  match fuel t:
    case 1n+more T.Application{T.Application{T.Atom{"pi"},domain},body}:
      local_rule(more,open_body(body,0n,T.Atom{prefix ++ Nat.show(i)}),prefix,1n+i,
        Con{domain,ds},index,g,rest)
    case _ goal:
      scoped_rule(goal,List.reverse(&2,T.Term,ds),prefix,T.Atom{"r" ++ index},"local:" ++ index,
        "localRewrite:" ++ index,"localReverse:" ++ index,g,rest)

def local_moves(locals: List<&2,T.Term>, +i: Nat, +prefix: String, +g: Goal, +rest: List<&2,Goal>) -> String:
  match locals:
    case Nil{}: ""
    case Con{+ty,more}:
      local_rule(size(ty),ty,prefix,0n,Nil{},Nat.show(i),g,rest) ++ local_moves(more,1n+i,prefix,g,rest)

def reflexive(t: T.Term, slot: String, ctx: List<&2,T.Term>, rest: List<&2,Goal>) -> String:
  match t:
    case T.Application{T.Application{T.Application{T.Atom{"cEq"},_},a},b}:
      apply_rule(unify(a,b,T.Fits{Nil{}}),slot,ctx,T.Atom{"refl"},"refl:",rest)
    case _: ""

def intrinsic(t: T.Term, +prefix: String, +g: Goal, +rest: List<&2,Goal>) -> String:
  match t g:
    case T.Application{T.Application{T.Atom{"cIff"},+a},+b} Goal{_,_,ctx}:
      +ab = {T.Application{T.Application{T.Atom{"pi"},a},b} : T.Term}
      +ba = {T.Application{T.Application{T.Atom{"pi"},b},a} : T.Term}
      output(T.Fits{Nil{}},"apply:Iff.intro",List.append(&2,Goal,requirements([ab,ba],ctx,prefix,0n),rest))
    case T.Application{T.Application{T.Atom{"cAnd"},a},b} Goal{_,_,ctx}:
      output(T.Fits{Nil{}},"apply:And.intro",List.append(&2,Goal,requirements([a,b],ctx,prefix,0n),rest))
    case T.Application{T.Application{T.Atom{"cExists"},dom},T.Application{T.Application{T.Atom{"lambda"},_},body}} Goal{_,_,ctx}:
      +value = {T.Atom{prefix ++ "0"} : T.Term}
      output(T.Fits{Nil{}},"apply:Exists.intro",List.append(&2,Goal,requirements([dom,open_body(body,0n,value)],ctx,prefix,0n),rest))
    case T.Application{T.Application{T.Atom{"cOr"},a},b} Goal{_,_,+ctx}:
      output(T.Fits{Nil{}},"apply:Or.inl",Con{Goal{prefix ++ "0",a,ctx},rest}) ++
        output(T.Fits{Nil{}},"apply:Or.inr",Con{Goal{prefix ++ "0",b,ctx},rest})
    case _ _: ""

def parsed_rule(c: Maybe<&2,T.Term>, ds: String, +prefix: String, +name: String, g: Goal, rest: List<&2,Goal>) -> String:
  match c:
    case Some{t}: scoped_rule(fresh(t,prefix),terms(String.split(ds,';'),prefix),prefix,T.Atom{"c" ++ name},
      "apply:" ++ name,"rewrite:" ++ name,"reverse:" ++ name,g,rest)
    case None{}: ""

def instructions(fields: List<&2,String>, +prefix: String, g: Goal, +rest: List<&2,Goal>) -> String:
  match fields g:
    case Con{"context",_} Goal{+slot,+t,+ctx}:
      reflexive(t,slot,ctx,rest) ++ local_moves(ctx,0n,prefix,Goal{slot,t,ctx},rest) ++ intrinsic(t,prefix,Goal{slot,t,ctx},rest)
    case Con{name,Con{c,Con{ds,Nil{}}}} goal: parsed_rule(T.parse(c),ds,prefix,name,goal,rest)
    case _ _: ""

def page(rows: List<&2,String>, +prefix: String, +g: Goal, +rest: List<&2,Goal>) -> String:
  match rows:
    case Nil{}: ""
    case Con{row,more}: instructions(String.split(row,'\t'),prefix,g,rest) ++ page(more,prefix,g,rest)

def add_goal(t: Maybe<&2,T.Term>, slot: String, ctx: List<&2,T.Term>, rest: List<&2,Goal>) -> List<&2,Goal>:
  match t:
    case Some{x}: Con{Goal{slot,x,ctx},rest}
    case None{}: rest

def read_goal(fields: List<&2,String>, rest: List<&2,Goal>) -> List<&2,Goal>:
  match fields:
    case Con{slot,Con{t,Con{ctx,Nil{}}}}: add_goal(T.parse(t),slot,terms(String.split(ctx,';'),"r"),rest)
    case _: rest

def read_goals(rows: List<&2,String>) -> List<&2,Goal>:
  match rows:
    case Nil{}: Nil{}
    case Con{row,rest}: read_goal(String.split(row,':'),read_goals(rest))

def expand(goals: List<&2,Goal>, depth: String, rows: List<&2,String>) -> String:
  match goals:
    case Con{g,rest}: page(rows,"?s" ++ depth ++ "_",g,rest)
    case _: ""

def request(rows: List<&2,String>) -> String:
  match rows:
    case Con{goals,Con{depth,rest}}: expand(read_goals(String.split(goals,'|')),depth,rest)
    case _: ""

def run(args: List<String>) -> IO(Unit):
  match args:
    case Con{input,Con{output,Nil{}}}:
      do IO<Unit>:
        bytes : Bytes.Bytes <- CLI.read_all_bytes(input)
        CLI.write_all(output,request(String.lines(Bytes.to_string(bytes))))
    case _: IO.die(Unit,2,"expected an N frontier page and an output path")

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    run(args)
