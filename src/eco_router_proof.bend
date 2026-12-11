import Base
import ./router.bend as R
import ./economy.bend as E

# An absent quote imposes no upper bound. An absent decision fails the
# comparison against every present quote, including a quote of zero.
def within(chosen: +Maybe<Nat>, offered: +Maybe<Nat>) -> Bool:
  match chosen offered:
    case _ None{}:
      True{}
    case None{} Some{_}:
      False{}
    case Some{x} Some{y}:
      Nat.is_le(x, y)

def le_self(n: Nat) -> {Nat.is_le(n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      le_self(p)

def reverse(o: Cmp) -> Cmp:
  match o:
    case LT{}:
      GT{}
    case GT{}:
      LT{}
    case EQ{}:
      EQ{}

def reversed(a: Nat, b: Nat) -> {Nat.cmp(b, a) == reverse(Nat.cmp(a, b)) : Cmp}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+p:
      {==}
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      reversed(p, q)

def cpu_case(o: Cmp, +c: Nat, +g: Nat, e: {Nat.cmp(c, g) == o : Cmp}) -> {within(R.chosen_bid(R.compare_bids(c, g, o)), Some{c}) == True{} : Bool}:
  match o:
    case LT{}:
      le_self(c)
    case EQ{}:
      le_self(c)
    case GT{}:
      p = Equal.trans(Cmp, Nat.cmp(g, c), reverse(Nat.cmp(c, g)), LT{}, reversed(c, g), Equal.cong(Cmp, Cmp, reverse, Nat.cmp(c, g), GT{}, e))
      Equal.cong(Cmp, Bool, Cmp.is_le, Nat.cmp(g, c), LT{}, p)

def gpu_case(o: Cmp, +c: Nat, +g: Nat, e: {Nat.cmp(c, g) == o : Cmp}) -> {within(R.chosen_bid(R.compare_bids(c, g, o)), Some{g}) == True{} : Bool}:
  match o:
    case LT{}:
      Equal.cong(Cmp, Bool, Cmp.is_le, Nat.cmp(c, g), LT{}, e)
    case EQ{}:
      Equal.cong(Cmp, Bool, Cmp.is_le, Nat.cmp(c, g), EQ{}, e)
    case GT{}:
      le_self(g)

def minimum_cpu(c: +Maybe<Nat>, g: +Maybe<Nat>) -> {within(R.chosen_bid(R.select_bids(c, g)), c) == True{} : Bool}:
  match c g:
    case None{} None{}:
      {==}
    case None{} Some{_}:
      {==}
    case Some{x} None{}:
      le_self(x)
    case Some{+x} Some{+y}:
      cpu_case(Nat.cmp(x, y), x, y, {==})

def minimum_gpu(c: +Maybe<Nat>, g: +Maybe<Nat>) -> {within(R.chosen_bid(R.select_bids(c, g)), g) == True{} : Bool}:
  match c g:
    case None{} None{}:
      {==}
    case None{} Some{y}:
      le_self(y)
    case Some{x} None{}:
      {==}
    case Some{+x} Some{+y}:
      gpu_case(Nat.cmp(x, y), x, y, {==})

def route_min_cpu(+now: Nat, +cpu: R.Supplier, gpu: R.Supplier) -> {within(R.chosen_bid(R.route(now, cpu, gpu)), R.bid(now, cpu)) == True{} : Bool}:
  minimum_cpu(R.bid(now, cpu), R.bid(now, gpu))

def route_min_gpu(+now: Nat, cpu: R.Supplier, +gpu: R.Supplier) -> {within(R.chosen_bid(R.route(now, cpu, gpu)), R.bid(now, gpu)) == True{} : Bool}:
  minimum_gpu(R.bid(now, cpu), R.bid(now, gpu))

def is_spill(d: R.RouteDecision) -> Bool:
  match d:
    case R.StrictSpillCPU{_}:
      True{}
    case _:
      False{}

def is_tie(d: R.RouteDecision) -> Bool:
  match d:
    case R.TieCPU{_}:
      True{}
    case _:
      False{}

def strictly_faster(c: +Maybe<Nat>, g: +Maybe<Nat>) -> Bool:
  match c g:
    case None{} _:
      False{}
    case Some{x} None{}:
      True{}
    case Some{x} Some{y}:
      Nat.is_lt(x, y)

def tied(c: +Maybe<Nat>, g: +Maybe<Nat>) -> Bool:
  match c g:
    case Some{x} Some{y}:
      Nat.is_eq(x, y)
    case _ _:
      False{}

def strict_case(o: Cmp, c: Nat, g: Nat) -> {is_spill(R.compare_bids(c, g, o)) == Cmp.is_lt(o) : Bool}:
  match o:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def tie_case(o: Cmp, c: Nat, g: Nat) -> {is_tie(R.compare_bids(c, g, o)) == Cmp.is_eq(o) : Bool}:
  match o:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def strict_bids(c: +Maybe<Nat>, g: +Maybe<Nat>) -> {is_spill(R.select_bids(c, g)) == strictly_faster(c, g) : Bool}:
  match c g:
    case Some{+x} Some{+y}:
      strict_case(Nat.cmp(x, y), x, y)
    case Some{_} None{}:
      {==}
    case None{} Some{_}:
      {==}
    case None{} None{}:
      {==}

def tie_bids(c: +Maybe<Nat>, g: +Maybe<Nat>) -> {is_tie(R.select_bids(c, g)) == tied(c, g) : Bool}:
  match c g:
    case Some{+x} Some{+y}:
      tie_case(Nat.cmp(x, y), x, y)
    case Some{_} None{}:
      {==}
    case None{} Some{_}:
      {==}
    case None{} None{}:
      {==}

def route_strict_iff(+now: Nat, +cpu: R.Supplier, +gpu: R.Supplier) -> {is_spill(R.route(now, cpu, gpu)) == strictly_faster(R.bid(now, cpu), R.bid(now, gpu)) : Bool}:
  strict_bids(R.bid(now, cpu), R.bid(now, gpu))

def route_tie_iff(+now: Nat, +cpu: R.Supplier, +gpu: R.Supplier) -> {is_tie(R.route(now, cpu, gpu)) == tied(R.bid(now, cpu), R.bid(now, gpu)) : Bool}:
  tie_bids(R.bid(now, cpu), R.bid(now, gpu))

def uniform_total() -> {E.sum_counts(E.uniform_forecast()) == 65536 : U32}:
  {==}

def uniform_positive(b: U32) -> {U32.is_gt(E.count_at(E.uniform_forecast(), b), 0) == True{} : Bool}:
  {==}

def uniform_length(b: U32) -> {E.shannon_len(E.count_at(E.uniform_forecast(), b)) == 8 : U32}:
  {==}

def add_zero(x: Nat) -> {Nat.add(x, 0n) == x : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      %add_zero(p) : {1n+Nat.add(p, 0n) == 1n+_ : Nat}
      {==}

def add_succ(x: Nat, y: Nat) -> {Nat.add(x, 1n+y) == 1n+Nat.add(x, y) : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      %add_succ(p, y) : {1n+Nat.add(p, 1n+y) == 1n+_ : Nat}
      {==}

def assoc(a: Nat, b: Nat, c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      %assoc(p, b, c) : {1n+Nat.add(Nat.add(p, b), c) == 1n+_ : Nat}
      {==}

def comm(a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, add_zero(b))
    case 1n++p:
      %Equal.sym(Nat, Nat.add(b, 1n+p), 1n+Nat.add(b, p), add_succ(b, p)) : {Nat.add(1n+p, b) == _ : Nat}
      %comm(p, b) : {1n+Nat.add(p, b) == 1n+_ : Nat}
      {==}

def swap_front(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(a, Nat.add(b, c)) == Nat.add(b, Nat.add(a, c)) : Nat}:
  %assoc(b, a, c) : {Nat.add(a, Nat.add(b, c)) == _ : Nat}
  %comm(a, b) : {Nat.add(a, Nat.add(b, c)) == Nat.add(_, c) : Nat}
  Equal.sym(Nat, Nat.add(Nat.add(a, b), c), Nat.add(a, Nat.add(b, c)), assoc(a, b, c))

def split_sum(+source: Nat, +requested: Nat) -> {Nat.add(Nat.sub(source, requested), Nat.min(source, requested)) == source : Nat}:
  match source requested:
    case 0n _:
      {==}
    case 1n+p 0n:
      add_zero(1n+p)
    case 1n++p 1n++q:
      Equal.trans(Nat, Nat.add(Nat.sub(p, q), 1n+Nat.min(p, q)), 1n+Nat.add(Nat.sub(p, q), Nat.min(p, q)), 1n+p, add_succ(Nat.sub(p, q), Nat.min(p, q)), Equal.cong(Nat, Nat, x => 1n+x, Nat.add(Nat.sub(p, q), Nat.min(p, q)), p, split_sum(p, q)))

def transfer_sum(+s: Nat, +k: Nat, +d: Nat) -> {Nat.add(Nat.sub(s, k), Nat.add(Nat.min(s, k), d)) == Nat.add(s, d) : Nat}:
  %split_sum(s, k) : {Nat.add(Nat.sub(s, k), Nat.add(Nat.min(s, k), d)) == Nat.add(_, d) : Nat}
  Equal.sym(Nat, Nat.add(Nat.add(Nat.sub(s, k), Nat.min(s, k)), d), Nat.add(Nat.sub(s, k), Nat.add(Nat.min(s, k), d)), assoc(Nat.sub(s, k), Nat.min(s, k), d))

def wallet_sum(w: E.Wallet) -> Nat:
  match w:
    case E.Wallet{t, e, b}:
      Nat.add(b, Nat.add(e, t))

def lock_conserves(w: E.Wallet, +k: Nat) -> {wallet_sum(E.lock(w, k)) == wallet_sum(w) : Nat}:
  match w:
    case E.Wallet{+t, +e, +b}:
      p = assoc(Nat.min(b, k), e, t)
      a = Equal.cong(Nat, Nat, x => Nat.add(Nat.sub(b, k), x), Nat.add(Nat.add(Nat.min(b, k), e), t), Nat.add(Nat.min(b, k), Nat.add(e, t)), p)
      Equal.trans(Nat, wallet_sum(E.lock(E.Wallet{t, e, b}, k)), Nat.add(Nat.sub(b, k), Nat.add(Nat.min(b, k), Nat.add(e, t))), Nat.add(b, Nat.add(e, t)), a, transfer_sum(b, k, Nat.add(e, t)))

def charge_conserves(w: E.Wallet, +k: Nat) -> {wallet_sum(E.charge(w, k)) == wallet_sum(w) : Nat}:
  match w:
    case E.Wallet{+t, +e, +b}:
      Equal.cong(Nat, Nat, x => Nat.add(b, x), Nat.add(Nat.sub(e, k), Nat.add(Nat.min(e, k), t)), Nat.add(e, t), transfer_sum(e, k, t))

def gain_pair(+t: Nat, +k: Nat, +e: Nat) -> {Nat.add(Nat.add(Nat.min(t, k), e), Nat.sub(t, k)) == Nat.add(e, t) : Nat}:
  %split_sum(t, k) : {Nat.add(Nat.add(Nat.min(t, k), e), Nat.sub(t, k)) == Nat.add(e, _) : Nat}
  %swap_front(Nat.sub(t, k), e, Nat.min(t, k)) : {Nat.add(Nat.add(Nat.min(t, k), e), Nat.sub(t, k)) == _ : Nat}
  %comm(Nat.min(t, k), e) : {Nat.add(Nat.add(Nat.min(t, k), e), Nat.sub(t, k)) == Nat.add(Nat.sub(t, k), _) : Nat}
  comm(Nat.add(Nat.min(t, k), e), Nat.sub(t, k))

def gain_conserves(w: E.Wallet, +k: Nat) -> {wallet_sum(E.gain(w, k)) == wallet_sum(w) : Nat}:
  match w:
    case E.Wallet{+t, +e, +b}:
      Equal.cong(Nat, Nat, x => Nat.add(b, x), Nat.add(Nat.add(Nat.min(t, k), e), Nat.sub(t, k)), Nat.add(e, t), gain_pair(t, k, e))

def refund_conserves(w: E.Wallet) -> {wallet_sum(E.refund(w)) == wallet_sum(w) : Nat}:
  match w:
    case E.Wallet{t, e, b}:
      assoc(b, e, t)

def grant_conserves(w: E.Wallet, +k: Nat) -> {wallet_sum(E.grant(w, k)) == wallet_sum(w) : Nat}:
  match w:
    case E.Wallet{+t, +e, +b}:
      +paid = Nat.min(t, k)
      +rest = Nat.sub(t, k)
      %gain_pair(t, k, e) : {Nat.add(Nat.add(paid, b), Nat.add(e, rest)) == Nat.add(b, _) : Nat}
      %Equal.sym(Nat, Nat.add(Nat.add(paid, e), rest), Nat.add(paid, Nat.add(e, rest)), assoc(paid, e, rest)) : {Nat.add(Nat.add(paid, b), Nat.add(e, rest)) == Nat.add(b, _) : Nat}
      %assoc(b, paid, Nat.add(e, rest)) : {Nat.add(Nat.add(paid, b), Nat.add(e, rest)) == _ : Nat}
      Equal.cong(Nat, Nat, x => Nat.add(x, Nat.add(e, rest)), Nat.add(paid, b), Nat.add(b, paid), comm(paid, b))

def transfer_conserves(f: E.Funds, +w: E.Wallet) -> {wallet_sum(E.transfer(f, w)) == wallet_sum(w) : Nat}:
  match f:
    case E.Lock{k}:
      lock_conserves(w, k)
    case E.Grant{k}:
      grant_conserves(w, k)
    case E.Pay{+r, +l, +g}:
      +billed = E.charge(w, r)
      +slashed = E.charge(billed, l)
      +paid = E.gain(slashed, g)
      %charge_conserves(w, r) : {wallet_sum(E.refund(paid)) == _ : Nat}
      %charge_conserves(billed, l) : {wallet_sum(E.refund(paid)) == _ : Nat}
      %gain_conserves(slashed, g) : {wallet_sum(E.refund(paid)) == _ : Nat}
      refund_conserves(paid)

def put_sum(i: U32, b: Nat, a: +List<E.Account>) -> {E.sum_accounts(E.put(i, b, a)) == Nat.add(b, E.sum_accounts(a)) : Nat}:
  match b:
    case 0n:
      {==}
    case 1n+p:
      {==}

def cull_sum(a: +List<E.Account>) -> {E.sum_accounts(E.live_accounts(a)) == E.sum_accounts(a) : Nat}:
  match a:
    case Nil{}:
      {==}
    case Con{E.Account{i, +b}, +rest}:
      Equal.trans(Nat, E.sum_accounts(E.put(i, b, E.live_accounts(rest))), Nat.add(b, E.sum_accounts(E.live_accounts(rest))), Nat.add(b, E.sum_accounts(rest)), put_sum(i, b, E.live_accounts(rest)), Equal.cong(Nat, Nat, x => Nat.add(b, x), E.sum_accounts(E.live_accounts(rest)), E.sum_accounts(rest), cull_sum(rest)))

def located_sum(l: E.Located) -> Nat:
  match l:
    case E.Located{b, rest}:
      Nat.add(b, E.sum_accounts(rest))

def restored_sum(i: U32, +b: Nat, l: E.Located) -> {located_sum(E.restore(E.Account{i, b}, l)) == Nat.add(b, located_sum(l)) : Nat}:
  match l:
    case E.Located{x, rest}:
      swap_front(x, b, E.sum_accounts(rest))

def pick_sum(same: Bool, +i: U32, +b: Nat, +rest: +List<E.Account>, +id: U32, ih: {located_sum(E.locate(rest, id)) == E.sum_accounts(rest) : Nat}) -> {located_sum(E.pick_account(same, i, b, rest, u => E.locate(rest, id))) == Nat.add(b, E.sum_accounts(rest)) : Nat}:
  match same:
    case True{}:
      {==}
    case False{}:
      %ih : {located_sum(E.restore(E.Account{i, b}, E.locate(rest, id))) == Nat.add(b, _) : Nat}
      restored_sum(i, b, E.locate(rest, id))

def locate_sum(a: +List<E.Account>, +id: U32) -> {located_sum(E.locate(a, id)) == E.sum_accounts(a) : Nat}:
  match a:
    case Nil{}:
      {==}
    case Con{E.Account{+i, b}, +rest}:
      pick_sum(U32.is_eq(i, id), i, b, rest, id, locate_sum(rest, id))

def write_sum(w: E.Wallet, i: Nat, +id: U32, +rest: +List<E.Account>, n: U32, p: E.Pending, r: E.Receipt) -> {E.total_capital(E.write_wallet(w, i, id, rest, n, p, r)) == Nat.add(E.sum_accounts(rest), wallet_sum(w)) : Nat}:
  match w:
    case E.Wallet{+t, +e, +b}:
      +s = E.sum_accounts(rest)
      +v = Nat.add(e, t)
      a = Equal.cong(Nat, Nat, x => Nat.add(x, v), E.sum_accounts(E.put(id, b, rest)), Nat.add(b, s), put_sum(id, b, rest))
      h = assoc(b, s, v)
      z = Equal.trans(Nat, Nat.add(Nat.add(b, s), v), Nat.add(b, Nat.add(s, v)), Nat.add(s, Nat.add(b, v)), h, swap_front(b, s, v))
      Equal.trans(Nat, Nat.add(E.sum_accounts(E.put(id, b, rest)), v), Nat.add(Nat.add(b, s), v), Nat.add(s, Nat.add(b, v)), a, z)

def edit_sum(l: E.Located, i: Nat, +t: Nat, +e: Nat, id: U32, +f: E.Funds, n: U32, p: E.Pending, r: E.Receipt) -> {E.total_capital(E.edit(l, i, t, e, id, f, n, p, r)) == Nat.add(located_sum(l), Nat.add(e, t)) : Nat}:
  match l:
    case E.Located{+b, +rest}:
      +s = E.sum_accounts(rest)
      +v = Nat.add(e, t)
      +w = {E.Wallet{t, e, b} : E.Wallet}
      +new = E.transfer(f, w)
      %Equal.sym(Nat, Nat.add(Nat.add(b, s), v), Nat.add(b, Nat.add(s, v)), assoc(b, s, v)) : {E.total_capital(E.write_wallet(new, i, id, rest, n, p, r)) == _ : Nat}
      %swap_front(s, b, v) : {E.total_capital(E.write_wallet(new, i, id, rest, n, p, r)) == _ : Nat}
      %transfer_conserves(f, w) : {E.total_capital(E.write_wallet(new, i, id, rest, n, p, r)) == Nat.add(s, _) : Nat}
      write_sum(new, i, id, rest, n, p, r)

def execute_conserves(s: E.EconomyState, cmd: E.Instruction) -> {E.total_capital(E.execute(s, cmd)) == E.total_capital(s) : Nat}:
  match s cmd:
    case E.EconomyState{_, _, _, _, _, _, _} E.ReplayCut{}:
      {==}
    case E.EconomyState{_, _, _, _, _, _, _} E.Report{_}:
      {==}
    case E.EconomyState{i, +t, +e, +a, _, _, _} E.BookTransfer{+id, f, n, p, r}:
      %locate_sum(a, id) : {E.total_capital(E.edit(E.locate(a, id), i, t, e, id, f, n, p, r)) == Nat.add(_, Nat.add(e, t)) : Nat}
      edit_sum(E.locate(a, id), i, t, e, id, f, n, p, r)
    case E.EconomyState{i, +t, +e, +a, n, p, r} E.Cull{}:
      Equal.cong(Nat, Nat, x => Nat.add(x, Nat.add(e, t)), E.sum_accounts(E.live_accounts(a)), E.sum_accounts(a), cull_sum(a))
    case E.EconomyState{_, _, _, _, _, _, _} E.Seal{}:
      {==}

def choose_conserves(+s: E.EconomyState, q: +List<E.Offer>) -> {E.total_capital(E.choose(s, q)) == E.total_capital(s) : Nat}:
  execute_conserves(s, E.choose_order(s, q))

# A single universal byte theorem covers every hit and every Chu-minus loss.
def settle_conserves(+s: E.EconomyState, id: U32, x: U32) -> {E.total_capital(E.settle(s, id, x)) == E.total_capital(s) : Nat}:
  execute_conserves(s, E.settlement(s, id, E.Actual{x}))

def cut_conserves(+s: E.EconomyState, id: U32, fault: Bool) -> {E.total_capital(E.settle_cut(s, id, fault)) == E.total_capital(s) : Nat}:
  execute_conserves(s, E.settlement(s, id, E.Denied{fault}))

def endow_conserves(+s: E.EconomyState, id: U32, k: Nat) -> {E.total_capital(E.endow_specialist(s, id, k)) == E.total_capital(s) : Nat}:
  execute_conserves(s, E.endow_order(s, id, k))

def prune_conserves(s: E.EconomyState) -> {E.total_capital(E.prune(s)) == E.total_capital(s) : Nat}:
  execute_conserves(s, E.Cull{})

def retire_conserves(s: E.EconomyState) -> {E.total_capital(E.retire_all_to_treasury(s)) == E.total_capital(s) : Nat}:
  execute_conserves(s, E.Seal{})

def step_conserves(event: E.Step, s: E.EconomyState) -> {E.total_capital(E.step(event, s)) == E.total_capital(s) : Nat}:
  match event:
    case E.Auction{q}:
      choose_conserves(s, q)
    case E.Reveal{id, b}:
      settle_conserves(s, id, b)
    case E.Denial{id, fault}:
      cut_conserves(s, id, fault)
    case E.Endowment{id, k}:
      endow_conserves(s, id, k)
    case E.Pruning{}:
      prune_conserves(s)
    case E.Retirement{}:
      retire_conserves(s)

def fold_conserves(events: +List<E.Step>, +s: E.EconomyState) -> {E.total_capital(E.fold_steps(events, s)) == E.total_capital(s) : Nat}:
  match events:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      +next = E.step(e, s)
      Equal.trans(Nat, E.total_capital(E.fold_steps(rest, next)), E.total_capital(next), E.total_capital(s), fold_conserves(rest, next), step_conserves(e, s))

def initial_capital_stream(events: +List<E.Step>, +capital: Nat) -> {E.total_capital(E.fold_steps(events, E.initial(capital))) == capital : Nat}:
  fold_conserves(events, E.initial(capital))

def kraft_branch(fits: Bool, +c: U32, lo: U32, +mid: U32, +hi: U32, next: U32 -> U32 -> U32, mid_test: {U32.is_le(E.kraft_mass(mid), c) == fits : Bool}, hi_ok: {U32.is_le(E.kraft_mass(hi), c) == True{} : Bool}, ih: @a:U32 -> @b:U32 -> {U32.is_le(E.kraft_mass(b), c) == True{} : Bool} -> {U32.is_le(E.kraft_mass(next(a, b)), c) == True{} : Bool}) -> {U32.is_le(E.kraft_mass(E.half_interval(fits, lo, mid, hi, next)), c) == True{} : Bool}:
  match fits:
    case True{}:
      ih(lo, mid, mid_test)
    case False{}:
      ih(U32.add(mid, 1), hi, hi_ok)

def kraft_loop(fuel: Nat, +c: U32, +lo: U32, +hi: U32, sufficient: {U32.is_le(E.kraft_mass(hi), c) == True{} : Bool}) -> {U32.is_le(E.kraft_mass(E.length_loop(fuel, c, lo, hi)), c) == True{} : Bool}:
  match fuel:
    case 0n:
      sufficient
    case 1n++p:
      +mid = U32.shr(U32.add(lo, hi))
      kraft_branch(U32.is_le(E.kraft_mass(mid), c), c, lo, mid, hi, a => b => E.length_loop(p, c, a, b), {==}, sufficient, a => b => e => kraft_loop(p, c, a, b, e))

# In units of 1/65536, each codeword uses at most its outcome's count.
# Summing these inequalities over a canonical forecast is Kraft's bound.
def shannon_kraft(+c: U32, positive: {U32.is_le(1, c) == True{} : Bool}) -> {U32.is_le(E.kraft_mass(E.shannon_len(c)), c) == True{} : Bool}:
  kraft_loop(5n, c, 0, 16, positive)

def false_space(b: Bool) -> Type:
  match b:
    case False{}:
      Unit
    case True{}:
      Empty

def impossible(e: {False{} == True{} : Bool}) -> Empty:
  %e : false_space(_)
  Unit{}

def le_trans(a: Nat, b: Nat, c: Nat, ab: {Nat.is_le(a, b) == True{} : Bool}, bc: {Nat.is_le(b, c) == True{} : Bool}) -> {Nat.is_le(a, c) == True{} : Bool}:
  match a b c:
    case 0n _ 0n:
      {==}
    case 0n _ 1n+p:
      {==}
    case 1n+p 0n _:
      Empty.absurd({Nat.is_le(1n+p, c) == True{} : Bool}, impossible(ab))
    case 1n+p 1n+q 0n:
      Empty.absurd({False{} == True{} : Bool}, impossible(bc))
    case 1n+p 1n+q 1n+r:
      le_trans(p, q, r, ab, bc)

def no_bound(a: +Maybe<Nat>) -> {within(a, None{}) == True{} : Bool}:
  match a:
    case None{}:
      {==}
    case Some{_}:
      {==}

def within_trans(a: +Maybe<Nat>, b: +Maybe<Nat>, c: +Maybe<Nat>, ab: {within(a, b) == True{} : Bool}, bc: {within(b, c) == True{} : Bool}) -> {within(a, c) == True{} : Bool}:
  match a b c:
    case _ _ None{}:
      no_bound(a)
    case _ None{} Some{_}:
      Empty.absurd({within(a, c) == True{} : Bool}, impossible(bc))
    case None{} Some{_} Some{_}:
      Empty.absurd({False{} == True{} : Bool}, impossible(ab))
    case Some{x} Some{y} Some{z}:
      le_trans(x, y, z, ab, bc)

def plan_bid(p: R.Plan) -> +Maybe<Nat>:
  match p:
    case R.Unplaceable{}:
      None{}
    case R.Assigned{t, _}:
      Some{t}

def prefer_price(order: Cmp, c: Nat, g: Nat, a: +List<R.Device>, b: +List<R.Device>) -> {plan_bid(R.prefer(R.Assigned{c, a}, R.Assigned{g, b}, Cmp.is_le(order))) == R.chosen_bid(R.compare_bids(c, g, order)) : +Maybe<Nat>}:
  match order:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def best_price(+a: R.Plan, +b: R.Plan) -> {plan_bid(R.best(a, b)) == R.chosen_bid(R.select_bids(plan_bid(a), plan_bid(b))) : +Maybe<Nat>}:
  match a b:
    case R.Unplaceable{} R.Unplaceable{}:
      {==}
    case R.Unplaceable{} R.Assigned{_, _}:
      {==}
    case R.Assigned{_, _} R.Unplaceable{}:
      {==}
    case R.Assigned{+x, p} R.Assigned{+y, q}:
      prefer_price(Nat.cmp(x, y), x, y, p, q)

def best_cpu(+a: R.Plan, +b: R.Plan) -> {within(plan_bid(R.best(a, b)), plan_bid(a)) == True{} : Bool}:
  %Equal.sym(+Maybe<Nat>, plan_bid(R.best(a, b)), R.chosen_bid(R.select_bids(plan_bid(a), plan_bid(b))), best_price(a, b)) : {within(_, plan_bid(a)) == True{} : Bool}
  minimum_cpu(plan_bid(a), plan_bid(b))

def best_gpu(+a: R.Plan, +b: R.Plan) -> {within(plan_bid(R.best(a, b)), plan_bid(b)) == True{} : Bool}:
  %Equal.sym(+Maybe<Nat>, plan_bid(R.best(a, b)), R.chosen_bid(R.select_bids(plan_bid(a), plan_bid(b))), best_price(a, b)) : {within(_, plan_bid(b)) == True{} : Bool}
  minimum_gpu(plan_bid(a), plan_bid(b))

def prepend_price(d: R.Device, p: R.Plan) -> {plan_bid(R.prepend(d, p)) == plan_bid(p) : +Maybe<Nat>}:
  match p:
    case R.Unplaceable{}:
      {==}
    case R.Assigned{_, _}:
      {==}

def branch_bound(ok: Bool, d: R.Device, +p: R.Plan, v: +Maybe<Nat>, ih: {within(plan_bid(p), v) == True{} : Bool}) -> {within(plan_bid(R.branch(ok, d, u => p)), R.admissible(ok, u => v)) == True{} : Bool}:
  match ok:
    case False{}:
      {==}
    case True{}:
      %Equal.sym(+Maybe<Nat>, plan_bid(R.prepend(d, p)), plan_bid(p), prepend_price(d, p)) : {within(_, v) == True{} : Bool}
      ih

def search_min(jobs: +List<R.Job>, path: +List<R.Device>, +ct: Nat, +gt: Nat, +cpu: R.Supplier, +gpu: R.Supplier) -> {within(plan_bid(R.search(jobs, ct, gt, cpu, gpu)), R.placement_bid(jobs, path, ct, gt, cpu, gpu)) == True{} : Bool}:
  match jobs path:
    case Nil{} Nil{}:
      le_self(Nat.max(ct, gt))
    case Nil{} Con{_, _}:
      {==}
    case Con{j, tail} Nil{}:
      no_bound(plan_bid(R.search(j <> tail, ct, gt, cpu, gpu)))
    case Con{R.Job{cp, gp, ce, ge}, +tail} Con{R.CPU{}, +rest}:
      +ct2 = R.finish_job(ct, cpu, cp)
      +gt2 = R.finish_job(gt, gpu, gp)
      +ok = ce && R.enabled(cpu)
      +cp_plan = R.search(tail, ct2, gt, cpu, gpu)
      +a = R.branch(ok, R.CPU{}, u => cp_plan)
      +b = R.branch(ge && R.enabled(gpu), R.GPU{}, u => R.search(tail, ct, gt2, cpu, gpu))
      +v = R.placement_bid(tail, rest, ct2, gt, cpu, gpu)
      h = branch_bound(ok, R.CPU{}, cp_plan, v, search_min(tail, rest, ct2, gt, cpu, gpu))
      within_trans(plan_bid(R.best(a, b)), plan_bid(a), R.admissible(ok, u => v), best_cpu(a, b), h)
    case Con{R.Job{cp, gp, ce, ge}, +tail} Con{R.GPU{}, +rest}:
      +ct2 = R.finish_job(ct, cpu, cp)
      +gt2 = R.finish_job(gt, gpu, gp)
      +ok = ge && R.enabled(gpu)
      +gp_plan = R.search(tail, ct, gt2, cpu, gpu)
      +a = R.branch(ce && R.enabled(cpu), R.CPU{}, u => R.search(tail, ct2, gt, cpu, gpu))
      +b = R.branch(ok, R.GPU{}, u => gp_plan)
      +v = R.placement_bid(tail, rest, ct, gt2, cpu, gpu)
      h = branch_bound(ok, R.GPU{}, gp_plan, v, search_min(tail, rest, ct, gt2, cpu, gpu))
      within_trans(plan_bid(R.best(a, b)), plan_bid(b), R.admissible(ok, u => v), best_gpu(a, b), h)

def batch_bid(b: R.Batch) -> +Maybe<Nat>:
  match b:
    case R.Placement{t, _}:
      Some{t}
    case _:
      None{}

def published_bid(p: R.Plan) -> {batch_bid(R.publish_plan(p)) == plan_bid(p) : +Maybe<Nat>}:
  match p:
    case R.Unplaceable{}:
      {==}
    case R.Assigned{_, _}:
      {==}

def batch_minimum(+fuel: Nat, +now: Nat, +jobs: +List<R.Job>, +cpu: R.Supplier, +gpu: R.Supplier, +path: +List<R.Device>, funded: {R.covers(fuel, jobs) == True{} : Bool}) -> {within(batch_bid(R.allocate_batch(fuel, now, jobs, cpu, gpu)), R.placement_bid(jobs, path, now, now, cpu, gpu)) == True{} : Bool}:
  +p = R.search(jobs, now, now, cpu, gpu)
  %Equal.sym(Bool, R.covers(fuel, jobs), True{}, funded) : {within(batch_bid(R.allocate(_, jobs, now, cpu, gpu)), R.placement_bid(jobs, path, now, now, cpu, gpu)) == True{} : Bool}
  %Equal.sym(+Maybe<Nat>, batch_bid(R.publish_plan(p)), plan_bid(p), published_bid(p)) : {within(_, R.placement_bid(jobs, path, now, now, cpu, gpu)) == True{} : Bool}
  search_min(jobs, path, now, now, cpu, gpu)

def batch_fuel_cut(fuel: Nat, now: Nat, jobs: +List<R.Job>, cpu: R.Supplier, gpu: R.Supplier, short: {R.covers(fuel, jobs) == False{} : Bool}) -> {R.allocate_batch(fuel, now, jobs, cpu, gpu) == R.BatchFuelCut{} : R.Batch}:
  %Equal.sym(Bool, R.covers(fuel, jobs), False{}, short) : {R.allocate(_, jobs, now, cpu, gpu) == R.BatchFuelCut{} : R.Batch}
  {==}

# The lower bound is attained by the supplier named on the decision.
def owns_bid(d: R.RouteDecision, cpu: +Maybe<Nat>, gpu: +Maybe<Nat>) -> Type:
  match d:
    case R.NoSupplierCut{}:
      {cpu == None{} : +Maybe<Nat>} & {gpu == None{} : +Maybe<Nat>}
    case R.StrictSpillCPU{t}:
      {cpu == Some{t} : +Maybe<Nat>}
    case R.TieCPU{t}:
      {cpu == Some{t} : +Maybe<Nat>}
    case R.SelectGPU{t}:
      {gpu == Some{t} : +Maybe<Nat>}

def attained_cmp(o: Cmp, c: Nat, g: Nat) -> owns_bid(R.compare_bids(c, g, o), Some{c}, Some{g}):
  match o:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def attained_bids(c: +Maybe<Nat>, g: +Maybe<Nat>) -> owns_bid(R.select_bids(c, g), c, g):
  match c g:
    case None{} None{}:
      ({==}, {==})
    case None{} Some{_}:
      {==}
    case Some{_} None{}:
      {==}
    case Some{+x} Some{+y}:
      attained_cmp(Nat.cmp(x, y), x, y)

def route_attains_minimum(+now: Nat, +cpu: R.Supplier, +gpu: R.Supplier) -> owns_bid(R.route(now, cpu, gpu), R.bid(now, cpu), R.bid(now, gpu)):
  attained_bids(R.bid(now, cpu), R.bid(now, gpu))

# A returned placement must realize its quoted tick under independent
# replay. Together with batch_minimum this excludes fictitious lower bids.
def realizes(plan: R.Plan, jobs: +List<R.Job>, ct: Nat, gt: Nat, cpu: R.Supplier, gpu: R.Supplier) -> Type:
  match plan:
    case R.Unplaceable{}:
      Unit
    case R.Assigned{t, path}:
      {R.placement_bid(jobs, path, ct, gt, cpu, gpu) == Some{t} : +Maybe<Nat>}

def preferred_realizes(first: Bool, +a: R.Plan, +b: R.Plan, jobs: +List<R.Job>, ct: Nat, gt: Nat, cpu: R.Supplier, gpu: R.Supplier, ah: realizes(a, jobs, ct, gt, cpu, gpu), bh: realizes(b, jobs, ct, gt, cpu, gpu)) -> realizes(R.prefer(a, b, first), jobs, ct, gt, cpu, gpu):
  match first:
    case True{}:
      ah
    case False{}:
      bh

def best_realizes(+a: R.Plan, +b: R.Plan, jobs: +List<R.Job>, ct: Nat, gt: Nat, cpu: R.Supplier, gpu: R.Supplier, ah: realizes(a, jobs, ct, gt, cpu, gpu), bh: realizes(b, jobs, ct, gt, cpu, gpu)) -> realizes(R.best(a, b), jobs, ct, gt, cpu, gpu):
  match a b:
    case R.Unplaceable{} R.Unplaceable{}:
      bh
    case R.Unplaceable{} R.Assigned{_, _}:
      bh
    case R.Assigned{_, _} R.Unplaceable{}:
      ah
    case R.Assigned{x, _} R.Assigned{y, _}:
      preferred_realizes(Nat.is_le(x, y), a, b, jobs, ct, gt, cpu, gpu, ah, bh)

def cpu_realizes(ok: Bool, plan: R.Plan, +cp: Nat, +gp: Nat, +ce: Bool, +ge: Bool, +jobs: +List<R.Job>, +ct: Nat, +gt: Nat, +cpu: R.Supplier, +gpu: R.Supplier, valid: {ce && R.enabled(cpu) == ok : Bool}, h: realizes(plan, jobs, R.finish_job(ct, cpu, cp), gt, cpu, gpu)) -> realizes(R.branch(ok, R.CPU{}, u => plan), R.Job{cp, gp, ce, ge} <> jobs, ct, gt, cpu, gpu):
  match ok plan:
    case False{} _:
      Unit{}
    case True{} R.Unplaceable{}:
      Unit{}
    case True{} R.Assigned{t, path}:
      %Equal.sym(Bool, ce && R.enabled(cpu), True{}, valid) : {R.admissible(_, u => R.placement_bid(jobs, path, R.finish_job(ct, cpu, cp), gt, cpu, gpu)) == Some{t} : +Maybe<Nat>}
      h

def gpu_realizes(ok: Bool, plan: R.Plan, +cp: Nat, +gp: Nat, +ce: Bool, +ge: Bool, +jobs: +List<R.Job>, +ct: Nat, +gt: Nat, +cpu: R.Supplier, +gpu: R.Supplier, valid: {ge && R.enabled(gpu) == ok : Bool}, h: realizes(plan, jobs, ct, R.finish_job(gt, gpu, gp), cpu, gpu)) -> realizes(R.branch(ok, R.GPU{}, u => plan), R.Job{cp, gp, ce, ge} <> jobs, ct, gt, cpu, gpu):
  match ok plan:
    case False{} _:
      Unit{}
    case True{} R.Unplaceable{}:
      Unit{}
    case True{} R.Assigned{t, path}:
      %Equal.sym(Bool, ge && R.enabled(gpu), True{}, valid) : {R.admissible(_, u => R.placement_bid(jobs, path, ct, R.finish_job(gt, gpu, gp), cpu, gpu)) == Some{t} : +Maybe<Nat>}
      h

def search_realizes(jobs: +List<R.Job>, +ct: Nat, +gt: Nat, +cpu: R.Supplier, +gpu: R.Supplier) -> realizes(R.search(jobs, ct, gt, cpu, gpu), jobs, ct, gt, cpu, gpu):
  match jobs:
    case Nil{}:
      {==}
    case Con{R.Job{+cp, +gp, +ce, +ge}, +rest}:
      +ct2 = R.finish_job(ct, cpu, cp)
      +gt2 = R.finish_job(gt, gpu, gp)
      +ca = ce && R.enabled(cpu)
      +ga = ge && R.enabled(gpu)
      +a = R.search(rest, ct2, gt, cpu, gpu)
      +b = R.search(rest, ct, gt2, cpu, gpu)
      ah = cpu_realizes(ca, a, cp, gp, ce, ge, rest, ct, gt, cpu, gpu, {==}, search_realizes(rest, ct2, gt, cpu, gpu))
      bh = gpu_realizes(ga, b, cp, gp, ce, ge, rest, ct, gt, cpu, gpu, {==}, search_realizes(rest, ct, gt2, cpu, gpu))
      best_realizes(R.branch(ca, R.CPU{}, u => a), R.branch(ga, R.GPU{}, u => b), R.Job{cp, gp, ce, ge} <> rest, ct, gt, cpu, gpu, ah, bh)

def batch_realizes(b: R.Batch, jobs: +List<R.Job>, now: Nat, cpu: R.Supplier, gpu: R.Supplier) -> Type:
  match b:
    case R.Placement{t, path}:
      {R.placement_bid(jobs, path, now, now, cpu, gpu) == Some{t} : +Maybe<Nat>}
    case _:
      Unit

def publication_realizes(p: R.Plan, jobs: +List<R.Job>, now: Nat, cpu: R.Supplier, gpu: R.Supplier, h: realizes(p, jobs, now, now, cpu, gpu)) -> batch_realizes(R.publish_plan(p), jobs, now, cpu, gpu):
  match p:
    case R.Unplaceable{}:
      Unit{}
    case R.Assigned{_, _}:
      h

def issued_realizes(funded: Bool, +jobs: +List<R.Job>, +now: Nat, +cpu: R.Supplier, +gpu: R.Supplier) -> batch_realizes(R.allocate(funded, jobs, now, cpu, gpu), jobs, now, cpu, gpu):
  match funded:
    case False{}:
      Unit{}
    case True{}:
      publication_realizes(R.search(jobs, now, now, cpu, gpu), jobs, now, cpu, gpu, search_realizes(jobs, now, now, cpu, gpu))

def batch_attains_minimum(fuel: Nat, now: Nat, +jobs: +List<R.Job>, cpu: R.Supplier, gpu: R.Supplier) -> batch_realizes(R.allocate_batch(fuel, now, jobs, cpu, gpu), jobs, now, cpu, gpu):
  issued_realizes(R.covers(fuel, jobs), jobs, now, cpu, gpu)
