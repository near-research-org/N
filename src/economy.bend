import Base

# Each address is one byte. Nodes cache the sum of their leaf weights.
# Sparse scales those weights by 256, while Exact stores individual counts.
type VoteTree is Data:
  Vacant{}
  Votes{total: U32, left: VoteTree, right: VoteTree}

type Vote is Data:
  Vote{byte: U32, units: U32}

type Forecast is Data:
  Uniform{}
  Sparse{units: U32, tree: VoteTree}
  Exact{base: U32, bonuses: VoteTree}

def uniform_forecast() -> Forecast:
  Uniform{}

def umin(a: U32, b: U32, order: Cmp) -> U32:
  match order:
    case GT{}:
      b
    case _:
      a

def cap(+a: U32, +b: U32) -> U32:
  umin(a, b, U32.cmp(a, b))

def mass(t: VoteTree) -> U32:
  match t:
    case Vacant{}:
      0
    case Votes{n, _, _}:
      n

def left(t: VoteTree) -> VoteTree:
  match t:
    case Vacant{}:
      Vacant{}
    case Votes{_, l, _}:
      l

def right(t: VoteTree) -> VoteTree:
  match t:
    case Vacant{}:
      Vacant{}
    case Votes{_, _, r}:
      r

def fork(+l: VoteTree, +r: VoteTree) -> VoteTree:
  Votes{U32.add(mass(l), mass(r)), l, r}

def insert_child(low: Bool, +t: VoteTree, add: VoteTree -> VoteTree) -> VoteTree:
  match low:
    case True{}:
      fork(add(left(t)), right(t))
    case False{}:
      fork(left(t), add(right(t)))

def add_vote(depth: Nat, +t: VoteTree, +b: U32, units: U32) -> VoteTree:
  match depth:
    case 0n:
      Votes{U32.add(mass(t), units), Vacant{}, Vacant{}}
    case 1n+d:
      add = {child => add_vote(d, child, U32.shr(b), units) : VoteTree -> VoteTree}
      insert_child(U32.is_eq(U32.and(b, 1), 0), t, add)


def accept_vote(ok: Bool, next: Unit -> +Maybe<VoteTree>) -> +Maybe<VoteTree>:
  match ok:
    case True{}:
      next(Unit{})
    case False{}:
      None{}

def gather(fuel: Nat, votes: +List<Vote>, t: VoteTree) -> +Maybe<VoteTree>:
  match fuel votes:
    case _ Nil{}:
      Some{t}
    case 0n Con{_, _}:
      None{}
    case 1n+f Con{Vote{+b, u}, rest}:
      ok = U32.is_lt(b, 256)
      accept_vote(ok, ignored => gather(f, rest, add_vote(8n, t, b, cap(u, 255))))


def apportion(depth: Nat, t: VoteTree, +budget: U32, +demand: U32) -> VoteTree:
  match depth t:
    case _ Vacant{}:
      Vacant{}
    case 0n Votes{n, _, _}:
      Votes{U32.div(U32.mul(n, budget), demand), Vacant{}, Vacant{}}
    case 1n++d Votes{_, l, r}:
      fork(apportion(d, l, budget, demand), apportion(d, r, budget, demand))

def freeze(t: VoteTree, amount: U32) -> Forecast:
  match amount:
    case 0:
      Uniform{}
    case n:
      Sparse{n, t}

def granted(+t: VoteTree) -> Forecast:
  freeze(t, mass(t))

def scale_votes(t: VoteTree, budget: U32, demand: U32, fits: Bool) -> Forecast:
  match fits:
    case True{}:
      freeze(t, demand)
    case False{}:
      granted(apportion(8n, t, budget, demand))

def build_forecast(budget: U32, input: +Maybe<VoteTree>) -> Forecast:
  match input:
    case None{}:
      Uniform{}
    case Some{+t}:
      +demand = mass(t)
      +room = budget
      scale_votes(t, room, demand, U32.is_le(demand, room))

# base_mass is the requested minimum count per byte. Each requested unit
# costs 256 counts. Oversubscribed recipients round down after aggregating
# duplicate votes, so all unsplittable units return to the common base.
def make_sparse_forecast(base_mass: U32, votes: +List<Vote>) -> Forecast:
  room = cap(U32.sub(256, cap(base_mass, 256)), 255)
  build_forecast(room, gather(256n, votes, Vacant{}))

# Exact votes request individual counts above the common baseline. Each
# insertion spends from the remaining budget before it touches the tree.
def gather_exact(fuel: Nat, votes: +List<Vote>, +room: U32, t: VoteTree) -> +Maybe<VoteTree>:
  match fuel votes:
    case _ Nil{}:
      accept_vote(U32.is_eq(room,0), u => Some{t})
    case 0n Con{_,_}: None{}
    case 1n+f Con{Vote{+byte,+bonus},rest}:
      accept_vote(U32.is_lt(byte,256) && U32.is_le(bonus,room), u =>
        gather_exact(f,rest,U32.sub(room,bonus),add_vote(8n,t,byte,bonus)))

def exact_result(+base: U32, tree: +Maybe<VoteTree>) -> +Maybe<Forecast>:
  match tree:
    case None{}: None{}
    case Some{t}: Some{Bool.pick(Forecast,U32.is_eq(base,256),Uniform{},Exact{base,t})}

def gather_at_base(valid: Bool,+base: U32, bonuses: +List<Vote>) -> +Maybe<Forecast>:
  match valid:
    case False{}: None{}
    case True{}: exact_result(base,gather_exact(256n,bonuses,U32.mul(256,U32.sub(256,base)),Vacant{}))

def make_exact_forecast(+base: U32, bonuses: +List<Vote>) -> +Maybe<Forecast>:
  gather_at_base(U32.is_gt(base,0) && U32.is_le(base,256),base,bonuses)

def descend(low: Bool, l: VoteTree, r: VoteTree, left_units: U32, right_units: U32, k: VoteTree -> U32 -> U32) -> U32:
  match low:
    case True{}:
      k(l, left_units)
    case False{}:
      k(r, right_units)

# The input budget is partitioned at every fork. This also makes projections
# of externally reconstructed Sparse values canonical, independent of caches.
def units_at(depth: Nat, +t: VoteTree, +units: U32, +b: U32) -> U32:
  match depth:
    case 0n:
      units
    case 1n+d:
      +u = cap(mass(left(t)), units)
      descend(U32.is_eq(U32.and(b, 1), 0), left(t), right(t), u, U32.sub(units, u), child => n => units_at(d, child, n, U32.shr(b)))

# Slack is the count mass above the one compulsory count per leaf.
# Both lookup and enumeration use the same bounded partition at every fork.
type Allocation is Data:
  Allocation{tree: VoteTree,units: U32,base_extra: U32,unit_size: Nat,slack: Nat}

def leaf_count(depth: Nat) -> Nat:
  match depth:
    case 0n: 1n
    case 1n+p:
      +n = leaf_count(p)
      Nat.add(n,n)

def root_allocation(n: U32,t: VoteTree) -> Allocation:
  +u = cap(n,255)
  Allocation{t,u,U32.sub(255,u),256n,65280n}

def exact_allocation(base: U32,t: VoteTree) -> Allocation:
  +extra = cap(U32.sub(U32.max(base,1),1),255)
  Allocation{t,U32.mul(256,U32.sub(255,extra)),extra,1n,65280n}

def allocation_split(depth: Nat,a: Allocation) -> Allocation & Allocation:
  Allocation{+t,+units,+base,+size,+slack} = a
  +l = left(t)
  +u = cap(mass(l),units)
  +wanted = Nat.add(Nat.mul(leaf_count(depth),U32.to_nat(base)),Nat.mul(size,U32.to_nat(u)))
  (Allocation{l,u,base,size,Nat.min(slack,wanted)},Allocation{right(t),U32.sub(units,u),base,size,Nat.sub(slack,wanted)})

def select_child(low: Bool,pair: Allocation & Allocation) -> Allocation:
  (l,r) = pair
  Bool.pick(Allocation,low,l,r)

def count_leaf(a: Allocation) -> Nat:
  Allocation{_,_,_,_,slack} = a
  1n+slack

def lookup_count(depth: Nat,a: Allocation,+byte: U32) -> Nat:
  match depth:
    case 0n: count_leaf(a)
    case 1n++p:
      child = select_child(U32.is_eq(U32.and(byte,1),0),allocation_split(p,a))
      lookup_count(p,child,U32.shr(byte))

def count_at(f: Forecast,b: U32) -> U32:
  match f:
    case Uniform{}: 256
    case Sparse{n,t}: U32.from_nat(lookup_count(8n,root_allocation(n,t),b))
    case Exact{n,t}: U32.from_nat(lookup_count(8n,exact_allocation(n,t),b))

def count_children(pair: Allocation & Allocation,fold_left: Allocation -> Nat,fold_right: Allocation -> Nat) -> Nat:
  (l,r) = pair
  Nat.add(fold_left(l),fold_right(r))

def count_tree(depth: Nat,a: Allocation) -> Nat:
  match depth:
    case 0n: count_leaf(a)
    case 1n++p: count_children(allocation_split(p,a),x => count_tree(p,x),x => count_tree(p,x))

def sum_range(fuel: Nat, +f: Forecast, +b: U32, acc: U32) -> U32:
  match fuel:
    case 0n:
      acc
    case 1n+p:
      sum_range(p, f, U32.add(b, 1), U32.add(acc, count_at(f, b)))

def sum_counts(f: Forecast) -> U32:
  match f:
    case Uniform{}: sum_range(256n,Uniform{},0,0)
    case Sparse{n,t}: U32.from_nat(count_tree(8n,root_allocation(n,t)))
    case Exact{n,t}: U32.from_nat(count_tree(8n,exact_allocation(n,t)))

type Peak is Data:
  Peak{count: U32, mode: +Maybe<U32>}

def peak_step(order: Cmp, +old: Peak, b: U32, count: U32) -> Peak:
  match order old:
    case LT{} _:
      old
    case EQ{} Peak{n, _}:
      Peak{n, None{}}
    case GT{} _:
      Peak{count, Some{b}}

def update_peak(old: Peak, b: U32, +count: U32) -> Peak:
  match old:
    case Peak{+n, m}:
      peak_step(U32.cmp(count, n), Peak{n, m}, b, count)

def peak_scan(fuel: Nat, +f: Forecast, +b: U32, peak: Peak) -> +Maybe<U32>:
  match fuel:
    case 0n:
      match peak:
        case Peak{_, m}:
          m
    case 1n+p:
      peak_scan(p, f, U32.add(b, 1), update_peak(peak, b, count_at(f, b)))

def peak_tree(depth: Nat,+addr: U32,+stride: U32,+room: U32,+t: VoteTree,peak: Peak) -> Peak:
  match depth room:
    case _ 0: peak
    case 0n n: update_peak(peak,addr,n)
    case 1n++k +n:
      +l = left(t)
      +used = cap(n,mass(l))
      peak_tree(k,U32.add(addr,stride),U32.shl(stride),U32.sub(n,used),right(t),
        peak_tree(k,addr,U32.shl(stride),used,l,peak))

def peak_choice(p: Peak) -> +Maybe<U32>:
  Peak{_,who} = p
  who

def unique_mode(f: Forecast) -> +Maybe<U32>:
  match f:
    case Uniform{}:
      None{}
    case Sparse{u,t}:
      +room = cap(u,255)
      peak_choice(peak_tree(8n,0,1,room,t,Peak{0,None{}}))
    case Exact{base,t}:
      +extra = cap(U32.sub(U32.max(base,1),1),255)
      +room = U32.mul(256,U32.sub(255,extra))
      peak_choice(peak_tree(8n,0,1,room,t,Peak{0,None{}}))

# 65536 times the Kraft mass of a codeword. Comparing this integer with
# c avoids both a potentially overflowing product and logarithms.
def kraft_mass(bits: U32) -> U32:
  U32.shrn(65536, U32.to_nat(cap(bits, 17)))

def half_interval(fits: Bool, lo: U32, +mid: U32, hi: U32, next: U32 -> U32 -> U32) -> U32:
  match fits:
    case True{}:
      next(lo, mid)
    case False{}:
      next(U32.add(mid, 1), hi)

# Inclusive lower-bound search over 17 thresholds needs five comparisons.
def length_loop(fuel: Nat, +count: U32, +lo: U32, +hi: U32) -> U32:
  match fuel:
    case 0n:
      hi
    case 1n+p:
      +mid = U32.shr(U32.add(lo, hi))
      half_interval(U32.is_le(kraft_mass(mid), count), lo, mid, hi, a => b => length_loop(p, count, a, b))

def shannon_len(count: U32) -> U32:
  length_loop(5n, count, 0, 16)

type Account is Data:
  Account{id: U32, balance: Nat}

type Located is Data:
  Located{balance: Nat, others: +List<Account>}

def restore(a: Account, l: Located) -> Located:
  match l:
    case Located{b, rest}:
      Located{b, a <> rest}

def pick_account(same: Bool, id: U32, b: Nat, rest: +List<Account>, next: Unit -> Located) -> Located:
  match same:
    case True{}:
      Located{b, rest}
    case False{}:
      restore(Account{id, b}, next(Unit{}))

def locate(accounts: +List<Account>, +id: U32) -> Located:
  match accounts:
    case Nil{}:
      Located{0n, []}
    case Con{Account{+i, b}, +rest}:
      pick_account(U32.is_eq(i, id), i, b, rest, u => locate(rest, id))

def balance(l: Located) -> Nat:
  match l:
    case Located{b, _}:
      b

def lookup_result(found: Bool, b: Nat, next: Unit -> Nat) -> Nat:
  match found:
    case True{}:
      b
    case False{}:
      next(Unit{})

# Read-only pricing never detaches an account or builds a replacement pool.
def lookup_balance(fuel: Nat, accounts: +List<Account>, +id: U32) -> Nat:
  match fuel accounts:
    case 0n _:
      0n
    case 1n+p Nil{}:
      0n
    case 1n+p Con{Account{i, b}, rest}:
      lookup_result(U32.is_eq(i, id), b, u => lookup_balance(p, rest, id))

def put(id: U32, b: Nat, rest: +List<Account>) -> +List<Account>:
  match b:
    case 0n:
      rest
    case 1n+p:
      Account{id, 1n+p} <> rest

def live_accounts(accounts: +List<Account>) -> +List<Account>:
  match accounts:
    case Nil{}:
      []
    case Con{Account{i, b}, rest}:
      put(i, b, live_accounts(rest))

def sum_accounts(accounts: +List<Account>) -> Nat:
  match accounts:
    case Nil{}:
      0n
    case Con{Account{_, b}, rest}:
      Nat.add(b, sum_accounts(rest))

type WorkBid is Data:
  WorkBid{stake: Nat, work: Nat, listing: Nat}

type Score is Data:
  Nonnegative{value: Nat}
  Negative{deficit: Nat}

type Offer is Data:
  Offer{id: U32, forecast: Forecast, binding_effect: Nat, claim: +Maybe<U32>, stake: Nat, rent: Nat, score: Score}

type Pending is Data:
  Idle{}
  Reserved{tx_id: U32, offer: Offer}

type Receipt is Data:
  MarketReady{}
  Abstain{}
  Busy{}
  InsufficientStake{}
  TicketExhausted{}
  Committed{tx_id: U32}
  Hit{length: U32}
  ChuMinus{length: U32}
  CutSettled{}
  Endowed{}
  CapacityCut{}
  Retired{}

type EconomyState is Data:
  EconomyState{initial_capital: Nat, treasury: Nat, escrow: Nat, accounts: +List<Account>, next_tx_id: U32, pending: Pending, receipt: Receipt}

def initial(+capital: Nat) -> EconomyState:
  EconomyState{capital, capital, 0n, [], 0, Idle{}, MarketReady{}}

def total_capital(econ: EconomyState) -> Nat:
  match econ:
    case EconomyState{_, t, e, a, _, _, _}:
      Nat.add(sum_accounts(a), Nat.add(e, t))

# All balance-changing commands use this local three-party wallet. The
# unaffected pool is reattached after the transfer; empty accounts disappear.
type Wallet is Data:
  Wallet{treasury: Nat, escrow: Nat, account: Nat}

type Funds is Data:
  Lock{amount: Nat}
  Pay{rent: Nat, loss: Nat, gain: Nat}
  Grant{amount: Nat}

def lock(w: Wallet, +amount: Nat) -> Wallet:
  match w:
    case Wallet{t, e, +b}:
      Wallet{t, Nat.add(Nat.min(b, amount), e), Nat.sub(b, amount)}

def charge(w: Wallet, +amount: Nat) -> Wallet:
  match w:
    case Wallet{t, +e, b}:
      Wallet{Nat.add(Nat.min(e, amount), t), Nat.sub(e, amount), b}

def gain(w: Wallet, +amount: Nat) -> Wallet:
  match w:
    case Wallet{+t, e, b}:
      Wallet{Nat.sub(t, amount), Nat.add(Nat.min(t, amount), e), b}

def refund(w: Wallet) -> Wallet:
  match w:
    case Wallet{t, e, b}:
      Wallet{t, 0n, Nat.add(b, e)}

def grant(w: Wallet, +amount: Nat) -> Wallet:
  match w:
    case Wallet{+t, e, b}:
      Wallet{Nat.sub(t, amount), e, Nat.add(Nat.min(t, amount), b)}

def transfer(f: Funds, w: Wallet) -> Wallet:
  match f:
    case Lock{k}:
      lock(w, k)
    case Pay{rent, loss, prize}:
      refund(gain(charge(charge(w, rent), loss), prize))
    case Grant{k}:
      grant(w, k)

type Instruction is Data:
  ReplayCut{}
  Report{receipt: Receipt}
  BookTransfer{id: U32, funds: Funds, next: U32, pending: Pending, receipt: Receipt}
  Cull{}
  Seal{}

def write_wallet(w: Wallet, init: Nat, id: U32, others: +List<Account>, next: U32, p: Pending, r: Receipt) -> EconomyState:
  match w:
    case Wallet{t, e, b}:
      EconomyState{init, t, e, put(id, b, others), next, p, r}

def edit(l: Located, init: Nat, t: Nat, e: Nat, id: U32, f: Funds, next: U32, p: Pending, r: Receipt) -> EconomyState:
  match l:
    case Located{b, others}:
      write_wallet(transfer(f, Wallet{t, e, b}), init, id, others, next, p, r)

def execute(econ: EconomyState, command: Instruction) -> EconomyState:
  match econ command:
    case s ReplayCut{}:
      s
    case EconomyState{i, t, e, a, n, p, _} Report{r}:
      EconomyState{i, t, e, a, n, p, r}
    case EconomyState{i, t, e, a, _, _, _} BookTransfer{+id, f, n, p, r}:
      edit(locate(a, id), i, t, e, id, f, n, p, r)
    case EconomyState{i, t, e, a, n, p, r} Cull{}:
      EconomyState{i, t, e, live_accounts(a), n, p, r}
    case EconomyState{i, t, e, a, n, _, _} Seal{}:
      EconomyState{i, Nat.add(sum_accounts(a), Nat.add(e, t)), 0n, [], n, Idle{}, Retired{}}

def prune(econ: EconomyState) -> EconomyState:
  execute(econ, Cull{})

def retire_all_to_treasury(econ: EconomyState) -> EconomyState:
  execute(econ, Seal{})

def room(fuel: Nat, a: +List<Account>) -> Bool:
  match fuel a:
    case 0n _:
      False{}
    case 1n+p Nil{}:
      True{}
    case 1n+p Con{_, rest}:
      room(p, rest)

def purchase(ok: Bool, id: U32, amount: Nat, n: U32, pending: Pending) -> Instruction:
  match ok:
    case False{}:
      Report{CapacityCut{}}
    case True{}:
      BookTransfer{id, Grant{amount}, n, pending, Endowed{}}

def grant_capacity(pending: Pending, +a: +List<Account>, id: U32) -> Bool:
  match pending:
    case Idle{}:
      room(64n, a)
    case Reserved{_, Offer{+owner, _, _, _, _, _, _}}:
      # A fully staked winner has no live account until settlement. Keep
      # its slot available for the refund without blocking unrelated grants.
      U32.is_ne(owner, id) && (room(63n, a) || (room(64n, a) && Nat.is_gt(lookup_balance(64n, a, owner), 0n)))

def endow_order(econ: EconomyState, +id: U32, amount: Nat) -> Instruction:
  match econ:
    case EconomyState{_, _, _, +a, n, +p, _}:
      ok = grant_capacity(p, a, id) && Nat.is_eq(lookup_balance(64n, a, id), 0n)
      purchase(ok, id, amount, n, p)

def endow_specialist(+econ: EconomyState, id: U32, amount: Nat) -> EconomyState:
  execute(econ, endow_order(econ, id, amount))

# Leaf rows are the caller's paid, bounded evidence epoch. binding_effect
# is an interned semantic effect identity from the admitted circuit registry.
type Evidence is Data:
  Evidence{id: U32, forecast: Forecast, binding_effect: Nat, claim_mode: Bool, heldout_gain: Nat, billed_cost: Nat}

def signed_score(order: Cmp, g: Nat, bill: Nat) -> Score:
  match order:
    case LT{}:
      Negative{Nat.sub(bill, g)}
    case _:
      Nonnegative{Nat.sub(g, bill)}

def claim(enabled: Bool, f: Forecast) -> +Maybe<U32>:
  match enabled:
    case True{}:
      unique_mode(f)
    case False{}:
      None{}

#  (2^24 - 1)(2^24 + 1) is the greatest native Nat. Check both
# additions against remaining room before evaluating either of them.
def max_credit() -> Nat:
  Nat.mul(U32.to_nat(16777215),U32.to_nat(16777217))

def checked_charges(small: Bool,cost: Nat,+work: Nat,listing: Nat) -> Bool:
  match small:
    case True{}: True{}
    case False{}:
      +room = Nat.sub(max_credit(),listing)
      Nat.is_le(work,room) && Nat.is_le(cost,Nat.sub(room,work))

def charges_fit(+cost: Nat,+work: Nat,+listing: Nat) -> Bool:
  # Three 16-bit charges fit the native result without a wide comparison.
  checked_charges(Nat.is_le(cost,65535n) && Nat.is_le(work,65535n) && Nat.is_le(listing,65535n),cost,work,listing)

def bounded_offer(ok: Bool, id: U32, +f: Forecast, effect: Nat, enabled: Bool,
                 +g: Nat, cost: Nat, stake: Nat, work: Nat, listing: Nat) -> Offer:
  match ok:
    case False{}: Offer{id,f,effect,None{},stake,0n,Nonnegative{0n}}
    case True{}:
      +rent = Nat.add(work,listing)
      +bill = Nat.add(cost,rent)
      Offer{id,f,effect,claim(enabled,f),stake,rent,signed_score(Nat.cmp(g,bill),g,bill)}

def offer_from(row: Evidence, w: WorkBid) -> Offer:
  match row w:
    case Evidence{id,f,effect,enabled,+g,+cost} WorkBid{stake,+work,+listing}:
      bounded_offer(charges_fit(cost,work,listing),
                    id,f,effect,enabled,g,cost,stake,work,listing)

def row_choice(ok: Bool, row: Evidence, next: Unit -> +Maybe<Evidence>) -> +Maybe<Evidence>:
  match ok:
    case True{}:
      Some{row}
    case False{}:
      next(Unit{})

def find_row(fuel: Nat, rows: +List<Evidence>, +id: U32) -> +Maybe<Evidence>:
  match fuel rows:
    case 0n _:
      None{}
    case 1n+p Nil{}:
      None{}
    case 1n+p Con{Evidence{+i, f, effect, top, g, cost}, rest}:
      row_choice(U32.is_eq(i, id), Evidence{i, f, effect, top, g, cost}, u => find_row(p, rest, id))

def eligible(+b: Nat, w: WorkBid) -> Bool:
  match w:
    case WorkBid{0n, _, _}:
      False{}
    case WorkBid{1n++s, +work, listing}:
      +after_stake = Nat.sub(b, 1n+s)
      Nat.is_ge(b, 1n+s) && Nat.is_ge(after_stake, work) && Nat.is_ge(Nat.sub(after_stake, work), listing)

def list_offer(ok: Bool, row: +Maybe<Evidence>, w: WorkBid, tail: +List<Offer>) -> +List<Offer>:
  match ok row:
    case True{} Some{r}:
      offer_from(r, w) <> tail
    case _ _:
      tail

def quote_ids(fuel: Nat, ids: +List<U32>, +accounts: +List<Account>, +rows: +List<Evidence>, +w: WorkBid) -> +List<Offer>:
  match fuel ids:
    case 0n _:
      []
    case 1n+p Nil{}:
      []
    case 1n+p Con{+id, rest}:
      list_offer(eligible(lookup_balance(64n, accounts, id), w), find_row(4n, rows, id), w, quote_ids(p, rest, accounts, rows, w))

def quote(econ: EconomyState, shortlist_ids: +List<U32>, leaf_evidence: +List<Evidence>, work_bid: WorkBid) -> +List<Offer>:
  match econ:
    case EconomyState{_, _, _, a, _, Idle{}, _}:
      quote_ids(4n, shortlist_ids, a, leaf_evidence, work_bid)
    case EconomyState{_, _, _, _, _, Reserved{_, _}, _}:
      []

def same_counts(fuel: Nat, +b: U32, +a: Forecast, +c: Forecast) -> Bool:
  match fuel:
    case 0n:
      True{}
    case 1n+p:
      U32.is_eq(count_at(a, b), count_at(c, b)) && same_counts(p, U32.add(b, 1), a, c)

def same_claim(a: +Maybe<U32>, b: +Maybe<U32>) -> Bool:
  match a b:
    case None{} None{}:
      True{}
    case Some{x} Some{y}:
      U32.is_eq(x, y)
    case _ _:
      False{}

def equivalent(a: Offer, b: Offer) -> Bool:
  match a b:
    case Offer{_, f, x, c, _, _, _} Offer{_, g, y, d, _, _, _}:
      Nat.is_eq(x, y) && same_claim(c, d) && same_counts(256n, 0, f, g)

type Ranking is Data:
  EmptyBook{}
  Underfunded{}
  Leading{offer: Offer, score: Nat, conflict: Bool}

def offer_id(o: Offer) -> U32:
  match o:
    case Offer{i, _, _, _, _, _, _}:
      i

def lower_id(ok: Bool, a: Offer, b: Offer) -> Offer:
  match ok:
    case True{}:
      a
    case False{}:
      b

def compare_offers(order: Cmp, +old: Offer, old_score: Nat, conflict: Bool, +new: Offer, new_score: Nat) -> Ranking:
  match order:
    case LT{}:
      Leading{old, old_score, conflict}
    case GT{}:
      Leading{new, new_score, False{}}
    case EQ{}:
      winner = lower_id(U32.is_le(offer_id(old), offer_id(new)), old, new)
      Leading{winner, old_score, conflict || Bool.not(equivalent(old, new))}

def rank(ok: Bool, best: Ranking, new: Offer, +score: Nat) -> Ranking:
  match ok best:
    case False{} EmptyBook{}:
      Underfunded{}
    case False{} b:
      b
    case True{} Leading{o, +s, c}:
      compare_offers(Nat.cmp(score, s), o, s, c, new, score)
    case True{} _:
      Leading{new, score, False{}}

def valid_claim(c: +Maybe<U32>, f: Forecast) -> Bool:
  match c:
    case None{}:
      True{}
    case Some{b}:
      same_claim(Some{b}, unique_mode(f))

def consider_claim(valid: Bool, funded: Bool, best: Ranking, o: Offer, score: Nat) -> Ranking:
  match valid:
    case False{}: best
    case True{}: rank(funded,best,o,score)

def consider(+o: Offer, accounts: +List<Account>, best: Ranking) -> Ranking:
  match o:
    case Offer{id,f,_,c,stake,rent,Nonnegative{1n+p}}:
      funded = eligible(lookup_balance(64n,accounts,id),WorkBid{stake,rent,0n})
      consider_claim(valid_claim(c,f),funded,best,o,1n+p)
    case _: best

def auction(fuel: Nat, offers: +List<Offer>, +accounts: +List<Account>, best: Ranking) -> Ranking:
  match fuel offers:
    case 0n _:
      best
    case 1n+p Nil{}:
      best
    case 1n+p Con{o, rest}:
      auction(p, rest, accounts, consider(o, accounts, best))

def reserve(ok: Bool, +o: Offer, id: U32, amount: Nat, +ticket: U32) -> Instruction:
  match ok:
    case False{}:
      Report{Abstain{}}
    case True{}:
      BookTransfer{id, Lock{amount}, U32.add(ticket, 1), Reserved{ticket, o}, Committed{ticket}}

def winner(ticket: U32, best: Ranking) -> Instruction:
  match ticket best:
    case 4294967295 _:
      Report{TicketExhausted{}}
    case _ Underfunded{}:
      Report{InsufficientStake{}}
    case _ Leading{Offer{+id, +f, effect, +c, +s, +rent, score}, _, False{}}:
      o = {Offer{id, f, effect, c, s, rent, score} : Offer}
      reserve(valid_claim(c, f), o, id, Nat.add(s, rent), ticket)
    case _ _:
      Report{Abstain{}}

def same_score(a: Score,b: Score) -> Bool:
  match a b:
    case Nonnegative{x} Nonnegative{y}: Nat.is_eq(x,y)
    case Negative{x} Negative{y}: Nat.is_eq(x,y)
    case _ _: False{}

def matches_quote(+offered: Offer,+priced: Offer) -> Bool:
  Offer{i,_,_,_,stake,rent,score} = offered
  Offer{j,_,_,_,expected,fee,price} = priced
  U32.is_eq(i,j) && Nat.is_eq(stake,expected) && Nat.is_eq(rent,fee) &&
    same_score(score,price) && equivalent(offered,priced)

def pick_quote(matches: Bool,priced: Offer,next: Unit -> +Maybe<Offer>) -> +Maybe<Offer>:
  match matches:
    case True{}: Some{priced}
    case False{}: next(Unit{})

def verified_quote(+o: Offer,book: +List<Offer>) -> +Maybe<Offer>:
  match book:
    case Nil{}: None{}
    case Con{+h,t}: pick_quote(matches_quote(o,h),h,u => verified_quote(o,t))

def consider_quoted(o: +Maybe<Offer>,a: +List<Account>,best: Ranking) -> Ranking:
  match o:
    case None{}: best
    case Some{priced}: consider(priced,a,best)

def checked_auction(fuel: Nat, offers: +List<Offer>, +book: +List<Offer>, +accounts: +List<Account>, best: Ranking) -> Ranking:
  match fuel offers:
    case 0n _: best
    case 1n+p Nil{}: best
    case 1n+p Con{+o,tail}:
      checked_auction(p,tail,book,accounts,consider_quoted(verified_quote(o,book),accounts,best))

def book_order(econ: EconomyState,offers: +List<Offer>,book: +List<Offer>) -> Instruction:
  match econ:
    case EconomyState{_,_,_,a,n,Idle{},_}: winner(n,checked_auction(4n,offers,book,a,EmptyBook{}))
    case EconomyState{_,_,_,_,_,Reserved{_,_},_}: Report{Busy{}}

def choose_checked(+econ: EconomyState, offers: +List<Offer>, ids: +List<U32>, rows: +List<Evidence>, bid: WorkBid) -> EconomyState:
  execute(econ,book_order(econ,offers,quote(econ,ids,rows,bid)))

# The two-argument wire adapter cannot authenticate a list detached from its
# pricing inputs. Live callers use choose_checked or choose_shortlist.
def choose_order(econ: EconomyState, offers: +List<Offer>) -> Instruction:
  book_order(econ,offers,[])

def choose(+econ: EconomyState, quotes: +List<Offer>) -> EconomyState:
  execute(econ, choose_order(econ, quotes))

def shortlist_order(econ: EconomyState,ids: +List<U32>,rows: +List<Evidence>,w: WorkBid) -> Instruction:
  match econ:
    case EconomyState{_,_,_,+accounts,n,Idle{},_}:
      offers = quote_ids(4n,ids,accounts,rows,w)
      winner(n,auction(4n,offers,accounts,EmptyBook{}))
    case EconomyState{_,_,_,_,_,Reserved{_,_},_}: Report{Busy{}}

def choose_shortlist(+econ: EconomyState,ids: +List<U32>,rows: +List<Evidence>,w: WorkBid) -> EconomyState:
  execute(econ,shortlist_order(econ,ids,rows,w))

def committed_forecast(econ: EconomyState) -> Forecast:
  match econ:
    case EconomyState{_, _, _, _, _, Idle{}, _}:
      uniform_forecast()
    case EconomyState{_, _, _, _, _, Reserved{_, Offer{_, f, _, _, _, _, _}}, _}:
      f

def mismatch(c: +Maybe<U32>, b: U32) -> Bool:
  match c:
    case None{}:
      False{}
    case Some{x}:
      U32.is_ne(x, b)

type ClaimOutcome is Data:
  CorrectClaim{}
  WrongClaim{}
  NoClaim{}

def classify_claim(c: +Maybe<U32>, f: Forecast, actual: U32) -> ClaimOutcome:
  match c:
    case None{}: NoClaim{}
    case Some{+b}:
      Bool.pick(ClaimOutcome,U32.is_eq(b,actual) && valid_claim(Some{b},f),CorrectClaim{},WrongClaim{})

def claim_price(outcome: ClaimOutcome, +length: U32, id: U32, rent: Nat, n: U32) -> Instruction:
  match outcome:
    case CorrectClaim{}:
      +bits = U32.to_nat(length)
      BookTransfer{id,Pay{rent,Nat.sub(bits,8n),Nat.sub(8n,bits)},n,Idle{},Hit{length}}
    case WrongClaim{}:
      BookTransfer{id,Pay{rent,1n+Nat.sub(U32.to_nat(length),8n),0n},n,Idle{},ChuMinus{length}}
    case NoClaim{}:
      BookTransfer{id,Pay{rent,Nat.sub(U32.to_nat(length),8n),0n},n,Idle{},CutSettled{}}

def price(miss: Bool, length: U32, id: U32, rent: Nat, n: U32) -> Instruction:
  claim_price(Bool.pick(ClaimOutcome,miss,WrongClaim{},CorrectClaim{}),length,id,rent,n)

type Revelation is Data:
  Actual{byte: U32}
  Denied{fault: Bool}

def deny(fault: Bool, id: U32, rent: Nat, n: U32) -> Instruction:
  match fault:
    case False{}:
      BookTransfer{id, Pay{rent, 0n, 0n}, n, Idle{}, CutSettled{}}
    case True{}:
      BookTransfer{id, Pay{rent, 1n, 0n}, n, Idle{}, CutSettled{}}

def price_byte(in_range: Bool, id: U32, rent: Nat, n: U32, +f: Forecast, c: +Maybe<U32>, +b: U32) -> Instruction:
  match in_range:
    case True{}:
      claim_price(classify_claim(c,f,b),shannon_len(count_at(f,b)),id,rent,n)
    case False{}:
      deny(False{}, id, rent, n)

def close_ticket(current: Bool, o: Offer, n: U32, x: Revelation) -> Instruction:
  match current o x:
    case False{} _ _:
      ReplayCut{}
    case True{} Offer{id, f, _, c, _, rent, _} Actual{+b}:
      price_byte(U32.is_lt(b, 256), id, rent, n, f, c, b)
    case True{} Offer{id, _, _, _, _, rent, _} Denied{fault}:
      deny(fault, id, rent, n)

def settlement(econ: EconomyState, ticket: U32, x: Revelation) -> Instruction:
  match econ:
    case EconomyState{_, _, _, _, _, Idle{}, _}:
      ReplayCut{}
    case EconomyState{_, _, _, _, n, Reserved{id, o}, _}:
      close_ticket(U32.is_eq(ticket, id), o, n, x)

def settle(+econ: EconomyState, committed_quote: U32, actual_byte: U32) -> EconomyState:
  execute(econ, settlement(econ, committed_quote, Actual{actual_byte}))

def settle_cut(+econ: EconomyState, committed_quote: U32, fault: Bool) -> EconomyState:
  execute(econ, settlement(econ, committed_quote, Denied{fault}))

type Step is Data:
  Auction{offers: +List<Offer>}
  QuotedAuction{offers: +List<Offer>,ids: +List<U32>,rows: +List<Evidence>,bid: WorkBid}
  Reveal{ticket: U32, byte: U32}
  Denial{ticket: U32, fault: Bool}
  Endowment{id: U32, amount: Nat}
  Pruning{}
  Retirement{}

def step(e: Step, s: EconomyState) -> EconomyState:
  match e:
    case Auction{offers}:
      choose(s, offers)
    case QuotedAuction{offers,ids,rows,bid}:
      choose_checked(s,offers,ids,rows,bid)
    case Reveal{t, b}:
      settle(s, t, b)
    case Denial{t, fault}:
      settle_cut(s, t, fault)
    case Endowment{i, k}:
      endow_specialist(s, i, k)
    case Pruning{}:
      prune(s)
    case Retirement{}:
      retire_all_to_treasury(s)

def fold_steps(events: +List<Step>, state: EconomyState) -> EconomyState:
  match events:
    case Nil{}:
      state
    case Con{e, rest}:
      fold_steps(rest, step(e, state))
