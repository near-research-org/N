import Base

# A trie over the eight bits of a byte. During construction its nodes carry
# subtree demand. The frozen trie carries granted 256-count units instead.
type VoteTree is Data:
  Vacant{}
  Votes{total: U32, left: VoteTree, right: VoteTree}

type Vote is Data:
  Vote{byte: U32, units: U32}

type Forecast is Data:
  Uniform{}
  Sparse{units: U32, tree: VoteTree}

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

def count_at(f: Forecast, b: U32) -> U32:
  match f:
    case Uniform{}:
      256
    case Sparse{n, t}:
      +units = cap(n, 255)
      U32.add(U32.sub(256, units), U32.mul(256, units_at(8n, t, units, b)))

def sum_range(fuel: Nat, +f: Forecast, +b: U32, acc: U32) -> U32:
  match fuel:
    case 0n:
      acc
    case 1n+p:
      sum_range(p, f, U32.add(b, 1), U32.add(acc, count_at(f, b)))

def sum_counts(f: Forecast) -> U32:
  sum_range(256n, f, 0, 0)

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

def unique_mode(f: Forecast) -> +Maybe<U32>:
  match f:
    case Uniform{}:
      None{}
    case Sparse{n, t}:
      peak_scan(256n, Sparse{n, t}, 0, Peak{0, None{}})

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

def offer_from(row: Evidence, w: WorkBid) -> Offer:
  match row w:
    case Evidence{id, +f, effect, enabled, +g, cost} WorkBid{stake, work, listing}:
      +rent = Nat.add(work, listing)
      +bill = Nat.add(cost, rent)
      Offer{id, f, effect, claim(enabled, f), stake, rent, signed_score(Nat.cmp(g, bill), g, bill)}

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

def consider(+o: Offer, accounts: +List<Account>, best: Ranking) -> Ranking:
  match o:
    case Offer{id, _, _, _, stake, rent, Nonnegative{1n+p}}:
      rank(eligible(lookup_balance(64n, accounts, id), WorkBid{stake, rent, 0n}), best, o, 1n+p)
    case _:
      best

def auction(fuel: Nat, offers: +List<Offer>, +accounts: +List<Account>, best: Ranking) -> Ranking:
  match fuel offers:
    case 0n _:
      best
    case 1n+p Nil{}:
      best
    case 1n+p Con{o, rest}:
      auction(p, rest, accounts, consider(o, accounts, best))

def valid_claim(c: +Maybe<U32>, f: Forecast) -> Bool:
  match c:
    case None{}:
      True{}
    case Some{b}:
      same_claim(Some{b}, unique_mode(f))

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

def choose_order(econ: EconomyState, offers: +List<Offer>) -> Instruction:
  match econ:
    case EconomyState{_, _, _, a, n, Idle{}, _}:
      winner(n, auction(4n, offers, a, EmptyBook{}))
    case EconomyState{_, _, _, _, _, Reserved{_, _}, _}:
      Report{Busy{}}

def choose(+econ: EconomyState, quotes: +List<Offer>) -> EconomyState:
  execute(econ, choose_order(econ, quotes))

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

def price(miss: Bool, +length: U32, id: U32, rent: Nat, n: U32) -> Instruction:
  match miss:
    case True{}:
      loss = Nat.sub(U32.to_nat(length), 8n)
      BookTransfer{id, Pay{rent, 1n+loss, 0n}, n, Idle{}, ChuMinus{length}}
    case False{}:
      +bits = U32.to_nat(length)
      BookTransfer{id, Pay{rent, Nat.sub(bits, 8n), Nat.sub(8n, bits)}, n, Idle{}, Hit{length}}

type Revelation is Data:
  Actual{byte: U32}
  Denied{fault: Bool}

def deny(fault: Bool, id: U32, rent: Nat, n: U32) -> Instruction:
  match fault:
    case False{}:
      BookTransfer{id, Pay{rent, 0n, 0n}, n, Idle{}, CutSettled{}}
    case True{}:
      BookTransfer{id, Pay{rent, 1n, 0n}, n, Idle{}, CutSettled{}}

def price_byte(in_range: Bool, id: U32, rent: Nat, n: U32, f: Forecast, c: +Maybe<U32>, +b: U32) -> Instruction:
  match in_range:
    case True{}:
      price(mismatch(c, b), shannon_len(count_at(f, b)), id, rent, n)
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
  Reveal{ticket: U32, byte: U32}
  Denial{ticket: U32, fault: Bool}
  Endowment{id: U32, amount: Nat}
  Pruning{}
  Retirement{}

def step(e: Step, s: EconomyState) -> EconomyState:
  match e:
    case Auction{offers}:
      choose(s, offers)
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
