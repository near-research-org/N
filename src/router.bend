import Base

# One market per measured kernel shape. service_minus_one represents a
# strictly positive service estimate even for an uncalibrated raw record.
type Supplier is Data:
  Supplier{available_tick: Nat, service_minus_one: Nat, eligible: Bool}

type ShapeClass is Data:
  ShapeClass{kernel_id: U32, tile_depth: U32, byte_span: U32}

type DeviceMarket is Data:
  DeviceMarket{shape: ShapeClass, cpu: Supplier, gpu: Supplier}

type Device is Data:
  CPU{}
  GPU{}

type RouteDecision is Data:
  StrictSpillCPU{finish: Nat}
  TieCPU{finish: Nat}
  SelectGPU{finish: Nat}
  NoSupplierCut{}

def supplier(available: Nat, observed: Nat, eligible: Bool) -> Supplier:
  Supplier{available, Nat.sub(observed, 1n), eligible}

def browser_market(shape: ShapeClass, cpu: Supplier) -> DeviceMarket:
  DeviceMarket{shape, cpu, Supplier{0n, 0n, False{}}}

# The exclusive limit leaves two bits of headroom below the native Nat ceiling.
def power_of_two(bits: Nat) -> Nat:
  match bits:
    case 0n: 1n
    case 1n+p: Nat.double(power_of_two(p))

def max_tick() -> Nat:
  power_of_two(46n)

type BidResult is Data:
  FinishTick{tick: Nat}
  TickOverflowCut{}
  Ineligible{}

def finish_tick(fits: Bool, base: Nat, duration_minus_one: Nat) -> BidResult:
  match fits:
    case True{}: FinishTick{Nat.add(base, 1n+duration_minus_one)}
    case False{}: TickOverflowCut{}

def checked_finish(+base: Nat, +duration_minus_one: Nat) -> BidResult:
  finish_tick(Nat.is_lt(base,max_tick()) && Nat.is_lt(duration_minus_one,Nat.sub(Nat.sub(max_tick(),base),1n)),base,duration_minus_one)

def checked_service_ticks(s: Supplier) -> BidResult:
  Supplier{_,p,_} = s
  checked_finish(0n,p)

def checked_bid(now: Nat, s: Supplier) -> BidResult:
  match s:
    case Supplier{a, p, True{}}: checked_finish(Nat.max(now, a), p)
    case Supplier{_, _, False{}}: Ineligible{}

def bid_tick(b: BidResult) -> +Maybe<Nat>:
  match b:
    case FinishTick{t}: Some{t}
    case _: None{}

def last_service_ticks(s: Supplier) -> Nat:
  Maybe.default(&2,Nat,bid_tick(checked_service_ticks(s)),0n)

def bid(now: Nat, s: Supplier) -> +Maybe<Nat>:
  bid_tick(checked_bid(now, s))

def compare_bids(c: Nat, g: Nat, order: Cmp) -> RouteDecision:
  match order:
    case LT{}:
      StrictSpillCPU{c}
    case EQ{}:
      TieCPU{c}
    case GT{}:
      SelectGPU{g}

def select_bids(cpu: +Maybe<Nat>, gpu: +Maybe<Nat>) -> RouteDecision:
  match cpu gpu:
    case Some{+c} Some{+g}:
      compare_bids(c, g, Nat.cmp(c, g))
    case Some{c} None{}:
      StrictSpillCPU{c}
    case None{} Some{g}:
      SelectGPU{g}
    case None{} None{}:
      NoSupplierCut{}

def route(+now: Nat, cpu: Supplier, gpu: Supplier) -> RouteDecision:
  select_bids(bid(now, cpu), bid(now, gpu))

def chosen_bid(d: RouteDecision) -> +Maybe<Nat>:
  match d:
    case StrictSpillCPU{c}:
      Some{c}
    case TieCPU{c}:
      Some{c}
    case SelectGPU{g}:
      Some{g}
    case NoSupplierCut{}:
      None{}

# Call after the CPU preparation boundary. The caller supplies the same
# closed native tile for both paths and materializes its output before timing.
def run_tile(~A: Type, ~B: Type, ~tile: A -> B, input: A) -> B:
  tile(input)

def dispatch(~A: Type, ~B: Type, ~tile: A -> B, decision: RouteDecision, input: A) -> Maybe<B>:
  match decision:
    case NoSupplierCut{}:
      None{}
    case SelectGPU{_}:
      Some{run_tile!(~A, ~B, ~tile, input)}
    case StrictSpillCPU{_}:
      Some{tile(input)}
    case TieCPU{_}:
      Some{tile(input)}

type Completion is Data:
  Recorded{market: DeviceMarket}
  ClockCut{market: DeviceMarket}
  DeviceCut{market: DeviceMarket}

def measured(s: Supplier, +start: Nat, +end: Nat) -> Supplier:
  match s:
    case Supplier{previous, _, enabled}:
      supplier(Nat.max(previous, end), Nat.sub(end, start), enabled)

def update_supplier(device: Device, shape: ShapeClass, +c: Supplier, +g: Supplier, start: Nat, end: Nat) -> Completion:
  match device:
    case CPU{}:
      match c:
        case Supplier{_, _, True{}}:
          Recorded{DeviceMarket{shape, measured(c, start, end), g}}
        case Supplier{_, _, False{}}:
          DeviceCut{DeviceMarket{shape, c, g}}
    case GPU{}:
      match g:
        case Supplier{_, _, True{}}:
          Recorded{DeviceMarket{shape, c, measured(g, start, end)}}
        case Supplier{_, _, False{}}:
          DeviceCut{DeviceMarket{shape, c, g}}

def finish_record(backwards: Bool, m: DeviceMarket, d: Device, start: Nat, end: Nat) -> Completion:
  match backwards:
    case True{}:
      ClockCut{m}
    case False{}:
      match m:
        case DeviceMarket{s, c, g}:
          update_supplier(d, s, c, g, start, end)

type Sample is Data:
  Sample{last_completed_tick: Nat, last_job_id: Nat}

type CompletionHistory is Data:
  History{cpu: +Maybe<Sample>, gpu: +Maybe<Sample>}

def fresh_sample(previous: +Maybe<Sample>, end: Nat, job: Nat) -> Bool:
  match previous:
    case None{}: True{}
    case Some{Sample{tick, id}}: Nat.is_gt(end, tick) && Nat.is_gt(job, id)

def sample_for(d: Device, h: CompletionHistory) -> +Maybe<Sample>:
  match d h:
    case CPU{} History{c,_}: c
    case GPU{} History{_,g}: g

def record_sample(result: Completion, d: Device, h: CompletionHistory, s: Sample)
  -> Completion & CompletionHistory:
  match result d h:
    case Recorded{m} CPU{} History{_,g}: (Recorded{m},History{Some{s},g})
    case Recorded{m} GPU{} History{c,_}: (Recorded{m},History{c,Some{s}})
    case r _ old: (r,old)

def record_job_completion(m: DeviceMarket, +h: CompletionHistory, +d: Device, +job: Nat, +start: Nat, +end: Nat)
  -> Completion & CompletionHistory:
  ok = Nat.is_lt(end,max_tick()) && Nat.is_le(start,end) && fresh_sample(sample_for(d,h),end,job)
  record_sample(finish_record(Bool.not(ok),m,d,start,end),d,h,Sample{end,job})

# The wire-compatible API has no job id or sample history. Use the last
# availability as a conservative watermark. Live job queues carry History.
def record_completion(+m: DeviceMarket, +d: Device, +start: Nat, +end: Nat) -> Completion:
  DeviceMarket{_,Supplier{c,_,_},Supplier{g,_,_}} = m
  h = {History{Some{Sample{c,c}},Some{Sample{g,g}}} : CompletionHistory}
  Pair.fst(Completion,CompletionHistory,record_job_completion(m,h,d,end,start,end))

# A job is a positive number of shape quanta on either eligible device.
# All jobs are ready at now; list order is the queue order on each device.
type Job is Data:
  Job{cpu_quanta_minus_one: Nat, gpu_quanta_minus_one: Nat, cpu_ok: Bool, gpu_ok: Bool}

type Batch is Data:
  Placement{makespan: Nat, devices: +List<Device>}
  BatchNoSupplier{}
  BatchFuelCut{}

type Plan is Data:
  Assigned{finish: Nat, devices: +List<Device>}
  Unplaceable{}

def prefer(a: Plan, b: Plan, first: Bool) -> Plan:
  match first:
    case True{}:
      a
    case False{}:
      b

def best(+a: Plan, +b: Plan) -> Plan:
  match a b:
    case Unplaceable{} _:
      b
    case _ Unplaceable{}:
      a
    case Assigned{x, _} Assigned{y, _}:
      prefer(a, b, Nat.is_le(x, y))

def prepend(d: Device, plan: Plan) -> Plan:
  match plan:
    case Assigned{t, path}:
      Assigned{t, d <> path}
    case Unplaceable{}:
      Unplaceable{}

def enabled(s: Supplier) -> Bool:
  match s:
    case Supplier{_, _, ok}:
      ok

# The search consults the typed bid before consuming the legacy tick projection.
def job_finish_bounded(ok: Bool, base: Nat, p: Nat, duration: Nat) -> BidResult:
  match ok:
    case True{}: FinishTick{Nat.add(base,Nat.mul(1n+p,1n+duration))}
    case False{}: TickOverflowCut{}

def job_finish_if(in_range: Bool, +base: Nat, +p: Nat, +duration: Nat) -> BidResult:
  match in_range:
    case False{}: TickOverflowCut{}
    case True{}:
      room = Nat.sub(Nat.sub(max_tick(),base),1n)
      job_finish_bounded(Nat.is_lt(p,Nat.div(room,1n+duration)),base,p,duration)

def checked_job(now: Nat, s: Supplier, +p: Nat) -> BidResult:
  Supplier{a,+duration,_} = s
  +base = Nat.max(now,a)
  job_finish_if(Nat.is_lt(base,max_tick()) && Nat.is_lt(duration,max_tick()) && Nat.is_lt(p,max_tick()),base,p,duration)

def finish_job(now: Nat, s: Supplier, p: Nat) -> Nat:
  Maybe.default(&2,Nat,bid_tick(checked_job(now,s,p)),0n)

def can_finish(r: BidResult) -> Bool:
  match r:
    case FinishTick{_}: True{}
    case _: False{}

def job_ok(offered: Bool, +s: Supplier, now: Nat, p: Nat) -> Bool:
  offered && enabled(s) && can_finish(checked_job(now,s,p))

def branch(ok: Bool, device: Device, continuation: Unit -> Plan) -> Plan:
  match ok:
    case False{}:
      Unplaceable{}
    case True{}:
      prepend(device, continuation(Unit{}))

# Depth-first enumeration retains one winning suffix per live stack frame.
# The queues start at now. Earlier unrelated work on an unused supplier
# does not increase this batch's makespan.
def search(jobs: +List<Job>, +ct: Nat, +gt: Nat, +cpu: Supplier, +gpu: Supplier) -> Plan:
  match jobs:
    case Nil{}:
      Assigned{Nat.max(ct, gt), []}
    case Con{Job{+cp, +gp, ce, ge}, +tail}:
      c = branch(job_ok(ce,cpu,ct,cp), CPU{}, u => search(tail, finish_job(ct, cpu, cp), gt, cpu, gpu))
      g = branch(job_ok(ge,gpu,gt,gp), GPU{}, u => search(tail, ct, finish_job(gt, gpu, gp), cpu, gpu))
      best(c, g)

def covers(fuel: Nat, jobs: +List<Job>) -> Bool:
  match fuel jobs:
    case _ Nil{}:
      True{}
    case 0n Con{_, _}:
      False{}
    case 1n+p Con{_, tail}:
      covers(p, tail)

def publish_plan(p: Plan) -> Batch:
  match p:
    case Unplaceable{}:
      BatchNoSupplier{}
    case Assigned{t, path}:
      Placement{t, path}

def allocate(funded: Bool, jobs: +List<Job>, +now: Nat, cpu: Supplier, gpu: Supplier) -> Batch:
  match funded:
    case False{}:
      BatchFuelCut{}
    case True{}:
      publish_plan(search(jobs, now, now, cpu, gpu))

def max_batch_jobs() -> Nat:
  8n

def batch_funded(fuel: Nat, jobs: +List<Job>) -> Bool:
  covers(Nat.min(fuel,max_batch_jobs()),jobs)

def allocate_batch(fuel: Nat, now: Nat, +jobs: +List<Job>, cpu: Supplier, gpu: Supplier) -> Batch:
  allocate(batch_funded(fuel, jobs), jobs, now, cpu, gpu)

# Reprice a concrete placement against the same frozen shape bids. A
# mismatched length or ineligible assignment has no quoted completion.
def admissible(ok: Bool, next: Unit -> +Maybe<Nat>) -> +Maybe<Nat>:
  match ok:
    case False{}:
      None{}
    case True{}:
      next(Unit{})

def placement_bid(jobs: +List<Job>, path: +List<Device>, +ct: Nat, +gt: Nat, +cpu: Supplier, +gpu: Supplier) -> +Maybe<Nat>:
  match jobs path:
    case Nil{} Nil{}:
      Some{Nat.max(ct, gt)}
    case Con{Job{+cp, _, ce, _}, tail} Con{CPU{}, rest}:
      admissible(job_ok(ce,cpu,ct,cp), u => placement_bid(tail, rest, finish_job(ct, cpu, cp), gt, cpu, gpu))
    case Con{Job{_, +gp, _, ge}, tail} Con{GPU{}, rest}:
      admissible(job_ok(ge,gpu,gt,gp), u => placement_bid(tail, rest, ct, finish_job(gt, gpu, gp), cpu, gpu))
    case _ _:
      None{}
