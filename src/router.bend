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

def last_service_ticks(s: Supplier) -> Nat:
  match s:
    case Supplier{_, p, _}:
      1n+p

def browser_market(shape: ShapeClass, cpu: Supplier) -> DeviceMarket:
  DeviceMarket{shape, cpu, Supplier{0n, 0n, False{}}}

def bid(now: Nat, s: Supplier) -> +Maybe<Nat>:
  match s:
    case Supplier{a, p, True{}}:
      Some{Nat.add(Nat.max(now, a), 1n+p)}
    case Supplier{_, _, False{}}:
      None{}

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

def record_completion(m: DeviceMarket, d: Device, +start: Nat, +end: Nat) -> Completion:
  finish_record(Nat.is_lt(end, start), m, d, start, end)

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

def finish_job(now: Nat, s: Supplier, p: Nat) -> Nat:
  match s:
    case Supplier{a, duration, _}:
      Nat.add(Nat.max(now, a), Nat.mul(1n+p, 1n+duration))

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
    case Con{Job{cp, gp, ce, ge}, +tail}:
      c = branch(ce && enabled(cpu), CPU{}, u => search(tail, finish_job(ct, cpu, cp), gt, cpu, gpu))
      g = branch(ge && enabled(gpu), GPU{}, u => search(tail, ct, finish_job(gt, gpu, gp), cpu, gpu))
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

def allocate_batch(fuel: Nat, now: Nat, +jobs: +List<Job>, cpu: Supplier, gpu: Supplier) -> Batch:
  allocate(covers(fuel, jobs), jobs, now, cpu, gpu)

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
    case Con{Job{cp, _, ce, _}, tail} Con{CPU{}, rest}:
      admissible(ce && enabled(cpu), u => placement_bid(tail, rest, finish_job(ct, cpu, cp), gt, cpu, gpu))
    case Con{Job{_, gp, _, ge}, tail} Con{GPU{}, rest}:
      admissible(ge && enabled(gpu), u => placement_bid(tail, rest, ct, finish_job(gt, gpu, gp), cpu, gpu))
    case _ _:
      None{}
