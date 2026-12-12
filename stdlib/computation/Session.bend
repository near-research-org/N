import ../N.bend as N
import ../collections/List.bend as Items
import ../collections/Pair.bend as Pair
import ../logic/Boolean.bend as Boolean
import ./Capacity.bend as Capacity
import ./Dispatch.bend as Dispatch
import ./Pattern.bend as Pattern

def begin(plan: N.Category) -> N.Category:
  N.Parallel{N.Refute{}, plan}

law Laws.begin:
  for plan: N.Category
  {begin(plan) == N.Parallel{N.Refute{}, plan} : N.Category}

def Laws.begin(plan):
  {==}

def work(active: N.Category) -> N.Category:
  match active:
    case N.Parallel{_, N.Parallel{N.Sequence{N.Tick{_}, _}, _}}: N.Tick{N.Construct{}}
    case _: N.Construct{}

law Laws.work:
  for index: N.Category
  for item: N.Category
  for rest: N.Category
  for slots: N.Category
  {work(N.Parallel{index, N.Parallel{N.Sequence{N.Tick{item}, rest}, slots}}) == N.Tick{N.Construct{}} : N.Category}

def Laws.work(index, item, rest, slots):
  {==}

def fund(+turn: N.Category) -> N.Category:
  match turn:
    case N.Parallel{N.Parallel{index, N.Parallel{N.Sequence{N.Tick{item}, rest}, slots}}, +queue}:
      match queue:
        case N.Parallel{jobs, N.Parallel{N.Tick{time}, space}}:
          N.Parallel{N.Parallel{index, N.Parallel{N.Sequence{N.Tick{item}, rest}, slots}}, N.Parallel{jobs, N.Parallel{time, space}}}
        case _: N.Parallel{N.Refute{}, queue}
    case _: turn

law Laws.fund:
  for index: N.Category
  for item: N.Category
  for rest: N.Category
  for slots: N.Category
  for jobs: N.Category
  for time: N.Category
  for space: N.Category
  {N.Parallel{
     fund(N.Parallel{N.Parallel{index, N.Parallel{N.Sequence{N.Tick{item}, rest}, slots}}, N.Parallel{jobs, N.Parallel{N.Construct{}, space}}}),
     fund(N.Parallel{N.Parallel{index, N.Parallel{N.Sequence{N.Tick{item}, rest}, slots}}, N.Parallel{jobs, N.Parallel{N.Tick{time}, space}}})} ==
   N.Parallel{N.Parallel{N.Refute{}, N.Parallel{jobs, N.Parallel{N.Construct{}, space}}},
              N.Parallel{N.Parallel{index, N.Parallel{N.Sequence{N.Tick{item}, rest}, slots}}, N.Parallel{jobs, N.Parallel{time, space}}}} : N.Category}

def Laws.fund(index, item, rest, slots, jobs, time, space):
  {==}

def resume(~read: N.Category -> N.Category -> N.Category,
           ~write: N.Category -> N.Category -> N.Category -> N.Category,
           session: N.Category, past: N.Category) -> N.Category:
  match session:
    case N.Parallel{active, N.Parallel{jobs, available}}: fund(Dispatch.seek(~read, ~write, jobs, active, past, available))
    case _: N.Refute{}

law Laws.resume:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for available: N.Category
  for past: N.Category
  {resume(~read, ~write, N.Parallel{N.Refute{}, N.Parallel{N.Construct{}, available}}, past) ==
   N.Parallel{N.Refute{}, N.Parallel{N.Construct{}, available}} : N.Category}

def Laws.resume(read, write, available, past):
  {==}

def start(~read: N.Category -> N.Category -> N.Category,
          ~write: N.Category -> N.Category -> N.Category -> N.Category,
          plan: N.Category, prefix: N.Category) -> N.Category:
  match plan:
    case N.Parallel{N.Sequence{job, rest}, available}:
      Pair.first(resume(~read, ~write, begin(plan), Items.reverse(prefix)))
    case _: N.Refute{}

law Laws.start:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for prefix: N.Category
  for available: N.Category
  {start(~read, ~write, N.Parallel{N.Construct{}, available}, prefix) == N.Refute{} : N.Category}

def Laws.start(read, write, prefix, available):
  {==}

def context(~read: N.Category -> N.Category -> N.Category,
            ~write: N.Category -> N.Category -> N.Category -> N.Category,
            ~load: N.Category -> N.Category -> N.Category,
            active: N.Category, storage: N.Category, space: N.Category) -> N.Category:
  match active:
    case N.Parallel{index, cursor}:
      Pattern.resume(~read, ~write, cursor, load(storage, index), space)
    case _: N.Refute{}

law Laws.context:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for ~load: N.Category -> N.Category -> N.Category
  for storage: N.Category
  for space: N.Category
  {context(~read, ~write, ~load, N.Refute{}, storage, space) == N.Refute{} : N.Category}

def Laws.context(read, write, load, storage, space):
  {==}

def retain(~load: N.Category -> N.Category -> N.Category,
           ~save: N.Category -> N.Category -> N.Category -> N.Category,
           active: N.Category, +storage: N.Category, space: N.Category) -> N.Category:
  match active:
    case N.Parallel{+index, N.Parallel{N.Construct{}, +slots}}:
      Boolean.choose(Capacity.fits(slots, load(storage, index), space), save(storage, index, slots), storage)
    case _: storage

law Laws.retain:
  for ~load: N.Category -> N.Category -> N.Category
  for ~save: N.Category -> N.Category -> N.Category -> N.Category
  for storage: N.Category
  for index: N.Category
  for item: N.Category
  for rest: N.Category
  for slots: N.Category
  for space: N.Category
  for enough: {N.Construct{} == Capacity.fits(slots, load(storage, index), space) : N.Category}
  {N.Parallel{retain(~load, ~save, N.Parallel{index, N.Parallel{N.Sequence{item, rest}, slots}}, storage, space),
              retain(~load, ~save, N.Parallel{index, N.Parallel{N.Construct{}, slots}}, storage, space)} ==
   N.Parallel{storage, save(storage, index, slots)} : N.Category}

def Laws.retain(load, save, storage, index, item, rest, slots, space, enough):
  %enough :
    {N.Parallel{storage, Boolean.choose(_, save(storage, index, slots), storage)} ==
     N.Parallel{storage, save(storage, index, slots)} : N.Category}
  {==}

def advance(~read: N.Category -> N.Category -> N.Category,
            ~write: N.Category -> N.Category -> N.Category -> N.Category,
            ~load: N.Category -> N.Category -> N.Category,
            storage: N.Category, turn: N.Category, observation: N.Category) -> N.Category:
  match turn:
    case N.Parallel{N.Parallel{+index, cursor}, +queue}:
      +space = Pair.second(Pair.second(queue))
      +next = Pattern.advance(~read, ~write, cursor, observation, space)
      allowed = Capacity.fits(Pair.second(next), load(storage, index), space)
      N.Parallel{N.Parallel{index, Boolean.choose(allowed, next, N.Refute{})}, queue}
    case _: turn

law Laws.advance:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for ~load: N.Category -> N.Category -> N.Category
  for storage: N.Category
  for index: N.Category
  for cursor: N.Category
  for queue: N.Category
  for observation: N.Category
  for rest: N.Category
  for slots: N.Category
  for step: {N.Parallel{rest, slots} == Pattern.advance(~read, ~write, cursor, observation, Pair.second(Pair.second(queue))) : N.Category}
  for enough: {N.Construct{} == Capacity.fits(slots, load(storage, index), Pair.second(Pair.second(queue))) : N.Category}
  {advance(~read, ~write, ~load, storage, N.Parallel{N.Parallel{index, cursor}, queue}, observation) ==
   N.Parallel{N.Parallel{index, N.Parallel{rest, slots}}, queue} : N.Category}

def Laws.advance(read, write, load, storage, index, cursor, queue, observation, rest, slots, step, enough):
  %step :
    {N.Parallel{N.Parallel{index, Boolean.choose(Capacity.fits(Pair.second(_), load(storage, index), Pair.second(Pair.second(queue))),
       _, N.Refute{})}, queue} == N.Parallel{N.Parallel{index, N.Parallel{rest, slots}}, queue} : N.Category}
  %enough :
    {N.Parallel{N.Parallel{index, Boolean.choose(_, N.Parallel{rest, slots}, N.Refute{})}, queue} ==
     N.Parallel{N.Parallel{index, N.Parallel{rest, slots}}, queue} : N.Category}
  {==}

law Laws.overflow:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for ~load: N.Category -> N.Category -> N.Category
  for storage: N.Category
  for index: N.Category
  for cursor: N.Category
  for queue: N.Category
  for observation: N.Category
  for rest: N.Category
  for slots: N.Category
  for step: {N.Parallel{rest, slots} == Pattern.advance(~read, ~write, cursor, observation, Pair.second(Pair.second(queue))) : N.Category}
  for denied: {N.Refute{} == Capacity.fits(slots, load(storage, index), Pair.second(Pair.second(queue))) : N.Category}
  {advance(~read, ~write, ~load, storage, N.Parallel{N.Parallel{index, cursor}, queue}, observation) ==
   N.Parallel{N.Parallel{index, N.Refute{}}, queue} : N.Category}

def Laws.overflow(read, write, load, storage, index, cursor, queue, observation, rest, slots, step, denied):
  %step :
    {N.Parallel{N.Parallel{index, Boolean.choose(Capacity.fits(Pair.second(_), load(storage, index), Pair.second(Pair.second(queue))),
       _, N.Refute{})}, queue} == N.Parallel{N.Parallel{index, N.Refute{}}, queue} : N.Category}
  %denied :
    {N.Parallel{N.Parallel{index, Boolean.choose(_, N.Parallel{rest, slots}, N.Refute{})}, queue} ==
     N.Parallel{N.Parallel{index, N.Refute{}}, queue} : N.Category}
  {==}

def finish(~load: N.Category -> N.Category -> N.Category,
           ~save: N.Category -> N.Category -> N.Category -> N.Category,
           session: N.Category, storage: N.Category) -> N.Category:
  match session:
    case N.Parallel{N.Parallel{index, cursor}, +queue}:
      closed = Pattern.finish(cursor, Pair.second(Pair.second(queue)))
      retain(~load, ~save, N.Parallel{index, closed}, storage, Pair.second(Pair.second(queue)))
    case _: storage

law Laws.finish:
  for ~load: N.Category -> N.Category -> N.Category
  for ~save: N.Category -> N.Category -> N.Category -> N.Category
  for index: N.Category
  for cursor: N.Category
  for queue: N.Category
  for storage: N.Category
  for slots: N.Category
  for enough: {N.Construct{} == Capacity.fits(slots, load(storage, index), Pair.second(Pair.second(queue))) : N.Category}
  for complete: {N.Parallel{N.Construct{}, slots} == Pattern.finish(cursor, Pair.second(Pair.second(queue))) : N.Category}
  {finish(~load, ~save, N.Parallel{N.Parallel{index, cursor}, queue}, storage) == save(storage, index, slots) : N.Category}

def Laws.finish(load, save, index, cursor, queue, storage, slots, enough, complete):
  %complete :
    {retain(~load, ~save, N.Parallel{index, _}, storage, Pair.second(Pair.second(queue))) ==
     save(storage, index, slots) : N.Category}
  %enough :
    {Boolean.choose(_, save(storage, index, slots), storage) == save(storage, index, slots) : N.Category}
  {==}

law Laws.reject_finish:
  for ~load: N.Category -> N.Category -> N.Category
  for ~save: N.Category -> N.Category -> N.Category -> N.Category
  for index: N.Category
  for cursor: N.Category
  for queue: N.Category
  for storage: N.Category
  for slots: N.Category
  for denied: {N.Refute{} == Capacity.fits(slots, load(storage, index), Pair.second(Pair.second(queue))) : N.Category}
  for complete: {N.Parallel{N.Construct{}, slots} == Pattern.finish(cursor, Pair.second(Pair.second(queue))) : N.Category}
  {finish(~load, ~save, N.Parallel{N.Parallel{index, cursor}, queue}, storage) == storage : N.Category}

def Laws.reject_finish(load, save, index, cursor, queue, storage, slots, denied, complete):
  %complete :
    {retain(~load, ~save, N.Parallel{index, _}, storage, Pair.second(Pair.second(queue))) ==
     storage : N.Category}
  %denied :
    {Boolean.choose(_, save(storage, index, slots), storage) == storage : N.Category}
  {==}

law Laws.pending:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for ~load: N.Category -> N.Category -> N.Category
  for ~save: N.Category -> N.Category -> N.Category -> N.Category
  for index: N.Category
  for item: N.Category
  for rest: N.Category
  for slots: N.Category
  for storage: N.Category
  for space: N.Category
  {context(~read, ~write, ~load, N.Parallel{index, N.Parallel{N.Sequence{item, rest}, slots}},
           retain(~load, ~save, N.Parallel{index, N.Parallel{N.Sequence{item, rest}, slots}}, storage, space), space) ==
   Pattern.resume(~read, ~write, N.Parallel{N.Sequence{item, rest}, slots}, load(storage, index), space) : N.Category}

def Laws.pending(read, write, load, save, index, item, rest, slots, storage, space):
  {==}

law Laws.open:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for job: N.Category
  for rest: N.Category
  for available: N.Category
  for prefix: N.Category
  {start(~read, ~write, N.Parallel{N.Sequence{job, rest}, available}, prefix) ==
   Pair.first(resume(~read, ~write, begin(N.Parallel{N.Sequence{job, rest}, available}), Items.reverse(prefix))) : N.Category}

def Laws.open(read, write, job, rest, available, prefix):
  {==}

law Laws.unfinished:
  for ~load: N.Category -> N.Category -> N.Category
  for ~save: N.Category -> N.Category -> N.Category -> N.Category
  for index: N.Category
  for cursor: N.Category
  for queue: N.Category
  for storage: N.Category
  for item: N.Category
  for rest: N.Category
  for slots: N.Category
  for pending: {Pattern.finish(cursor, Pair.second(Pair.second(queue))) == N.Parallel{N.Sequence{item, rest}, slots} : N.Category}
  {finish(~load, ~save, N.Parallel{N.Parallel{index, cursor}, queue}, storage) == storage : N.Category}

def Laws.unfinished(load, save, index, cursor, queue, storage, item, rest, slots, pending):
  %pending :
    {finish(~load, ~save, N.Parallel{N.Parallel{index, cursor}, queue}, storage) ==
     retain(~load, ~save, N.Parallel{index, _}, storage, Pair.second(Pair.second(queue))) : N.Category}
  {==}

law Laws.failed:
  for ~load: N.Category -> N.Category -> N.Category
  for ~save: N.Category -> N.Category -> N.Category -> N.Category
  for index: N.Category
  for cursor: N.Category
  for queue: N.Category
  for storage: N.Category
  for failure: {Pattern.finish(cursor, Pair.second(Pair.second(queue))) == N.Refute{} : N.Category}
  {finish(~load, ~save, N.Parallel{N.Parallel{index, cursor}, queue}, storage) == storage : N.Category}

def Laws.failed(load, save, index, cursor, queue, storage, failure):
  %failure :
    {finish(~load, ~save, N.Parallel{N.Parallel{index, cursor}, queue}, storage) ==
     retain(~load, ~save, N.Parallel{index, _}, storage, Pair.second(Pair.second(queue))) : N.Category}
  {==}

law Laws.resume_active:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for index: N.Category
  for item: N.Category
  for rest: N.Category
  for slots: N.Category
  for jobs: N.Category
  for available: N.Category
  for past: N.Category
  for eligible: {N.Parallel{index, N.Parallel{N.Sequence{item, rest}, slots}} ==
    Dispatch.ready(N.Parallel{index, N.Parallel{N.Sequence{item, rest}, slots}}, available) : N.Category}
  {resume(~read, ~write, N.Parallel{N.Parallel{index, N.Parallel{N.Sequence{item, rest}, slots}},
                                    N.Parallel{jobs, available}}, past) ==
   fund(N.Parallel{N.Parallel{index, N.Parallel{N.Sequence{item, rest}, slots}}, N.Parallel{jobs, available}}) : N.Category}

def Laws.resume_active(read, write, index, item, rest, slots, jobs, available, past, eligible):
  %Dispatch.Laws.seek(~read, ~write, jobs, past, available, index, item, rest, slots, eligible) :
  {resume(~read, ~write, N.Parallel{N.Parallel{index, N.Parallel{N.Sequence{item, rest}, slots}},
                                      N.Parallel{jobs, available}}, past) == fund(_) : N.Category}
  {==}

law Laws.active_context:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for ~load: N.Category -> N.Category -> N.Category
  for index: N.Category
  for cursor: N.Category
  for storage: N.Category
  for space: N.Category
  {context(~read, ~write, ~load, N.Parallel{index, cursor}, storage, space) ==
   Pattern.resume(~read, ~write, cursor, load(storage, index), space) : N.Category}

def Laws.active_context(read, write, load, index, cursor, storage, space):
  {==}

law Laws.fallthrough:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for index: N.Category
  for item: N.Category
  for rest: N.Category
  for slots: N.Category
  for jobs: N.Category
  for space: N.Category
  for past: N.Category
  {resume(~read, ~write, N.Parallel{N.Parallel{index, N.Parallel{N.Sequence{N.Tick{item}, rest}, slots}},
                                    N.Parallel{jobs, N.Parallel{N.Construct{}, space}}}, past) ==
   resume(~read, ~write, begin(N.Parallel{jobs, N.Parallel{N.Construct{}, space}}), past) : N.Category}

def Laws.fallthrough(read, write, index, item, rest, slots, jobs, space, past):
  {==}

law Laws.progress:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for index: N.Category
  for item: N.Category
  for rest: N.Category
  for slots: N.Category
  for jobs: N.Category
  for time: N.Category
  for space: N.Category
  for past: N.Category
  {resume(~read, ~write, N.Parallel{N.Parallel{index, N.Parallel{N.Sequence{N.Tick{item}, rest}, slots}},
                                    N.Parallel{jobs, N.Parallel{N.Tick{time}, space}}}, past) ==
   N.Parallel{N.Parallel{index, N.Parallel{N.Sequence{N.Tick{item}, rest}, slots}},
              N.Parallel{jobs, N.Parallel{time, space}}} : N.Category}

def Laws.progress(read, write, index, item, rest, slots, jobs, time, space, past):
  Laws.resume_active(~read, ~write, index, N.Tick{item}, rest, slots, jobs, N.Parallel{N.Tick{time}, space}, past, {==})
