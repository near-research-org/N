import ../N.bend as N
import ../collections/List.bend as Items
import ../collections/Pair.bend as Pair
import ./Dispatch.bend as Dispatch
import ./Pattern.bend as Pattern

def begin(plan: N.Category) -> N.Category:
  N.Parallel{N.Refute{}, plan}

law Laws.begin:
  for plan: N.Category
  {begin(plan) == N.Parallel{N.Refute{}, plan} : N.Category}

def Laws.begin(plan):
  {==}

def resume(~read: N.Category -> N.Category -> N.Category,
           ~write: N.Category -> N.Category -> N.Category -> N.Category,
           session: N.Category, past: N.Category) -> N.Category:
  match session:
    case N.Parallel{active, N.Parallel{jobs, available}}: Dispatch.seek(~read, ~write, jobs, active, past, available)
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
      Pair.first(Dispatch.seek(~read, ~write, N.Sequence{job, rest}, N.Refute{}, Items.reverse(prefix), available))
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

def retain(~save: N.Category -> N.Category -> N.Category -> N.Category,
           active: N.Category, storage: N.Category) -> N.Category:
  match active:
    case N.Parallel{index, N.Parallel{N.Construct{}, slots}}: save(storage, index, slots)
    case _: storage

law Laws.retain:
  for ~save: N.Category -> N.Category -> N.Category -> N.Category
  for storage: N.Category
  for index: N.Category
  for item: N.Category
  for rest: N.Category
  for slots: N.Category
  {N.Parallel{retain(~save, N.Parallel{index, N.Parallel{N.Sequence{item, rest}, slots}}, storage),
              retain(~save, N.Parallel{index, N.Parallel{N.Construct{}, slots}}, storage)} ==
   N.Parallel{storage, save(storage, index, slots)} : N.Category}

def Laws.retain(save, storage, index, item, rest, slots):
  {==}

def advance(~read: N.Category -> N.Category -> N.Category,
            ~write: N.Category -> N.Category -> N.Category -> N.Category,
            turn: N.Category, observation: N.Category) -> N.Category:
  match turn:
    case N.Parallel{N.Parallel{index, cursor}, +queue}:
      N.Parallel{N.Parallel{index, Pattern.advance(~read, ~write, cursor, observation, Pair.second(Pair.second(queue)))}, queue}
    case _: turn

law Laws.advance:
  for ~read: N.Category -> N.Category -> N.Category
  for ~write: N.Category -> N.Category -> N.Category -> N.Category
  for index: N.Category
  for cursor: N.Category
  for queue: N.Category
  for observation: N.Category
  {advance(~read, ~write, N.Parallel{N.Parallel{index, cursor}, queue}, observation) ==
   N.Parallel{N.Parallel{index, Pattern.advance(~read, ~write, cursor, observation, Pair.second(Pair.second(queue)))}, queue} : N.Category}

def Laws.advance(read, write, index, cursor, queue, observation):
  {==}

def finish(~save: N.Category -> N.Category -> N.Category -> N.Category,
           session: N.Category, storage: N.Category) -> N.Category:
  match session:
    case N.Parallel{N.Parallel{index, cursor}, queue}:
      closed = Pattern.finish(cursor, Pair.second(Pair.second(queue)))
      retain(~save, N.Parallel{index, closed}, storage)
    case _: storage

law Laws.finish:
  for ~save: N.Category -> N.Category -> N.Category -> N.Category
  for index: N.Category
  for cursor: N.Category
  for queue: N.Category
  for storage: N.Category
  for slots: N.Category
  for complete: {Pattern.finish(cursor, Pair.second(Pair.second(queue))) == N.Parallel{N.Construct{}, slots} : N.Category}
  {finish(~save, N.Parallel{N.Parallel{index, cursor}, queue}, storage) == save(storage, index, slots) : N.Category}

def Laws.finish(save, index, cursor, queue, storage, slots, complete):
  %complete :
    {finish(~save, N.Parallel{N.Parallel{index, cursor}, queue}, storage) ==
     retain(~save, N.Parallel{index, _}, storage) : N.Category}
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
           retain(~save, N.Parallel{index, N.Parallel{N.Sequence{item, rest}, slots}}, storage), space) ==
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
  for ~save: N.Category -> N.Category -> N.Category -> N.Category
  for index: N.Category
  for cursor: N.Category
  for queue: N.Category
  for storage: N.Category
  for item: N.Category
  for rest: N.Category
  for slots: N.Category
  for pending: {Pattern.finish(cursor, Pair.second(Pair.second(queue))) == N.Parallel{N.Sequence{item, rest}, slots} : N.Category}
  {finish(~save, N.Parallel{N.Parallel{index, cursor}, queue}, storage) == storage : N.Category}

def Laws.unfinished(save, index, cursor, queue, storage, item, rest, slots, pending):
  %pending :
    {finish(~save, N.Parallel{N.Parallel{index, cursor}, queue}, storage) ==
     retain(~save, N.Parallel{index, _}, storage) : N.Category}
  {==}

law Laws.failed:
  for ~save: N.Category -> N.Category -> N.Category -> N.Category
  for index: N.Category
  for cursor: N.Category
  for queue: N.Category
  for storage: N.Category
  for failure: {Pattern.finish(cursor, Pair.second(Pair.second(queue))) == N.Refute{} : N.Category}
  {finish(~save, N.Parallel{N.Parallel{index, cursor}, queue}, storage) == storage : N.Category}

def Laws.failed(save, index, cursor, queue, storage, failure):
  %failure :
    {finish(~save, N.Parallel{N.Parallel{index, cursor}, queue}, storage) ==
     retain(~save, N.Parallel{index, _}, storage) : N.Category}
  {==}
