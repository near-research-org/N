prelude
import «Standard Library».Result

namespace N

universe a
universe b

abbrev Async (Error : Type a) (Value : Type b) : Type (max a b) :=
  Option (Result.{a, b} Error Value)

def Async.pending {Error : Type a} {Value : Type b} : Async.{a, b} Error Value :=
  none

def Async.ok {Error : Type a} {Value : Type b} (value : Value) : Async.{a, b} Error Value :=
  some (.ok value)

def Async.error {Error : Type a} {Value : Type b} (reason : Error) : Async.{a, b} Error Value :=
  some (.error reason)

def Async.done : Async Empty Unit :=
  Async.ok Unit.unit

end N
