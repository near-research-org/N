prelude
import «Standard Library».Result

namespace N

universe «1»
universe «2»

abbrev Async (Error : Type «1») (Value : Type «2») : Type (max «1» «2») :=
  Option (Result.{«1», «2»} Error Value)

def Async.pending {Error : Type «1»} {Value : Type «2»} : Async.{«1», «2»} Error Value :=
  none

def Async.ok {Error : Type «1»} {Value : Type «2»} (value : Value) : Async.{«1», «2»} Error Value :=
  some (.ok value)

def Async.error {Error : Type «1»} {Value : Type «2»} (reason : Error) : Async.{«1», «2»} Error Value :=
  some (.error reason)

def Async.done : Async Empty Unit :=
  Async.ok Unit.unit

end N
