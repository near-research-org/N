# Look up the exact typed source of a declaration for the Lean import command.
import Base
import ./NativeDB.bend as DB

def read_scope(empty: Bool, +name: String) -> IO(Unit):
  match empty:
    case True{}: IO.pure(Unit, Unit{})
    case False{}:
      do IO<Unit>:
        text : String <- IO.try(String, DB.query(0, "SELECT scope FROM exact WHERE name=" ++ DB.quote(name) ++
          " UNION ALL SELECT n_scope(scope) FROM rules WHERE name=" ++ DB.quote(name) ++ " LIMIT 1"))
        IO.write(text)

def go(args: List<String>) -> IO(Unit):
  match args:
    case Con{file, Con{+name, Nil{}}}:
      do IO<Unit>:
        _ : Unit <- IO.try(Unit, DB.open(0, file, 1))
        schema : String <- IO.try(String, DB.query(0, "SELECT name FROM sqlite_schema WHERE type='table' AND name='exact'"))
        read_scope(String.is_empty(schema), name)
    case _: IO.die(Unit, 2, "Expected a typed catalog path and declaration.")

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    go(args)
