import Base
import ./MinimizeArgs.bend as Opt
import ./MinimizeIO.bend as M
import ./SharedMinimize.bend as Shared
import ./ShortestMinimize.bend as Shortest

def shortest(parsed: Result<&2, &2, String, Opt.Args>, +ctx: M.Context) -> IO(Unit):
  match parsed ctx:
    case Done{Opt.Args{source, args}} M.Context{root, _, _, _, _}:
      do IO<Unit>:
        options : Shortest.Params <- Shortest.parse(root, args)
        Shortest.run(ctx, source, options)
    case Fail{message} _: IO.die(Unit, 2, message)

def shared(parsed: Result<&2, &2, String, Opt.Args>, ctx: M.Context) -> IO(Unit):
  match parsed:
    case Done{Opt.Args{source, +opts}}:
      Shared.run(Opt.duration(Opt.setting(opts, "--seconds", "60")), ctx, source, Opt.setting(opts, "--output", ""))
    case Fail{message}: IO.die(Unit, 2, message)

def dispatch(args: List<String>) -> IO(Unit):
  match args:
    case ["--shared-worker", source, certificate]: Shared.worker(source, certificate)
    case ["--shortest-worker", root, wrapper, project, driver, config]:
      Shortest.worker(root, wrapper, project, driver, config)
    case Con{root, Con{wrapper, Con{self, Con{temp, Con{packages, Con{"search", rest}}}}}}:
      shortest(Opt.parse(rest, True{}), M.Context{root, wrapper, self, temp, packages})
    case Con{root, Con{wrapper, Con{self, Con{temp, Con{packages, Con{"compress", rest}}}}}}:
      shared(Opt.parse(rest, False{}), M.Context{root, wrapper, self, temp, packages})
    case _: IO.die(Unit, 2, "Usage: n compress SOURCE or n search SOURCE --shortest.")

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    dispatch(args)
