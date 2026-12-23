import Compiler

/-- Entry point for `lake exe nCompile`. -/
def main : List String → IO Unit := Native.cliMain
