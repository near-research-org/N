# Resolve a spelling among installed declarations of one kind.
# The package linker supplies checked declarations and their revisions.
import Base

type Export is Data:
  Export{key: String, label: String, revision: String, explicit: Bool}

def key(entry: Export) -> String:
  match entry:
    case Export{name, _, _, _}: name

def is_explicit(entry: Export) -> Bool:
  match entry:
    case Export{_, _, _, selected}: selected

def matches(entry: Export, +name: String) -> Bool:
  match entry:
    case Export{key, label, _, _}: {String.eq(name, key) || String.eq(name, label) : Bool}

def same_revision(entry: Export, hash: String) -> Bool:
  match entry:
    case Export{_, _, revision, _}: String.eq(revision, hash)

def ordered(a: Export, b: Export) -> Bool:
  String.is_le(key(a), key(b))

def all_same(entries: List<&2, Export>, +hash: String) -> Bool:
  match entries:
    case Nil{}: True{}
    case Con{entry, rest}: {same_revision(entry, hash) && all_same(rest, hash) : Bool}

def coalesce(sorted: List<&2, Export>) -> List<&2, Export>:
  match sorted:
    case Con{Export{+key, +label, +hash, +explicit}, +rest}:
      +first : Export = Export{key, label, hash, explicit}
      Bool.pick(List<&2, Export>, all_same(rest, hash),
        Con{first, Nil{}}, Con{first, rest})
    case Nil{}: Nil{}

def preferred(explicit: List<&2, Export>, +matching: List<&2, Export>) -> List<&2, Export>:
  match explicit:
    case Nil{}: coalesce(List.sort(~Export, ~ordered, matching))
    case Con{first, rest}: coalesce(List.sort(~Export, ~ordered, Con{first, rest}))

def include(keep: Bool, entry: Export, rest: List<&2, Export>) -> List<&2, Export>:
  match keep:
    case False{}: rest
    case True{}: Con{entry, rest}

def named(entries: List<&2, Export>, +name: String) -> List<&2, Export>:
  match entries:
    case Nil{}: Nil{}
    case Con{+entry, rest}: include(matches(entry, name), entry, named(rest, name))

def choices(name: String, exports: List<&2, Export>) -> List<&2, Export>:
  +matching = named(exports, name)
  preferred(List.filter(~Export, ~is_explicit, matching), matching)

def keys(exports: List<&2, Export>) -> List<&2, String>:
  match exports:
    case Nil{}: Nil{}
    case Con{entry, rest}: Con{key(entry), keys(rest)}
