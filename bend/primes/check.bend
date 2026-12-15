import Base
import ./class.bend as A
import ./window.bend as W

def witnesses() -> List<W.Witness>:
  [W.Prime{14n,23n,[2n,2n,2n,2n,2n,3n,5n,7n,7n,11n]},
   W.Prime{43n,17n,[2n,2n,2n,2n,3n,5n,7n,11n,43n]},
   W.Prime{46n,31n,[2n,2n,2n,2n,2n,3n,5n,7n,11n,23n]}]

def early() -> {W.interval(1n,37n,[]) == True{} : Bool}: {==}
def gap() -> {W.interval(37n,38n,[]) == False{} : Bool}: {==}
def extension() -> {W.interval(37n,38n,witnesses()) == True{} : Bool}: {==}
