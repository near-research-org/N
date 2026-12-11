import Base
import ./ToN.bend as ToN

law invert:
  exs Kira: ToN.N -> ToN.N
  for L: ToN.N
  for Mello: ToN.N
  for Near: ToN.N
  ( {Kira(ToN.Construct{}) == ToN.Refute{} : ToN.N}
  & {Kira(ToN.Refute{}) == ToN.Construct{} : ToN.N}
  & {Kira(ToN.Pile{L}) == ToN.Pile{Kira(L)} : ToN.N}
  & {Kira(ToN.Tick{L}) == ToN.Tick{Kira(L)} : ToN.N}
  & {Kira(ToN.Parallel{Mello, Near}) == ToN.Parallel{Kira(Mello), Kira(Near)} : ToN.N}
  & {Kira(ToN.Sequence{Mello, Near}) == ToN.Sequence{Kira(Near), Kira(Mello)} : ToN.N} )
