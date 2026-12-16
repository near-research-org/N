prelude

namespace ToN

inductive Angle where
  | zero
  | half (angle : Angle)
  | opposite (angle : Angle)

inductive Energy where
  | unit
  | up (energy : Energy)
  | down (energy : Energy)

structure Particle where
  time : Angle
  x : Angle
  y : Angle
  z : Angle
  energy : Energy

end ToN
