prelude
import ComputerScience.UTM
import ComputerScience.DataStructures.QByte

dynamize ByteRole     as β¹
    with Lead         as ↑
      or Continuation as ─
     and Ascii        as ↓

dynamize β¹ and λ₁ as UTF8     and υ₁¹
    with ↑  and ∅  as Header   and hd
      or ─  and ↻  as Decode   and dec
     and ↓  and ∅  as Scalar   and ch

dynamize β¹ and λ₁ as UTF8     and υ₁¹
    with ↓  and ∅  as Scalar   and ch
      or ─  and ↺  as Encode   and enc
     and ↑  and ∅  as Header   and hd

dynamize β¹ and λ₁ as UTF8     and υ₁¹
    with ─  and ∅  as Boundary and eos

dynamize ψ⁸ and υ₁¹ as CodeUnit    and υ₁⁹
    with bh and hd  as OctetHead   and u0
      or bm and dec as OctetDecode and u1
     and bl and ch  as OctetScalar and u2

dynamize ψ⁸ and υ₁¹ as CodeUnit    and υ₁⁹
    with bl and ch  as OctetScalar and u2
      or bb and enc as OctetEncode and u3
     and bh and hd  as OctetHead   and u0

dynamize ψ⁸ and υ₁¹ as CodeUnit    and υ₁⁹
    with bi and eos as OctetIdle   and uEq
