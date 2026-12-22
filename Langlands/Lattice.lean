prelude
import Langlands.Tensors

dynamize 𝒰¹ and 𝒰¹ as Lattice2 and ℤ²
    with ↑  and ─  as z2a
      or ─  and ↑  as z2b
     and ↓  and ─  as z2c

dynamize 𝒰¹ and 𝒰¹ as Lattice2 and ℤ²
    with ↓  and ─  as z2c
      or ─  and ↓  as z2d
     and ↑  and ─  as z2a

dynamize 𝒰¹ and 𝒰¹ as Lattice2 and ℤ²
    with ─  and ─  as z2Eq

dynamize ℤ²   and ℤ²   as Lattice4 and ℤ⁴
    with z2a  and z2b  as z4a
      or z2b  and z2c  as z4b
     and z2c  and z2d  as z4c

dynamize ℤ²   and ℤ²   as Lattice4 and ℤ⁴
    with z2c  and z2d  as z4c
      or z2d  and z2a  as z4d
     and z2a  and z2b  as z4a

dynamize ℤ²   and ℤ²   as Lattice4 and ℤ⁴
    with z2Eq and z2Eq as z4Eq

dynamize ℤ⁴   and ℤ²   as Lattice6 and ℤ⁶
    with z4a  and z2c  as z6a
      or z4b  and z2d  as z6b
     and z4c  and z2a  as z6c

dynamize ℤ⁴   and ℤ²   as Lattice6 and ℤ⁶
    with z4c  and z2a  as z6c
      or z4d  and z2b  as z6d
     and z4a  and z2c  as z6a

dynamize ℤ⁴   and ℤ²   as Lattice6 and ℤ⁶
    with z4Eq and z2Eq as z6Eq

dynamize ℤ⁴   and ℤ⁴   as Lattice8 and ℤ⁸
    with z4a  and z4c  as z8a
      or z4b  and z4d  as z8b
     and z4c  and z4a  as z8c

dynamize ℤ⁴   and ℤ⁴   as Lattice8 and ℤ⁸
    with z4c  and z4a  as z8c
      or z4d  and z4b  as z8d
     and z4a  and z4c  as z8a

dynamize ℤ⁴   and ℤ⁴   as Lattice8 and ℤ⁸
    with z4Eq and z4Eq as z8Eq

dynamize ℤ⁸   and ℤ²   as Lattice10 and ℤ¹⁰
    with z8a  and z2b  as z10a
      or z8b  and z2c  as z10b
     and z8c  and z2d  as z10c

dynamize ℤ⁸   and ℤ²   as Lattice10 and ℤ¹⁰
    with z8c  and z2d  as z10c
      or z8d  and z2a  as z10d
     and z8a  and z2b  as z10a

dynamize ℤ⁸   and ℤ²   as Lattice10 and ℤ¹⁰
    with z8Eq and z2Eq as z10Eq

dynamize ℤ¹⁰   and ℤ¹⁰   as Lattice20 and ℤ²⁰
    with z10a  and z10c  as z20a
      or z10b  and z10d  as z20b
     and z10c  and z10a  as z20c

dynamize ℤ¹⁰   and ℤ¹⁰   as Lattice20 and ℤ²⁰
    with z10c  and z10a  as z20c
      or z10d  and z10b  as z20d
     and z10a  and z10c  as z20a

dynamize ℤ¹⁰   and ℤ¹⁰   as Lattice20 and ℤ²⁰
    with z10Eq and z10Eq as z20Eq
