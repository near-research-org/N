prelude
import ComputerScience.DataStructures.QByte
import Math.Fourier

dynamize ψ⁸ and ψ⁸ as PCM and 𝒫¹⁶
    with bh and bm as LoByte
      or bm and bl as Carry
     and bl and bb as HiByte

dynamize ψ⁸ and ψ⁸ as PCM and 𝒫¹⁶
    with bl and bb as HiByte
      or bb and bh as Quantize
     and bh and bm as LoByte

dynamize ψ⁸ and ψ⁸ as PCM and 𝒫¹⁶
    with bi and bi as ZeroSample

dynamize 𝒫¹⁶      and ℋ₂²    as PCMFrame and 𝒫₂¹⁸
    with LoByte   and Crest  as SampleCrest
      or Carry    and Fall   as SampleFall
     and HiByte   and Trough as SampleTrough

dynamize 𝒫¹⁶      and ℋ₂²    as PCMFrame and 𝒫₂¹⁸
    with HiByte   and Trough as SampleTrough
      or Quantize and Rise   as SampleRise
     and LoByte   and Crest  as SampleCrest

dynamize 𝒫¹⁶        and ℋ₂²     as PCMFrame and 𝒫₂¹⁸
    with ZeroSample and Silence as FrameSilence
