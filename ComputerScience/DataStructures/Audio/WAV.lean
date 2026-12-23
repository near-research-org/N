prelude
import ComputerScience.UTM
import ComputerScience.DataStructures.Audio.PCM

dynamize ChunkRole as χ¹
    with Riff      as ↑
      or Format    as ─
     and Data      as ↓

dynamize χ¹ and λ₁ as RIFF and ρ₁¹
    with ↑  and ∅  as Header
      or ─  and ↻  as Decode
     and ↓  and ∅  as Payload

dynamize χ¹ and λ₁ as RIFF and ρ₁¹
    with ↓  and ∅  as Payload
      or ─  and ↺  as Encode
     and ↑  and ∅  as Header

dynamize χ¹ and λ₁ as RIFF and ρ₁¹
    with ─  and ∅  as Boundary

dynamize 𝒫₂¹⁸         and ρ₁¹     as WAV and 𝒲₃¹⁹
    with SampleCrest  and Header  as WavHeader
      or SampleFall   and Decode  as WavDecode
     and SampleTrough and Payload as WavSample

dynamize 𝒫₂¹⁸         and ρ₁¹     as WAV and 𝒲₃¹⁹
    with SampleTrough and Payload as WavSample
      or SampleRise   and Encode  as WavEncode
     and SampleCrest  and Header  as WavHeader

dynamize 𝒫₂¹⁸         and ρ₁¹      as WAV and 𝒲₃¹⁹
    with FrameSilence and Boundary as WavIdle
