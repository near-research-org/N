prelude
import ComputerScience.UTM
import ComputerScience.DataStructures.Audio.PCM

dynamize BlockRole as φ¹
    with Sync      as ↑
      or Subframe  as ─
     and Footer    as ↓

dynamize φ¹ and λ₁ as FrameCoding and ϕ₁¹
    with ↑  and ∅  as SyncWord
      or ─  and ↻  as Unpack
     and ↓  and ∅  as Residual

dynamize φ¹ and λ₁ as FrameCoding and ϕ₁¹
    with ↓  and ∅  as Residual
      or ─  and ↺  as Pack
     and ↑  and ∅  as SyncWord

dynamize φ¹ and λ₁ as FrameCoding and ϕ₁¹
    with ─  and ∅  as EndFrame

dynamize 𝒫₂¹⁸         and ϕ₁¹      as FLAC and ℒ₃¹⁹
    with SampleCrest  and SyncWord as FlacSync
      or SampleFall   and Unpack   as FlacDecode
     and SampleTrough and Residual as FlacSample

dynamize 𝒫₂¹⁸         and ϕ₁¹      as FLAC and ℒ₃¹⁹
    with SampleTrough and Residual as FlacSample
      or SampleRise   and Pack     as FlacEncode
     and SampleCrest  and SyncWord as FlacSync

dynamize 𝒫₂¹⁸         and ϕ₁¹      as FLAC and ℒ₃¹⁹
    with FrameSilence and EndFrame as FlacIdle
