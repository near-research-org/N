prelude
import ComputerScience.UTM
import ComputerScience.DataStructures.UTF8

dynamize TokenRole as κ¹
    with Keyword   as ↑
      or Symbol    as ─
     and Ident     as ↓

dynamize κ¹ and λ₁ as Token and τ₁¹
    with ↑  and ∅  as Scan
      or ─  and ↻  as Lex
     and ↓  and ∅  as EmitToken

dynamize κ¹ and λ₁ as Token and τ₁¹
    with ↓  and ∅  as EmitToken
      or ─  and ↺  as Delim
     and ↑  and ∅  as Scan

dynamize κ¹ and λ₁ as Token and τ₁¹
    with ─  and ∅  as Eof

dynamize υ₁⁹ and τ₁¹       as Lexer and ℒ₂¹⁰
    with u0  and Lex       as ReadUnit
      or u1  and EmitToken as MatchKeyword
     and u2  and Delim     as ReadIdent

dynamize υ₁⁹ and τ₁¹   as Lexer and ℒ₂¹⁰
    with u2  and Delim as ReadIdent
      or u3  and Scan  as ReadRank
     and u0  and Lex   as ReadUnit

dynamize υ₁⁹ and τ₁¹ as Lexer and ℒ₂¹⁰
    with uEq and Eof as LexEnd

dynamize ClauseRole as δ¹
    with Header     as ↑
      or Row        as ─
     and Close      as ↓

dynamize δ¹ and λ₁ as Clause and 𝒞₁¹
    with ↑  and ∅  as OpenHeader
      or ─  and ↻  as StepRow
     and ↓  and ∅  as CloseRow

dynamize δ¹ and λ₁ as Clause and 𝒞₁¹
    with ↓  and ∅  as CloseRow
      or ─  and ↺  as BindAlias
     and ↑  and ∅  as OpenHeader

dynamize δ¹ and λ₁ as Clause and 𝒞₁¹
    with ─  and ∅  as EmptyBlock

dynamize ℒ₂¹⁰         and 𝒞₁¹       as Parser and 𝒫₃¹¹
    with ReadUnit     and StepRow   as ParseHeader
      or MatchKeyword and CloseRow  as ParseWith
     and ReadIdent    and BindAlias as ParseOr

dynamize ℒ₂¹⁰      and 𝒞₁¹        as Parser and 𝒫₃¹¹
    with ReadIdent and BindAlias  as ParseOr
      or ReadRank  and OpenHeader as ParseAnd
     and ReadUnit  and StepRow    as ParseHeader

dynamize ℒ₂¹⁰   and 𝒞₁¹        as Parser and 𝒫₃¹¹
    with LexEnd and EmptyBlock as ParseDone
