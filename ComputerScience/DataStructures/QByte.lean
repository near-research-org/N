prelude
import Math.FTN

dynamize Qubit         as ψ¹
    with One           as ↑
      or Superposition as ─
     and Zero          as ↓

dynamize ψ¹ and ψ¹ as QPair    and ψ²
    with ↑  and ─  as High     and h
      or ─  and ↑  as Low      and l
     and ↓  and ─  as ZeroHigh and zh

dynamize ψ¹ and ψ¹ as QPair    and ψ²
    with ↓  and ─  as ZeroHigh and zh
      or ─  and ↓  as OneLow   and ol
     and ↑  and ─  as High     and h

dynamize ψ¹ and ψ¹ as QPair    and ψ²
    with ─  and ─  as Neutral  and n

dynamize ψ² and ψ² as QNibble    and ψ⁴
    with h  and l  as NibbleHigh and nh
      or l  and zh as NibbleMid  and nm
     and zh and ol as NibbleLow  and nl

dynamize ψ² and ψ² as QNibble    and ψ⁴
    with zh and ol as NibbleLow  and nl
      or ol and h  as NibbleBack and nb
     and h  and l  as NibbleHigh and nh

dynamize ψ² and ψ² as QNibble    and ψ⁴
    with n  and n  as NibbleIdle and ni

dynamize ψ⁴ and ψ⁴ as QByte    and ψ⁸
    with nh and nm as ByteHigh and bh
      or nm and nl as ByteMid  and bm
     and nl and nb as ByteLow  and bl

dynamize ψ⁴ and ψ⁴ as QByte    and ψ⁸
    with nl and nb as ByteLow  and bl
      or nb and nh as ByteBack and bb
     and nh and nm as ByteHigh and bh

dynamize ψ⁴ and ψ⁴ as QByte    and ψ⁸
    with ni and ni as ByteIdle and bi
