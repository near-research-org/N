# Lemmas mined from set.mm's proofs

`tactics/mm_mine.py` took each of these lines out of the proof of the theorem it is listed under.
Each one is an equation, inequality or O(1) fact about μ (`mmu`), Λ (`Lam`), ψ (`psi`), θ (`theta`),
π (`ppi`) or Dirichlet characters, inside a sum or an asymptotic, and set.mm states it in none of its
theorems (up to renaming). N1's kernel checked each one standalone, from the steps it rests on and the
hypotheses it cites. Statements are in Metamath's notation. The data is in [mined.json](mined.json);
the clock-position lemmas are discussed in `GRH/src/iterations/087-set-mm`.

## Inside `mudivsum`

- `mm.mudivsum.s504` (95 steps).
  `` |- ( ( x e. RR+ /\ 1 <_ x ) -> sum_ k e. ( 1 ... ( |_ ` x ) ) sum_ n e. { y e. NN | y || k } ( mmu ` n ) = 1 ) ``
- `mm.mudivsum.s503` (51 steps).
  `` |- ( ( x e. RR+ /\ 1 <_ x ) -> sum_ k e. ( 1 ... ( |_ ` x ) ) sum_ n e. { y e. NN | y || k } ( ( mmu ` n ) x. 1 ) = 1 ) ``
- `mm.mudivsum.s322` (262 steps).
  `` |- ( T. -> ( x e. RR+ |-> ( sum_ n e. ( 1 ... ( |_ ` x ) ) ( ( ( x / n ) - ( |_ ` ( x / n ) ) ) x. ( mmu ` n ) ) / x ) ) e. O(1) ) ``

## Inside `mulogsum`

- `mm.mulogsum.s333` (308 steps).
  `` |- ( T. -> ( x e. RR+ |-> ( 1 - sum_ n e. ( 1 ... ( |_ ` x ) ) ( ( ( mmu ` n ) / n ) x. ( log ` ( x / n ) ) ) ) ) e. O(1) ) ``
- `mm.mulogsum.s284` (67 steps).
  `` |- ( ( x e. RR+ /\ 1 <_ x ) -> sum_ k e. ( 1 ... ( |_ ` x ) ) sum_ n e. { y e. NN | y || k } ( ( mmu ` n ) x. ( 1 / k ) ) = 1 ) ``
- `mm.mulogsum.s328` (214 steps).
  `` |- ( ( x e. RR+ /\ 1 <_ x ) -> sum_ n e. ( 1 ... ( |_ ` x ) ) ( ( ( mmu ` n ) / n ) x. sum_ m e. ( 1 ... ( |_ ` ( x / n ) ) ) ( 1 / m ) ) = 1 ) ``

## Inside `mulog2sum`

- `mm.mulog2sum.s70` (37 steps).
  `` |- ( ( y e. RR+ |-> ( sum_ m e. ( 1 ... ( |_ ` y ) ) ( ( log ` m ) / m ) - ( ( ( log ` y ) ^ 2 ) / 2 ) ) ) ~~>r z -> ( x e. RR+ |-> ( sum_ n e. ( 1 ... ( |_ ` x ) ) ( ( ( mmu ` n ) / n ) x. ( ( log ` ( x / n ) ) ^ 2 ) ) - ( 2 x. ( log ` x ) ) ) ) e. O(1) ) ``

## Inside `vmadivsum`

- `mm.vmadivsum.s282` (2 steps).
  `` |- ( x e. RR -> ( psi ` x ) = sum_ n e. ( 1 ... ( |_ ` x ) ) ( Lam ` n ) ) ``
- `mm.vmadivsum.s283` (20 steps).
  `` |- ( x e. RR+ -> ( psi ` x ) = sum_ n e. ( 1 ... ( |_ ` x ) ) ( Lam ` n ) ) ``
- `mm.vmadivsum.s275` (32 steps).
  `` |- ( x e. RR+ -> ( log ` ( ! ` ( |_ ` x ) ) ) = sum_ n e. ( 1 ... ( |_ ` x ) ) ( ( Lam ` n ) x. ( |_ ` ( x / n ) ) ) ) ``

## Inside `rplogsum`

- `mm.rplogsum.s357` (151 steps).
  `` |- ( ph -> ( x e. RR+ |-> sum_ p e. ( ( 1 ... ( |_ ` x ) ) i^i T ) ( ( ( Lam ` p ) - if ( p e. Prime , ( log ` p ) , 0 ) ) / p ) ) e. O(1) ) ``
- `mm.rplogsum.s353` (39 steps).
  `` |- ( ( ph /\ x e. RR+ ) -> sum_ p e. ( 1 ... ( |_ ` x ) ) ( ( ( Lam ` p ) - if ( p e. Prime , ( log ` p ) , 0 ) ) / p ) <_ 2 ) ``
- `mm.rplogsum.s352` (4 steps).
  `` |- ( ( |_ ` x ) e. ZZ -> sum_ p e. ( 1 ... ( |_ ` x ) ) ( ( ( Lam ` p ) - if ( p e. Prime , ( log ` p ) , 0 ) ) / p ) <_ 2 ) ``

## Inside `chebbnd2`

- `mm.chebbnd2.s181` (60 steps).
  `` |- ( T. -> ( x e. ( 2 [,) +oo ) |-> ( ( theta ` x ) / x ) ) e. O(1) ) ``
- `mm.chebbnd2.s239` (123 steps).
  `` |- ( T. -> ( x e. ( 2 [,) +oo ) |-> ( 1 / ( ( theta ` x ) / ( ( ppi ` x ) x. ( log ` x ) ) ) ) ) e. O(1) ) ``
- `mm.chebbnd2.s241` (164 steps).
  `` |- ( T. -> ( ( x e. ( 2 [,) +oo ) |-> ( ( theta ` x ) / x ) ) oF x. ( x e. ( 2 [,) +oo ) |-> ( 1 / ( ( theta ` x ) / ( ( ppi ` x ) x. ( log ` x ) ) ) ) ) ) e. O(1) ) ``

## Inside `selberg`

- `mm.selberg.s203` (7 steps).
  `` |- ( ( x / d ) e. RR -> ( psi ` ( x / d ) ) = sum_ m e. ( 1 ... ( |_ ` ( x / d ) ) ) ( Lam ` m ) ) ``
- `mm.selberg.s204` (42 steps).
  `` |- ( ( x e. RR+ /\ d e. ( 1 ... ( |_ ` x ) ) ) -> ( psi ` ( x / d ) ) = sum_ m e. ( 1 ... ( |_ ` ( x / d ) ) ) ( Lam ` m ) ) ``
- `mm.selberg.s152` (36 steps).
  `` |- sum_ n e. ( 1 ... ( |_ ` x ) ) ( ( Lam ` n ) x. ( psi ` ( x / n ) ) ) = sum_ d e. ( 1 ... ( |_ ` x ) ) ( ( Lam ` d ) x. ( psi ` ( x / d ) ) ) ``

## Inside `selberg2`

- `mm.selberg2.s193` (60 steps).
  `` |- ( x e. RR+ -> sum_ n e. ( 1 ... ( |_ ` x ) ) ( ( Lam ` n ) x. ( ( log ` n ) + ( psi ` ( x / n ) ) ) ) = sum_ n e. ( 1 ... ( |_ ` x ) ) ( ( ( Lam ` n ) x. ( log ` n ) ) + ( ( Lam ` n ) x. ( psi ` ( x / n ) ) ) ) ) ``
- `mm.selberg2.s196` (72 steps).
  `` |- ( x e. RR+ -> sum_ n e. ( 1 ... ( |_ ` x ) ) ( ( Lam ` n ) x. ( ( log ` n ) + ( psi ` ( x / n ) ) ) ) = ( sum_ n e. ( 1 ... ( |_ ` x ) ) ( ( Lam ` n ) x. ( log ` n ) ) + sum_ n e. ( 1 ... ( |_ ` x ) ) ( ( Lam ` n ) x. ( psi ` ( x / n ) ) ) ) ) ``
- `mm.selberg2.s195` (57 steps).
  `` |- ( x e. RR+ -> sum_ n e. ( 1 ... ( |_ ` x ) ) ( ( ( Lam ` n ) x. ( log ` n ) ) + ( ( Lam ` n ) x. ( psi ` ( x / n ) ) ) ) = ( sum_ n e. ( 1 ... ( |_ ` x ) ) ( ( Lam ` n ) x. ( log ` n ) ) + sum_ n e. ( 1 ... ( |_ ` x ) ) ( ( Lam ` n ) x. ( psi ` ( x / n ) ) ) ) ) ``

## Inside `selberg3`

- `mm.selberg3.s206` (85 steps).
  `` |- ( T. -> ( x e. ( 1 (,) +oo ) |-> ( ( ( ( ( psi ` x ) x. ( log ` x ) ) + sum_ n e. ( 1 ... ( |_ ` x ) ) ( ( Lam ` n ) x. ( psi ` ( x / n ) ) ) ) / x ) - ( 2 x. ( log ` x ) ) ) ) e. O(1) ) ``
- `mm.selberg3.s213` (156 steps).
  `` |- ( T. -> ( x e. ( 1 (,) +oo ) |-> ( ( ( ( ( ( psi ` x ) x. ( log ` x ) ) + sum_ n e. ( 1 ... ( |_ ` x ) ) ( ( Lam ` n ) x. ( psi ` ( x / n ) ) ) ) / x ) - ( 2 x. ( log ` x ) ) ) + ( ( ( ( 2 / ( log ` x ) ) x. sum_ n e. ( 1 ... ( |_ ` x ) ) ( ( ( Lam ` n ) x. ( psi ` ( x / n ) ) ) x. ( log ` n ) ) ) - sum_ n e. ( 1 ... ( |_ ` x ) ) ( ( Lam ` n ) x. ( psi ` ( x / n ) ) ) ) / x ) ) ) e. O(1) ) ``

## Inside `selberg4`

- `mm.selberg4.s257` (47 steps).
  `` |- ( ( ( T. /\ x e. ( 1 (,) +oo ) ) /\ m e. ( 1 ... ( |_ ` x ) ) ) -> ( psi ` ( x / m ) ) = sum_ n e. ( 1 ... ( |_ ` ( x / m ) ) ) ( Lam ` n ) ) ``
- `mm.selberg4.s258` (55 steps).
  `` |- ( ( ( T. /\ x e. ( 1 (,) +oo ) ) /\ m e. ( 1 ... ( |_ ` x ) ) ) -> ( ( psi ` ( x / m ) ) x. ( ( Lam ` m ) x. ( log ` m ) ) ) = ( sum_ n e. ( 1 ... ( |_ ` ( x / m ) ) ) ( Lam ` n ) x. ( ( Lam ` m ) x. ( log ` m ) ) ) ) ``
- `mm.selberg4.s265` (89 steps).
  `` |- ( ( ( T. /\ x e. ( 1 (,) +oo ) ) /\ m e. ( 1 ... ( |_ ` x ) ) ) -> ( ( psi ` ( x / m ) ) x. ( ( Lam ` m ) x. ( log ` m ) ) ) = sum_ n e. ( 1 ... ( |_ ` ( x / m ) ) ) ( ( Lam ` n ) x. ( ( Lam ` m ) x. ( log ` m ) ) ) ) ``

## Inside `selberg34r`

- `mm.selberg34r.s388` (118 steps). Hypotheses: `` |- R = ( a e. RR+ |-> ( ( psi ` a ) - a ) ) ``.
  `` |- ( ( ( T. /\ x e. ( 1 (,) +oo ) ) /\ n e. ( 1 ... ( |_ ` x ) ) ) -> ( ( R ` ( x / n ) ) x. sum_ m e. { y e. NN | y || n } ( ( Lam ` m ) x. ( Lam ` ( n / m ) ) ) ) = sum_ m e. { y e. NN | y || n } ( ( R ` ( x / n ) ) x. ( ( Lam ` m ) x. ( Lam ` ( n / m ) ) ) ) ) ``
- `mm.selberg34r.s486` (108 steps). Hypotheses: `` |- R = ( a e. RR+ |-> ( ( psi ` a ) - a ) ) ``.
  `` |- ( ( ( T. /\ x e. ( 1 (,) +oo ) ) /\ m e. ( 1 ... ( |_ ` x ) ) ) -> ( ( Lam ` m ) x. sum_ k e. ( 1 ... ( |_ ` ( x / m ) ) ) ( ( Lam ` k ) x. ( R ` ( ( x / m ) / k ) ) ) ) = sum_ k e. ( 1 ... ( |_ ` ( x / m ) ) ) ( ( Lam ` m ) x. ( ( Lam ` k ) x. ( R ` ( ( x / m ) / k ) ) ) ) ) ``
- `mm.selberg34r.s550` (461 steps). Hypotheses: `` |- R = ( a e. RR+ |-> ( ( psi ` a ) - a ) ) ``.
  `` |- ( T. -> ( x e. ( 1 (,) +oo ) |-> ( ( ( 2 x. ( ( R ` x ) x. ( log ` x ) ) ) - ( ( 2 / ( log ` x ) ) x. sum_ n e. ( 1 ... ( |_ ` x ) ) ( ( R ` ( x / n ) ) x. ( sum_ m e. { y e. NN | y || n } ( ( Lam ` m ) x. ( Lam ` ( n / m ) ) ) - ( ( Lam ` n ) x. ( log ` n ) ) ) ) ) ) / x ) ) e. O(1) ) ``

## Inside `pntrsumo1`

- `mm.pntrsumo1.s948` (117 steps).
  `` |- ( T. -> ( x e. RR+ |-> ( ( ( psi ` x ) + 1 ) / x ) ) e. O(1) ) ``
- `mm.pntrsumo1.s947` (88 steps).
  `` |- ( T. -> ( x e. RR+ |-> ( ( ( psi ` x ) / x ) + ( 1 / x ) ) ) e. O(1) ) ``
- `mm.pntrsumo1.s1011` (217 steps).
  `` |- ( T. -> ( x e. RR+ |-> ( ( ( psi ` x ) + 1 ) / ( ( |_ ` x ) + 1 ) ) ) e. O(1) ) ``

## Inside `pntrlog2bnd`

- `mm.pntrlog2bnd.s362` (273 steps). Hypotheses: `` |- R = ( a e. RR+ |-> ( ( psi ` a ) - a ) ) ``.
  `` |- ( ( ( ( A e. RR /\ 1 <_ A ) /\ x e. ( 1 (,) +oo ) ) /\ ( ( y e. RR /\ 1 <_ y ) /\ x < y ) ) -> ( ( ( abs ` ( R ` x ) ) x. ( log ` x ) ) - ( ( 2 / ( log ` x ) ) x. sum_ n e. ( 1 ... ( |_ ` ( x / A ) ) ) ( ( abs ` ( R ` ( x / n ) ) ) x. ( log ` n ) ) ) ) <_ ( ( ( psi ` y ) + y ) x. ( log ` y ) ) ) ``
- `mm.pntrlog2bnd.s393` (319 steps). Hypotheses: `` |- R = ( a e. RR+ |-> ( ( psi ` a ) - a ) ) ``.
  `` |- ( ( ( ( A e. RR /\ 1 <_ A ) /\ x e. ( 1 (,) +oo ) ) /\ ( ( y e. RR /\ 1 <_ y ) /\ x < y ) ) -> ( ( ( ( abs ` ( R ` x ) ) x. ( log ` x ) ) - ( ( 2 / ( log ` x ) ) x. sum_ n e. ( 1 ... ( |_ ` ( x / A ) ) ) ( ( abs ` ( R ` ( x / n ) ) ) x. ( log ` n ) ) ) ) / x ) <_ ( ( ( psi ` y ) + y ) x. ( log ` y ) ) ) ``
- `mm.pntrlog2bnd.s363` (274 steps). Hypotheses: `` |- R = ( a e. RR+ |-> ( ( psi ` a ) - a ) ) ``.
  `` |- ( ( ( ( A e. RR /\ 1 <_ A ) /\ x e. ( 1 (,) +oo ) ) /\ ( ( y e. RR /\ 1 <_ y ) /\ x < y ) ) -> ( ( ( ( abs ` ( R ` x ) ) x. ( log ` x ) ) - ( ( 2 / ( log ` x ) ) x. sum_ n e. ( 1 ... ( |_ ` ( x / A ) ) ) ( ( abs ` ( R ` ( x / n ) ) ) x. ( log ` n ) ) ) ) / x ) <_ ( ( ( ( psi ` y ) + y ) x. ( log ` y ) ) / x ) ) ``

## Inside `dchrmusum`

- `mm.dchrmusum.s91` (81 steps). Hypotheses: `` |- Z = ( Z/nZ ` N ) ``; `` |- L = ( ZRHom ` Z ) ``; `` |- ( ph -> N e. NN ) ``; `` |- G = ( DChr ` N ) ``; `` |- D = ( Base ` G ) ``; `` |- .1. = ( 0g ` G ) ``; `` |- ( ph -> X e. D ) ``; `` |- ( ph -> X =/= .1. ) ``.
  `` |- ( ph -> ( E. c e. ( 0 [,) +oo ) ( seq 1 ( + , ( a e. NN |-> ( ( X ` ( L ` a ) ) / a ) ) ) ~~> t /\ A. y e. ( 1 [,) +oo ) ( abs ` ( ( seq 1 ( + , ( a e. NN |-> ( ( X ` ( L ` a ) ) / a ) ) ) ` ( |_ ` y ) ) - t ) ) <_ ( c / y ) ) -> ( x e. RR+ |-> sum_ n e. ( 1 ... ( |_ ` x ) ) ( ( X ` ( L ` n ) ) x. ( ( mmu ` n ) / n ) ) ) e. O(1) ) ) ``
- `mm.dchrmusum.s90` (59 steps). Hypotheses: `` |- Z = ( Z/nZ ` N ) ``; `` |- L = ( ZRHom ` Z ) ``; `` |- ( ph -> N e. NN ) ``; `` |- G = ( DChr ` N ) ``; `` |- D = ( Base ` G ) ``; `` |- .1. = ( 0g ` G ) ``; `` |- ( ph -> X e. D ) ``; `` |- ( ph -> X =/= .1. ) ``.
  `` |- ( ( ph /\ ( c e. ( 0 [,) +oo ) /\ ( seq 1 ( + , ( a e. NN |-> ( ( X ` ( L ` a ) ) / a ) ) ) ~~> t /\ A. y e. ( 1 [,) +oo ) ( abs ` ( ( seq 1 ( + , ( a e. NN |-> ( ( X ` ( L ` a ) ) / a ) ) ) ` ( |_ ` y ) ) - t ) ) <_ ( c / y ) ) ) ) -> ( x e. RR+ |-> sum_ n e. ( 1 ... ( |_ ` x ) ) ( ( X ` ( L ` n ) ) x. ( ( mmu ` n ) / n ) ) ) e. O(1) ) ``
- `mm.dchrmusum.s92` (85 steps). Hypotheses: `` |- Z = ( Z/nZ ` N ) ``; `` |- L = ( ZRHom ` Z ) ``; `` |- ( ph -> N e. NN ) ``; `` |- G = ( DChr ` N ) ``; `` |- D = ( Base ` G ) ``; `` |- .1. = ( 0g ` G ) ``; `` |- ( ph -> X e. D ) ``; `` |- ( ph -> X =/= .1. ) ``.
  `` |- ( ph -> ( E. t E. c e. ( 0 [,) +oo ) ( seq 1 ( + , ( a e. NN |-> ( ( X ` ( L ` a ) ) / a ) ) ) ~~> t /\ A. y e. ( 1 [,) +oo ) ( abs ` ( ( seq 1 ( + , ( a e. NN |-> ( ( X ` ( L ` a ) ) / a ) ) ) ` ( |_ ` y ) ) - t ) ) <_ ( c / y ) ) -> ( x e. RR+ |-> sum_ n e. ( 1 ... ( |_ ` x ) ) ( ( X ` ( L ` n ) ) x. ( ( mmu ` n ) / n ) ) ) e. O(1) ) ) ``

## Inside `dchrvmasum`

- `mm.dchrvmasum.s91` (81 steps). Hypotheses: `` |- Z = ( Z/nZ ` N ) ``; `` |- L = ( ZRHom ` Z ) ``; `` |- ( ph -> N e. NN ) ``; `` |- G = ( DChr ` N ) ``; `` |- D = ( Base ` G ) ``; `` |- .1. = ( 0g ` G ) ``; `` |- ( ph -> X e. D ) ``; `` |- ( ph -> X =/= .1. ) ``.
  `` |- ( ph -> ( E. c e. ( 0 [,) +oo ) ( seq 1 ( + , ( a e. NN |-> ( ( X ` ( L ` a ) ) / a ) ) ) ~~> t /\ A. y e. ( 1 [,) +oo ) ( abs ` ( ( seq 1 ( + , ( a e. NN |-> ( ( X ` ( L ` a ) ) / a ) ) ) ` ( |_ ` y ) ) - t ) ) <_ ( c / y ) ) -> ( x e. RR+ |-> sum_ n e. ( 1 ... ( |_ ` x ) ) ( ( X ` ( L ` n ) ) x. ( ( Lam ` n ) / n ) ) ) e. O(1) ) ) ``
- `mm.dchrvmasum.s90` (59 steps). Hypotheses: `` |- Z = ( Z/nZ ` N ) ``; `` |- L = ( ZRHom ` Z ) ``; `` |- ( ph -> N e. NN ) ``; `` |- G = ( DChr ` N ) ``; `` |- D = ( Base ` G ) ``; `` |- .1. = ( 0g ` G ) ``; `` |- ( ph -> X e. D ) ``; `` |- ( ph -> X =/= .1. ) ``.
  `` |- ( ( ph /\ ( c e. ( 0 [,) +oo ) /\ ( seq 1 ( + , ( a e. NN |-> ( ( X ` ( L ` a ) ) / a ) ) ) ~~> t /\ A. y e. ( 1 [,) +oo ) ( abs ` ( ( seq 1 ( + , ( a e. NN |-> ( ( X ` ( L ` a ) ) / a ) ) ) ` ( |_ ` y ) ) - t ) ) <_ ( c / y ) ) ) ) -> ( x e. RR+ |-> sum_ n e. ( 1 ... ( |_ ` x ) ) ( ( X ` ( L ` n ) ) x. ( ( Lam ` n ) / n ) ) ) e. O(1) ) ``
- `mm.dchrvmasum.s92` (85 steps). Hypotheses: `` |- Z = ( Z/nZ ` N ) ``; `` |- L = ( ZRHom ` Z ) ``; `` |- ( ph -> N e. NN ) ``; `` |- G = ( DChr ` N ) ``; `` |- D = ( Base ` G ) ``; `` |- .1. = ( 0g ` G ) ``; `` |- ( ph -> X e. D ) ``; `` |- ( ph -> X =/= .1. ) ``.
  `` |- ( ph -> ( E. t E. c e. ( 0 [,) +oo ) ( seq 1 ( + , ( a e. NN |-> ( ( X ` ( L ` a ) ) / a ) ) ) ~~> t /\ A. y e. ( 1 [,) +oo ) ( abs ` ( ( seq 1 ( + , ( a e. NN |-> ( ( X ` ( L ` a ) ) / a ) ) ) ` ( |_ ` y ) ) - t ) ) <_ ( c / y ) ) -> ( x e. RR+ |-> sum_ n e. ( 1 ... ( |_ ` x ) ) ( ( X ` ( L ` n ) ) x. ( ( Lam ` n ) / n ) ) ) e. O(1) ) ) ``

## Inside `rpvmasum`

- `mm.rpvmasum.s120` (61 steps). Hypotheses: `` |- Z = ( Z/nZ ` N ) ``; `` |- L = ( ZRHom ` Z ) ``; `` |- ( ph -> N e. NN ) ``.
  `` |- ( ph -> { y e. ( ( Base ` ( DChr ` N ) ) \ { ( 0g ` ( DChr ` N ) ) } ) | sum_ m e. NN ( ( y ` ( L ` m ) ) / m ) = 0 } = (/) ) ``
- `mm.rpvmasum.s123` (72 steps). Hypotheses: `` |- Z = ( Z/nZ ` N ) ``; `` |- L = ( ZRHom ` Z ) ``; `` |- ( ph -> N e. NN ) ``.
  `` |- ( ph -> ( # ` { y e. ( ( Base ` ( DChr ` N ) ) \ { ( 0g ` ( DChr ` N ) ) } ) | sum_ m e. NN ( ( y ` ( L ` m ) ) / m ) = 0 } ) = 0 ) ``
- `mm.rpvmasum.s121` (64 steps). Hypotheses: `` |- Z = ( Z/nZ ` N ) ``; `` |- L = ( ZRHom ` Z ) ``; `` |- ( ph -> N e. NN ) ``.
  `` |- ( ph -> ( # ` { y e. ( ( Base ` ( DChr ` N ) ) \ { ( 0g ` ( DChr ` N ) ) } ) | sum_ m e. NN ( ( y ` ( L ` m ) ) / m ) = 0 } ) = ( # ` (/) ) ) ``

## Inside `musumsum`

- `mm.musumsum.s39` (2 steps).
  `` |- ( m e. NN -> sum_ k e. { n e. NN | n || m } ( mmu ` k ) = if ( m = 1 , 1 , 0 ) ) ``
- `mm.musumsum.s40` (24 steps). Hypotheses: `` |- ( ph -> A C_ NN ) ``.
  `` |- ( ( ph /\ m e. A ) -> sum_ k e. { n e. NN | n || m } ( mmu ` k ) = if ( m = 1 , 1 , 0 ) ) ``
- `mm.musumsum.s90` (87 steps). Hypotheses: `` |- ( ph -> A C_ NN ) ``; `` |- ( ( ph /\ m e. A ) -> B e. CC ) ``.
  `` |- ( ( ph /\ m e. A ) -> sum_ k e. { n e. NN | n || m } ( ( mmu ` k ) x. B ) = if ( m e. { 1 } , B , 0 ) ) ``

## Inside `muinv`

- `mm.muinv.s324` (316 steps). Hypotheses: `` |- ( ph -> F : NN --> CC ) ``; `` |- ( ph -> G = ( n e. NN |-> sum_ k e. { x e. NN | x || n } ( F ` k ) ) ) ``.
  `` |- ( ( ph /\ m e. NN ) -> sum_ j e. { x e. NN | x || m } ( ( mmu ` j ) x. ( G ` ( m / j ) ) ) = ( F ` m ) ) ``
- `mm.muinv.s325` (318 steps). Hypotheses: `` |- ( ph -> F : NN --> CC ) ``; `` |- ( ph -> G = ( n e. NN |-> sum_ k e. { x e. NN | x || n } ( F ` k ) ) ) ``.
  `` |- ( ph -> ( m e. NN |-> sum_ j e. { x e. NN | x || m } ( ( mmu ` j ) x. ( G ` ( m / j ) ) ) ) = ( m e. NN |-> ( F ` m ) ) ) ``
- `mm.muinv.s206` (5 steps).
  `` |- ( ( m / k ) e. NN -> sum_ j e. { x e. NN | x || ( m / k ) } ( mmu ` j ) = if ( ( m / k ) = 1 , 1 , 0 ) ) ``

