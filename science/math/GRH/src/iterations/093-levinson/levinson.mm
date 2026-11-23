$( 093-levinson: the mirror (S6) on the critical line and on the births' mollifier (S2), in set.mm's
   vocabulary. Appended to set.mm (commit bb40d1b) and checked by N1's kernel (check.py); written by
   mmproof.py from levinson_src.py. Nothing here is an axiom. $)

${
  $( The mirror commutes with a real base's power: for a positive real base A, conjugating A ^c B conjugates the exponent.  Each term n ^c -u s of a Dirichlet series is mirrored this way.  (Contributed by N1 093-levinson.) $)
  levcxpcj $p |- ( ( A e. RR+ /\ B e. CC ) -> ( * ` ( A ^c B ) ) = ( A ^c ( * ` B ) ) ) $=
    cA.wceq crp wcel cB.wceq cc wcel wa cA.wceq cB.wceq ccxp co ccj cfv cB.wceq
    ccj cfv cA.wceq clog cfv cmul co ce cfv cA.wceq cB.wceq ccj cfv ccxp co
    cA.wceq crp wcel cB.wceq cc wcel wa cA.wceq cB.wceq ccxp co ccj cfv cB.wceq
    cA.wceq clog cfv cmul co ccj cfv ce cfv cB.wceq ccj cfv cA.wceq clog cfv
    cmul co ce cfv cA.wceq crp wcel cB.wceq cc wcel wa cA.wceq cB.wceq ccxp co
    ccj cfv cB.wceq cA.wceq clog cfv cmul co ce cfv ccj cfv cB.wceq cA.wceq
    clog cfv cmul co ccj cfv ce cfv cA.wceq crp wcel cB.wceq cc wcel wa cA.wceq
    cB.wceq ccxp co cB.wceq cA.wceq clog cfv cmul co ce cfv ccj cA.wceq crp
    wcel cB.wceq cc wcel wa cA.wceq cc wcel cA.wceq cc0 wne cB.wceq cc wcel
    cA.wceq cB.wceq ccxp co cB.wceq cA.wceq clog cfv cmul co ce cfv wceq
    cA.wceq crp wcel cB.wceq cc wcel wa cA.wceq crp wcel cA.wceq cc wcel
    cA.wceq crp wcel cB.wceq cc wcel simpl cA.wceq rpcn syl cA.wceq crp wcel
    cB.wceq cc wcel wa cA.wceq crp wcel cA.wceq cc0 wne cA.wceq crp wcel
    cB.wceq cc wcel simpl cA.wceq rpne0 syl cA.wceq crp wcel cB.wceq cc wcel
    simpr cA.wceq cB.wceq cxpef syl3anc fveq2d cA.wceq crp wcel cB.wceq cc wcel
    wa cB.wceq cA.wceq clog cfv cmul co cc wcel cB.wceq cA.wceq clog cfv cmul
    co ccj cfv ce cfv cB.wceq cA.wceq clog cfv cmul co ce cfv ccj cfv wceq
    cA.wceq crp wcel cB.wceq cc wcel wa cB.wceq cA.wceq clog cfv cA.wceq crp
    wcel cB.wceq cc wcel simpr cA.wceq crp wcel cB.wceq cc wcel wa cA.wceq clog
    cfv cA.wceq crp wcel cB.wceq cc wcel wa cA.wceq crp wcel cA.wceq clog cfv
    cr wcel cA.wceq crp wcel cB.wceq cc wcel simpl cA.wceq relogcl syl recnd
    mulcld cB.wceq cA.wceq clog cfv cmul co efcj syl eqtr4d cA.wceq crp wcel
    cB.wceq cc wcel wa cB.wceq cA.wceq clog cfv cmul co ccj cfv cB.wceq ccj cfv
    cA.wceq clog cfv cmul co ce cA.wceq crp wcel cB.wceq cc wcel wa cB.wceq
    cA.wceq clog cfv cmul co ccj cfv cB.wceq ccj cfv cA.wceq clog cfv ccj cfv
    cmul co cB.wceq ccj cfv cA.wceq clog cfv cmul co cA.wceq crp wcel cB.wceq
    cc wcel wa cB.wceq cA.wceq clog cfv cA.wceq crp wcel cB.wceq cc wcel simpr
    cA.wceq crp wcel cB.wceq cc wcel wa cA.wceq clog cfv cA.wceq crp wcel
    cB.wceq cc wcel wa cA.wceq crp wcel cA.wceq clog cfv cr wcel cA.wceq crp
    wcel cB.wceq cc wcel simpl cA.wceq relogcl syl recnd cjmuld cA.wceq crp
    wcel cB.wceq cc wcel wa cA.wceq clog cfv ccj cfv cA.wceq clog cfv cB.wceq
    ccj cfv cmul cA.wceq crp wcel cB.wceq cc wcel wa cA.wceq clog cfv cA.wceq
    crp wcel cB.wceq cc wcel wa cA.wceq crp wcel cA.wceq clog cfv cr wcel
    cA.wceq crp wcel cB.wceq cc wcel simpl cA.wceq relogcl syl cjred oveq2d
    eqtrd fveq2d eqtrd cA.wceq crp wcel cB.wceq cc wcel wa cA.wceq cc wcel
    cA.wceq cc0 wne cB.wceq ccj cfv cc wcel cA.wceq cB.wceq ccj cfv ccxp co
    cB.wceq ccj cfv cA.wceq clog cfv cmul co ce cfv wceq cA.wceq crp wcel
    cB.wceq cc wcel wa cA.wceq crp wcel cA.wceq cc wcel cA.wceq crp wcel
    cB.wceq cc wcel simpl cA.wceq rpcn syl cA.wceq crp wcel cB.wceq cc wcel wa
    cA.wceq crp wcel cA.wceq cc0 wne cA.wceq crp wcel cB.wceq cc wcel simpl
    cA.wceq rpne0 syl cA.wceq crp wcel cB.wceq cc wcel wa cB.wceq cA.wceq crp
    wcel cB.wceq cc wcel simpr cjcld cA.wceq cB.wceq ccj cfv cxpef syl3anc
    eqtr4d $.
$}

${
  $( On the critical line the mirror s |-> 1 - s is conjugation: the conjugate of 1/2 + iT is 1 - ( 1/2 + iT ).  (Contributed by N1 093-levinson.) $)
  levcritcj $p |- ( T e. RR -> ( * ` ( ( 1 / 2 ) + ( _i x. T ) ) ) = ( 1 - ( ( 1 / 2 ) + ( _i x. T ) ) ) ) $=
    cT cr wcel c1 c2 cdiv co ci cT cmul co caddc co ccj cfv c1 c2 cdiv co ci cT
    cmul co cmin co c1 c1 c2 cdiv co ci cT cmul co caddc co cmin co cT cr wcel
    c1 c2 cdiv co cr wcel cT cr wcel c1 c2 cdiv co ci cT cmul co caddc co ccj
    cfv c1 c2 cdiv co ci cT cmul co cmin co wceq c1 c2 cdiv co cr wcel cT cr
    wcel halfre a1i cT cr wcel id c1 c2 cdiv co cT cjreim syl2anc cT cr wcel c1
    c1 c2 cdiv co cmin co ci cT cmul co cmin co c1 c2 cdiv co ci cT cmul co
    cmin co c1 c1 c2 cdiv co ci cT cmul co caddc co cmin co cT cr wcel c1 c1 c2
    cdiv co cmin co c1 c2 cdiv co ci cT cmul co cmin c1 c1 c2 cdiv co cmin co
    c1 c2 cdiv co wceq cT cr wcel 1mhlfehlf a1i oveq1d cT cr wcel c1 c1 c2 cdiv
    co ci cT cmul co cT cr wcel 1cnd c1 c2 cdiv co cc wcel cT cr wcel halfcn
    a1i cT cr wcel ci cT ci cc wcel cT cr wcel ax-icn a1i cT cr wcel cT cT cr
    wcel id recnd mulcld subsub4d eqtr3d eqtrd $.
$}

${
  $d s F $.
  $d s D $.
  $d s T $.
  $d s ph $.
  levmirreal.1 $e |- ( ph -> F : D --> CC ) $.
  levmirreal.2 $e |- ( ( ph /\ s e. D ) -> ( F ` ( 1 - s ) ) = ( F ` s ) ) $.
  levmirreal.3 $e |- ( ( ph /\ s e. D ) -> ( F ` ( * ` s ) ) = ( * ` ( F ` s ) ) ) $.
  levmirreal.4 $e |- ( ph -> T e. RR ) $.
  levmirreal.5 $e |- ( ph -> ( ( 1 / 2 ) + ( _i x. T ) ) e. D ) $.
  $( Hardy's realness from the mirror.  If F satisfies the functional equation F ( 1 - s ) = F ( s ) (the mirror, S6) and the reflection F ( * s ) = * F ( s ) on a domain D, then F is real on the critical line.  For Riemann's xi this makes xi ( 1/2 + iT ) real: Hardy's Z, the force with one real axis.  (Contributed by N1 093-levinson.) $)
  levmirreal $p |- ( ph -> ( F ` ( ( 1 / 2 ) + ( _i x. T ) ) ) e. RR ) $=
    wph c1 c2 cdiv co ci cT cmul co caddc co cF cfv cr wcel c1 c2 cdiv co ci cT
    cmul co caddc co cF cfv ccj cfv c1 c2 cdiv co ci cT cmul co caddc co cF cfv
    wceq wph c1 c2 cdiv co ci cT cmul co caddc co cF cfv ccj cfv c1 c1 c2 cdiv
    co ci cT cmul co caddc co cmin co cF cfv c1 c2 cdiv co ci cT cmul co caddc
    co cF cfv wph c1 c2 cdiv co ci cT cmul co caddc co ccj cfv cF cfv c1 c2
    cdiv co ci cT cmul co caddc co cF cfv ccj cfv c1 c1 c2 cdiv co ci cT cmul
    co caddc co cmin co cF cfv wph v.vs cv ccj cfv cF cfv v.vs cv cF cfv ccj
    cfv wceq c1 c2 cdiv co ci cT cmul co caddc co ccj cfv cF cfv c1 c2 cdiv co
    ci cT cmul co caddc co cF cfv ccj cfv wceq v.vs cD c1 c2 cdiv co ci cT cmul
    co caddc co v.vs cv c1 c2 cdiv co ci cT cmul co caddc co wceq v.vs cv ccj
    cfv cF cfv c1 c2 cdiv co ci cT cmul co caddc co ccj cfv cF cfv v.vs cv cF
    cfv ccj cfv c1 c2 cdiv co ci cT cmul co caddc co cF cfv ccj cfv v.vs cv c1
    c2 cdiv co ci cT cmul co caddc co wceq v.vs cv ccj cfv c1 c2 cdiv co ci cT
    cmul co caddc co ccj cfv cF v.vs cv c1 c2 cdiv co ci cT cmul co caddc co
    ccj fveq2 fveq2d v.vs cv c1 c2 cdiv co ci cT cmul co caddc co wceq v.vs cv
    cF cfv c1 c2 cdiv co ci cT cmul co caddc co cF cfv ccj v.vs cv c1 c2 cdiv
    co ci cT cmul co caddc co cF fveq2 fveq2d eqeq12d wph v.vs cv ccj cfv cF
    cfv v.vs cv cF cfv ccj cfv wceq v.vs cD levmirreal.3 ralrimiva levmirreal.5
    rspcdva wph c1 c2 cdiv co ci cT cmul co caddc co ccj cfv c1 c1 c2 cdiv co
    ci cT cmul co caddc co cmin co cF wph cT cr wcel c1 c2 cdiv co ci cT cmul
    co caddc co ccj cfv c1 c1 c2 cdiv co ci cT cmul co caddc co cmin co wceq
    levmirreal.4 cT levcritcj syl fveq2d eqtr3d wph c1 v.vs cv cmin co cF cfv
    v.vs cv cF cfv wceq c1 c1 c2 cdiv co ci cT cmul co caddc co cmin co cF cfv
    c1 c2 cdiv co ci cT cmul co caddc co cF cfv wceq v.vs cD c1 c2 cdiv co ci
    cT cmul co caddc co v.vs cv c1 c2 cdiv co ci cT cmul co caddc co wceq c1
    v.vs cv cmin co cF cfv c1 c1 c2 cdiv co ci cT cmul co caddc co cmin co cF
    cfv v.vs cv cF cfv c1 c2 cdiv co ci cT cmul co caddc co cF cfv v.vs cv c1
    c2 cdiv co ci cT cmul co caddc co wceq c1 v.vs cv cmin co c1 c1 c2 cdiv co
    ci cT cmul co caddc co cmin co cF v.vs cv c1 c2 cdiv co ci cT cmul co caddc
    co c1 cmin oveq2 fveq2d v.vs cv c1 c2 cdiv co ci cT cmul co caddc co cF
    fveq2 eqeq12d wph c1 v.vs cv cmin co cF cfv v.vs cv cF cfv wceq v.vs cD
    levmirreal.2 ralrimiva levmirreal.5 rspcdva eqtrd wph c1 c2 cdiv co ci cT
    cmul co caddc co cF cfv cc wcel c1 c2 cdiv co ci cT cmul co caddc co cF cfv
    cr wcel c1 c2 cdiv co ci cT cmul co caddc co cF cfv ccj cfv c1 c2 cdiv co
    ci cT cmul co caddc co cF cfv wceq wb wph cD cc cF wf c1 c2 cdiv co ci cT
    cmul co caddc co cD wcel c1 c2 cdiv co ci cT cmul co caddc co cF cfv cc
    wcel levmirreal.1 levmirreal.5 cD cc c1 c2 cdiv co ci cT cmul co caddc co
    cF ffvelcdm syl2anc c1 c2 cdiv co ci cT cmul co caddc co cF cfv cjreb syl
    mpbird $.
$}

${
  $d n ph $.
  $d n A $.
  $d n S $.
  levdirpolcj.1 $e |- ( ph -> A e. Fin ) $.
  levdirpolcj.2 $e |- ( ( ph /\ n e. A ) -> n e. RR+ ) $.
  levdirpolcj.3 $e |- ( ( ph /\ n e. A ) -> B e. RR ) $.
  levdirpolcj.4 $e |- ( ph -> S e. CC ) $.
  $( A Dirichlet polynomial with real coefficients commutes with the mirror: * sum_n B ( n ) n ^c -u S = sum_n B ( n ) n ^c -u ( * S ) .  Levinson's mollifier sum_{n <_ y} mmu ( n ) P ( log ( y / n ) / log y ) n ^c -u s is one (the births, S2, with real weights).  (Contributed by N1 093-levinson.) $)
  levdirpolcj $p |- ( ph -> ( * ` sum_ n e. A ( B x. ( n ^c -u S ) ) ) = sum_ n e. A ( B x. ( n ^c -u ( * ` S ) ) ) ) $=
    wph cA.wceq cB.wceq vn cv cS cneg ccxp co cmul co vn csu ccj cfv cA.wceq
    cB.wceq vn cv cS cneg ccxp co cmul co ccj cfv vn csu cA.wceq cB.wceq vn cv
    cS ccj cfv cneg ccxp co cmul co vn csu wph cA.wceq cB.wceq vn cv cS cneg
    ccxp co cmul co vn levdirpolcj.1 wph vn cv cA.wceq wcel wa cB.wceq vn cv cS
    cneg ccxp co wph vn cv cA.wceq wcel wa cB.wceq levdirpolcj.3 recnd wph vn
    cv cA.wceq wcel wa vn cv cS cneg wph vn cv cA.wceq wcel wa vn cv crp wcel
    vn cv cc wcel levdirpolcj.2 vn cv rpcn syl wph vn cv cA.wceq wcel wa cS wph
    cS cc wcel vn cv cA.wceq wcel levdirpolcj.4 adantr negcld cxpcld mulcld
    fsumcj wph cA.wceq cB.wceq vn cv cS cneg ccxp co cmul co ccj cfv cB.wceq vn
    cv cS ccj cfv cneg ccxp co cmul co vn wph vn cv cA.wceq wcel wa cB.wceq vn
    cv cS cneg ccxp co cmul co ccj cfv cB.wceq ccj cfv vn cv cS cneg ccxp co
    ccj cfv cmul co cB.wceq vn cv cS ccj cfv cneg ccxp co cmul co wph vn cv
    cA.wceq wcel wa cB.wceq vn cv cS cneg ccxp co wph vn cv cA.wceq wcel wa
    cB.wceq levdirpolcj.3 recnd wph vn cv cA.wceq wcel wa vn cv cS cneg wph vn
    cv cA.wceq wcel wa vn cv crp wcel vn cv cc wcel levdirpolcj.2 vn cv rpcn
    syl wph vn cv cA.wceq wcel wa cS wph cS cc wcel vn cv cA.wceq wcel
    levdirpolcj.4 adantr negcld cxpcld cjmuld wph vn cv cA.wceq wcel wa cB.wceq
    ccj cfv cB.wceq vn cv cS cneg ccxp co ccj cfv vn cv cS ccj cfv cneg ccxp co
    cmul wph vn cv cA.wceq wcel wa cB.wceq levdirpolcj.3 cjred wph vn cv
    cA.wceq wcel wa vn cv cS cneg ccxp co ccj cfv vn cv cS cneg ccj cfv ccxp co
    vn cv cS ccj cfv cneg ccxp co wph vn cv cA.wceq wcel wa vn cv crp wcel cS
    cneg cc wcel vn cv cS cneg ccxp co ccj cfv vn cv cS cneg ccj cfv ccxp co
    wceq levdirpolcj.2 wph vn cv cA.wceq wcel wa cS wph cS cc wcel vn cv
    cA.wceq wcel levdirpolcj.4 adantr negcld vn cv cS cneg levcxpcj syl2anc wph
    vn cv cA.wceq wcel wa cS cneg ccj cfv cS ccj cfv cneg vn cv ccxp wph vn cv
    cA.wceq wcel wa cS wph cS cc wcel vn cv cA.wceq wcel levdirpolcj.4 adantr
    cjnegd oveq2d eqtrd oveq12d eqtrd sumeq2dv eqtrd $.
$}

${
  $d n ph $.
  $d n A $.
  $d n T $.
  levdirpolmir.1 $e |- ( ph -> A e. Fin ) $.
  levdirpolmir.2 $e |- ( ( ph /\ n e. A ) -> n e. RR+ ) $.
  levdirpolmir.3 $e |- ( ( ph /\ n e. A ) -> B e. RR ) $.
  levdirpolmir.4 $e |- ( ph -> T e. RR ) $.
  $( On the critical line the mirror of a real Dirichlet polynomial is its conjugate: M ( 1 - S ) = * M ( S ) for S = 1/2 + iT.  (Contributed by N1 093-levinson.) $)
  levdirpolmir $p |- ( ph -> ( * ` sum_ n e. A ( B x. ( n ^c -u ( ( 1 / 2 ) + ( _i x. T ) ) ) ) ) = sum_ n e. A ( B x. ( n ^c -u ( 1 - ( ( 1 / 2 ) + ( _i x. T ) ) ) ) ) ) $=
    wph cA.wceq cB.wceq vn cv c1 c2 cdiv co ci cT cmul co caddc co cneg ccxp co
    cmul co vn csu ccj cfv cA.wceq cB.wceq vn cv c1 c2 cdiv co ci cT cmul co
    caddc co ccj cfv cneg ccxp co cmul co vn csu cA.wceq cB.wceq vn cv c1 c1 c2
    cdiv co ci cT cmul co caddc co cmin co cneg ccxp co cmul co vn csu wph
    cA.wceq cB.wceq c1 c2 cdiv co ci cT cmul co caddc co vn levdirpolmir.1
    levdirpolmir.2 levdirpolmir.3 wph c1 c2 cdiv co ci cT cmul co c1 c2 cdiv co
    cc wcel wph halfcn a1i wph ci cT ci cc wcel wph ax-icn a1i wph cT
    levdirpolmir.4 recnd mulcld addcld levdirpolcj wph cA.wceq cB.wceq vn cv c1
    c2 cdiv co ci cT cmul co caddc co ccj cfv cneg ccxp co cmul co cB.wceq vn
    cv c1 c1 c2 cdiv co ci cT cmul co caddc co cmin co cneg ccxp co cmul co vn
    wph vn cv cA.wceq wcel wa vn cv c1 c2 cdiv co ci cT cmul co caddc co ccj
    cfv cneg ccxp co vn cv c1 c1 c2 cdiv co ci cT cmul co caddc co cmin co cneg
    ccxp co cB.wceq cmul wph vn cv cA.wceq wcel wa c1 c2 cdiv co ci cT cmul co
    caddc co ccj cfv cneg c1 c1 c2 cdiv co ci cT cmul co caddc co cmin co cneg
    vn cv ccxp wph vn cv cA.wceq wcel wa c1 c2 cdiv co ci cT cmul co caddc co
    ccj cfv c1 c1 c2 cdiv co ci cT cmul co caddc co cmin co wph c1 c2 cdiv co
    ci cT cmul co caddc co ccj cfv c1 c1 c2 cdiv co ci cT cmul co caddc co cmin
    co wceq vn cv cA.wceq wcel wph cT cr wcel c1 c2 cdiv co ci cT cmul co caddc
    co ccj cfv c1 c1 c2 cdiv co ci cT cmul co caddc co cmin co wceq
    levdirpolmir.4 cT levcritcj syl adantr negeqd oveq2d oveq2d sumeq2dv eqtrd $.
$}
