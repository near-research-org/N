$( To be read after set.mm (commit bb40d1b, sha256 7d332a1e...): one theorem in set.mm's
   own vocabulary, the S5 locking threshold.  tactics/import_mm.py checks it, with its
   whole dependency cone, by N1's kernel and writes lib/lock_threshold.n1. $)

${
  $d x D $.  $d x K $.
  $( The S5 locking threshold (N1: n1/lang/lib/lock.n1 and lock_threshold.n1).
       For a real rhythm difference D and a real coupling K greater than 0, some
       real phase x makes D minus 2 K sin x vanish exactly when the absolute
       value of D is at most 2 K.  The same statement as N.Force.locks_iff in
       theories/physics/force/Force.lean.  Forward: abs D = 2 K abs sin x, and
       abs sin x is at most 1 ( ~ subeq0d , ~ absmuld , ~ abssinbd , ~ lemul2ad ).
       Backward: D / 2 K has absolute value at most 1, so it lies in the closed
       interval from -1 to 1, its arcsine is real ( ~ asinrecl ), and the sine
       of that arcsine is D / 2 K ( ~ sinasin ); take x to be it ( ~ rspcedvd ). $)
  lockthreshold $p |- ( ( D e. RR /\ K e. RR /\ 0 < K ) -> ( E. x e. RR ( D - ( ( 2 x. K ) x. ( sin ` x ) ) ) = 0 <-> ( abs ` D ) <_ ( 2 x. K ) ) ) $=
      ( cr wcel cc0 clt wbr w3a c2 cmul co cv csin cfv cmin wceq wrex cabs cle
      wa c1 cc simpll simp1 recnd syl 2re a1i simp2 remulcld simplr resincl
      mulcld simpr subeq0d fveq2d absmuld eqtrd 0red 2pos simp3 mulgt0d ltled
      absidd oveq1d abscld 1red abssinbd lemul2ad eqbrtrd mulridd breqtrd ex
      rexlimdva cdiv casin cneg cicc simpl wne gt0ne0d redivcld absdivd oveq2d
      breqtrrd elrpd ledivmuld mpbird absled mpbid simpld simprd 3jca neg1rr
      1re elicc2i sylibr asinrecl wb fveq2 eqeq1d adantl sinasin divcan2d
      subidd rspcedvd impbid )
      BDZEZCXIEZFZCGZHZIZBJZCKZLZAMZNZOZXQLZPZLZXLQZAXIRZBSZOZXRTZHZXOYEYJAXIX
      OXSXIEZUAZYEYJYLYEUAZYHXRUBZXQLZXRYIYMYHXRYAYGOZXQLZYOYIYMYHXRYGOZYPXQLZ
      YQYMYHYBYGOZYSYMBYBYGYMBYBYMXOBUCZEZXOYKYEUDZXOBXJXKXNUEZUFZUGZYMXRYAYMX
      OXRUUAEZUUCXOXRXOXPCXPXIEZXOUHZUIZXJXKXNUJZUKZUFZUGZYMYAYMYKYAXIEZXOYKYE
      ULZXSUMZUGZUFZUNZYLYEUOZUPZUQZYMXRYAUUNUUSURZUSZYMYRXRYPXQYMXOYRXRQZUUCX
      OXRUULXOXLXRXOUTZUULXOXPCUUJUUKXLXPXMHZXOVAZUIZXJXKXNVBZVCZVDZVEZUGZVFZU
      SZYMYPYNXRYMYAUUSVGZYMVHZYMXOXRXIEZUUCUULUGZYMXOXLXRYIHZUUCUVMUGZYMYKYPY
      NYIHZUUPXSVIZUGZVJZVKZYMXRUUNVLZVMZVNZVOZXOYJYFXOYJUAZYEBXRBXRVPZLZVQZOZ
      XTOZXQLZYCLZXLQZAUWQXIUWMUWOYNVRZYNVSZLZEZUWQXIEZUWMUWOXIEZUXBUWOYIHZUWO
      YNYIHZIZUXEUWMUXGUXHUXIUWMBXRUWMXOXJXOYJVTZUUDUGZUWMXOUVTUXKUULUGZUWMXOX
      RXLWAZUXKXOXRUVLWBZUGZWCZUWMUXHUXIUWMUWOYGOZYNYIHZUXHUXIUAZUWMUXRYHXRUWN
      LZYNYIUWMUXRYHYRUWNLZUYAUWMBXRUWMXOUUBUXKUUEUGZUWMXOUUGUXKUUMUGZUXPWDZUW
      MYRXRYHUWNUWMXOUVFUXKUVNUGZWEZUSZUWMUYAYNYIHZYHYOYIHZUWMYHXRYOYIXOYJUOZU
      WMXRUYDVLZWFZUWMYHYNXRUWMBUYCVGZUWMVHZUWMXRUXMUWMXOXLXRXMHZUXKUVLUGZWGZW
      HZWIZVKZUWMUWOYNUXQUYOWJZWKZWLZUWMUXHUXIVUCWMZWNZUXBYNUWOWOZWPZWQZWRZUWO
      WSZUGZXSUWQQZYEUXAWTZUWMVUMYDUWTXLVUMYBUWSBYCVUMYAUWRXRXQXSUWQXTXAZWEZWE
      ZXBZXCZUWMUWTBBYCLZXLUWMUWSBBYCUWMUWSXRUWOXQLZBUWMUWRUWOXRXQUWMUWOUUAEZU
      WRUWOQZUWMUWOUXQUFZUWOXDZUGZWEZUWMBXRUYCUYDUXPXEZUSZWEZUWMBUYCXFZUSZXGZV
      NZXHZ $.
$}
