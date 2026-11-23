"""093: the first building blocks of Levinson's method, as set.mm theorems (source for mmproof.py).

Each step: (id, set.mm assertion, [cited ids for its essential hypotheses, in set.mm's order], formula or
None). mmproof.py turns these into Metamath proofs (levinson.mm); check.py has N1's kernel check them
against set.mm. Shorthand: S is the point 1/2 + iT on the critical line.
"""

HEADER = """$( 093-levinson: the mirror (S6) on the critical line and on the births' mollifier (S2), in set.mm's
   vocabulary. Appended to set.mm (commit bb40d1b) and checked by N1's kernel (check.py); written by
   mmproof.py from levinson_src.py. Nothing here is an axiom. $)
"""

S = "( ( 1 / 2 ) + ( _i x. T ) )"
P = "( A e. RR+ /\\ B e. CC )"
BLA = "( B x. ( log ` A ) )"
Q = "( ph /\\ n e. A )"
MS = "sum_ n e. A ( B x. ( n ^c -u S ) )"


def r(t, **kw):
    """Formula shorthand: {S}, {P}, ... are replaced."""
    d = dict(S=S, P=P, BLA=BLA, Q=Q, MS=MS)
    d.update(kw)
    for k, v in d.items():
        t = t.replace('{' + k + '}', v)
    return t


THEOREMS = []

# ---------------------------------------------------------------------------------------------------------
THEOREMS.append(dict(
    label='levcxpcj',
    comment="The mirror commutes with a real base's power: for a positive real base A, conjugating "
            "A ^c B conjugates the exponent.  Each term n ^c -u s of a Dirichlet series is mirrored "
            "this way.  (Contributed by N1 093-levinson.)",
    hyps=[],
    concl=r("|- ( {P} -> ( * ` ( A ^c B ) ) = ( A ^c ( * ` B ) ) )"),
    steps=[
        (1, 'simpl', [], r("|- ( {P} -> A e. RR+ )")),
        (2, 'simpr', [], r("|- ( {P} -> B e. CC )")),
        (3, 'rpcn', [], None),
        (4, 'syl', [1, 3], None),
        (5, 'rpne0', [], None),
        (6, 'syl', [1, 5], None),
        (7, 'cxpef', [], None),
        (8, 'syl3anc', [4, 6, 2, 7], None),
        (9, 'fveq2d', [8], r("|- ( {P} -> ( * ` ( A ^c B ) ) = ( * ` ( exp ` {BLA} ) ) )")),
        (10, 'relogcl', [], None),
        (11, 'syl', [1, 10], None),
        (12, 'recnd', [11], None),
        (13, 'mulcld', [2, 12], None),
        (14, 'efcj', [], r("|- ( {BLA} e. CC -> ( exp ` ( * ` {BLA} ) ) = ( * ` ( exp ` {BLA} ) ) )")),
        (15, 'syl', [13, 14], None),
        (16, 'cjmuld', [2, 12], None),
        (17, 'cjred', [11], None),
        (18, 'oveq2d', [17], r("|- ( {P} -> ( ( * ` B ) x. ( * ` ( log ` A ) ) ) = ( ( * ` B ) x. ( log ` A ) ) )")),
        (19, 'eqtrd', [16, 18], None),
        (20, 'fveq2d', [19], r("|- ( {P} -> ( exp ` ( * ` {BLA} ) ) = ( exp ` ( ( * ` B ) x. ( log ` A ) ) ) )")),
        (21, 'cjcld', [2], None),
        (22, 'cxpef', [], r("|- ( ( A e. CC /\\ A =/= 0 /\\ ( * ` B ) e. CC ) -> "
                             "( A ^c ( * ` B ) ) = ( exp ` ( ( * ` B ) x. ( log ` A ) ) ) )")),
        (23, 'syl3anc', [4, 6, 21, 22], None),
        (24, 'eqtr4d', [9, 15], None),
        (25, 'eqtrd', [24, 20], None),
        (26, 'eqtr4d', [25, 23], None),
    ]))

# ---------------------------------------------------------------------------------------------------------
THEOREMS.append(dict(
    label='levcritcj',
    comment="On the critical line the mirror s |-> 1 - s is conjugation: the conjugate of 1/2 + iT is "
            "1 - ( 1/2 + iT ).  (Contributed by N1 093-levinson.)",
    hyps=[],
    concl=r("|- ( T e. RR -> ( * ` {S} ) = ( 1 - {S} ) )"),
    steps=[
        (1, 'id', [], "|- ( T e. RR -> T e. RR )"),
        (2, 'halfre', [], None),
        (3, 'a1i', [2], "|- ( T e. RR -> ( 1 / 2 ) e. RR )"),
        (4, 'cjreim', [], r("|- ( ( ( 1 / 2 ) e. RR /\\ T e. RR ) -> ( * ` {S} ) = ( ( 1 / 2 ) - ( _i x. T ) ) )")),
        (5, 'syl2anc', [3, 1, 4], None),
        (6, '1cnd', [], "|- ( T e. RR -> 1 e. CC )"),
        (7, 'halfcn', [], None),
        (8, 'a1i', [7], "|- ( T e. RR -> ( 1 / 2 ) e. CC )"),
        (9, 'recnd', [1], None),
        (10, 'ax-icn', [], None),
        (11, 'a1i', [10], "|- ( T e. RR -> _i e. CC )"),
        (12, 'mulcld', [11, 9], None),
        (13, 'subsub4d', [6, 8, 12], None),
        (14, '1mhlfehlf', [], None),
        (15, 'a1i', [14], "|- ( T e. RR -> ( 1 - ( 1 / 2 ) ) = ( 1 / 2 ) )"),
        (16, 'oveq1d', [15], "|- ( T e. RR -> ( ( 1 - ( 1 / 2 ) ) - ( _i x. T ) ) = ( ( 1 / 2 ) - ( _i x. T ) ) )"),
        (17, 'eqtr3d', [16, 13], None),
        (18, 'eqtrd', [5, 17], None),
    ]))

# ---------------------------------------------------------------------------------------------------------
THEOREMS.append(dict(
    label='levmirreal',
    comment="Hardy's realness from the mirror.  If F satisfies the functional equation "
            "F ( 1 - s ) = F ( s ) (the mirror, S6) and the reflection F ( * s ) = * F ( s ) on a "
            "domain D, then F is real on the critical line.  For Riemann's xi this makes "
            "xi ( 1/2 + iT ) real: Hardy's Z, the force with one real axis.  (Contributed by N1 "
            "093-levinson.)",
    hyps=[
        ('levmirreal.1', "|- ( ph -> F : D --> CC )"),
        ('levmirreal.2', "|- ( ( ph /\\ s e. D ) -> ( F ` ( 1 - s ) ) = ( F ` s ) )"),
        ('levmirreal.3', "|- ( ( ph /\\ s e. D ) -> ( F ` ( * ` s ) ) = ( * ` ( F ` s ) ) )"),
        ('levmirreal.4', "|- ( ph -> T e. RR )"),
        ('levmirreal.5', r("|- ( ph -> {S} e. D )")),
    ],
    dv=['s F', 's D', 's T', 's ph'],
    concl=r("|- ( ph -> ( F ` {S} ) e. RR )"),
    steps=[
        (1, 'ralrimiva', ['levmirreal.2'], None),
        (2, 'oveq2', [], r("|- ( s = {S} -> ( 1 - s ) = ( 1 - {S} ) )")),
        (3, 'fveq2d', [2], r("|- ( s = {S} -> ( F ` ( 1 - s ) ) = ( F ` ( 1 - {S} ) ) )")),
        (4, 'fveq2', [], r("|- ( s = {S} -> ( F ` s ) = ( F ` {S} ) )")),
        (5, 'eqeq12d', [3, 4], None),
        (6, 'rspcdva', [5, 1, 'levmirreal.5'], None),
        (7, 'ralrimiva', ['levmirreal.3'], None),
        (8, 'fveq2', [], r("|- ( s = {S} -> ( * ` s ) = ( * ` {S} ) )")),
        (9, 'fveq2d', [8], r("|- ( s = {S} -> ( F ` ( * ` s ) ) = ( F ` ( * ` {S} ) ) )")),
        (10, 'fveq2d', [4], r("|- ( s = {S} -> ( * ` ( F ` s ) ) = ( * ` ( F ` {S} ) ) )")),
        (11, 'eqeq12d', [9, 10], None),
        (12, 'rspcdva', [11, 7, 'levmirreal.5'], None),
        (13, 'levcritcj', [], None),
        (14, 'syl', ['levmirreal.4', 13], None),
        (15, 'fveq2d', [14], r("|- ( ph -> ( F ` ( * ` {S} ) ) = ( F ` ( 1 - {S} ) ) )")),
        (16, 'eqtr3d', [12, 15], None),
        (17, 'eqtrd', [16, 6], None),
        (18, 'ffvelcdm', [], r("|- ( ( F : D --> CC /\\ {S} e. D ) -> ( F ` {S} ) e. CC )")),
        (19, 'syl2anc', ['levmirreal.1', 'levmirreal.5', 18], None),
        (20, 'cjreb', [], r("|- ( ( F ` {S} ) e. CC -> ( ( F ` {S} ) e. RR <-> ( * ` ( F ` {S} ) ) = ( F ` {S} ) ) )")),
        (21, 'syl', [19, 20], None),
        (22, 'mpbird', [17, 21], None),
    ]))

# ---------------------------------------------------------------------------------------------------------
THEOREMS.append(dict(
    label='levdirpolcj',
    comment="A Dirichlet polynomial with real coefficients commutes with the mirror: "
            "* sum_n B ( n ) n ^c -u S = sum_n B ( n ) n ^c -u ( * S ) .  Levinson's mollifier "
            "sum_{n <_ y} mmu ( n ) P ( log ( y / n ) / log y ) n ^c -u s is one (the births, S2, with "
            "real weights).  (Contributed by N1 093-levinson.)",
    hyps=[
        ('levdirpolcj.1', "|- ( ph -> A e. Fin )"),
        ('levdirpolcj.2', r("|- ( {Q} -> n e. RR+ )")),
        ('levdirpolcj.3', r("|- ( {Q} -> B e. RR )")),
        ('levdirpolcj.4', "|- ( ph -> S e. CC )"),
    ],
    dv=['n ph', 'n A', 'n S'],
    concl="|- ( ph -> ( * ` sum_ n e. A ( B x. ( n ^c -u S ) ) ) = sum_ n e. A ( B x. ( n ^c -u ( * ` S ) ) ) )",
    steps=[
        (1, 'adantr', ['levdirpolcj.4'], r("|- ( {Q} -> S e. CC )")),
        (2, 'negcld', [1], None),
        (3, 'rpcn', [], "|- ( n e. RR+ -> n e. CC )"),
        (4, 'syl', ['levdirpolcj.2', 3], None),
        (5, 'cxpcld', [4, 2], None),
        (6, 'recnd', ['levdirpolcj.3'], None),
        (7, 'mulcld', [6, 5], None),
        (8, 'fsumcj', ['levdirpolcj.1', 7], None),
        (9, 'cjmuld', [6, 5], None),
        (10, 'cjred', ['levdirpolcj.3'], None),
        (11, 'levcxpcj', [], "|- ( ( n e. RR+ /\\ -u S e. CC ) -> ( * ` ( n ^c -u S ) ) = ( n ^c ( * ` -u S ) ) )"),
        (12, 'syl2anc', ['levdirpolcj.2', 2, 11], None),
        (13, 'cjnegd', [1], None),
        (14, 'oveq2d', [13], r("|- ( {Q} -> ( n ^c ( * ` -u S ) ) = ( n ^c -u ( * ` S ) ) )")),
        (15, 'eqtrd', [12, 14], None),
        (16, 'oveq12d', [10, 15], r("|- ( {Q} -> ( ( * ` B ) x. ( * ` ( n ^c -u S ) ) ) = "
                                    "( B x. ( n ^c -u ( * ` S ) ) ) )")),
        (17, 'eqtrd', [9, 16], None),
        (18, 'sumeq2dv', [17], None),
        (19, 'eqtrd', [8, 18], None),
    ]))

# ---------------------------------------------------------------------------------------------------------
MSL = "sum_ n e. A ( B x. ( n ^c -u {S} ) )"
MSR = "sum_ n e. A ( B x. ( n ^c -u ( 1 - {S} ) ) )"
THEOREMS.append(dict(
    label='levdirpolmir',
    comment="On the critical line the mirror of a real Dirichlet polynomial is its conjugate: "
            "M ( 1 - S ) = * M ( S ) for S = 1/2 + iT.  (Contributed by N1 093-levinson.)",
    hyps=[
        ('levdirpolmir.1', "|- ( ph -> A e. Fin )"),
        ('levdirpolmir.2', r("|- ( {Q} -> n e. RR+ )")),
        ('levdirpolmir.3', r("|- ( {Q} -> B e. RR )")),
        ('levdirpolmir.4', "|- ( ph -> T e. RR )"),
    ],
    dv=['n ph', 'n A', 'n T'],
    concl=r(r("|- ( ph -> ( * ` {MSL} ) = {MSR} )", MSL=MSL, MSR=MSR)),
    steps=[
        (1, 'halfcn', [], None),
        (2, 'a1i', [1], "|- ( ph -> ( 1 / 2 ) e. CC )"),
        (3, 'ax-icn', [], None),
        (4, 'a1i', [3], "|- ( ph -> _i e. CC )"),
        (5, 'recnd', ['levdirpolmir.4'], None),
        (6, 'mulcld', [4, 5], None),
        (7, 'addcld', [2, 6], None),
        (8, 'levdirpolcj', ['levdirpolmir.1', 'levdirpolmir.2', 'levdirpolmir.3', 7], None),
        (9, 'levcritcj', [], None),
        (10, 'syl', ['levdirpolmir.4', 9], None),
        (11, 'adantr', [10], r("|- ( {Q} -> ( * ` {S} ) = ( 1 - {S} ) )")),
        (12, 'negeqd', [11], None),
        (13, 'oveq2d', [12], r("|- ( {Q} -> ( n ^c -u ( * ` {S} ) ) = ( n ^c -u ( 1 - {S} ) ) )")),
        (14, 'oveq2d', [13], r("|- ( {Q} -> ( B x. ( n ^c -u ( * ` {S} ) ) ) = ( B x. ( n ^c -u ( 1 - {S} ) ) ) )")),
        (15, 'sumeq2dv', [14], None),
        (16, 'eqtrd', [8, 15], None),
    ]))
