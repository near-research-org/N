# A Proof of the Mathematical Quasi-Theory of Everything

## Version 2: The Four-Pillar Fundamental Theorem of N

PedroAVJ  
Near Research  
Proved with a very early version of N1  
https://github.com/near-research-org/N

## Abstract

We construct, in a predicative dependent type theory with no axioms, a unified formal development joining constructive foundations to the algebra and polynomial dynamics of the Hamilton quaternions $\mathbb{H}$ (with integral witnesses in the Hurwitz order). Function extensionality, propositional extensionality, quotients and choice are not assumed; we work with the introduction, elimination, computation and conversion rules of the type formers, stating pointwise laws explicitly wherever extensionality would be stronger. Each core structural object is unique: the initial object $\mathbf{0}$, the terminal object $\mathbf{1}$, and the natural numbers object $\mathbb{N}$ with Lambek isomorphism $\mathbf{1} + \mathbb{N} \cong \mathbb{N}$ are unique up to canonical isomorphism (pointwise on functions), and any sound complete internal truth predicate on $U_0$ is pointwise equivalent to $\mathrm{Prov}_\omega$. In polarized Chu spaces over $\mathbf{0}$, double dualization restores both carriers definitionally, and for every small proposition $P$ we prove $\neg\neg(P + \neg P)$ and $\neg(\neg P \times \neg\neg P)$. Among the Cayley-Dickson algebras of dimensions $2$, $4$, $8$ and $16$, only $\mathbb{H}$ is associative with multiplicative squared norm and an order-dependent three-step trace; for the exhibited octonion triple $((i, 0), (j, 0), (0, r))$ the associator has squared norm $4\|r\|^2$, and the sedenions have zero divisors. Nondegenerate nonnegative diagonal quadratic forms compatible with the basis quaternion products are rigid ($g_0 = g_1 = g_2 = g_3 = 1$), with no continuous deformation parameters, and the directional derivative of $V(q) = \|q\|^2$ along $-\gamma q + \omega q$ with $\omega$ pure satisfies the exact polynomial Lyapunov identity $\dot V = -2\gamma\|q\|^2$. At stage $4$ we prove the internal base-stage refutations $\neg(\mathbf{1} \to \mathbf{0})$ and $\neg(\mathbf{1} \to \mathsf{t} = \mathsf{f})$ (metatheoretic consistency is not claimed). The universe hierarchy $U_0 : U_1 : U_2 : U_3 : U_4$ extends without a top stage via $U_k : U_{k+1}$, while explicit cross-stage reflection requires $s < t$ and $U_k : U_k$ is underivable, ruling out Girard self-typing and same-stage reflection. The Fundamental Theorem of N constructs an explicit inhabitant of a culminating type in $U_5$ packaging five quaternion and Lyapunov certificates, double-negated excluded middle, and the universe stack $U_4 \times U_3 \times U_2 \times U_1$. Above it we prove a constructive ceiling in three further stages. At stage $5$, $\mathbb{H}$ satisfies the standard identity $s_4 = 0$ of Amitsur-Levitzki degree $4$ while $s_3$ and the commutator survive, with exact witnesses $\operatorname{Re} s_3(i, j, k) = -6$ and $\|[i, j]\|^2 = 4$; the Hurwitz unit $\omega_\mathbb{H} = \tfrac12(1 + i + j + k)$ satisfies $\omega_\mathbb{H}^2 = \omega_\mathbb{H} - 1$; the squared commutator of pure quaternions equals the compass discriminant $\|[u, w]\|^2 = 4\|q\|^2 - (2\operatorname{Re} q)^2$ at $q = uw$, which also bridges the Euclidean split $\|q\|^2 = (\operatorname{Re} q)^2 + \|\vec q\|^2$ to the signed form $(\operatorname{Re} q)^2 - \|\vec q\|^2$ and to the compass eigenvalue; spin conjugation $\mathrm{spin}(a, b) := ab\bar a$ is left self-distributive up to the scalar $\|a\|^4$; the Hopf map $q \mapsto qi\bar q$ is invariant under the circle phase $q \mapsto qz$, $z \in \mathbb{C}$, up to $\|z\|^2$; and the commutator-perturbed quaternionic flow at rate $\tfrac43$ is a Lyapunov sink with exact dissipation $\dot V = -\tfrac83\|q\|^2$. At stage $6$, the polarized algebra $\mathcal{N}_u : U_{u+1}$, the full type of polarized Chu spaces at level $u$ equipped with $\top$, $\bot$, $\otimes$, duality, the derived sum $\oplus$, identities, composition and the universe lift $\uparrow$, satisfies for every universe level $u$: definitional involution of the carriers under double duality, the exact carriers of $\oplus$, pointwise unit and associativity laws, functoriality of duality and of the lift on morphisms, strict commutation $\uparrow(X^\perp) = (\uparrow X)^\perp$ of the lift with duality, and forward transport of witnesses with backward transport of refutations along every morphism. At the base level $u = 0$ it satisfies $\top^\perp = \bot$ definitionally, every object maps to $\top$ and $\bot$ maps to every object, decidable predicates on $\mathbb{N}$ have a Markov-free $\Pi^0_1$ boundary, and the generators are separated; the constructive spectrum consists of objects with positive carriers $\mathbf{1} + \mathbf{1}$, $\mathbb{N}$ and $2^{\mathbb{N}}$ at level $0$, together with the universe object of positive carrier $U_{u}$ in $\mathcal{N}_{u+1}$ for every $u$. At stage $7$ the Constructive Ceiling Theorem packages the reflected stage-$6$ core, which itself contains the Fundamental Theorem of N, with the internal refutation $\neg\,\mathrm{Hom}(\top, \bot)$ and the explosion morphism $\bot \to \top$. All $302$ formal declarations of the development ($260$ theorems and polynomial claims and $42$ explicit cross-stage reflections) are machine-checked in standalone `prelude` Lean 4 with zero axioms and no imports, universe-polymorphically where stated, while the syntactic underivability statements are metatheoretic. Version $2$ continues the tower to stage $8$ and proves the Four-Pillar Fundamental Theorem of N: for every universe level $u$, a single term inhabits a type in $U_{u+1}$ whose four factors are irreducibility, decomposition, a phase dichotomy and a vertical frontier. Irreducibility pairs the separation of the generators of the polarized algebra with $p \ne 0$ and $p \ne 1$ for every prime $p$. Decomposition contains a zero-axiom constructive Fundamental Theorem of Arithmetic over $\mathbb{N}$, built from division with remainder, decidable divisibility, a prime divisor of every $n \ge 2$, a greatest common divisor with a signed Bézout witness and Euclid's lemma: every positive integer is a product of primes, and any two prime factorizations with equal products have equal multiplicity at every $t : \mathbb{N}$. Next to it, decomposition contains a sound reflective normalizer for commutative-semiring expressions over $\mathbb{N}$ together with its Cayley representations, the reflected version-$2$ synthesis certificate (which contains the Fundamental Theorem of N), the separation $\bot_u \ne \top_u$ of the polarized objects, and the closure $\neg\,\mathrm{Hom}_u(\top_u, \bot_u) \times \mathrm{Hom}_u(\bot_u, \top_u)$ at every level $u$. The phase dichotomy proves that adding a point never absorbs in finite arithmetic ($n + 1 \ne n$, and $c + a = c + b$ implies $a = b$) while $\mathbf{1} + \mathbb{N} \cong \mathbb{N}$, which refutes the cardinal cancellation law $\Pi(X : U_0).\,\neg(\mathbf{1} + X \cong X)$. The vertical frontier proves at every level $u$ that witnesses lift along the universe elevator, that refutations of lifted counter-witnesses descend, that a double-negated $\Pi^0_1$ statement over a decidable predicate holds outright, that no $A : U_{u}$ maps pointwise onto $A \to \mathbf{2}$, and that the strict stage order is irreflexive. The $96$ new declarations ($83$ theorems and polynomial claims and $13$ explicit cross-stage reflections) bring the total to $398$. The zero-axiom N1 kernel checks all $398$ on both its C backend and its self-hosted direct Darwin ARM64 Mach-O backend, with $38$ negative probes rejected, $0$ unexpected failures, and all $14$ declarations marked `unconditional` passing its hypothesis gate. The native compiler reaches a byte-for-byte three-stage fixed point with no C compiler and emits executables that import no dynamic libraries. In standalone `prelude` Lean 4, $391$ of the $398$ declarations check with zero axioms; the remaining $7$, among them the four-pillar theorem itself, are stated at an arbitrary level $u$ and are checked by the N1 kernel. The theory is called a quasi-theory because this paper establishes only its pure mathematical foundation, motivated by Hilbert's sixth problem; whether empirical physics can be modeled on this construction, which is the content of Near's Hypothesis, is outside the scope of this paper and left to separate work.

## 1. Introduction

Hurwitz proved in 1898 that a positive-definite real composition algebra with unit (equivalently, a real normed division algebra) has dimension $1$, $2$, $4$ or $8$ [7]. The Hamilton quaternions $\mathbb{H}$ are the largest of these that is still associative, and the Cayley-Dickson doubling that produces the octonions $\mathbb{O}$ and then the sedenions $\mathbb{S}$ loses associativity at dimension $8$ and the multiplicativity of the squared norm at dimension $16$. In dimension $2$ the complex numbers are commutative, so every trace of a product is independent of the order of its factors. Dimension $4$ is therefore pinched from both sides, and this paper makes that pinch explicit with polynomial identities over $\mathbb{Q}$.

On the logical side, Lawvere's fixed point theorem [9] derives Cantor's diagonal obstruction in a cartesian closed category, alongside the separate diagonal refutation of Russell's naive comprehension. Dependent type theory [12] gives these arguments a constructive reading, and it also carries categorical structure: pullbacks, a Boolean classifier and propext-free type-family comprehension, a natural numbers object, the Yoneda lemma, and forcing over a preorder. Many formal developments of this material rely on function extensionality, propositional extensionality, quotients or choice; the development here uses none of them.

Each type former is given by its introduction, elimination, computation and conversion rules: $\mathbf{0}$ and $\mathbf{1}$ as initial and terminal objects, $A \times B$ and $A + B$ as product and coproduct, $\Sigma$ and $\Pi$ as dependent sum and product, and $\mathbb{N}$ as the natural numbers object. Where function or object extensionality would be stronger, we state the required pointwise laws explicitly, so facts that an axiomatic library would postulate are here either derived from these rules or stated as explicit hypotheses. The universe tower has no final stage. Negation on $\mathbf{2}$ has no fixed point, so by Lawvere's theorem no small type $A$ maps pointwise surjectively onto $\mathbf{2}^A$. Girard's paradox [4] excludes a universe that contains itself, and Löb's theorem [11] constrains a stage that reflects its own provability. Rather than closing off at a top stage, the universe rule $U_k : U_{k+1}$ extends upward at every level, and Cohen-style prefix forcing has the same open-ended shape: every finite prefix has proper extensions, and every dense requirement is met by a further extension.

The title refers to the Fundamental Theorem of N, Theorem 5.5 (where N denotes the language and proof framework developed in the accompanying repository), and to its constructive ceiling, Theorem 6.8, which reflects it to stage $7$. In a predicative type theory with a cumulative hierarchy of universes and no axioms, there is a single term whose type lies in $U_5$ and records (a) five polynomial certificates for the norm multiplicativity and chiral ordering of $\mathbb{H}$, the octonion associator and sedenion zero-divisor obstructions in dimensions $8$ and $16$, and the exact Lyapunov identity of the quaternionic flow, (b) double-negated excluded middle $\Pi(P : U_0).\,\neg\neg(P + \neg P)$, and (c) the universe stack $U_4 \times U_3 \times U_2 \times U_1$. Each supporting result is proved in the earlier sections, and explicit cross-stage reflection passes only from stage $s$ to stage $t$ with $s < t$.

Theorem 5.5 is not the top of the development. Section 6 proves its constructive ceiling, Theorem 6.8, at stage $7$. The ceiling has three layers. The first is algebraic: $\mathbb{H}$ satisfies the degree-$4$ standard identity $s_4 = 0$ of Amitsur and Levitzki [1] while the degree-$3$ alternating sum and the commutator do not vanish, so the noncommutativity of $\mathbb{H}$ is bounded exactly at degree $4$; the squared commutator of pure quaternions is the compass discriminant of their product; spin conjugation obeys the left self-distributive law of Laver's LD-systems [8] up to an explicit scalar; the Hopf map [6] has a circle phase fiber; and a commutator-perturbed quaternionic flow is a Lyapunov sink. The second layer is logical and holds at every universe level $u$: the polarized Chu spaces of Section 2, generalized to $\mathcal{N}_u : U_{u+1}$, carry a duality involution and a universe lift $\uparrow : \mathcal{N}_u \to \mathcal{N}_{u+1}$ that commute definitionally, form a category under pointwise unit and associativity laws on which duality and the lift act functorially, and every morphism transports witnesses forward and refutations backward. The third layer is the synthesis: the stage-$6$ core packages the certificate of Theorem 5.5, the algebraic ceiling and the universe object $\mathsf{N}_{U_0}$ of the polarized algebra, and stage $7$ proves that no morphism of $\mathcal{N}_0$ sends the top object to the bottom object. Section 9 states the scope of both theorems.

Version $2$ adds one more stage. Section 7 proves the Four-Pillar Fundamental Theorem of N, Theorem 7.9, at stage $8$. Its type lies in $U_{u+1}$ for an arbitrary universe level $u$, and its four factors organize the arithmetic of $\mathbb{N}$ and the polarized algebra under four headings. *Irreducibility*: the generators of the polarized algebra are separated, and every prime $p$ satisfies $p \ne 0$ and $p \ne 1$. *Decomposition*: every positive integer factors into primes, uniquely up to multiplicity, by a constructive proof that uses no axioms, no quotients and no function extensionality; every commutative-semiring expression over $\mathbb{N}$ has a sound normal form; and at every level $u$ the top and bottom polarized objects are distinct, with no morphism from top to bottom and a morphism from bottom to top. *Phase dichotomy*: adding a point to a natural number never returns the same number, but adding a point to the type $\mathbb{N}$ returns an isomorphic type, so cardinal cancellation fails. *Vertical frontier*: witnesses lift and refutations descend along the universe elevator, double-negated $\Pi^0_1$ statements over decidable predicates hold outright, Cantor's diagonal escapes every $A \to (A \to \mathbf{2})$ at every level, and no stage strictly precedes itself. Stage $8$ reaches the Fundamental Theorem of N by reflecting a version-$2$ synthesis built at stages $5$ to $7$ in parallel with the ceiling of Section 6. Section 8 describes the machine that checks the development: N1's compiler now emits signed Darwin ARM64 Mach-O executables directly, reaches a byte-for-byte fixed point without any C compiler, and checks every declaration with a kernel whose proof search closes equational goals by typed congruence closure and refuses to accept a conditional theorem that is declared unconditional.

Section 2 treats polarized Chu duality, categorical rigidity, pullbacks, Boolean classification and propext-free type-family comprehension, the contravariant Yoneda embedding, and forcing on a three-element poset. Section 3 proves the equivalence of sound complete internal truth predicates on $U_0$. It then develops double-negation forcing and constant-predicate forcing laws over the infinite binary-prefix preorder $2^{<\omega}$, and support escape for fresh coordinates in the synchronized-prefix multi-index preorder $\mathcal{M}_I := \mathbb{N} \times (I \to \mathbb{N} \to \mathbf{2})$ (which differs from finite-support Cohen forcing $\mathrm{Fn}(I \times \omega, 2)$). It shows that a perfect-set dichotomy for all predicates implies excluded middle and fails to be uniformly forced at every finite prefix. It ends with a Cantor-Bendixson-style uncountability theorem: a decidable prefix predicate with a splitting oracle (which replaces countable choice) has uncountably many branches. Section 4 contains the algebra and polynomial dynamics of $\mathbb{H}$ together with auxiliary discrete Dirichlet-energy, fusion and scalar recurrence estimates. Section 5 builds the stratified universe tower through stage $7$ and proves the Fundamental Theorem of N, and Section 6 proves the quaternionic ceiling, the all-universe polarized algebra and the Constructive Ceiling Theorem. Section 7 proves the constructive Fundamental Theorem of Arithmetic, polynomial reflection, the phase dichotomy, the vertical frontier and the Four-Pillar Fundamental Theorem of N, and Section 8 describes the self-hosted native compiler and the prover. Appendix A describes the formal verification and reproduction of both versions.

## 2. Polarized Chu duality, categorical rigidity, and forcing

### 2.1 The ambient type theory

**Definition 2.1**. Let $\mathcal{T}$ be the dependent type theory with $\Pi$-types, $\Sigma$-types, binary sums $A + B$, the empty type $\mathbf{0}$, the unit type $\mathbf{1}$ with element $\star$, the Booleans $\mathbf{2} = \{\mathsf{t}, \mathsf{f}\}$, the natural numbers $\mathbb{N}$, identity types $a =_A b$, and a cumulative hierarchy of universes $U_0 : U_1 : U_2 : \cdots$ with $U_{k} \subseteq U_{k+1}$. Each type former has only its structural introduction and elimination rules. There is no function extensionality, propositional extensionality, univalence, quotient rule, choice principle or excluded middle.

Propositions are types. We write $\neg P := P \to \mathbf{0}$, $P \times Q$ for conjunction, $P + Q$ for disjunction, and $P \leftrightarrow Q := (P \to Q) \times (Q \to P)$. A map $f : A \to B$ is surjective when $\Pi(b : B).\,\Sigma(a : A).\,f(a) = b$. Large elimination on $\mathbf{2}$ gives the type family that sends $\mathsf{t}$ to $\mathbf{1}$ and $\mathsf{f}$ to $\mathbf{0}$, so $\mathsf{t} \neq \mathsf{f}$, and Boolean negation $b \mapsto \bar b$ has no fixed point.

### 2.2 Lawvere, Cantor and Russell

**Theorem 2.2**. Let $A, B : U_0$.

(i) (Lawvere) Let $f : A \to (A \to B)$ be pointwise surjective, that is, for every $h : A \to B$ there is $a : A$ with $f(a)(x) = h(x)$ for all $x : A$. Then every $g : B \to B$ has a fixed point $b : B$ with $g(b) = b$.

(ii) (Cantor) No map $A \to (A \to \mathbf{2})$ is pointwise surjective. In particular there is no surjection $\mathbb{N} \to (\mathbb{N} \to \mathbf{2})$.

(iii) (Russell) For no relation $\in\, : A \to A \to U_0$ does naive comprehension

$$
\Pi(P : A \to U_0).\,\Sigma(r : A).\,\Pi(x : A).\,\bigl(x \in r \leftrightarrow P(x)\bigr)
$$

hold.

*Proof.* (i) Put $h(x) := g(f(x)(x))$ and choose $a$ with $f(a)(x) = h(x)$ for all $x$. At $x = a$ this reads $f(a)(a) = g(f(a)(a))$, so $b := f(a)(a)$ is a fixed point of $g$.
(ii) Boolean negation has no fixed point, so (i) with $B = \mathbf{2}$ excludes a pointwise surjection. A surjection $\mathbb{N} \to (\mathbb{N} \to \mathbf{2})$ is pointwise surjective by congruence of application.
(iii) Take $P(x) := \neg(x \in x)$. Comprehension yields $r$ with $r \in r \leftrightarrow \neg(r \in r)$. For any type $Q$, $Q \leftrightarrow \neg Q$ is refuted: from $Q \to \neg Q$ we get $\neg Q$, then $Q$ from $\neg Q \to Q$, and the two give $\mathbf{0}$. ∎

### 2.3 Polarized Chu spaces over the empty type

**Definition 2.3**. A *polarized Chu space over $\mathbf{0}$* is a triple $X = (X^+, X^-, \langle\cdot,\cdot\rangle_X)$ with $X^+, X^- : U_0$ and $\langle\cdot,\cdot\rangle_X : X^+ \to X^- \to \mathbf{0}$. These triples form the type $\mathrm{Chu}(\mathbf{0}) := \Sigma(P : U_0).\,\Sigma(N : U_0).\,(P \to N \to \mathbf{0})$, which lies in $U_1$. Elements of $X^+$ are *witnesses* and elements of $X^-$ are *counter-witnesses*. The *dual* is $X^\perp := (X^-, X^+, \lambda r\,p.\,\langle p, r\rangle_X)$. A *morphism* $X \to Y$ is a pair $f : X^+ \to Y^+$, $b : Y^- \to X^-$ together with $\langle f(p), r\rangle_Y = \langle p, b(r)\rangle_X$ for all $p, r$. This is the Chu construction of Barr and Chu [2] with dualizing object $\mathbf{0}$.

Every type $A$ gives the Chu space $\widehat{A} := (A, \neg A, \lambda a\,n.\,n(a))$, whose counter-witnesses are refutations of $A$.

**Theorem 2.4**.

(i) For every $X : \mathrm{Chu}(\mathbf{0})$, $(X^{\perp\perp})^+ = X^+$ and $(X^{\perp\perp})^- = X^-$ hold definitionally (and the pairing agrees up to $\eta$-equivalence for functions).

(ii) Every $f : A \to B$ lifts to a morphism $\widehat{A} \to \widehat{B}$ with backward map the contrapositive $n \mapsto n \circ f$.

(iii) For every $P : U_0$, $\neg(\neg P \times \neg\neg P)$: a refutation and a double negation cannot coexist.

(iv) For every $P : U_0$, $\neg\neg(P + \neg P)$.

*Proof.* (i) Dualizing twice swaps the carriers twice, so the carrier identities hold by reflexivity.
(ii) For $a : A$ and $n : \neg B$ both $\langle f(a), n\rangle$ and $\langle a, n \circ f\rangle$ reduce to $n(f(a))$, so the adjointness identity holds by reflexivity (over $\mathbf{0}$, any equation in $\mathbf{0}$ also holds automatically by $\mathrm{elim}_\mathbf{0}$).
(iii) Given $(n, m) : \neg P \times \neg\neg P$, the term $m(n)$ lies in $\mathbf{0}$.
(iv) Let $k : \neg(P + \neg P)$. Then $\lambda p.\,k(\mathrm{inl}\,p) : \neg P$, and $k(\mathrm{inr}(\lambda p.\,k(\mathrm{inl}\,p))) : \mathbf{0}$. ∎

### 2.4 Categorical rigidity

**Definition 2.5**. A *small category* $\mathcal{C}$ has a type of objects in $U_0$, hom types $\mathcal{C}(A,B) : U_0$, identities and composition, with the unit and associativity laws stated as identities in the hom types. An object $T$ is *terminal* if there are maps $!_X : X \to T$ with $f = {!_X}$ for every $f : X \to T$. A type $E : U_0$ is *initial* if there is a map $E \to \mathbf{0}$ (which by $\mathrm{elim}_\mathbf{0}$ is equivalent to admitting a pointwise unique map to every type $X : U_0$). A type $N : U_0$ with $z : N$ and $s : N \to N$ is a *natural numbers object* if for every $X : U_0$, $x_0 : X$ and $\sigma : X \to X$ there is $u : N \to X$ with $u(z) = x_0$ and $u(s(n)) = \sigma(u(n))$, and every $v$ satisfying the same two equations agrees with $u$ pointwise.

**Theorem 2.6**.

(i) Any two terminal objects of a small category have canonical inverse arrows, and the components of any other isomorphism between them equal the canonical arrows.

(ii) Any two initial types $E_1, E_2$ are pointwise isomorphic, and every map $E_1 \to E_2$ agrees pointwise with the canonical one.

(iii) $(\mathbb{N}, 0, \mathrm{succ})$ is a natural numbers object, and $[0, \mathrm{succ}] : \mathbf{1} + \mathbb{N} \to \mathbb{N}$ is a pointwise isomorphism (Lambek).

(iv) Every natural numbers object $(N, z, s)$ has pointwise inverse maps to and from $\mathbb{N}$ preserving zero and successor, and any other maps satisfying those preservation equations agree with them pointwise.

*Proof.* (i) Let $T_1, T_2$ be terminal, $f := {!_{T_1}} : T_1 \to T_2$ and $g := {!_{T_2}} : T_2 \to T_1$. Then $g \circ f$ and $\mathrm{id}_{T_1}$ are both maps into the terminal object $T_1$, hence both equal ${!_{T_1}}$, so $g \circ f = \mathrm{id}$, and symmetrically $f \circ g = \mathrm{id}$. The components of any other isomorphism are maps into a terminal object and so equal $f$ and $g$.
(ii) With $k_i : E_i \to \mathbf{0}$, define $f(x) := \mathrm{elim}_\mathbf{0}(k_1(x))$ and $g(y) := \mathrm{elim}_\mathbf{0}(k_2(y))$. Each required identity concerns an element $x$ of $E_1$ or $E_2$, and $k_i(x) : \mathbf{0}$ proves it.
(iii) The recursor of $\mathbb{N}$ gives $u$; uniqueness follows by induction on $n$, using congruence of $\sigma$ in the successor step. The inverse of $[0, \mathrm{succ}]$ sends $0$ to $\mathrm{inl}(\star)$ and $n + 1$ to $\mathrm{inr}(n)$; both composites are pointwise the identity, by induction on $\mathbb{N}$ and by case analysis on $\mathbf{1} + \mathbb{N}$.
(iv) Let $\phi : \mathbb{N} \to N$ be the recursor of $\mathbb{N}$ at $(z, s)$ and $\psi : N \to \mathbb{N}$ the universal map of $N$ at $(0, \mathrm{succ})$. Induction on $\mathbb{N}$ gives $\psi \circ \phi = \mathrm{id}$ pointwise. The maps $\phi \circ \psi$ and $\mathrm{id}_N$ both satisfy the recursion equations for $(z, s)$ in $N$, so the uniqueness clause of $N$ gives $\phi \circ \psi = \mathrm{id}$ pointwise. (The Lean declaration `nno_unique_up_to_unique_iso` exposes this pointwise inverse pair $(\phi, \psi)$; zero/successor preservation and pointwise uniqueness of any other preserving maps follow from the same recursion clauses for $N$ and $\mathbb{N}$.) ∎

### 2.5 Pullbacks, type-family comprehension, and the Yoneda lemma

Put $\Omega := U_0$, regarded as an element of $U_1$, with $\mathrm{true} : \mathbf{1} \to \Omega$ the constant map with value $\mathbf{1}$. For $P : B \to \Omega$ write $\{B \mid P\} := \Sigma(b : B).\,P(b)$, and for $\chi : B \to \mathbf{2}$ write $\{B \mid \chi\} := \Sigma(b : B).\,\chi(b) = \mathsf{t}$. The pullback of $f : A \to D$ and $g : B \to D$ is $A \times_D B := \Sigma(a : A).\,\Sigma(b : B).\,f(a) = g(b)$.

**Theorem 2.7**.

(i) Every commuting cone $(u, v, h)$ from $X$ over $f$ and $g$ admits a mediator into $A \times_D B$ whose projections onto $A$ and $B$ recover $u$ and $v$ (so any two such mediators agree pointwise after either projection, though equality of their identity-witness components is not claimed without UIP).

(ii) For $\chi : B \to \mathbf{2}$, the first projection $\{B \mid \chi\} \to B$ is the equality pullback of $\mathsf{t} : \mathbf{1} \to \mathbf{2}$ along $\chi$ (with mediating maps agreeing pointwise on the $B$-projection).

(iii) (Propext-free type-family comprehension) For $P : B \to \Omega$, every $(b, p) : \{B \mid P\}$ satisfies $P(b) \leftrightarrow \mathrm{true}(\star)$; every cone $(u, v)$ with $\Pi(x : X).\,\mathrm{true}(v(x)) \to P(u(x))$ lifts through the first projection $\{B \mid P\} \to B$ with mediators agreeing pointwise on the $B$-projection; and pointwise equivalent predicates $P \leftrightarrow Q$ induce logically equivalent total spaces $\{B \mid P\} \leftrightarrow \{B \mid Q\}$.

(iv) (Yoneda) For a small category $\mathcal{C}$, an object $A$ and a covariant functor $F : \mathcal{C} \to U_0$, natural transformations $\mathcal{C}(A, -) \Rightarrow F$ correspond bijectively, up to pointwise equality of components, to elements of $F(A)$. The contravariant Yoneda embedding $A \mapsto \mathcal{C}(A, -)$ from $\mathcal{C}^{\mathrm{op}}$ to covariant $U_0$-valued functors on $\mathcal{C}$ preserves identities and composition (reversing arrows, sending $f : B \to A$ to $\mathcal{C}(A, -) \Rightarrow \mathcal{C}(B, -)$) and is full and faithful up to pointwise equality of natural transformations.

*Proof.* (i) A cone $(u, v, h)$ from $X$ factors as $x \mapsto (u(x), v(x), h(x))$, and the $A$- and $B$-components of any other mediator agree pointwise with $u$ and $v$ by hypothesis.
(ii) An element $(b, p)$ of $\{B \mid \chi\}$ lies over $b$ with $\chi(b) = \mathsf{t}$, and any cone $(u, v, h)$ with $\chi(u(x)) = \mathsf{t}$ lifts to $x \mapsto (u(x), h(x))$, unique pointwise on the $B$-projection.
(iii) For $(b, p) : \{B \mid P\}$, the maps $\lambda \_.\,\star$ and $\lambda \_.\,p$ witness $P(b) \leftrightarrow \mathbf{1}$. A cone $(u, v)$ with $\mathrm{true}(v(x)) \to P(u(x))$ lifts to $x \mapsto (u(x), p_x(\star))$, and any other lift over $u$ has the same first projection. Pointwise equivalence $P \leftrightarrow Q$ acts fiberwise on second components. (Without propositional extensionality, $P(b) \leftrightarrow \mathbf{1}$ does not yield an identity $P(b) =_{U_0} \mathbf{1}$, so this is a propext-free comprehension substitute rather than a strict topos subobject classifier.)
(iv) Send $\alpha$ to $\alpha_A(\mathrm{id}_A)$ and $x : F(A)$ to $\alpha^x_X(h) := F(h)(x)$. Then $\alpha^x_A(\mathrm{id}_A) = F(\mathrm{id}_A)(x) = x$ by functoriality, and $\alpha^{\alpha_A(\mathrm{id})}_X(h) = F(h)(\alpha_A(\mathrm{id})) = \alpha_X(h \circ \mathrm{id}) = \alpha_X(h)$ by naturality. With $F = \mathcal{C}(B, -)$, sending $f : \mathcal{C}(B, A)$ to $\alpha^f : \mathcal{C}(A, -) \Rightarrow \mathcal{C}(B, -)$ (precomposition with $f$) is the bijection on hom sets, giving fullness and faithfulness; preservation of identities and contravariant composition comes from the unit and associativity laws. ∎

### 2.6 Double negation and forcing on a splitting poset

The double-negation operator $\neg\neg$ satisfies the following closure properties on propositions: it is inflationary ($P \to \neg\neg P$), monotone, idempotent ($\neg\neg\neg\neg P \to \neg\neg P$, a consequence of $\neg\neg\neg P \to \neg P$), and preserves conjunction. It proves double-negated excluded middle $\neg\neg(P + \neg P)$, Peirce's law $\neg\neg(((P \to Q) \to P) \to P)$ and the De Morgan law $\neg(P \times Q) \to \neg\neg(\neg P + \neg Q)$. Each of these is a short $\lambda$-term in $\mathcal{T}$.

**Definition 2.8**. The *splitting poset* $\mathbb{P}$ has three conditions $r$, $\ell$, $\rho$, with order $q \le p$ (read: $q$ extends $p$) defined by a $\mathbf{1}/\mathbf{0}$ lookup table taking value $\mathbf{1}$ when $q = p$ or $p = r$ and $\mathbf{0}$ otherwise. For the atom $G$ put $p \Vdash G$ if and only if $p = \ell$ (again via $\mathbf{1}/\mathbf{0}$), and put $p \Vdash \neg\varphi$ if no $q \le p$ forces $\varphi$.

**Theorem 2.9**.

(i) The order on $\mathbb{P}$ is reflexive and transitive, each order witness type has at most one inhabitant (via $\mathbf{1}$ and $\mathbf{0}$), and $\ell$ and $\rho$ have no common extension.

(ii) Both $p \Vdash G$ and $p \Vdash \neg G$ are downward monotone, and no condition forces both.

(iii) $\ell \Vdash G$ and $\rho \Vdash \neg G$, while $r$ forces neither $G$ nor $\neg G$.

(iv) Every $q \le r$ has an extension forcing $G$ or forcing $\neg G$. Hence $r$ forces $G \vee \neg G$ in the double-negation sense: for every $q \le r$, $\neg\neg\,\Sigma(q' \le q).\,(q' \Vdash G) + (q' \Vdash \neg G)$.

(v) As a category, $\mathbb{P}$ is small with terminal object $r$, and $\mathbb{P}^{\mathrm{op}}$ embeds fully and faithfully into covariant $U_0$-valued functors on $\mathbb{P}$ by Theorem 2.7(iv).

*Proof.* (i) is a finite case analysis, using uniqueness of $\star : \mathbf{1}$ and $\mathrm{elim}_\mathbf{0}$ for proof uniqueness. (ii) The only condition forcing $G$ is $\ell$, and the only $q \le \ell$ is $\ell$; negated forcing is monotone by transitivity, and $p \Vdash G$ together with $p \Vdash \neg G$ applied to $q = p$ gives $\mathbf{0}$. (iii) $\ell \Vdash G$ by definition. The extensions of $\rho$ are $\rho$ alone, which does not force $G$. The root $r$ does not force $G$ since $r \neq \ell$, and it does not force $\neg G$ because its extension $\ell$ forces $G$. (iv) For $q = r$ or $q = \ell$ choose $\ell$; for $q = \rho$ choose $\rho$. The double-negation form follows from $P \to \neg\neg P$. (v) Every condition extends $r$, and order proofs are unique, so $r$ is terminal. ∎

Theorem 2.9(iii) and (iv) together say that $G$ is independent at the root $r$, while excluded middle for $G$ is forced there in the double-negation sense (though $r$ does not Kripke-force $G \vee \neg G$).

## 3. $\omega$-maximality, infinite Cohen forcing, and the continuum

### 3.1 Peano arithmetic and the internal $\omega$-rule

Addition and predecessor on $\mathbb{N}$ are defined by recursion. By induction one proves $0 \ne n + 1$, injectivity of the successor, $n + 0 = n$, $m + (n + 1) = (m + n) + 1$, commutativity and associativity of addition, and decidability of equality, $\Pi(a, b : \mathbb{N}).\,(a = b) + \neg(a = b)$.

**Definition 3.1**. A *formula* is an element of $\mathrm{Form} := U_0$. *Internal truth* (written $\mathrm{True}_{\mathbb{N}}$) is ambient type inhabitation, $\mathrm{True}_{\mathbb{N}}(\varphi) := \varphi$, and *$\omega$-provability* is $\mathrm{Prov}_\omega(\varphi) := \Pi(k : \mathbb{N}).\,\varphi$. A *theory* is a predicate $T : \mathrm{Form} \to U_0$. It is *sound* if $T(\varphi) \to \mathrm{True}_{\mathbb{N}}(\varphi)$ and *semantically complete* (called $\omega$-complete in the formalization) if $\mathrm{True}_{\mathbb{N}}(\varphi) \to T(\varphi)$, for all $\varphi$.

**Theorem 3.2**.

(i) $\mathrm{Prov}_\omega$ satisfies the $\omega$-rule: if $\mathrm{Prov}_\omega(\varphi(n))$ for every $n : \mathbb{N}$, then $\mathrm{Prov}_\omega(\Pi(n : \mathbb{N}).\,\varphi(n))$. It is sound and $\omega$-complete, closed under cut ($\mathrm{Prov}_\omega(\varphi)$ and $\mathrm{Prov}_\omega(\varphi \to \psi)$ give $\mathrm{Prov}_\omega(\psi)$), and consistent: $\neg\mathrm{Prov}_\omega(\mathbf{0})$.

(ii) Every sound theory is contained in $\mathrm{Prov}_\omega$, and no sound theory properly extends $\mathrm{Prov}_\omega$. Any two sound $\omega$-complete theories are pointwise equivalent, and $\mathrm{Prov}_\omega(\varphi) \leftrightarrow \mathrm{True}_{\mathbb{N}}(\varphi)$.

(iii) For all $a, b : \mathbb{N}$, either $\mathrm{Prov}_\omega(a = b)$ or $\mathrm{Prov}_\omega(\neg(a = b))$.

*Proof.* Evaluation at $0 : \mathbb{N}$ gives $\mathrm{Prov}_\omega(\varphi) \to \varphi$, and constant functions give $\varphi \to \mathrm{Prov}_\omega(\varphi)$, so $\mathrm{Prov}_\omega(\varphi) \leftrightarrow \mathrm{True}_{\mathbb{N}}(\varphi)$. Soundness, $\omega$-completeness and consistency follow at once. For the $\omega$-rule, given $h : \Pi n.\,\Pi k.\,\varphi(n)$, the term $\lambda k\,n.\,h(n)(k)$ proves the conclusion, and cut is pointwise application. A sound theory $T$ satisfies $T(\varphi) \to \mathrm{True}_{\mathbb{N}}(\varphi) \to \mathrm{Prov}_\omega(\varphi)$; if a sound $T'$ contains $\mathrm{Prov}_\omega$, then $T'(\varphi) \to \mathrm{True}_{\mathbb{N}}(\varphi) \to \mathrm{Prov}_\omega(\varphi)$, so the extension is not proper. Two sound $\omega$-complete theories are both equivalent to $\mathrm{True}_{\mathbb{N}}$. Part (iii) is decidable equality on $\mathbb{N}$ composed with $\varphi \to \mathrm{Prov}_\omega(\varphi)$. ∎

**Remark 3.3**. In Definition 3.1, formulas are semantic objects (types in $U_0$) rather than Gödel-coded syntax of first-order arithmetic, and $\mathrm{Prov}_\omega(\varphi) := \Pi(k : \mathbb{N}).\,\varphi$ is trivially equivalent to $\mathrm{True}_{\mathbb{N}}(\varphi) = \varphi$ via evaluation at $0$ and constant functions. Thus Theorem 3.2(ii) is a direct consequence of assuming soundness and semantic completeness relative to inhabitation, and contradicts neither Gödel's incompleteness theorems nor Tarski's undefinability theorem.

### 3.2 Infinite binary-prefix forcing, constant predicates, and support escape

**Definition 3.4**. Let $\mathrm{lt} : \mathbb{N} \to \mathbb{N} \to \mathbf{2}$ be defined by recursion: $\mathrm{lt}(a, 0) := \mathsf{f}$, $\mathrm{lt}(0, b + 1) := \mathsf{t}$ and $\mathrm{lt}(a + 1, b + 1) := \mathrm{lt}(a, b)$. Put $a < b := (\mathrm{lt}(a, b) = \mathsf{t})$ and $a \le b := a < b + 1$. By induction, $\neg(n < n)$, $n < n + 1$, $a < b \to a < b + 1$, $a < b \le c \to a < c$, $\le$ is transitive, and $a < b \to \Sigma(d : \mathbb{N}).\,d + (a + 1) = b$.

The *infinite binary-prefix preorder* $2^{<\omega}$ has as conditions the pairs $p = (|p|, s) \in \mathbb{N} \times (\mathbb{N} \to \mathbf{2})$, and we write $p(k) := s(k)$; the condition $p$ represents the finite binary prefix $(p(0), \ldots, p(|p| - 1))$ without quotienting out the unused tail $k \ge |p|$ (since quotients are not assumed). The root is $r_0 := (0, \mathrm{const}_\mathsf{f})$. Extension $q \le p$ means $|p| \le |q|$ and $q(k) = p(k)$ for all $k < |p|$. For $b \in \mathbf{2}$, the one-bit extension $p^{\frown} b$ has length $|p| + 1$, agrees with $p$ at every $k < |p|$, and takes the value $b$ at every $k \ge |p|$.

For predicates $\Phi, \Psi : 2^{<\omega} \to U_0$ define

$$
(\neg\Phi)(p) := \Pi(q \le p).\,\neg\Phi(q), \qquad (\Phi \vee \Psi)(p) := \Phi(p) + \Psi(p),
$$

$$
p \Vdash \Phi := \Pi(q \le p).\,\neg\neg\,\Sigma(r \le q).\,\Phi(r), \qquad \models_\omega \Phi := \Pi(p : 2^{<\omega}).\,p \Vdash \Phi.
$$

For $P : U_0$, let $\underline{P}$ denote the constant predicate with value $P$.

**Theorem 3.5**. Over the infinite binary-prefix preorder $2^{<\omega}$ the following hold.

(i) (Order and atomless splitting) Extension $\le$ is reflexive and transitive. For every $p$ and $b$, $p^{\frown} b \le p$ and $(p^{\frown} b)(|p|) = b$, and $p^{\frown}\mathsf{t}$ and $p^{\frown}\mathsf{f}$ have no common extension.

(ii) (Forcing laws and consistency) If $q \le p$ and $p \Vdash \Phi$, then $q \Vdash \Phi$. For every $p$ and $\Phi$, $p \Vdash (\Phi \vee \neg\Phi)$. Moreover $\neg(\models_\omega \underline{\mathbf{0}})$.

(iii) (Forcing laws for constant predicates) For $P : U_0$ and $p : 2^{<\omega}$, $P \to (\models_\omega \underline{P})$ and $(p \Vdash \underline{P}) \to \neg\neg P$. If $P + \neg P$, then $(p \Vdash \underline{P}) \leftrightarrow (q \Vdash \underline{P})$ for all $p, q \in 2^{<\omega}$.

(iv) (Dense escape from any supplied sequence) For $g : 2^{\mathbb{N}}$ put $D_g(p) := \Sigma(n : \mathbb{N}).\,(n < |p|) \times (p(n) \ne g(n))$. For every $g : 2^{\mathbb{N}}$ and $p \in 2^{<\omega}$ there is $q \le p$ with $D_g(q)$. Consequently $p \Vdash D_g$ for all $p \in 2^{<\omega}$.

*Proof.* (i) Reflexivity uses $|p| < |p| + 1$ and the identity on bits. If $r \le q \le p$, then $|p| \le |r|$ by transitivity of $\le$, and for $k < |p|$ we have $k < |q|$ by $k < |p| \le |q|$, so $r(k) = q(k) = p(k)$. For $p^{\frown} b \le p$, note $|p| < |p| + 1$ gives $|p| \le |p| + 1$, and $\mathrm{lt}(k, |p|) = \mathsf{t}$ for $k < |p|$ selects the old bit. Since $\mathrm{lt}(|p|, |p|) = \mathsf{f}$, the bit of $p^{\frown} b$ at $|p|$ is $b$. If $r \le p^{\frown}\mathsf{t}$ and $r \le p^{\frown}\mathsf{f}$, then $|p| < |p| + 1$ gives $\mathsf{t} = r(|p|) = \mathsf{f}$, which is impossible.

(ii) If $q \le p$ and $r \le q$, then $r \le p$ by (i), so the hypothesis at $r$ applies. For excluded middle, let $q \le p$ and let $k$ refute $\Sigma(r \le q).\,(\Phi \vee \neg\Phi)(r)$. Apply $k$ to $q$, with $q \le q$ and the right disjunct $\Pi(r \le q).\,\neg\Phi(r)$; this disjunct holds because $r \le q$ and $\Phi(r)$ would give $k$ the witness $r$ with the left disjunct. Consistency follows from (iii): $\models_\omega \underline{\mathbf{0}}$ gives $r_0 \Vdash \underline{\mathbf{0}}$, hence $\neg\neg\mathbf{0}$, which applied to the identity of $\mathbf{0}$ yields an element of $\mathbf{0}$.

(iii) Given $h : P$, $p$, $q \le p$ and a refutation $k$, apply $k$ to $q$ with $q \le q$ and $h$. Given $p \Vdash \underline{P}$ and $\neg P$, instantiate at $q = p$; the resulting $\neg\neg\,\Sigma(r \le p).\,P$ is refuted by projecting out the element of $P$. If $P + \neg P$, then $p \Vdash \underline{P}$ gives $P$: in the right case, $\neg P$ contradicts $\neg\neg P$. Upward forcing then gives $q \Vdash \underline{P}$, and the converse is symmetric.

(iv) Put $q := p^{\frown}\,\overline{g(|p|)}$. Then $q \le p$ by (i), $|p| < |q|$, and $q(|p|) = \overline{g(|p|)} \ne g(|p|)$ since negation on $\mathbf{2}$ has no fixed point. For the forcing statement, given $q \le p$, the condition supplied by the first part at $q$ is an $r \le q$ with $D_g(r)$, which refutes any refutation. ∎

**Remark 3.6**. In set theory, Shoenfield's theorem [14] asserts that $\Sigma^1_2$ sentences are absolute across forcing extensions. Theorem 3.5(iii) is only the elementary counterpart for constant predicates $\underline{P}$ that do not depend on the condition (and is not a formalization of Shoenfield's theorem): $P$ implies $\models_\omega \underline{P}$, $p \Vdash \underline{P}$ implies $\neg\neg P$, and for decidable $P$ the forcing relation does not depend on the condition.

Let $I : U_0$ have decidable equality. The *synchronized-prefix multi-index preorder* $\mathcal{M}_I := \mathbb{N} \times (I \to \mathbb{N} \to \mathbf{2})$ has conditions $p = (|p|, s)$, written $p(i, k) := s(i)(k)$, and $q \le p$ means $|p| \le |q|$ and $q(i, k) = p(i, k)$ for all $i : I$ and $k < |p|$. Note that every condition of length $|p|$ fixes the first $|p|$ bits simultaneously across all $i : I$, so $\mathcal{M}_I$ is the length-uniform full-width product $(2^I)^{<\omega}$ rather than the finite-support Cohen forcing $\mathrm{Fn}(I \times \omega, 2)$. For $i_0 : I$ and $b_h, b_o \in \mathbf{2}$, let $p^{\frown}_{i_0}(b_h, b_o)$ have length $|p| + 1$, agree with $p$ at every $k < |p|$, and at $k \ge |p|$ take the value $b_h$ at index $i_0$ and $b_o$ at every index $i \ne i_0$; the case split uses decidable equality on $I$. As in Theorem 3.5(i), $p^{\frown}_{i_0}(b_h, b_o) \le p$ and its bit at $(i_0, |p|)$ is $b_h$. A map $F : \mathcal{M}_I \to \mathbb{N} \to \mathbf{2}$ is *supported on* $J : I \to U_0$ if, whenever $|p_1| = |p_2|$ and $p_1(j, k) = p_2(j, k)$ for all $j$ with $J(j)$ and all $k : \mathbb{N}$, we have $F(p_1, n) = F(p_2, n)$ for all $n : \mathbb{N}$.

**Theorem 3.7** (Multi-index separation and support escape). Let $I : U_0$ have decidable equality.

(i) (Coordinate separation) For $i, j : I$ with $j \ne i$ and any condition $p$, there are $q \le p$ and $n < |q|$ with $q(i, n) \ne q(j, n)$.

(ii) (Fresh-coordinate support escape) Let $J : I \to U_0$, let $F$ be supported on $J$, and let $i_\ast : I$ satisfy $\neg J(i_\ast)$. For every condition $p$ there are $q \le p$ and $n < |q|$ with $q(i_\ast, n) \ne F(q, n)$.

*Proof.* (i) Put $q := p^{\frown}_{i}(\mathsf{t}, \mathsf{f})$ and $n := |p| < |q|$. Then $q(i, n) = \mathsf{t}$, and since $j \ne i$ the decision of $j = i$ falls in the negative case, so $q(j, n) = \mathsf{f}$.

(ii) Put $q_0 := p^{\frown}_{i_\ast}(\mathsf{f}, \mathsf{f})$, $b := \overline{F(q_0, |p|)}$ and $q := p^{\frown}_{i_\ast}(b, \mathsf{f})$. Then $q \le p$ and $|q| = |q_0|$. Let $j$ satisfy $J(j)$. If $j = i_\ast$ then $J(i_\ast)$, contrary to hypothesis, so $j \ne i_\ast$; hence $q(j, k) = q_0(j, k)$ for all $k$, both being $p(j, k)$ for $k < |p|$ and $\mathsf{f}$ otherwise. Support on $J$ gives $F(q, |p|) = F(q_0, |p|)$, while $q(i_\ast, |p|) = b \ne F(q_0, |p|)$. Take $n := |p| < |q|$. ∎

### 3.3 Perfect-set dichotomy and splitting-oracle uncountability

Set $2^{\mathbb{N}} := \mathbb{N} \to \mathbf{2}$. A predicate $S : 2^{\mathbb{N}} \to U_0$ is *countably covered* (called *enumerable* in the formalization; $e$ may also emit points outside $S$) if

$$
\Sigma(e : \mathbb{N} \to 2^{\mathbb{N}}).\,\Pi(p : 2^{\mathbb{N}}).\,S(p) \to \Sigma(n : \mathbb{N}).\,e(n) = p,
$$

and admits a *split copy of $2^{\mathbb{N}}$* (called a *perfect kernel* in the formalization, with no continuity hypothesis on $\iota, \delta$) if

$$
\Sigma(\iota, \delta : 2^{\mathbb{N}} \to 2^{\mathbb{N}}).\,\bigl(\Pi p.\,S(\iota(p))\bigr) \times \bigl(\Pi p.\,\delta(\iota(p)) = p\bigr).
$$

**Theorem 3.8**.

(i) (Cantor diagonalization and exclusivity) For every $f : \mathbb{N} \to 2^{\mathbb{N}}$, the sequence $d(n) := \overline{f(n)(n)}$ differs from every $f(n)$, so there is no surjection $\mathbb{N} \to 2^{\mathbb{N}}$. No $S : 2^{\mathbb{N}} \to U_0$ is both enumerable and has a perfect kernel.

(ii) (Perfect-set dichotomy for all predicates implies excluded middle) If every $S : 2^{\mathbb{N}} \to U_0$ is enumerable or has a perfect kernel, then $\Pi(P : U_0).\,P + \neg P$.

(iii) (Stagewise non-forcing of the dichotomy) For $n : \mathbb{N}$ and $q \in 2^{<\omega}$ let $G_n(q)(x) := (n < |q|) \times (q(n) = \mathsf{t})$. Call $G_n$ *Kripke-enumerable* at $p$ if $G_n(q)$ is enumerable for every $q \le p$, and *Kripke-perfect* at $p$ if $G_n(q)$ has a perfect kernel for every $q \le p$. For every $p \in 2^{<\omega}$, $G_{|p|}(p^{\frown}\mathsf{t})$ has a perfect kernel, $G_{|p|}(p^{\frown}\mathsf{f})$ is enumerable, and the next-bit predicate $G_{|p|}$ is neither Kripke-enumerable nor Kripke-perfect at $p$.

*Proof.* (i) If $f(n) = d$, evaluation at $n$ gives $f(n)(n) = \overline{f(n)(n)}$, and negation on $\mathbf{2}$ has no fixed point. Given a surjection, apply it to $d$. Given an enumeration $e$ of $S$ and a perfect kernel $(\iota, \delta)$, let $w$ be the diagonal of $n \mapsto \delta(e(n))$. Since $S(\iota(w))$, there is $m$ with $e(m) = \iota(w)$, so $\delta(e(m)) = \delta(\iota(w)) = w$, which contradicts the choice of $w$.

(ii) Apply the hypothesis to the constant predicate $S(x) := P$. If $S$ is enumerable by $e$, then every element of $P$ makes $e$ a surjection $\mathbb{N} \to 2^{\mathbb{N}}$, so $\neg P$ by (i). If $(\iota, \delta)$ is a perfect kernel, then $S(\iota(\mathrm{const}_\mathsf{f}))$ is an element of $P$.

(iii) By Theorem 3.5(i), $p^{\frown}\mathsf{t} \le p$ and $p^{\frown}\mathsf{f} \le p$. Every $x$ satisfies $G_{|p|}(p^{\frown}\mathsf{t})(x)$, since $|p| < |p| + 1$ and $(p^{\frown}\mathsf{t})(|p|) = \mathsf{t}$, so $\iota = \delta = \mathrm{id}$ is a perfect kernel. No $x$ satisfies $G_{|p|}(p^{\frown}\mathsf{f})(x)$, since that would give $\mathsf{t} = \mathsf{f}$, so the constant enumeration with value $\mathrm{const}_\mathsf{f}$ is vacuously an enumeration. If $G_{|p|}$ were Kripke-enumerable at $p$, then $G_{|p|}(p^{\frown}\mathsf{t})$ would be enumerable and have a perfect kernel, contrary to (i). If it were Kripke-perfect at $p$, then taking $q = p$ and applying $\iota$ to $\mathrm{const}_\mathsf{f}$ would give $|p| < |p|$, which is false. ∎

**Definition 3.9**. A *decidable prefix predicate* is a map $T : 2^{<\omega} \to \mathbf{2}$, and $p \in T$ means $T(p) = \mathsf{t}$ (neither prefix closure nor tail invariance is assumed on $T$). A *splitting oracle* for $T$ is a pair of maps $L, R : 2^{<\omega} \to 2^{<\omega}$ such that $r_0 \in T$ and, for every $p \in T$, $L(p) \in T$ with $L(p) \le p^{\frown}\mathsf{f}$ and $R(p) \in T$ with $R(p) \le p^{\frown}\mathsf{t}$. (Constructively, $(L, R)$ supplies explicit Skolem witnesses in place of countable choice.) The set of *infinite branches* $[T] : 2^{\mathbb{N}} \to U_0$ asks for arbitrarily long $p \in T$ matching $y$ below $|p|$:

$$
y \in [T] \;:=\; \Pi(m : \mathbb{N}).\,\Sigma(p \in 2^{<\omega}).\,(p \in T) \times (m < |p|) \times \Pi(j < |p|).\,y(j) = p(j).
$$

A predicate $S : 2^{\mathbb{N}} \to U_0$ is *pointwise enumerable* if there is $e : \mathbb{N} \to 2^{\mathbb{N}}$ such that every $y$ with $S(y)$ satisfies $\Sigma(n : \mathbb{N}).\,\Pi(k : \mathbb{N}).\,e(n)(k) = y(k)$.

**Theorem 3.10** (Splitting-oracle uncountability). Let $T : 2^{<\omega} \to \mathbf{2}$ admit a splitting oracle $(L, R)$.

(i) There are explicit maps $\Phi, \Psi : 2^{\mathbb{N}} \to 2^{\mathbb{N}}$ such that $\Phi(x) \in [T]$ and $\Psi(\Phi(x))(k) = x(k)$ for every $x \in 2^{\mathbb{N}}$ and $k \in \mathbb{N}$.

(ii) $[T]$ is not pointwise enumerable.

*Proof.* (i) Define the oracle walk by $w(x, 0) := r_0$ and $w(x, n + 1) := R(w(x, n))$ if $x(n) = \mathsf{t}$, $w(x, n + 1) := L(w(x, n))$ if $x(n) = \mathsf{f}$. By induction on $n$: $w(x, n) \in T$; $w(x, n + 1) \le w(x, n)^{\frown} x(n)$, hence $w(x, n + 1) \le w(x, n)$ and $|w(x, n)| + 1 \le |w(x, n + 1)|$; and so $n \le |w(x, n)|$. Induction on $d$ gives $w(x, d + n) \le w(x, n)$.

Put $\Phi(x)(m) := w(x, m + 1)(m)$. We claim $\Phi(x)(m) = w(x, n)(m)$ whenever $m < |w(x, n)|$. Decide $m < n$. If $m < n$, write $n = d + (m + 1)$, so $w(x, n) \le w(x, m + 1)$, and $m < m + 1 \le |w(x, m + 1)|$ gives agreement at $m$. Otherwise $\mathrm{lt}(m, n) = \mathsf{f}$, so $n < m + 1$; write $m + 1 = d + (n + 1)$. Then $w(x, m + 1) \le w(x, n + 1) \le w(x, n)$, and agreement at $m < |w(x, n)|$ follows. For $m : \mathbb{N}$, the condition $w(x, m + 1) \in T$ has $m < |w(x, m + 1)|$ and agrees with $\Phi(x)$ below its length, so $\Phi(x) \in [T]$.

Applying the claim at $n = j + 1$ and position $|w(x, j)| < |w(x, j + 1)|$, together with $w(x, j + 1) \le w(x, j)^{\frown} x(j)$, gives $\Phi(x)(|w(x, j)|) = x(j)$. Define the decoder state by $u(y, 0) := r_0$ and $u(y, k + 1) := R(u(y, k))$ if $y(|u(y, k)|) = \mathsf{t}$, $u(y, k + 1) := L(u(y, k))$ otherwise, and put $\Psi(y)(k) := y(|u(y, k)|)$. By induction on $k$, using the previous identity at each step, $u(\Phi(x), k) = w(x, k)$. Hence $\Psi(\Phi(x))(k) = \Phi(x)(|w(x, k)|) = x(k)$.

(ii) Let $e$ be a pointwise enumeration of $[T]$. Put $z(k) := \overline{\Psi(e(k))(k)}$ and $y := \Phi(z)$. By (i), $y \in [T]$, so there is $n$ with $e(n)(k) = y(k)$ for all $k$. The decoder reads only values of its argument, so induction on $k$ gives $u(e(n), k) = u(y, k)$, and therefore $\Psi(e(n))(n) = \Psi(y)(n) = z(n) = \overline{\Psi(e(n))(n)}$, which is impossible. The argument uses only pointwise agreement $e(n)(k) = y(k)$ and no equality of functions, so function extensionality is not needed. ∎

## 4. The quaternionic pinch, metric rigidity, and polynomial dynamics

Throughout, $\mathbb{H}$ is the Hamilton quaternion algebra with basis $1, i, j, k$, $i^2 = j^2 = k^2 = ijk = -1$, and coefficients in $\mathbb{Q}$ (extending to $\mathbb{R}$ by polynomial identity and real nonnegativity of sums of squares). For $q = w + xi + yj + zk$ put $\bar q := w - xi - yj - zk$, $\operatorname{Re} q := w$, $\|q\|^2 := w^2 + x^2 + y^2 + z^2$ (the reduced, or squared Euclidean, norm) and $\langle p, q\rangle := \operatorname{Re}(p\bar q)$. A quaternion is *pure* if $\operatorname{Re} q = 0$. The Hurwitz order of integral quaternions in $\mathbb{H}$ contains $P_3 := 1 + i + j$, $P_5 := 2 + i$ and $P_7 := 2 + i + j + k$, of squared norms $3$, $5$ and $7$. Every formal claim in this section is a polynomial identity, or a polynomial inequality on a semialgebraic set, certified over $\mathbb{Q}$: identities are verified by reflective normalization, and inequalities by exhibiting the difference as a sum of squares with nonnegative rational weights and nonnegative products with the inequality hypotheses, modulo the defining equations.

### 4.1 Monotone potential and directed cost

**Proposition 4.1**. Let $\phi_A \ge \phi_B \ge \phi_C$ and $\varepsilon \ge 0$ be rational, and put $e(X, Y) := \phi_X - \phi_Y$. Then $e(A, B) \ge 0$, $e(A, C) = e(A, B) + e(B, C)$ and $e(A, A) = 0$, and $-(1 + \varepsilon) \ge 0$ fails.

*Proof.* Each claim is linear arithmetic; the last fails at every point since $1 + \varepsilon \ge 1$. ∎

The cost $e$ is nonnegative along every chain $A \to B \to C$ and additive under composition. If a step $A \to B$ carries strictly positive cost $1 + \varepsilon$ ($\varepsilon \ge 0$), additivity $e(A, B) + e(B, A) = e(A, A) = 0$ forces $e(B, A) = -(1 + \varepsilon)$, which cannot be nonnegative; thus no nonnegative-cost step inverts it.

### 4.2 The two-sided pinch at dimension four

Identify $\mathbb{C}$ with the commutative subalgebra $\{w + xi \in \mathbb{H}\}$. Octonions are pairs $(a_L, a_R) \in \mathbb{H}^2$ with the Cayley-Dickson product

$$
(a_L, a_R)(b_L, b_R) = \bigl(a_L b_L - \bar b_R a_R,\; b_R a_L + a_R \bar b_L\bigr),
$$

and sedenions are pairs of octonions with the same doubling formula, written as quadruples in $\mathbb{H}^4$. The squared norm on each is the sum of the squared quaternion norms of the components. For $q = w + xi + yj + zk$ put

$$
\lambda(q) := \tfrac{1}{3}\bigl(4w^2 - \|q\|^2\bigr).
$$

**Theorem 4.2** (Two-sided pinch).

(i) (Dimension $4$) For all $a, b, c \in \mathbb{H}$, $\|ab\|^2 = \|a\|^2\|b\|^2$ and $(ab)c = a(bc)$.

(ii) (Dimension $2$) For all $z_1, z_2, z_3 \in \mathbb{C}$, $\operatorname{Re}((z_1 z_2) z_3) = \operatorname{Re}((z_2 z_1) z_3)$.

(iii) (Chirality in dimension $4$) For all $a, b \in \mathbb{H}$, $\operatorname{Re}(ab) = \operatorname{Re}(ba)$ and $\lambda(ab) = \lambda(ba)$. The identities $\operatorname{Re}((ab)c) = \operatorname{Re}((ba)c)$ and $\operatorname{Re}\bigl(\sum_{\sigma \in S_3} \operatorname{sgn}(\sigma)\, (a_{\sigma 1} a_{\sigma 2}) a_{\sigma 3}\bigr) = 0$ fail. For the Hurwitz-order elements $P_3, P_5, P_7$,

$$
\|(P_3 P_5) P_7\|^2 = \|(P_5 P_3) P_7\|^2 = 105,
\qquad
\lambda((P_5 P_3) P_7) - \lambda((P_3 P_5) P_7) = 16.
$$

(iv) (Dimension $8$) Let $A = (i, 0)$, $B = (j, 0)$ and $C = (0, r)$ with $r \in \mathbb{H}$. The associator $(AB)C - A(BC) = (o_L, o_R)$ satisfies $\|o_L\|^2 + \|o_R\|^2 = 4\|r\|^2$, and $o_R$ is not identically zero.

(v) (Dimension $16$) For $X = (k, 0, j, 0)$ and $Y = (0, j, 0, -k)$ in $\mathbb{H}^4$, $\|XY\|^2 - \|X\|^2\|Y\|^2 = -4$. Since $\|X\|^2 = \|Y\|^2 = 2$, this gives $XY = 0$.

*Proof.* (i) Norm multiplicativity is Euler's four-square identity, and associativity is checked on coefficients.
(ii) $\mathbb{C}$ is commutative.
(iii) Write $a = a_0 + \vec a$ and so on. Then $\operatorname{Re}(ab) = a_0 b_0 - \vec a \cdot \vec b$ is symmetric, and $\|ab\|^2 = \|ba\|^2$ by (i), so $\lambda(ab) = \lambda(ba)$. Since $ab - ba = 2\,\vec a \times \vec b$, we get $\operatorname{Re}((ab)c) - \operatorname{Re}((ba)c) = -2\,(\vec a \times \vec b) \cdot \vec c$, which is $-2$ at $(a,b,c) = (i,j,k)$; at the same point the alternating sum has real part $-6$. Next, $P_3P_5 = 1 + 3i + 2j - k$ and $P_5 P_3 = 1 + 3i + 2j + k$, and multiplying by $P_7$ gives real parts $-2$ and $-4$. Both triple products have squared norm $3 \cdot 5 \cdot 7 = 105$ by (i), so the difference of $\lambda$ values is $\tfrac{4}{3}(16 - 4) = 16$.
(iv) $AB = (k, 0)$, $(AB)C = (0, rk)$, $BC = (0, rj)$ and $A(BC) = (0, rji) = (0, -rk)$. So $(o_L, o_R) = (0, 2rk)$ and $\|o_R\|^2 = 4\|r\|^2$; at $r = 1$, $o_R = 2k \ne 0$.
(v) Expanding the doubling formula gives the certified defect $-4$; direct evaluation gives $\|X\|^2 = \|Y\|^2 = 2$, hence $\|XY\|^2 = 0$, and a quaternion vector of squared norm $0$ is zero. ∎

So among the Cayley-Dickson algebras of dimension $2$, $4$, $8$ and $16$, only $\mathbb{H}$ is associative, has multiplicative squared norm and has a three-step real-part trace $\operatorname{Re}((ab)c)$ that depends on the order of its factors.

### 4.3 Metric rigidity

**Theorem 4.3**. Let $g_0, g_1, g_2, g_3 \ge 0$ and $N_g(q) := g_0 w^2 + g_1 x^2 + g_2 y^2 + g_3 z^2$. Suppose $g_0$ is invertible (excluding the trivial zero form) and $N_g$ is multiplicative on the five basis products $1 \cdot 1$, $i \cdot i$, $j \cdot j$, $k \cdot k$ and $i \cdot j = k$, that is,

$$
g_0^2 = g_0, \quad g_1^2 = g_2^2 = g_3^2 = g_0, \quad g_1 g_2 = g_3 .
$$

Then $g_0 = g_1 = g_2 = g_3 = 1$. Consequently the nondegenerate nonnegative diagonal quadratic forms in the Hamilton basis satisfying these five product equations form a single point, with no continuous deformation parameters.

*Proof.* Multiplying $g_0^2 = g_0$ by the inverse of $g_0$ gives $g_0 = 1$. Then $(g_m - 1)(g_m + 1) = g_m^2 - 1 = 0$ for $m = 1, 2, 3$, and $g_m + 1 \ge 1$ since $g_m \ge 0$, so $g_m = 1$. (The Lean export certifies $g_0 = 1$, $(g_m - 1)(g_m + 1) = 0$ and $g_m + 1 \ge 1$, from which $g_m = 1$ follows by cancelling the positive factor $g_m + 1$.) ∎

In the same formal block, the auxiliary linear equation $\tfrac{9}{4}\mu = 3$ is separately checked to have the unique solution $\mu = \tfrac{4}{3}$; this is independent of the diagonal metric equations and is used only as a rational arithmetic constant in Theorem 4.6(ii).

### 4.4 The polynomial Lyapunov identity and its boundaries

Let $q \in \mathbb{H}$, let $\omega$ be pure and $\gamma \ge 0$, and consider the vector field $F(q) := -\gamma q + \omega q$, the potential $V(q) := \|q\|^2$, and its algebraic directional derivative $\dot V := 2\langle q, F(q)\rangle$ (which equals $\tfrac{d}{dt}V(q(t))$ along any differentiable real solution of $\dot q = F(q)$ by the chain rule).

**Theorem 4.4**.

(i) (Unit-quaternion $\mathrm{SU}(2)$ tangency) $\langle q, \omega q\rangle = 0$, so left multiplication by a pure quaternion is tangent to every sphere $\|q\|^2 = \mathrm{const}$.

(ii) (Polynomial Lyapunov identity) $\dot V = -2\gamma\|q\|^2$.

(iii) At the chosen rational rate $\gamma = \tfrac43$, $-\dot V = \tfrac{8}{3}\|q\|^2 \ge 0$, so $V$ contracts. For the separate anti-damped field $F_+(q) := \tfrac43 q + \omega q$, $\dot V_+ = \tfrac{8}{3}\|q\|^2 \ge 0$, and $-\dot V_+ \ge 0$ fails at $q = 1$.

(iv) (Radial Hopf normal form) For $r \in \mathbb{R}$ and $\mu \ge 0$, $4r^2(r^2 - \mu)^2 \ge 0$. This is the dissipation of $W := (r^2 - \mu)^2$ along $\dot r = r(\mu - r^2)$, where $\dot W = -4r^2(r^2 - \mu)^2$; it vanishes at $r = 0$ and on $r^2 = \mu$ (which gives the limit cycle in a planar Hopf system with nonzero angular velocity for $\mu > 0$).

(v) (Linear hyperbolic saddle) For $\dot x = -x$, $\dot y = y$ and $V = x^2 + y^2$, $\dot V = 2(y^2 - x^2)$. Neither $\dot V \le 0$ nor $\dot V \ge 0$ holds on $\mathbb{R}^2$. On the stable branch $y = 0$, $-\dot V = 2x^2 \ge 0$, and on the unstable branch $x = 0$, $\dot V = 2y^2 \ge 0$.

*Proof.* (i) $\langle q, \omega q\rangle = \operatorname{Re}(q\,\bar q\,\bar \omega) = \|q\|^2 \operatorname{Re}\bar\omega = 0$.
(ii) $\dot V = 2\langle q, -\gamma q\rangle + 2\langle q, \omega q\rangle = -2\gamma\|q\|^2$ by (i).
(iii) Substitute $\gamma = \tfrac43$ in (ii), and compute $2\langle q, \tfrac43 q + \omega q\rangle = \tfrac83\|q\|^2$ directly using (i); $-\tfrac83\|q\|^2 \ge 0$ fails at $q = 1$.
(iv) $\dot W = 2(r^2 - \mu)\cdot 2r\dot r = -4r^2(r^2 - \mu)^2$, a negated square.
(v) $\dot V = 2x\dot x + 2y\dot y$. At $(1, 0)$ the value is $-2$ and at $(0, 1)$ it is $2$. ∎

Theorem 4.4 separates three regimes: contraction for $\gamma > 0$, rotation on spheres for $\gamma = 0$, and expansion for the anti-damped field. The radial Hopf normal form and the linear hyperbolic saddle provide two contrasting boundary cases.

### 4.5 Compass shells and auxiliary discrete estimates

Let $A_4$ act on pure quaternions as the rotation group of the tetrahedron, that is, by cyclic permutations of $(x, y, z)$ combined with an even number of sign changes. For $q = w + \vec u$ write $q_g := w + g\vec u$ and define the *compass operator*

$$
C_q(v) := \frac{1}{12}\sum_{g \in A_4} q_g\, v\, \bar q_g \qquad (v \text{ pure}).
$$

**Lemma 4.5**. $C_q(v) = \lambda(q)\,v$ for every pure $v$.

*Proof.* For $q = w + \vec u$, $q v \bar q = (w^2 - |\vec u|^2)v + 2(\vec u \cdot v)\vec u + 2w\,\vec u \times v$. The average of $g\vec u$ over $A_4$ is an $A_4$-fixed vector, hence $0$, and the average of $(g\vec u)(g\vec u)^{\mathsf T}$ is an $A_4$-invariant symmetric matrix of trace $|\vec u|^2$, hence $\tfrac13|\vec u|^2 I$, because the three-dimensional representation of $A_4$ is absolutely irreducible. So $C_q(v) = (w^2 - \tfrac13|\vec u|^2)v = \lambda(q)v$. ∎

**Theorem 4.6** (Compass shells and discrete Dirichlet-energy bounds). Let $p, q \in \mathbb{H}$, $v$ pure, and let $f = (f_1, f_2, f_3, f_4)$ be a function on the vertices of $K_4$ with $\sum f_i = 0$ and $\sum f_i^2 = 1$. Write the Dirichlet energy on $K_4$ as $\mathcal{E}_{K_4}(f) := \sum_{a < b}(f_a - f_b)^2$.

(i) $C_p C_q = C_q C_p$. If $q^{(0)}, \ldots, q^{(3)}$ are the four cyclic permutations of the coordinates $(w, x, y, z)$ of $q$, then $\sum_m \lambda(q^{(m)}) = 0$ and $\sum_m C_{q^{(m)}}(v) = 0$.

(ii) If $\|q\|^2 = 1$, then $-\tfrac13 \le \lambda(q) \le 1$. For the non-unit pure quaternion $q = i + j + k$ (which has $\|q\|^2 = 3$ and $\lambda(q) = -1$), the normalized gap $1 - \lambda(q)/\|q\|^2 = 1 - \lambda(q)/3$ equals $\tfrac43$ (equivalently $1 - \lambda(q/\|q\|) = \tfrac43$), and $\tfrac94 \cdot \tfrac43 = 3$.

(iii) $\mathcal{E}_{K_4}(f) = 4$. Hence $\beta\,\mathcal{E}_{K_4}(f) \ge 9$ for every $\beta \ge \tfrac94$, while $2\,\mathcal{E}_{K_4}(f) - 9 \ge 0$ fails.

(iv) For $c \ge 0$, $c(a^2 + b^2) \pm 2cab \ge 0$.

(v) On the cube $Q_3$, every function $f$ with zero mean satisfies $\mathcal{E}_{Q_3}(f) \ge 2\|f\|^2$, where $\|f\|^2 := \sum_{u \in Q_3} f(u)^2$ and $\mathcal{E}_{Q_3}(f)$ sums $(f(u) - f(u'))^2$ over the $12$ edges.

(vi) If $\kappa, d \ge 0$, $\mu = \kappa + d$ and $\beta\kappa = 3 + d'$ with $\beta, d' \ge 0$, then $\mu^2 - \kappa\mu = \mu(\mu - \kappa)$, $\mu \ge \kappa$ and $\beta\mu \ge 3$. The specified $2$-skeleton of the prism over $K_4$, with $8$ vertices, $16$ edges and $14 = 8 + 6$ two-cells, has Euler characteristic $8 - 16 + 14 = 6$.

(vii) For $v_A, v_B, \beta, w \ge 0$,

$$
(v_A + v_B)^3 - \bigl(v_A^3 + v_B^3 + \beta(v_A + v_B)^2 w\bigr) = 3v_Av_B(v_A + v_B) - \beta(v_A + v_B)^2 w,
$$

which at $v_A = v_B = V$ equals $2V^2(3V - 2\beta w)$.

*Proof.* (i) By Lemma 4.5 each $C_q$ is a scalar. The sum of $4w^2$ over the four cyclic permutations is $4\|q\|^2$, which cancels $4\|q\|^2$.
(ii) $\lambda(q) = \tfrac13(4w^2 - 1)$ with $0 \le w^2 \le 1$; for $q = i + j + k$, $\|q\|^2 = 3$ and $\lambda(q) = -1$, so $1 - \lambda(q)/\|q\|^2 = 1 + \tfrac13 = \tfrac43$.
(iii) $\sum_{a<b}(f_a - f_b)^2 = 4\sum f_a^2 - (\sum f_a)^2 = 4$.
(iv) The left side is $c(a \pm b)^2$.
(v) Expand $f = \sum_{\emptyset \ne S \subseteq \{1,2,3\}} c_S \chi_S$ in the seven nonconstant Walsh characters (which form a basis of the $7$-dimensional zero-mean subspace on $Q_3$; the Lean certificate verifies the polynomial SOS identity directly in the seven Walsh coordinates $c_S$). Then $\|f\|^2 = 8\sum c_S^2$ and $\mathcal{E}_{Q_3}(f) = 16\sum |S|\,c_S^2$, so $\mathcal{E}_{Q_3}(f) - 2\|f\|^2 = 16\sum(|S| - 1)c_S^2 \ge 0$.
(vi) $\beta\mu - 3 = \beta d + d' \ge 0$; the rest is arithmetic.
(vii) $(v_A + v_B)^3 - v_A^3 - v_B^3 = 3v_Av_B(v_A + v_B)$. ∎

Items (iii) and (v) establish the exact discrete Dirichlet-energy spectral gaps $4$ on $K_4$ and $2$ on $Q_3$ (with $\beta = \tfrac94$ being the threshold at which $\beta\,\mathcal{E}_{K_4}(f)$ reaches the target $9$). Item (vi) checks scalar monotonicity ($\beta\mu \ge 3$ given $\mu \ge \kappa$ and $\beta\kappa \ge 3$) together with the $2$-skeleton Euler count; no discrete curvature operator or Riemannian Lichnerowicz theorem [10] is formalized here.

For $v_A, v_B, w > 0$ the bridge term of Theorem 4.6(vii) is $B_\beta := 3v_Av_B(v_A + v_B) - \beta(v_A + v_B)^2 w$. It is nonpositive exactly when $\beta \ge \beta_\ast$, where

$$
\beta_\ast(v_A, v_B, w) := \frac{3v_Av_B}{(v_A + v_B)\,w}.
$$

We say that the pair *fuses* at $\beta$ if $\beta \ge \beta_\ast$ and *splits* otherwise.

**Theorem 4.7** (Algebraic fusion thresholds).

(i) Let $d \ge g \ge 0$ and $x, y \in \mathbb{R}$, and put $\mathcal{V} := d(x^2 + y^2) + 2gxy$ and $\mathcal{X} := (dx + gy)(dy + gx)$. Then $(d + g)\mathcal{V} - 2\mathcal{X} = d(d - g)(x - y)^2 \ge 0$, and the left side vanishes identically when $g = d$.

(ii) (Designated $T_7/T_5$ input pair) For the stipulated rational inputs $x = \tfrac37$, $y = \tfrac1{15}$, $v_A = 3x^2 + xy$, $v_B = 3y^2 + xy$ and $w = xy$, we have $\beta_\ast = \tfrac{2343}{571} < 5$, so the pair fuses at $\beta = 5$.

(iii) (Symmetric input pair) At $v_A = v_B = 4$ and $w = 1$, $\beta_\ast = \tfrac{3 \cdot 4 \cdot 4}{(4 + 4) \cdot 1} = 6$. At $\beta = 5$, $B_5 = 8^3 - (4^3 + 4^3 + 5 \cdot 8^2) = 64 > 0$, so the pair splits.

*Proof.* (i) Expanding, the left side is $d(d - g)x^2 + d(d - g)y^2 - 2d(d - g)xy = d(d - g)(x - y)^2$, and $d(d - g) \ge 0$. (ii) The equation $571 \cdot 3v_Av_B = 2343\,(v_A + v_B)w$ is an identity of rational numbers, and $5 \cdot 571 = 2855 > 2343$. (iii) $\beta_\ast = 3 \cdot 16 / 8 = 6$, and $B_5 = 3 \cdot 16 \cdot 8 - 5 \cdot 64 = 64$. ∎

**Theorem 4.8** (An RVW-inspired scalar recurrence at $q = 163$). Let $s_G, d_G, d_H \ge 0$, $B := s_G + d_G$ and $s_H := B^2 - d_H$.

(i) Put $s(q) := 10/q$, where $10 = 2(2(1 + 1) + 1)$. Then $s(q) \le \tfrac1{16}$ for $q \ge 160$.

(ii) At $q = 163$ (the least prime $\ge 160$), $\tfrac{10}{163} \le \tfrac1{16}$ and $\bigl(\tfrac{10}{163}\bigr)^2 \le \tfrac14$; the quadratic map $s \mapsto 4s^2$ fixes $\tfrac14$.

(iii) $4B^2 - 2(s_G^2 + s_H) \ge 0$.

(iv) For the stipulated value $\mu := 1 - \tfrac12 = \tfrac12$, the threshold inequality $\beta\mu \ge 3$ holds for every $\beta \ge 6$ and fails at $\beta = 5$.

*Proof.* (i), (ii) and (iv) are rational arithmetic. For (iii), $4B^2 - 2s_G^2 - 2s_H = 2B^2 - 2s_G^2 + 2d_H = 2d_G^2 + 4s_Gd_G + 2d_H \ge 0$. ∎

Theorem 4.8 certifies only these rational scalar inequalities, inspired by the zig-zag expander recurrence of Reingold, Vadhan and Wigderson [13]; no graph sequence, adjacency operator or spectral limit is constructed here.

## 5. Stratified universe tower and the Fundamental Theorem of N

### 5.1 Stages and reflection

**Definition 5.1**. A *stratified development* is a finite sequence of stages indexed by $s \in \{0, 1, \ldots, 7\}$. Each stage is a list of definitions and theorems in $\mathcal{T}$ (ordinary lemmas within a stage may be invoked freely at that stage). An explicit *cross-stage reflection* imports a theorem proved at stage $s$ into stage $t$ as a hypothesis-free declaration, and is permitted only when $s < t$. The universe rules are $U_{k} : U_{k+1}$ and $U_{k} \subseteq U_{k+1}$.

Each algebraic statement of Section 4 is a proposition about polynomials with rational coefficients. We lift it into $U_0$ as a type whose elements are its proofs (via `NPropLift` in the Lean export), so these statements can be collected into $\Sigma$-types and reflected like any other theorem.

**Proposition 5.2** (Metatheoretic universe and reflection discipline).

(i) For every $k$, the judgment $U_{k} : U_{k}$ is not derivable in $\mathcal{T}$.

(ii) No stage issues a cross-stage reflection of a theorem of its own stage.

*Proof.* (i) By universe inversion (together with the fact that distinct universe levels are not definitionally equal under conversion), every derivable judgment $U_{j} : U_{k}$ has $j < k$: the universe rule gives $k = j + 1$, and cumulativity only raises $k$. (ii) Explicit reflection from $s$ to $t$ requires $s < t$, and $<$ is irreflexive. ∎

Proposition 5.2 is a pen-and-paper metatheoretic property of the typing and staging rules (exercised in `nc` by concrete negative probes rejecting $U_{k} : U_{k}$ and same-stage `reflect` commands). By Girard's paradox [4], a single universe containing itself would make $\mathbf{0}$ inhabited, and same-stage reflection mirrors the self-reference constrained by Löb's theorem [11]; the universe rule excludes Girard self-typing, and the strict staging discipline prevents same-stage reflection. Since $U_{k} : U_{k+1}$ applies at every $k$, the ambient universe schema has no top stage; the concrete development below uses stages $0$ to $7$, the closed universes $U_0$ to $U_5$, and, in Section 6, universe-polymorphic declarations at the levels $U_{u}$, $U_{u+1}$ and $U_{u+2}$ for an arbitrary level variable $u$. At every such level the polymorphic probes reject $U_{u} : U_{u}$ and the typing $\mathcal{N}_u : U_{u}$ of Definition 6.4.

**Theorem 5.3** (The tower).

(i) (Stage $0$) Theorem 2.2, all of Section 3 and all of Section 4 are proved at stage $0$, together with $U_0 : U_1$, $U_1 : U_2$ and $U_0 : U_2$.

(ii) (Stage $1$) Theorems 2.6(i), (iii), 2.7 and 2.9 are proved at stage $1$, with the surjectivity versions of Theorem 2.2(i) and (ii) (`lawvere_fixed_point` and `cantor_no_surjection`) reflected across $0 < 1$. Also $U_2 : U_3$, and $(U_0, U_1, U_2)$ is an element of $U_1 \times U_2 \times U_3$, a type in $U_4$. Eighteen statements from Proposition 4.1 and Theorems 4.6, 4.7 and 4.8 (grouped across five stage-$0$ blocks of sizes $3, 4, 4, 3, 4$) form a conjunction $S_0 : U_0$, and the record $R_1 := \Sigma(B : U_1).\,S_0 \times \Pi(A : U_0).\,(A \to A)$ in $U_2$ is inhabited by $(U_0, s_0, \lambda A\,a.\,a)$, where $s_0$ is the tuple of their proofs. One declaration from each of those five blocks is explicitly reflected across $0 < 1$.

(iii) (Stages $2$ and $3$) Stage $2$ issues two explicit cross-stage reflections across $1 < 2$, of $R_1$ and of the stage-$1$ reflection binding of the fifth block (`stage2_ref_rvw`), and constructs an inhabited record $R_2$ in $U_3$ wrapping $R_1$; stage $3$ issues an explicit cross-stage reflection of $R_2$ across $2 < 3$ and constructs an inhabited record $R_3$ in $U_4$ wrapping $R_2$.

(iv) (Stage $4$) Twenty-four declarations of stages $0$, $1$ and $3$ are explicitly reflected across $0 < 4$, $1 < 4$ and $3 < 4$. Theorem 2.4, Theorem 2.6(ii) and (iv), and Proposition 5.4 below are proved at this stage.

(v) (Stages $5$, $6$ and $7$) Stage $5$ reflects the compass-shell commutation of Theorem 4.6(i) across $0 < 5$ and proves Theorem 6.2. Stage $6$ reflects Theorem 5.5 across $4 < 6$ and five certificates of Theorem 6.2 across $5 < 6$, and proves Theorems 6.5 and 6.7. Stage $7$ reflects Theorem 6.7 across $6 < 7$ and proves Theorem 6.8. In total the development issues $2 + 5 + 2 + 1 + 24 + 1 + 6 + 1 = 42$ explicit cross-stage reflections: $2 + 5$ at stage $1$, $2$ at stage $2$, $1$ at stage $3$, $24$ at stage $4$, $1$ at stage $5$, $6$ at stage $6$ and $1$ at stage $7$.

*Proof.* Each item is the construction it describes; every explicit reflection satisfies $s < t$, so Definition 5.1 admits it. ∎

**Proposition 5.4** (Two internal base-stage refutations). At stage $4$, for the base-stage types $\mathbf{1}, \mathbf{0}, \mathbf{2} : U_0$, we have $\neg(\mathbf{1} \to \mathbf{0})$ and $\neg(\mathbf{1} \to \mathsf{t} = \mathsf{f})$.

*Proof.* Apply a map $\mathbf{1} \to \mathbf{0}$ to $\star$. For the second, transport $\star : \mathbf{1}$ along $\mathsf{t} = \mathsf{f}$ in the family that sends $\mathsf{t}$ to $\mathbf{1}$ and $\mathsf{f}$ to $\mathbf{0}$. ∎

These are internal inhabitation refutations, not a metatheoretic consistency proof of $\mathcal{T}$ (for any effective consistent theory strong enough for arithmetic, Gödel's second incompleteness theorem rules out an internal consistency proof).

### 5.2 The Fundamental Theorem of N

Let $\mathsf{Pinch} : U_0$ be the conjunction of five polynomial certificates from Section 4: norm multiplicativity in $\mathbb{H}$ (Theorem 4.2(i)), the compass shift $16$ of the Hurwitz triple product (Theorem 4.2(iii)), the sedenion defect $-4$ (Theorem 4.2(v)), the octonion associator identity (Theorem 4.2(iv)) and the polynomial Lyapunov identity (Theorem 4.4(ii)). Let $\mathsf{Doll} := U_4 \times U_3 \times U_2 \times U_1$, a type in $U_5$.

**Theorem 5.5** (The Fundamental Theorem of N). In $U_5$ the type

$$
\mathsf{Pinch} \;\times\; \bigl(\Pi(P : U_0).\,\neg\neg(P + \neg P)\bigr) \;\times\; \mathsf{Doll}
$$

has an explicit inhabitant in $\mathcal{T}$, constructed without axioms.

*Proof.* The first component is the tuple of five proofs from Theorems 4.2 and 4.4, lifted to $U_0$ and reflected across $0 < 4$. The second is Theorem 2.4(iv). The third is $(U_3, U_2, U_1, U_0)$, which inhabits $\mathsf{Doll}$ because $U_{k} : U_{k+1}$. ∎

By the metatheoretic Proposition 5.2 at $k = 4$ and stage $4$, $U_4 : U_4$ is not derivable and Theorem 5.5 cannot be cross-stage reflected within stage $4$ (both prohibitions are exercised by negative probes in `nc`). It is reflected upward instead, across $4 < 6$, into the stage-$6$ core of Theorem 6.7. The properties summarized in the abstract refer to the following results: object-level uniqueness to Theorems 2.6 and 3.2, diagonal metric rigidity to Theorem 4.3, internal base-stage refutations to Proposition 5.4, Chu carrier involution and double-negated excluded middle to Theorem 2.4, and the metatheoretic extendability and staging discipline to Proposition 5.2.

## 6. The constructive ceiling

This section proves the three stages above Theorem 5.5. Stage $5$ establishes the algebraic ceiling of $\mathbb{H}$: the polynomial identities that bound its noncommutativity at degree $4$ and the quadratic, conjugation and flow structure carried by its commutator. Stage $6$ lifts the polarized Chu spaces of Section 2 to every universe level, with a universe lift that commutes strictly with duality, and packages the certificate of Theorem 5.5 with the algebraic ceiling. Stage $7$ proves the Constructive Ceiling Theorem. Every theorem and claim of this section is machine-checked; in Section 6.2, Theorem 6.5(i)–(v) are checked universe-polymorphically in a level variable $u$, and Theorem 6.5(vi)–(viii) at the base level $u = 0$.

### 6.1 The quaternionic algebraic ceiling

**Definition 6.1**. For $q = w + xi + yj + zk = w + \vec q \in \mathbb{H}$ put

$$
\tau(q) := w^2, \qquad \sigma(q) := x^2 + y^2 + z^2, \qquad \mathrm{ds}^2(q) := \tau(q) - \sigma(q), \qquad \Delta(q) := 4\|q\|^2 - (2\operatorname{Re} q)^2 .
$$

The *compass discriminant* $\Delta(q)$ is the negated discriminant of the reduced characteristic polynomial $t^2 - 2(\operatorname{Re} q)\,t + \|q\|^2$ of $q$, and $\mathrm{ds}^2$ is the quadratic form of signature $(1, 3)$ on the coordinates of $q$. Put $\mathrm{spin}(a, b) := a b \bar a$, and let

$$
s_3(a, b, c) := abc - acb + bca - bac + cab - cba,
$$

$$
s_4(a, b, c, d) := a\,s_3(b, c, d) - b\,s_3(a, c, d) + c\,s_3(a, b, d) - d\,s_3(a, b, c),
$$

the standard polynomials $s_n = \sum_{\pi \in S_n} \operatorname{sgn}(\pi)\, x_{\pi 1} \cdots x_{\pi n}$ of degrees $3$ and $4$ (the second written as its expansion along the first factor). Finally put $\omega_\mathbb{H} := \tfrac12(1 + i + j + k)$, a unit of the Hurwitz order.

**Theorem 6.2** (Quaternionic ceiling). For all $a, b, c, d, p, q \in \mathbb{H}$ and all pure $u, w \in \mathbb{H}$:

(i) (Hurwitz unit) $\|\omega_\mathbb{H}\|^2 = 1$ and $\omega_\mathbb{H}^2 = \omega_\mathbb{H} - 1$.

(ii) ($1 + 3$ split and discriminant bridges) $\|q\|^2 = \tau(q) + \sigma(q)$, $\mathrm{ds}^2(q) = \|q\|^2 - \tfrac12\Delta(q)$, $\Delta(q) = 4\sigma(q)$, $\Delta(q) = 3\bigl(\|q\|^2 - \lambda(q)\bigr)$ with $\lambda$ the compass eigenvalue of Section 4, and $\Delta(q) \ge 0$.

(iii) (Commutator curvature) $\|uw - wu\|^2 = \Delta(uw)$.

(iv) (Degree-$4$ ceiling) $s_4(a, b, c, d) = 0$, while $\|ij - ji\|^2 = 4$ and $\operatorname{Re} s_3(i, j, k) = -6$. In particular neither $ab = ba$ nor $\operatorname{Re} s_3(a, b, c) = 0$ holds identically.

(v) (Self-distributivity of spin conjugation) $\mathrm{spin}(\mathrm{spin}(a, b), \mathrm{spin}(a, c)) = \|a\|^4\,\mathrm{spin}(a, \mathrm{spin}(b, c))$.

(vi) (Hopf phase fiber) Let $z_p := \operatorname{Re} p + x_p\, i \in \mathbb{C}$, where $x_p$ is the $i$-coordinate of $p$. Then $\mathrm{spin}(q z_p, i) = \|z_p\|^2\,\mathrm{spin}(q, i)$.

(vii) (Lyapunov sink) For $F(q) := -\tfrac43 q + (uq - qu)$ and $\dot V := 2\langle q, F(q)\rangle$, the exact dissipation identity $\dot V = -\tfrac83\|q\|^2$ holds, and $-\dot V \ge 0$.

*Proof.* (i) $\|\omega_\mathbb{H}\|^2 = 4 \cdot \tfrac14 = 1$. Since $(i + j + k)^2 = -3$, $\omega_\mathbb{H}^2 = \tfrac14\bigl(1 + 2(i + j + k) - 3\bigr) = -\tfrac12 + \tfrac12(i + j + k) = \omega_\mathbb{H} - 1$.
(ii) The first identity is the definition of $\|q\|^2$. Then $\Delta(q) = 4(w^2 + \sigma(q)) - 4w^2 = 4\sigma(q)$, a sum of squares with weight $4$, and $\|q\|^2 - \tfrac12\Delta(q) = w^2 + \sigma(q) - 2\sigma(q) = \mathrm{ds}^2(q)$. With $\lambda(q) = \tfrac13(4w^2 - \|q\|^2)$, $3(\|q\|^2 - \lambda(q)) = 4\|q\|^2 - 4w^2 = \Delta(q)$.
(iii) For pure $u, w$, $uw = -u \cdot w + u \times w$ and $wu = -u \cdot w - u \times w$, so $uw - wu = 2\,u \times w$ and $\|uw - wu\|^2 = 4\|u \times w\|^2$. By (ii), $\Delta(uw) = 4\sigma(uw) = 4\|u \times w\|^2$.
(iv) The identity $s_4 = 0$ is a polynomial identity in the sixteen coordinates of $a, b, c, d$, certified by reflective normalization. Conceptually, write $\mathbb{H}_\mathbb{Q}$ for the rational quaternion algebra $\mathbb{H}$ of this paper; then $\mathbb{H}_\mathbb{Q} \otimes_\mathbb{Q} \mathbb{C} \cong M_2(\mathbb{C})$, and $s_4$ vanishes on $M_2(\mathbb{C})$ by the Amitsur-Levitzki theorem [1]; since $\mathbb{H}_\mathbb{Q}$ embeds as a subring of $M_2(\mathbb{C})$, $s_4$ vanishes on $\mathbb{H}_\mathbb{Q}$. At $(a, b, c) = (i, j, k)$ every one of the six terms of $s_3$ equals $-1$, so $\operatorname{Re} s_3(i, j, k) = -6$, and $ij - ji = 2k$ has squared norm $4$. Both values are exact Lean-checked theorems (`hq_s3_ijk_exact` and `hq_comm_ij_nonzero`), in addition to the `nc` tear probes that reject the identities $\operatorname{Re} s_3 = 0$ and $ab = ba$.
(v) Since $a\bar a = \|a\|^2$ is real and central and $\overline{ab\bar a} = a\bar b\bar a$,

$$
(ab\bar a)(ac\bar a)(a\bar b\bar a) = \|a\|^4\, a\,(bc\bar b)\,\bar a .
$$

(vi) $z_p$ lies in $\mathbb{C}$ and so commutes with $i$, hence $(q z_p)\, i\, \overline{q z_p} = q\, i\, z_p \bar z_p\, \bar q = \|z_p\|^2\, q i \bar q$.
(vii) By Theorem 4.4(i), $\langle q, uq\rangle = 0$, and $\langle q, qu\rangle = \operatorname{Re}(q\bar u\bar q) = \|q\|^2 \operatorname{Re}\bar u = 0$. Hence $\dot V = 2\langle q, -\tfrac43 q\rangle = -\tfrac83\|q\|^2$, which the formal development certifies as an exact polynomial identity, and $-\dot V = \tfrac83\|q\|^2$ is certified as a sum of squares with nonnegative rational weights. ∎

**Remark 6.3**. Item (iv) places the noncommutativity of $\mathbb{H}$ exactly. The commutator ($n = 2$) and the alternating sum $s_3$ do not vanish identically: each is exercised by an `nc` tear probe (the latter already at stage $0$, the former at stage $5$), and at stage $5$ each is backed by an exact Lean-checked witness value, $\|ij - ji\|^2 = 4$ and $\operatorname{Re} s_3(i, j, k) = -6$. By contrast $s_4$ vanishes identically. Since $\mathbb{H}_\mathbb{Q} \otimes_\mathbb{Q} \mathbb{C} \cong M_2(\mathbb{C})$ and $M_2(\mathbb{C})$ satisfies no polynomial identity of degree less than $4$ [1], degree $4$ is the minimal degree of a polynomial identity of $\mathbb{H}$; this minimality is classical and is not part of the formal development. Item (iii) shows that the commutator of two pure quaternions measures the compass discriminant of their product, which by (ii) is four times its spatial norm and links the Euclidean form $\tau + \sigma$ to the signed form $\tau - \sigma$. On unit quaternions, item (v) is the left self-distributive law $x \triangleright (y \triangleright z) = (x \triangleright y) \triangleright (x \triangleright z)$ for $x \triangleright y := \mathrm{spin}(x, y)$, the law of the LD-systems studied by Laver [8], and item (vi) says that the Hopf map $h(q) := q i \bar q$, from $S^3$ to the unit pure quaternions $S^2$ [6], is constant along each circle $q \cdot S^1$ with $S^1 := \{z \in \mathbb{C} : \|z\|^2 = 1\}$. Item (vii) extends Theorem 4.4(iii) to the flow perturbed by the inner derivation $q \mapsto uq - qu$, which is tangent to every sphere $\|q\|^2 = \mathrm{const}$, so the dissipation rate $-\tfrac83\|q\|^2$ is the same exact value as for the unperturbed flow. Item (i) concerns the unit $\omega_\mathbb{H}$ of the Hurwitz order, one of its $24$ units, which form the vertices of the $24$-cell; the formal development certifies its norm and the identity $\omega_\mathbb{H}^2 = \omega_\mathbb{H} - 1$, which exhibits $\omega_\mathbb{H}$ as a root of the monic integer polynomial $t^2 - t + 1$ (hence integral, and a primitive sixth root of unity), and stage $5$ also reflects the compass-shell commutation of Theorem 4.6(i) across $0 < 5$.

### 6.2 The all-universe polarized algebra

**Definition 6.4**. For a universe level $u$ let

$$
\mathcal{N}_u := \Sigma(P : U_{u}).\,\Sigma(N : U_{u}).\,(P \to N \to \mathbf{0}),
$$

a type in $U_{u+1}$; thus $\mathcal{N}_0 = \mathrm{Chu}(\mathbf{0})$. For $X : \mathcal{N}_u$ write $X^+$, $X^-$ and $\langle\cdot,\cdot\rangle_X$ as in Definition 2.3, and let $\mathrm{Hom}_u(X, Y) : U_{u}$ be the type of morphisms $(f, b)$ of Definition 2.3. The *polarized algebra* at level $u$ is the full type $\mathcal{N}_u$ equipped with the core operations

$$
\begin{aligned}
\top &:= (\mathbf{1}, \mathbf{0}, \lambda \_\,e.\,e), \qquad \bot := (\mathbf{0}, \mathbf{1}, \lambda e\,\_.\,e) \quad \text{in } \mathcal{N}_0, \\
  X \otimes Y &:= \bigl(X^+ \times Y^+,\; X^- + Y^-,\; \langle (p, p'), \mathrm{inl}\,r\rangle := \langle p, r\rangle_X,\; \langle (p, p'), \mathrm{inr}\,r'\rangle := \langle p', r'\rangle_Y\bigr), \\
  {\uparrow} X &:= \bigl(U_{u} \times X^+,\; U_{u} \times X^-,\; \lambda (A, p)\,(B, r).\,\langle p, r\rangle_X\bigr) \quad \text{in } \mathcal{N}_{u+1},
\end{aligned}
$$

the *duality* $X^\perp := (X^-, X^+, \lambda r\,p.\,\langle p, r\rangle_X)$, the derived sum $X \oplus Y := (X^\perp \otimes Y^\perp)^\perp$, the identities $\mathrm{id}_X := (\lambda p.\,p, \lambda r.\,r)$ and the composition of morphisms (Theorem 6.5(ii)). These operations act on all of $\mathcal{N}_u$; no claim is made that every object is generated from $\top$ and $\bot$ by them. The lift $\uparrow$ multiplies both carriers by $U_{u}$, so it does not preserve their cardinality and needs no primitive universe-lifting type former. The *constructive spectrum* consists of the objects

$$
\begin{gathered}
\mathsf{N}_2 := \top \oplus \top, \quad \mathsf{N}_\omega := (\mathbb{N}, \mathbf{0}, \lambda \_\,e.\,e), \quad \mathsf{N}_{\mathfrak c} := (2^{\mathbb{N}}, \mathbf{0}, \lambda \_\,e.\,e) \quad \text{in } \mathcal{N}_0, \\
\mathsf{N}_{U_{u}} := \bigl(U_{u}, \neg U_{u}, \lambda A\,n.\,n(A)\bigr) \quad \text{in } \mathcal{N}_{u+1},
\end{gathered}
$$

where $\mathsf{N}_2$ has positive carrier $\mathbf{1} + \mathbf{1}$ and negative carrier $\mathbf{0} \times \mathbf{0}$.

**Theorem 6.5** (All-universe polarized algebra). For every universe level $u$ and all $W, X, Y, Z : \mathcal{N}_u$:

(i) (Carrier involution and sum carriers) $(X^{\perp\perp})^+ = X^+$ and $(X^{\perp\perp})^- = X^-$ hold definitionally, and so do $(X \oplus Y)^+ = X^+ + Y^+$ and $(X \oplus Y)^- = X^- \times Y^-$.

(ii) (Category laws) There are identities $\mathrm{id}_X : \mathrm{Hom}_u(X, X)$ and a composition $\mathrm{Hom}_u(X, Y) \to \mathrm{Hom}_u(Y, Z) \to \mathrm{Hom}_u(X, Z)$ sending $(f, b)$ and $(g, c)$ to $(g \circ f, b \circ c)$. For all $k : \mathrm{Hom}_u(W, X)$, $m : \mathrm{Hom}_u(X, Y)$ and $n : \mathrm{Hom}_u(Y, Z)$, the forward and backward maps of $m \circ \mathrm{id}_X$ and $\mathrm{id}_Y \circ m$ agree pointwise with those of $m$, and those of $(n \circ m) \circ k$ agree pointwise with those of $n \circ (m \circ k)$, by reflexivity.

(iii) (Functoriality on morphisms) Every $m = (f, b) : \mathrm{Hom}_u(X, Y)$ yields $m^\perp := (b, f) : \mathrm{Hom}_u(Y^\perp, X^\perp)$ and ${\uparrow} m : \mathrm{Hom}_{u+1}({\uparrow} X, {\uparrow} Y)$ with forward map $(A, p) \mapsto (A, f(p))$ and backward map $(A, r) \mapsto (A, b(r))$.

(iv) (Strict elevator commutation) ${\uparrow}(X^\perp) = ({\uparrow} X)^\perp$ in $\mathcal{N}_{u+1}$, by reflexivity.

(v) (Dual transport) Every morphism $(f, b) : \mathrm{Hom}_u(X, Y)$ transports witnesses forward, $X^+ \to Y^+$, and refutations backward, $Y^- \to X^-$.

At the base level $u = 0$:

(vi) (Duality of the generators and universal maps) $\top^\perp = \bot$ in $\mathcal{N}_0$, by reflexivity. For every $X : \mathcal{N}_0$ there are morphisms $X \to \top$ and $\bot \to X$.

(vii) (Markov-free $\Pi^0_1$ boundary) For every $f : \mathbb{N} \to \mathbf{2}$, $\neg\bigl(\Sigma(n : \mathbb{N}).\,f(n) = \mathsf{f}\bigr) \to \Pi(n : \mathbb{N}).\,f(n) = \mathsf{t}$.

(viii) (Generator irreducibility) $\top$ is not empty, $\neg(\neg\top^+ \times \neg\top^-)$; $\bot$ is not purely positive, $\neg\neg\bot^-$; and $\mathsf{N}_2 = \top \oplus \top$ is not a subsingleton: its positive carrier $\mathbf{1} + \mathbf{1}$ contains $\mathrm{inl}\,\star \ne \mathrm{inr}\,\star$.

*Proof.* (i) Dualizing twice swaps the carriers twice; this is Theorem 2.4(i) at every level $u$. The positive carrier of $(X^\perp \otimes Y^\perp)^\perp$ is the negative carrier $X^+ + Y^+$ of $X^\perp \otimes Y^\perp$, and its negative carrier is $X^- \times Y^-$; both identities hold by reflexivity.
(ii) The adjointness equation of $\mathrm{id}_X$ holds by reflexivity. The adjointness equation of the composite is an identity in $\mathbf{0}$ between two elements of $\mathbf{0}$, and $\langle p, b(c(r))\rangle_X : \mathbf{0}$ proves it by $\mathrm{elim}_\mathbf{0}$. Both sides of each unit and associativity law have convertible forward maps ($p \mapsto f(p)$, respectively $p \mapsto h(g(f(p)))$ for $k = (f, \cdot)$, $m = (g, \cdot)$, $n = (h, \cdot)$) and convertible backward maps, so each pointwise identity holds by reflexivity. (Identity of the adjointness components, which are elements of identity types over $\mathbf{0}$, is not claimed.)
(iii) In both cases the adjointness equation is an identity in $\mathbf{0}$, proved by $\mathrm{elim}_\mathbf{0}$ from $\langle p, b(r)\rangle_X : \mathbf{0}$.
(iv) Both sides have carriers $U_{u} \times X^-$ and $U_{u} \times X^+$, and both pairings send $(A, r)$ and $(B, p)$ to $\langle p, r\rangle_X$; the two terms are convertible.
(v) The two transports are the projections $f$ and $b$.
(vi) $\top^\perp = (\mathbf{0}, \mathbf{1}, \lambda r\,p.\,\langle p, r\rangle_\top)$, and $\langle p, r\rangle_\top$ reduces to $r$, so $\top^\perp$ and $\bot$ are convertible. The morphism $X \to \top$ has forward map $\lambda \_.\,\star$ and backward map $\mathrm{elim}_\mathbf{0}$; the morphism $\bot \to X$ has forward map $\mathrm{elim}_\mathbf{0}$ and backward map $\lambda \_.\,\star$; in both cases the adjointness equation is quantified over an element of $\mathbf{0}$ and holds by $\mathrm{elim}_\mathbf{0}$.
(vii) Let $h$ refute $\Sigma(n : \mathbb{N}).\,f(n) = \mathsf{f}$ and let $n : \mathbb{N}$. Boolean case analysis gives $f(n) = \mathsf{t}$ or $f(n) = \mathsf{f}$. In the first case we are done; in the second, $h(n, \cdot) : \mathbf{0}$, and $\mathrm{elim}_\mathbf{0}$ gives $f(n) = \mathsf{t}$. Only Boolean case analysis is used; Markov's principle $\neg\neg\,\Sigma(n : \mathbb{N}).\,f(n) = \mathsf{f} \to \Sigma(n : \mathbb{N}).\,f(n) = \mathsf{f}$ is not used.
(viii) $\star : \mathbf{1} = \top^+$ refutes $\neg\top^+$, and $\star : \mathbf{1} = \bot^-$ refutes $\neg\bot^-$. A subsingleton proof for $(\top \oplus \top)^+ = \mathbf{1} + \mathbf{1}$ would give $\mathrm{inl}\,\star = \mathrm{inr}\,\star$; transport of $\star$ along this identity in the family sending $\mathrm{inl}$ to $\mathbf{1}$ and $\mathrm{inr}$ to $\mathbf{0}$ yields an element of $\mathbf{0}$. ∎

**Remark 6.6**. Items (i)–(v) are proved once for a level variable $u$ and so hold at every universe level; items (vi)–(viii) concern the generators $\top, \bot : \mathcal{N}_0$ and decidable predicates on $\mathbb{N}$, and are proved at the base level $u = 0$. Item (i) is a definitional involution of the carriers; the pairing of $X^{\perp\perp}$ agrees with that of $X$ up to $\eta$-equivalence, as in Theorem 2.4(i). Item (iv) holds by reflexivity because $\uparrow$ multiplies both carriers by $U_{u}$ instead of wrapping them in a cumulativity type, and item (iii) shows that $\uparrow$ and $(\cdot)^\perp$ are, respectively, covariant and contravariant on morphisms. Item (vi) provides the existence halves of terminality of $\top$ and initiality of $\bot$. Item (vii) is the boundary between $\Pi^0_1$ and $\Sigma^0_1$ statements over decidable predicates: an unrefutable $\Pi^0_1$ statement holds outright, with no appeal to Markov's principle, which is the corresponding step for $\Sigma^0_1$ statements. The constructive spectrum of Definition 6.4 realizes the finite, countable, continuum and universe sizes as objects of the polarized algebra: $\mathsf{N}_2$ has two distinct positive points in its carrier $\mathbf{1} + \mathbf{1}$ by Theorem 6.5(viii), the positive carriers $\mathbb{N}$ of $\mathsf{N}_\omega$ and $2^{\mathbb{N}}$ of $\mathsf{N}_{\mathfrak c}$ admit no surjection $\mathbb{N} \to 2^{\mathbb{N}}$ by Theorem 3.8(i), and the universe object $\mathsf{N}_{U_{u}}$ of level $u$ lies in $\mathcal{N}_{u+1}$. This level shift is forced: the polymorphic probe `N_cannot_drop` rejects the typing $\mathcal{N}_u : U_{u}$ at every level $u$.

### 6.3 The Constructive Ceiling Theorem

For a declaration $D$ checked at stage $s$, write $\mathsf{Cert}(D) : U_0$ for its certificate type. In the Lean export, a polynomial claim $D$ is a `Prop`, and `NPropLift` lifts it to the type in `Type 0` of its proofs; a type-theoretic declaration $D : A$ is represented by `NPropWitness.{_, 0} A D`, a witness-indexed certificate tag in `Type 0` whose single constructor is indexed by the term $D$ itself. Thus $\mathsf{Cert}(D) : U_0$ holds literally in both `nc` and the Lean export. In particular, `FTN_Synthesis.ftn_theorem` and `ftn_ceiling_stage6_core` occur in the signatures of Theorems 6.7 and 6.8 as type-checked dependencies; they are not data projected out of the inhabitants. `nc` admits the certificate type and its canonical inhabitant (`cad_prop` and `cad_wit`) from any stage $t \ge s$, and admits an explicit `reflect` binding only when $s < t$; every certificate used in this section is also bound by a `reflect` across a strict inequality $s < t$. Let $\mathsf{HQ} : U_0$ be the conjunction of five certificate types from Theorem 6.2: pure-quaternion commutator curvature (Theorem 6.2(iii)), the Amitsur-Levitzki vanishing $s_4 = 0$ (Theorem 6.2(iv)), scaled left self-distributivity of spin conjugation (Theorem 6.2(v)), Hopf phase invariance (Theorem 6.2(vi)), and nonnegativity of the Lyapunov dissipation $-\dot V \ge 0$ (Theorem 6.2(vii)).

**Theorem 6.7** (The stage-$6$ core). At stage $6$ the type

$$
\mathsf{Cert}(\text{Theorem 5.5}) \;\times\; \mathsf{HQ} \;\times\; \Sigma(Y : \mathcal{N}_1).\,\bigl(Y^+ =_{U_1} U_0\bigr)
$$

has an explicit inhabitant in $\mathcal{T}$, constructed without axioms.

*Proof.* The first component is the witness of Theorem 5.5, reflected across $4 < 6$. The second is the tuple of the five certificates of Theorem 6.2, each reflected across $5 < 6$. The third is $(\mathsf{N}_{U_0}, \mathrm{refl})$: the universe object $\mathsf{N}_{U_0}$ of Definition 6.4 has positive carrier $U_0$ definitionally, so the third factor pins it by its carrier rather than accepting an arbitrary element of $\mathcal{N}_1$. ∎

**Theorem 6.8** (The Constructive Ceiling Theorem). At stage $7$ the type

$$
\mathsf{Cert}(\text{Theorem 6.7}) \;\times\; \neg\,\mathrm{Hom}_0(\top, \bot) \;\times\; \mathrm{Hom}_0(\bot, \top)
$$

has an explicit inhabitant in $\mathcal{T}$, constructed without axioms.

*Proof.* The first component is the witness of Theorem 6.7, reflected across $6 < 7$. A morphism $(f, b) : \top \to \bot$ has a forward map $f : \mathbf{1} \to \mathbf{0}$, and $f(\star) : \mathbf{0}$. For $\bot \to \top$, the forward map $\mathbf{0} \to \mathbf{1}$, the backward map $\mathbf{0} \to \mathbf{1}$ and the adjointness equation, quantified over $p : \mathbf{0}$, are all given by $\mathrm{elim}_\mathbf{0}$. (Stage $7$ states these components with local level-$0$ copies of $\neg$, $\mathcal{N}_0$, $\mathrm{Hom}_0$, $\top$ and $\bot$, whose definitions coincide with those of Definition 6.4 at $u = 0$.) ∎

**Remark 6.9**. Through the certificate chain $4 < 6 < 7$, the single term of Theorem 6.8 references the Fundamental Theorem of N, the five Stage-$5$ certificates of the algebraic ceiling of $\mathbb{H}$, and the universe object $\mathsf{N}_{U_0}$ pinned by its positive carrier $U_0$, together with the statement that the top object of the polarized algebra admits no morphism to its bottom object while the bottom object maps to the top object. The refutation $\neg\,\mathrm{Hom}_0(\top, \bot)$ is, like Proposition 5.4, an internal inhabitation refutation proved inside $\mathcal{T}$; it is not a metatheoretic consistency proof of $\mathcal{T}$, which Gödel's second incompleteness theorem rules out internally. The staging discipline of Proposition 5.2 is exercised at the new stages by five negative probes: `N_girard_all_u` and `ftn_ceiling_girard_blocked` reject $U_{u} : U_{u}$ for a universe-polymorphic level $u$, `N_cannot_drop` rejects $\mathcal{N}_u : U_{u}$, and `N_lob_stage6` and `ftn_ceiling_lob_blocked` reject the same-stage reflection of Theorems 6.7 and 6.8. Since neither the universe rule nor the staging rule has a final stage, Theorem 6.8 can itself be reflected to stage $8$ and beyond. Version $1$ ended at stage $7$; Section 7 continues to stage $8$ through the parallel version-$2$ synthesis of Theorem 7.1.

## 7. The Four-Pillar Fundamental Theorem of N

This section adds stage $8$ to the stratified development: Definition 5.1 is used with $s \in \{0, 1, \ldots, 8\}$ and the same universe and reflection rules, so every explicit reflection still requires $s < t$. Version $2$ has two layers. Section 7.1 builds a version-$2$ synthesis at stages $5$, $6$ and $7$, in parallel with the ceiling of Section 6 and containing the Fundamental Theorem of N. Sections 7.2–7.7 then prove the four pillars at stage $8$ and package them in Theorem 7.9. Everything is stated in the theory $\mathcal{T}$ of Definition 2.1: no function extensionality, quotients or choice are used, and identities between functions appear only pointwise.

### 7.1 The version-2 synthesis at stages 5, 6 and 7

At stage $5$, the version-$2$ quaternion spine re-proves eleven polynomial claims of Sections 4 and 6 with every variable ranging over $\mathbb{H}$ (pure where stated): the split $\|q\|^2 = \tau(q) + \sigma(q)$, the bridge $\mathrm{ds}^2(q) = \|q\|^2 - \tfrac12\Delta(q)$, the identity $\Delta(q) = 4\sigma(q)$ and the inequality $\Delta(q) \ge 0$, the commutator curvature $\|uw - wu\|^2 = \Delta(uw)$, the Amitsur-Levitzki identity $s_4 = 0$, the scaled self-distributivity of $\mathrm{spin}$, the Hopf phase fiber, the Hurwitz triple norm $\|(P_3P_5)P_7\|^2 = 105$, the Lyapunov mirror $\dot V(q, -\tfrac43 q + \omega q) + \dot V(q, \tfrac43 q + \omega q) = 0$ with $\dot V(q, F) := 2\langle q, F\rangle$ and $\omega$ pure, and the sink inequality $-\dot V(q, -\tfrac43 q + \omega q) \ge 0$. It also reflects the compass-shell commutation of Theorem 4.6(i) across $0 < 5$. Let $\mathsf{HQ}_2 : U_0$ be the conjunction of six certificate types: the bound $\beta\,\mathcal{E}_{K_4}(f) \ge 9$ of Theorem 4.6(iii), and the stage-$5$ certificates of $\Delta \ge 0$, $s_4 = 0$, spin self-distributivity, the Hopf phase fiber and the sink inequality.

**Theorem 7.1** (The version-2 synthesis).

(i) At stage $6$ the type $\mathsf{Cert}(\text{Theorem 5.5}) \times \mathsf{HQ}_2 \times \mathcal{N}_1$ has an explicit inhabitant, whose third component is the universe object $\mathsf{N}_{U_0}$ of Definition 6.4.

(ii) At stage $6$, for every level $u$: morphisms of $\mathcal{N}_u$ compose; ${\uparrow}(X^\perp)$ and $({\uparrow}X)^\perp$ have equal positive and equal negative carriers, by reflexivity; a morphism $X \to Y$ and stability $\neg\neg Y^+ \to Y^+$ turn $\neg\neg X^+$ into $Y^+$, and a morphism $X \to Y$ turns $\neg\neg X^+$ into $\neg Y^-$; and for $c : \mathbb{N} \to \mathbf{2}$ and $Q : U_{u}$, if $\Sigma(n : \mathbb{N}).\,c(n) = \mathsf{f}$ implies $Q$ and $\neg Q$, then $\Pi(n : \mathbb{N}).\,c(n) = \mathsf{t}$. At level $0$ the generators are separated exactly as in Theorem 6.5(viii).

(iii) At stage $7$ the type

$$
\mathsf{Cert}(\text{(i)}) \;\times\; \neg\,\mathrm{Hom}_0(\top, \bot) \;\times\; \mathrm{Hom}_0(\bot, \top)
$$

has an explicit inhabitant in $\mathcal{T}$, constructed without axioms.

*Proof.* (i) The first component is the witness of Theorem 5.5, reflected across $4 < 6$ together with its five-certificate component $\mathsf{Pinch}$. The six certificates of $\mathsf{HQ}_2$ come from stage $0$ and from the five stage-$5$ certificates reflected across $5 < 6$. The third component is $\mathsf{N}_{U_0}$. (ii) These are the arguments of Theorem 6.5(ii), (iv), (v), (vii) and (viii), stated with level-$u$ negation; the build and kill maps compose the double negation with the forward map of the morphism and with its pairing. (iii) The first component is the witness of (i), reflected across $6 < 7$; the second and third are those of Theorem 6.8. ∎

The third factor of Theorem 7.1(i) is the full type $\mathcal{N}_1$, inhabited by $\mathsf{N}_{U_0}$; unlike Theorem 6.7, it does not pin the object by its carrier. Stages $5$ to $7$ of version $2$ contribute $32$ declarations: $23$ theorems and claims and $9$ explicit reflections ($1$ across $0 < 5$, $7$ into stage $6$ and $1$ across $6 < 7$).

### 7.2 Arithmetic, divisibility and primes in $\mathbb{N}$

**Definition 7.2**. Addition and multiplication on $\mathbb{N}$ are defined by recursion on the first argument: $0 + b := b$, $(a + 1) + b := (a + b) + 1$, $0 \cdot b := 0$ and $(a + 1) \cdot b := b + a \cdot b$. Put

$$
a \le b := \Sigma(k : \mathbb{N}).\,k + a = b, \qquad a < b := \Sigma(g : \mathbb{N}).\,(g + a) + 1 = b, \qquad d \mid n := \Sigma(q : \mathbb{N}).\,q \cdot d = n,
$$

$$
\mathrm{Prime}(p) := (2 \le p) \times \Pi(d : \mathbb{N}).\,d \mid p \to (d = 1) + (d = p).
$$

Let $\mathrm{Vec}(0) := \mathbf{1}$ and $\mathrm{Vec}(l + 1) := \mathbb{N} \times \mathrm{Vec}(l)$. For $v : \mathrm{Vec}(l)$ define the product $\pi(\star) := 1$, $\pi((h, v)) := \pi(v) \cdot h$, the predicate $\mathrm{AllPrime}$ asserting $\mathrm{Prime}$ of every entry, and, for $t : \mathbb{N}$, the multiplicity $\#_t(v)$, which adds $1$ for each entry equal to $t$ (using decidable equality on $\mathbb{N}$). A *prime factorization* of $n$ is a triple $(l, v, h)$ with $v : \mathrm{Vec}(l)$ and $h : \mathrm{AllPrime}(v) \times (\pi(v) = n)$. Two vectors $v : \mathrm{Vec}(l)$ and $w : \mathrm{Vec}(m)$ have the *same multiset* if $\Pi(t : \mathbb{N}).\,\#_t(v) = \#_t(w)$.

The divisibility relation and primality are proof-relevant: a proof of $d \mid n$ carries its quotient, and a proof of $\mathrm{Prime}(p)$ carries the witness $k$ with $k + 2 = p$ and a decision procedure on divisors. Course-of-values induction is derived from the recursor of $\mathbb{N}$ by building, at stage $k$ of an ordinary induction, a table of values at every $i < k$; no well-founded recursion primitive is used. The bounded least-number principle is derived the same way: for a decidable $P : \mathbb{N} \to U_0$ and every $n$, either there is a least $i \le n$ with $P(i)$, or $\neg P(i)$ for every $i \le n$.

### 7.3 The constructive Fundamental Theorem of Arithmetic

**Theorem 7.3** (Constructive Fundamental Theorem of Arithmetic). In $\mathcal{T}$, without axioms:

(i) (Cancellation) For all $a, b, c : \mathbb{N}$, $c + a = c + b \to a = b$ and $(c + 1) \cdot a = (c + 1) \cdot b \to a = b$.

(ii) (Division with remainder) For all $a, d : \mathbb{N}$ there are $q, r, g : \mathbb{N}$ with $a = q \cdot (d + 1) + r$ and $r + g = d$.

(iii) (Decidable divisibility) For all $d, n : \mathbb{N}$, $(d \mid n) + \neg(d \mid n)$.

(iv) (Prime divisors) For every $k : \mathbb{N}$ there is $p$ with $\mathrm{Prime}(p)$ and $p \mid k + 2$.

(v) (Greatest common divisor with Bézout witness) For all $a, b : \mathbb{N}$ there is $g$ with $g \mid a$ and $g \mid b$, such that every common divisor of $a$ and $b$ divides $g$, together with $u, v : \mathbb{N}$ satisfying $u \cdot a = v \cdot b + g$ or $v \cdot b = u \cdot a + g$.

(vi) (Euclid's lemma) If $\mathrm{Prime}(p)$ and $p \mid a \cdot b$, then $(p \mid a) + (p \mid b)$.

(vii) (Existence) Every $k + 1$ has a prime factorization.

(viii) (Uniqueness) If $v : \mathrm{Vec}(l)$ and $w : \mathrm{Vec}(m)$ satisfy $\mathrm{AllPrime}(v)$, $\mathrm{AllPrime}(w)$ and $\pi(v) = \pi(w)$, then $v$ and $w$ have the same multiset.

Moreover every prime satisfies $p \ne 0$ and $p \ne 1$.

*Proof.* (i) Additive cancellation is induction on $c$, using injectivity of the successor (transport along the predecessor). Multiplicative cancellation is induction on $a$ and then on $b$: the mixed cases contradict $0 \ne n + 1$, and the step cancels one copy of $c + 1$ by additive cancellation.

(ii) Induction on $a$, keeping the invariant $a = q(d + 1) + r$, $r + g = d$. At $a = 0$ take $(0, 0, d)$. Given $(q, r, g)$ for $a$: if $g = g' + 1$, then $(q, r + 1, g')$ works for $a + 1$; if $g = 0$, then $r = d$, so $a + 1 = (q + 1)(d + 1) + 0$ and $(q + 1, 0, d)$ works.

(iii) For $d = 0$, $0 \mid n$ holds exactly when $n = 0$, which is decidable. For $d = k + 1$, every quotient $q$ with $q(k + 1) = n$ satisfies $q \le n$, so the bounded least-number principle, applied to the decidable predicate $q \mapsto (q(k + 1) = n)$ with bound $n$, either finds a quotient or refutes all of them.

(iv) Apply the bounded least-number principle to the decidable predicate $i \mapsto (i + 2 \mid k + 2)$ with bound $k$; it holds at $i = k$, so a least $i$ exists. Put $p := i + 2$. A divisor $d$ of $p$ is not $0$, since $q \cdot 0 = 0 \ne p$. If $d = 1$ or $d = p$ we are done. Otherwise $d = j + 2$ with $j + 2 < p$, so $j < i$, and $j + 2 \mid p \mid k + 2$ contradicts the minimality of $i$. Hence $\mathrm{Prime}(p)$.

(v) Course-of-values induction on $b$, for all $a$ simultaneously. At $b = 0$ take $g := a$ with $u = 1$, $v = 0$. At $b = d + 1$, divide $a = q b + r$ with $r < b$ by (ii), and apply the induction hypothesis to $(b, r)$ to obtain $g$ with a Bézout witness $(u, v)$ for $(b, r)$. Then $g \mid qb + r = a$, and $(v, vq + u)$ is a Bézout witness for $(a, b)$ with the sides exchanged, since $v a = (vq) b + v r$. A common divisor $e$ of $a$ and $b$ divides $u a$ and $v b$, and divides their difference $g$ by subtracting equal multiples of $e$ (a natural-number form of subtraction that never leaves $\mathbb{N}$). The signed form of the Bézout witness is what lets the argument stay in $\mathbb{N}$ without integers.

(vi) Let $g$ be the greatest common divisor of $p$ and $a$ from (v). Since $g \mid p$, primality gives $g = 1$ or $g = p$. If $g = p$, then $p \mid a$. If $g = 1$, multiply the Bézout witness $u p = v a + 1$ (or $v a = u p + 1$) by $b$; $p$ divides $u p b$ and $v (a b)$, hence their difference $b$.

(vii) Course-of-values induction on $n = k + 1$. For $n = 1$ the empty vector has product $1$. For $n = j + 2$, (iv) gives a prime $p$ and a quotient $q$ with $q p = n$; $q \ne 0$, and $q < n$ because $p \ge 2$. A factorization $v$ of $q$ extends to the factorization $(p, v)$ of $n$, since $\pi((p, v)) = \pi(v) \cdot p = q p = n$.

(viii) Induction on $l$. If $l = 0$, then $\pi(w) = 1$; a nonempty $w$ would give a prime dividing $1$, which is impossible, so $w$ is empty and all multiplicities vanish. If $v = (p, v')$, then $p \mid \pi(v) = \pi(w)$. By Euclid's lemma (vi), iterated along $w$ by induction on $m$, either $p$ divides the product of the tail or $p$ divides the head $h$; in the second case primality of $h$ and $p \ne 1$ give $p = h$. This removes one occurrence of $p$ from $w$, producing $w'$ with $\pi(w) = \pi(w') \cdot p$, $\mathrm{AllPrime}(w')$ and $\#_t(w) = [t = p] + \#_t(w')$ for every $t$. Cancelling the positive factor $p$ by (i) gives $\pi(v') = \pi(w')$, the induction hypothesis gives $\#_t(v') = \#_t(w')$, and $\#_t(v) = [t = p] + \#_t(v')$ closes the step.

Finally, $\mathrm{Prime}(p)$ provides $k$ with $k + 2 = p$, and $k + 2$ is neither $0$ nor $1$. ∎

**Remark 7.4**. Theorem 7.3 is the classical Fundamental Theorem of Arithmetic, proved here without excluded middle, choice, quotients or function extensionality: each disjunction is decided by computation on $\mathbb{N}$, each existential carries its witness, and uniqueness is stated as equality of every multiplicity $\#_t$, which needs no quotient of lists by permutation. The prime divisor of (iv) is the least divisor at least $2$, so (vii) computes an explicit factorization. Theorem 4.2(iii) already exhibits the Hurwitz quaternions $P_3$, $P_5$, $P_7$ of squared norms $3$, $5$, $7$, and Section 7.1 re-certifies $\|(P_3P_5)P_7\|^2 = 105 = 3 \cdot 5 \cdot 7$; Theorem 7.3 is the corresponding statement in $\mathbb{N}$. Factorization in the Hurwitz order itself is not formalized.

### 7.4 Polynomial reflection

**Definition 7.5**. Let $\mathrm{Atom} := \mathbf{2} + \mathbb{N}$, read as the constants $1$ ($\mathsf{t}$) and $0$ ($\mathsf{f}$) and the variables $x_i$ ($i : \mathbb{N}$). Expressions of depth at most $n$ are $\mathrm{Expr}(0) := \mathrm{Atom}$ and $\mathrm{Expr}(n + 1) := \mathrm{Atom} + \bigl(\mathrm{Expr}(n)^2 + \mathrm{Expr}(n)^2\bigr)$, the two binary summands being sums and products. For a valuation $\rho : \mathbb{N} \to \mathbb{N}$, $\mathrm{eval}_\rho$ interprets atoms by $1$, $0$ and $\rho(i)$ and the two node kinds by $+$ and $\cdot$. Put $\mathrm{List}(A) := \Sigma(n : \mathbb{N}).\,A^n$, $\mathrm{Mono} := \mathrm{List}(\mathbb{N})$ and $\mathrm{Poly} := \mathrm{List}(\mathrm{Mono})$. A monomial is a list of variable indices, repeated according to exponent, and evaluates to the product of the $\rho(i)$; a polynomial is a list of monomials, repeated according to coefficient, and evaluates to the sum of its monomials. Monomials are multiplied by merging their index lists, polynomials are added by merging their monomial lists, and polynomials are multiplied by distributing monomials over the second factor; all merges insert with respect to fixed Boolean comparisons. The normalizer $\mathrm{norm} : \mathrm{Expr}(n) \to \mathrm{Poly}$ sends $1$, $0$ and $x_i$ to $[[\,]]$, $[\,]$ and $[[i]]$ and interprets the two node kinds by polynomial addition and multiplication. Finally, the Cayley representations of $a : \mathbb{N}$ are $\mathrm{CayleyAdd}(a) := (x \mapsto a + x)$ and $\mathrm{CayleyMul}(a) := (x \mapsto a \cdot x)$.

**Theorem 7.6** (Commutative-semiring reflection). In $\mathcal{T}$, without axioms:

(i) (Cayley representations) For all $a, b, x : \mathbb{N}$, $(a + b) + x = a + (b + x)$ and $(a \cdot b) \cdot x = a \cdot (b \cdot x)$. If $a + x = b + x$ for every $x$, or $a \cdot x = b \cdot x$ for every $x$, then $a = b$.

(ii) (Soundness) For every $\rho : \mathbb{N} \to \mathbb{N}$, $n : \mathbb{N}$ and $e : \mathrm{Expr}(n)$, the normal form $\mathrm{norm}(e)$ evaluates under $\rho$ to $\mathrm{eval}_\rho(e)$.

(iii) (Reflection) For $e : \mathrm{Expr}(i)$ and $f : \mathrm{Expr}(j)$, if $\mathrm{norm}(e) = \mathrm{norm}(f)$ in $\mathrm{Poly}$, then $\mathrm{eval}_\rho(e) = \mathrm{eval}_\rho(f)$ for every $\rho : \mathbb{N} \to \mathbb{N}$.

*Proof.* (i) The composition laws are associativity of $+$ and $\cdot$. Evaluating the pointwise hypothesis at $x = 0$, respectively $x = 1$, and using $a + 0 = a$ and $a \cdot 1 = a$, gives $a = b$.

(ii) Insertion of an element $x$ into a list $s$ evaluates to $x \circ \mathrm{ev}(s)$ for any binary operation $\circ$ satisfying the exchange law $x \circ (y \circ z) = y \circ (x \circ z)$, by induction on $s$ and whatever the comparison decides. Merging two lists then evaluates to the operation applied to their values, using in addition the left unit and associativity. Addition on $\mathbb{N}$ with unit $0$ and multiplication with unit $1$ satisfy all three laws, by associativity and commutativity. Hence monomial multiplication, polynomial addition, monomial-by-polynomial multiplication and polynomial multiplication are sound, the last by distributivity. Induction on the depth $n$ and case analysis on the node kind give (ii).

(iii) Both sides equal the evaluations of equal normal forms, by (ii) and congruence. ∎

Theorem 7.6 proves soundness only; completeness of the normal form (that equal evaluations under every $\rho$ force equal normal forms) is not claimed. Soundness never uses a property of the comparisons, so a wrong comparison could only make reflection less complete, never unsound. For closed syntax trees $e$ and $f$ both normal forms are closed terms of $\mathrm{Poly}$, whose equality is decidable.

### 7.5 The phase dichotomy

For a universe level $u$ and $A, B : U_{u}$, write $A \cong B$ for the type of pointwise inverse pairs

$$
\Sigma(f : A \to B).\,\Sigma(g : B \to A).\,\bigl(\Pi(a : A).\,g(f(a)) = a\bigr) \times \bigl(\Pi(b : B).\,f(g(b)) = b\bigr),
$$

an element of $U_{u}$. It is an isomorphism up to pointwise equality, not an identity of types; univalence is not assumed.

**Theorem 7.7** (Phase dichotomy).

(i) (Finite non-absorption) For every $n : \mathbb{N}$, $n + 1 \ne n$; and for all $a, b, c : \mathbb{N}$, $c + a = c + b \to a = b$.

(ii) (Hilbert's hotel) $[0, \mathrm{succ}] : \mathbf{1} + \mathbb{N} \to \mathbb{N}$ and its inverse form an element of $\mathbf{1} + \mathbb{N} \cong \mathbb{N}$.

(iii) (Failure of cardinal cancellation) $\neg\,\Pi(X : U_0).\,\neg(\mathbf{1} + X \cong X)$, a statement in $U_1$.

*Proof.* (i) Induction on $n$: $1 \ne 0$ by large elimination on $\mathbb{N}$, and $n + 2 = n + 1$ gives $n + 1 = n$ by injectivity of the successor. The second statement is Theorem 7.3(i). (ii) The inverse sends $0$ to $\mathrm{inl}(\star)$ and $n + 1$ to $\mathrm{inr}(n)$; both round trips are the identity, by case analysis on $\mathbf{1} + \mathbb{N}$ and induction on $\mathbb{N}$, as in the Lambek isomorphism of Theorem 2.6(iii). (iii) Apply the hypothesis at $X := \mathbb{N}$ to (ii). ∎

Item (i) concerns elements: adding a point to a natural number always changes it, and equal translates are equal. Item (ii) concerns the type: adding a point to $\mathbb{N}$ gives an isomorphic type, and (iii) records that the cancellation law valid in the finite phase fails for types.

### 7.6 The vertical frontier

For a level $u$, write $\top_u := (\mathbf{1}, \mathbf{0}, \lambda \_\,e.\,e)$ and $\bot_u := (\mathbf{0}, \mathbf{1}, \lambda e\,\_.\,e)$ in $\mathcal{N}_u$ (by cumulativity $\mathbf{1}, \mathbf{0} : U_{u}$), so that $\top_0 = \top$ and $\bot_0 = \bot$ in Definition 6.4, and let ${\uparrow} : \mathcal{N}_u \to \mathcal{N}_{u+1}$ be the universe lift of Definition 6.4. Negations are taken at the level indicated by a subscript, $\neg_u P := P \to \mathbf{0}$ for $P : U_{u}$.

**Theorem 7.8** (Vertical frontier). For every universe level $u$:

(i) (Separation and closure) $\bot_u \ne \top_u$ in $\mathcal{N}_u$, and $\neg\,\mathrm{Hom}_u(\top_u, \bot_u) \times \mathrm{Hom}_u(\bot_u, \top_u)$.

(ii) (Witness lift) For every $X : \mathcal{N}_u$ there are maps $X^+ \to ({\uparrow}X)^+$ and $X^- \to ({\uparrow}X)^-$.

(iii) (Refutation descent) For every $X : \mathcal{N}_u$, $\neg_{u+1}({\uparrow}X)^- \to \neg_u X^-$.

(iv) ($\Pi^0_1$ collapse) For every $c : \mathbb{N} \to \mathbf{2}$, $\neg_u\neg_u\,\Pi(n : \mathbb{N}).\,c(n) = \mathsf{t}$ implies $\Pi(n : \mathbb{N}).\,c(n) = \mathsf{t}$.

(v) (Cantor escape) For every $A : U_{u}$ and $f : A \to (A \to \mathbf{2})$, $\neg_u\,\Pi(g : A \to \mathbf{2}).\,\Sigma(a : A).\,\Pi(x : A).\,f(a)(x) = g(x)$.

Moreover, the strict stage order is irreflexive: $\neg(s < s)$ for every $s : \mathbb{N}$.

*Proof.* (i) Transport the map $\mathrm{id} : \bot_u^+ \to \mathbf{0}$ along $\bot_u = \top_u$ in the family $X \mapsto (X^+ \to \mathbf{0})$, and apply the result to $\star : \top_u^+$. The closure is the argument of Theorem 6.8 at level $u$: a forward map $\mathbf{1} \to \mathbf{0}$ applied to $\star$ lands in $\mathbf{0}$, and every component of $\bot_u \to \top_u$ is given by $\mathrm{elim}_\mathbf{0}$. (ii) Tag each witness and counter-witness with the element $X^+$ of $U_{u}$. (iii) Given $k : \neg_{u+1}({\uparrow}X)^-$ and $r : X^-$, apply $k$ to $(X^+, r)$. (iv) It suffices to prove $\neg_u\neg_u(b = \mathsf{t}) \to b = \mathsf{t}$ for each $b : \mathbf{2}$, and to apply it at $b := c(n)$, where the double negation of $c(n) = \mathsf{t}$ follows from that of the universal statement by instantiation. For $b = \mathsf{t}$ use $\mathrm{refl}$. For $b = \mathsf{f}$, the double negation applied to the refutation of $\mathsf{f} = \mathsf{t}$ by large elimination on $\mathbf{2}$ gives an element of $\mathbf{0}$. (v) This is Theorem 2.2(ii) at level $u$: the diagonal $x \mapsto \overline{f(x)(x)}$ would be hit by some $a$, and at $x = a$ Boolean negation would have a fixed point. For irreflexivity, induction on $s$: $s < 0$ contradicts $0 \ne n + 1$, and $s + 1 < s + 1$ gives $s < s$ by injectivity of the successor. ∎

Theorem 7.8(i) lifts the level-$0$ components of Theorem 6.8 to every universe level, and (iii) together with (ii) says that ${\uparrow}$ carries witnesses upward while refutations of the lifted counter-witnesses descend. Item (iv) is the double-negation-stable form of the Markov-free $\Pi^0_1$ boundary of Theorem 6.5(vii); Markov's principle is again not used. Irreflexivity of $<$ is the internal form, on $\mathbb{N}$, of the strict inequality $s < t$ that Definition 5.1 requires of every explicit reflection.

### 7.7 The four pillars

Let $\mathsf{Irr} : U_0$, $\mathsf{Dec}_u : U_{u+1}$, $\mathsf{Phase} : U_1$ and $\mathsf{Front}_u : U_{u+1}$ be the following conjunctions.

- $\mathsf{Irr} := \mathsf{Cert}(\text{generator separation}) \times \Pi(p : \mathbb{N}).\,\mathrm{Prime}(p) \to (p \ne 0) \times (p \ne 1)$, where the certificate is that of the stage-$6$ generator separation of Theorem 7.1(ii).

- $\mathsf{Dec}_u := \mathsf{Arith} \times \mathsf{Refl} \times \mathsf{Cert}(\text{Theorem 7.1(iii)}) \times (\bot_u \ne \top_u) \times \bigl(\neg\,\mathrm{Hom}_u(\top_u, \bot_u) \times \mathrm{Hom}_u(\bot_u, \top_u)\bigr)$, where $\mathsf{Arith}$ is the conjunction of the nine statements of Theorem 7.3(i)–(viii) and $\mathsf{Refl}$ is the conjunction of the six statements of Theorem 7.6.

- $\mathsf{Phase}$ is the conjunction of the four statements of Theorem 7.7.

- $\mathsf{Front}_u$ is the conjunction of Theorem 7.8(ii)–(v) at level $u$ and the irreflexivity of $<$.

**Theorem 7.9** (The Four-Pillar Fundamental Theorem of N). At stage $8$, for every universe level $u$, the type

$$
\mathsf{Irr} \;\times\; \mathsf{Dec}_u \;\times\; \mathsf{Phase} \;\times\; \mathsf{Front}_u,
$$

which lies in $U_{u+1}$, has an explicit inhabitant in $\mathcal{T}$, constructed without axioms.

*Proof.* The generator-separation certificate is reflected across $6 < 8$, and the non-degeneracy of primes is the last clause of Theorem 7.3. The factors $\mathsf{Arith}$ and $\mathsf{Refl}$ are the tuples of proofs of Theorems 7.3 and 7.6; the certificate of Theorem 7.1(iii) is reflected across $7 < 8$; separation and closure at level $u$ are Theorem 7.8(i). $\mathsf{Phase}$ is Theorem 7.7, and $\mathsf{Front}_u$ is Theorem 7.8(ii)–(v) together with irreflexivity. ∎

**Remark 7.10**. Through the reflection chain $4 < 6 < 7 < 8$, the term of Theorem 7.9 references the Fundamental Theorem of N (Theorem 5.5) and the six certificates of $\mathsf{HQ}_2$. Stage $8$ issues four explicit reflections: the generator separation and the elevator commutation of Theorem 7.1(ii) and its $\Pi^0_1$ boundary across $6 < 8$, and Theorem 7.1(iii) across $7 < 8$. It proves $60$ theorems: Theorems 7.3–7.9, their supporting lemmas, and an identity packaging the four reflected certificates. Fourteen of the $60$ are declared `unconditional` (Section 8.2): division with remainder, decidable divisibility, the prime divisor theorem, the greatest common divisor, existence of factorizations, Hilbert's hotel, the level-$u$ closure, the four pillar witnesses, the packaged arithmetic and reflection witnesses, and Theorem 7.9 itself. The staging discipline of Proposition 5.2 is exercised at stage $8$ by three negative probes: a universe-polymorphic $U_{u} : U_{u}$, a $\mathrm{refl}$ proof of $c(n, n) = \overline{c(n, n)}$ for an arbitrary $c : \mathbb{N} \to \mathbb{N} \to \mathbf{2}$, and the same-stage reflection of Theorem 7.9 into stage $8$, which the reflection guard rejects because it requires $s < t$. As before, the guard and the universe rule have no final stage, so Theorem 7.9 can be reflected to stage $9$ and beyond.

## 8. The verifying machine

Every declaration of this paper is checked by the kernel of the N compiler `nc`, a zero-axiom bidirectional checker for $\mathcal{T}$ with cumulative universes, reflective polynomial normalization, sum-of-squares and ideal-membership certificate checking, and the stage guard of Definition 5.1. The kernel has no declaration form for axioms, so every accepted term is built from the type formers of Definition 2.1. Version $2$ changes the machine in two ways: the compiler now emits native executables directly, and the prover closes equational goals and explains failures. Neither change alters what is checked: the C backend regenerates Paper $1$'s Lean export byte for byte.

### 8.1 A self-hosted direct Darwin ARM64 Mach-O compiler

The module `nc/src/10_arm64_macho.n` ($534$ lines) lowers the programming AST of N to AArch64 instructions, resolves branches and literals, and writes the Mach-O header and load commands. Every native program, including the compiler itself, carries the N runtime of `nc/src/09_runtime_n1.n` (1,420 lines), which performs allocation and file I/O by Darwin system calls (`svc #0x80`) and receives its arguments from `dyld`. The executables import no dynamic library: `otool -L` lists none, not even `libSystem`. The wrapper `nc/compile-arm64` signs each image ad hoc with `codesign`, verifies the signature, and publishes it by rename only after every step succeeds.

The native bootstrap decompresses the checked-in signed seed `nc/seed/nc-arm64.gz`, compiles the nine compiler modules to stage $1$, lets stage $1$ compile them to stage $2$ and stage $2$ to stage $3$, and compares the three signed executables byte for byte. On the commit of this paper, run with `CC=/bin/false` so that any attempt to invoke a C compiler would fail, the three stages coincide, with SHA-256

`9641087cad206fbed5fb5c38c4463e818b59e78480ade984f3f9df244ab71436`,

and this executable equals the decompressed seed itself, so the seed is a fixed point of the committed sources. The path uses no C file, Python, assembler, linker or hypervisor. Independently, the C bootstrap (Appendix A) compiles the same sources through C17 and reaches its own fixed point `stage1.c` = `stage2.c` = `stage3.c` with SHA-256 `1c975b90ac6cdb9c9f38bcebab2fea29f15df98b718248906ad5237a8ee682b1`. Using the C-built compiler in place of the seed, again with `CC=/bin/false`, the native bootstrap reproduces the same executable `9641087c...71436`, so the binary seed is reproduced from source through a second, independent path.

Both backends check the full version-$2$ development, `nc/nt/FTN_v2_4Pillar.n`, with the same kernel summary:

```text
KERNEL SUMMARY: 398 proved, 38 CAD tear/saddle/Lob probes verified,
0 unexpected failures.
```

Their complete logs differ in a single line: the numeric sample point and magnitude reported for the tear probe `three_step_chiral_order_alive` of Theorem 4.2(iii) ($3.332 \times 10^{-8}$ on the C backend, $2.10734 \times 10^{-8}$ on the native backend), because the native runtime's trigonometric range reduction rounds differently from Darwin `libm`. The exact tear polynomial, every proof and every verdict agree.

The N1 model-context server, `plugins/n1/server/n1_mcp.n` ($282$ lines) with its JSON, graph, rendering and chalkboard modules, is compiled by the native compiler into the signed executable `nc/bin/n1-mcp-native`, which likewise imports no dynamic library. It serves protocol version `2024-11-05` over JSONL and Content-Length stdio with a single tool `n1`, indexes the $145$ N source files under `nc/` into $572$ category nodes, and runs graph inspection and the chalkboard front end in process; its test suite passes on Darwin ARM64. The default launcher still runs the JavaScript server for the full tool contract (bootstrap, Lean export and compile-gated edits).

### 8.2 The Stage-A+ prover

A proof term, or any subterm of one, may be written `auto`. The kernel then searches in two phases. The first phase applies only invertible steps: $\Pi$-introduction, the unit, reflexivity up to conversion, congruence closure for identity goals, the canonical certificate of a declaration proved at an earlier stage, and pairing for non-dependent $\Sigma$-types; then it tries the hypotheses, ex falso from an element of $\mathbf{0}$, and polarized clashes between a refutation and a witness. A bounded second phase searches further. Every term found is checked by the kernel before it is accepted.

**Typed congruence closure with checked transports.** For an identity goal $l =_A r$, the procedure `t_cc_solve` builds a graph of typed term nodes for $l$, $r$ and both sides of every identity hypothesis in context, with children for the arguments of successors, applications, pairs, projections and injections, and joins the two sides of each hypothesis. It then merges classes until $l$ and $r$ meet or nothing changes: two nodes of convertible types merge when their terms are convertible, or when they have the same head and pairwise merged arguments. A congruence merge is justified by an explicit term, a chain of transports $\mathrm{ind}_{=}$ along the argument paths, and is admitted only after the kernel checks it, because in dependent families the endpoint types alone do not guarantee that the intermediate motives are well typed. Each justified edge is bound once by a `let`, so a class that recurs is referenced by name rather than copied. The final proof of $l = r$ is checked again against the goal. On $n$ term nodes there are at most $n - 1$ merges, and each round compares $O(n^2)$ pairs, so the closure loop performs polynomially many conversion tests and kernel checks in $n$. No function extensionality is involved: from $f = g$ and $a = b$, the closure proves $f(a) = g(b)$ by two transports.

**The unconditional gate.** A declaration may be introduced as `unconditional thm`. After the kernel checks its proof, it scans the leading $\Pi$-binders of the statement, in weak head normal form, and counts as a hypothesis every binder whose domain is not *concrete*, where the concrete domains are $\mathbb{N}$, $\mathbf{2}$, $\mathbf{1}$, certificate types $\mathsf{Cert}(D)$, and $\Sigma$-types and sums of concrete domains. An `unconditional` declaration with a hypothesis is rejected as `[FAIL | COND-BLK]` and counted as an unexpected failure. Every other proved theorem is labeled `[UNCONDITIONAL]` or `[CONDITIONAL: k hyps (...)]`, naming its hypotheses. The gate prevents a conditional result, for instance one that assumes its own key lemma, from being advertised as unconditional, whether it was written by a person or produced by automated search. In the version-$2$ run, all $14$ declarations marked `unconditional` pass and the gate fires $0$ times.

**Normalized failure diagnostics.** When a proof fails at an identity goal, the kernel reports both sides after normalization, the in-scope theorems whose conclusions unify with the goal (preferring those that leave fewer premises unassigned, and never one with a premise convertible to the goal itself), and an induction hint naming the variable of type $\mathbb{N}$ or $\mathbf{2}$ on which a recursor is stuck. For the deliberately stuck proof $\mathrm{refl} : n + 0 = n$, where $+$ recurses on its first argument, the kernel prints

```text
[FAIL   | MLTT-THM] stuck_add_zero : Type mismatch: refl requires
                                     convertible lhs and rhs
    lhs: nat_ind(lam(_) => Nat, n, zero, lam(k) => lam(ih) => succ(ih))
    rhs: n
    matching theorems: add_zero_r, add_zero, add_comm
    hint: try nat_ind on n
```

The regression test `nc/tests/verify-mltt-stage-a.mjs` runs this failure on both backends, together with eleven identity goals closed by `auto` (chained and reversed hypotheses, congruence under successors, binary application, application of equal functions to equal arguments, nested applications, pairs, projections and both injections, and the inductive step of $n + 0 = n$) and a negative probe asserting $a = c$ from $a = b$ alone, which the kernel rejects. It passes on both backends.

**Export parity.** The prover changes do not alter the Lean export of Paper $1$. The C backend regenerates `nc/lean_out/FTN.lean` byte for byte: 1,494,883 bytes, 9,553 lines, SHA-256 `c21042300365af6cb2bf7f2ec28c1140d646bd81f39c7e30d4355cffa77ca365`. The native backend's export differs from it in exactly one Lean comment line, the numeric witness of the tear probe `three_step_chiral_order_alive` described above; no declaration differs.

## 9. Scope

Theorem 5.5, the Fundamental Theorem of N, Theorem 6.8, the Constructive Ceiling Theorem, and their supporting sections are pure mathematics in dependent type theory and quaternion algebra; their claims concern only the mathematical objects constructed in this paper. Near's Hypothesis is the separate physical conjecture that empirical reality can be modeled on this extendable construction. It is motivated by Hilbert's sixth problem, is outside the scope of this paper (which states no physical derivation or experimental falsification criterion), and is left to separate empirical work.

The forcing and dichotomy results of Section 3 are proved inside the axiom-free type theory $\mathcal{T}$ over the preorders $2^{<\omega}$ and $\mathcal{M}_I = \mathbb{N} \times (I \to \mathbb{N} \to \mathbf{2})$, rather than over $\mathrm{ZFC}$, where (assuming $\mathrm{ZFC}$ is consistent) the Continuum Hypothesis is independent by the results of Gödel [5] and Cohen [3].

The results of Section 6 are polynomial identities and inequalities over $\mathbb{Q}$ and constructions in $\mathcal{T}$. The signed form $\mathrm{ds}^2$ is the quadratic form of signature $(1, 3)$ on the coordinates of a quaternion, the Hopf phase fiber is an identity in $\mathbb{H}$, and the Lyapunov sink is an inequality for a polynomial vector field on $\mathbb{H}$; none of them is asserted to describe spacetime or any other physical system. The refutation $\neg\,\mathrm{Hom}_0(\top, \bot)$ and the base-stage refutations of Proposition 5.4 are internal to $\mathcal{T}$, and the consistency of $\mathcal{T}$ itself is a metatheoretic question that this paper does not settle internally.

The results of Section 7 are theorems of $\mathcal{T}$ about $\mathbb{N}$, about polynomial expressions over $\mathbb{N}$, and about the polarized algebra $\mathcal{N}_u$. The Fundamental Theorem of Arithmetic and Hilbert's hotel are classical; what Section 7 adds is their construction without axioms, quotients or function extensionality, with every existential witnessed and every disjunction decided, packaged with the polarized and universe-level statements into a single term at stage $8$. The four pillars are names for the four factors of the type of Theorem 7.9; no claim is made that they describe a physical phase or a physical arrow of time. Section 8 describes the software that checks the development; its fixed points, hashes and logs are reproducible facts about that software on the stated commit and platform, not mathematical theorems.

## Acknowledgments

I thank Sam Altman and OpenAI for helping create the greatest technology in human history. I hope this is a very small part of what you had in mind when thinking of benefiting all of humanity.

I thank my girlfriend DEGAR for solving the last missing intuition of Near's Hypothesis, that N is all that there can be from all there is (only the mathematical foundation, the "quasi" half, is proved here; the physical conjecture itself is not proved and remains separate ongoing empirical work). I couldn't figure out why the universe would generate all the categories in the first place, or any at all for that matter. When asked, she answered at once, as if it were obvious: "God doesn't just play dice, 'cause he would eventually get bored."

I fear no man. But that WOMAN... she scares me.

Finally, I thank my family, and my mother above all. They are my little America; they are my home; there, I'm free to choose.

## Apologies

I'm sorry to my boss, Yorch, for being a very mediocre employee for the last couple of months. He provides me sustenance and lets me work from home. I owe you.

Finally, Santi, I'm sorry for everything I've put you through. You are the closest thing to a best friend I have, and I've been nothing but trouble.

It was truly an act of God that our paths ever crossed in the first place, and I came so close to missing it. I would have never treated my depression or ADHD, and I wouldn't have become anywhere near as ambitious, if it weren't for you coming into my life and showing me that life could be so much broader. I hope one day you can understand how much I owe you, and how sorry I am.

## Appendix A. Formal verification and reproduction

The formal development (written across five FTN source modules totaling 1,585 lines, namely `nc/ftn/FTN.n` (235 lines) and the four modules it imports, `01_logic_topos_forcing.n` (394), `02_omega_woodin_continuum.n` (481), `03_continuum_spine_and_universes.n` (200) and the ceiling module `04_n_theory_ceiling.n` (275), plus the 115-line algebra library `nc/lib/categories.n`) is exported to a single Lean 4.34.1 file, `nc/lean_out/FTN.lean` (9,553 lines), in the repository https://github.com/near-research-org/N. The first line of the file is `prelude`, so Lean's `Init` library is never loaded; the file has no `import` statements, no `axiom` declarations and no `sorry`. It defines its own standard inductive types (`PUnit`, `PProd`, `Empty`, `Eq`, `Bool`, `PNat`, `PSigma`, `PSum`, binary integers and rationals `QRat`), the NMLTT bootstrap types (`NEmpty`, `NUnit`, `NBool`, `NNat`, `NSum`, `NSig`, `NEq`, `NStaged`), quaternions over $\mathbb{Q}$, a reflective normalizer for polynomial identities, and sound checkers for ideal-membership and sum-of-squares certificates. Two of these declarations (`PUnit` and `PProd`) are preceded by `set_option bootstrap.inductiveCheckResultingUniverse false`, which is the same option core Lean uses for its own `PUnit`. The translation maps $U_0$ to $U_5$ to Lean's `Type 0` through `Type 5` using explicit wrapper lifts (`NULift` for universe cumulativity, `NPropLift` for lifting `Prop` algebraic claims into `Type 0`, and `NPropWitness.{_, 0}` for the witness-indexed certificate tags of Section 6.3, also in `Type 0`), so the closed development stays within `Type 0` through `Type 5`. It maps the universe-polymorphic declarations of Section 6 to Lean universe-polymorphic declarations in a level variable `nu_u`, with $U_{u}$ as `Type nu_u` and $\mathcal{N}_u$ in `Type (max 1 (nu_u + 1))`, which is $U_{u+1}$. Standalone Lean 4.34.1 checks all $302$ exported formal declarations ($260$ theorems and polynomial claims, of which $178$ carry type-theoretic certificates, $49$ reflective-normalization certificates, $27$ sum-of-squares certificates and $6$ ideal-membership certificates, plus $42$ explicit cross-stage reflection bindings), and `#print axioms` reports that none depends on any axiom; in particular `propext`, `Quot.sound` and `Classical.choice` are never used. Section 6 contributes $46$ of these declarations: $38$ theorems and claims ($15$ at stage $5$, $20$ at stage $6$ and $3$ at stage $7$) and $8$ reflections. The $30$ negative probes ($12$ paradox probes rejecting Girard self-typing $U_{k} : U_{k}$ at fixed and universe-polymorphic levels, the typing $\mathcal{N}_u : U_{u}$, and ill-typed proofs of $\mathbf{0}$ and of $\mathsf{t} = \mathsf{f}$; $7$ Löb probes rejecting same-stage reflection at stages $1$ to $4$, $6$ and $7$, two of them at stage $1$, in `FTN_Topos_NNO_Yoneda` and `FTN_Universe_Tower`; $4$ tear probes; and $7$ saddle probes; the paradox and Löb probes exercise Proposition 5.2) are checked natively by `nc` and emitted as comments in `FTN.lean`; the metatheoretic remarks (Proposition 5.2), Lemma 4.5's representation-theoretic proof, and the real-valued ODE/density interpretations of the rational polynomial certificates are given in prose. The file `FTN.lean` is generated deterministically by `nc` from `nc/ftn/FTN.n`, and the verification script rebuilds `nc` from source (verifying `stage1.c == stage2.c == stage3.c` byte for byte within the checkout), regenerates the Lean file, and compares it byte for byte with the committed copy.

From the repository root, with Nix and the pinned flake, to run the full pipeline (3-stage `nc` bootstrap, `nc check`, byte comparison, Lean check, and the axiom audit of all 302 declarations) and the flake checks:

```bash
nix run .#verify-ftn
nix flake check
```

Without Nix, with Lean 4.34.1 on the `PATH`, the same pipeline is:

```bash
./nc/verify_ftn.sh
```

To check the standalone Lean 4.34.1 file directly:

```bash
lean nc/lean_out/FTN.lean
```

From a controller checkout with the configured AWS NixOS runner:

```bash
nix develop --command lean-aws up --yes
nix develop --command lean-aws sync
nix develop --command lean-aws verify-ftn
nix develop --command lean-aws down --yes
```

Table 1 lists selected machine-checked declarations in `nc/lean_out/FTN.lean` and the results or subclaims they establish (the metatheoretic Proposition 5.2 and Lemma 4.5 are pen-and-paper arguments).

Table 1. Selected machine-checked declarations in `nc/lean_out/FTN.lean`.

| Result | Lean declaration |
|---|---|
| Theorem 2.2(i) | `FTN_Logic_And_Boundary.lawvere_fixed_point_pointwise`, `FTN_Logic_And_Boundary.lawvere_fixed_point` |
| Theorem 2.2(iii) | `FTN_Logic_And_Boundary.russell_no_naive_comprehension` |
| Theorem 2.4(i) | `FTN_Synthesis.chu_perp_involution` |
| Theorem 2.4(iii), (iv) | `FTN_Synthesis.no_third_witness`, `FTN_Synthesis.polarized_dn_completeness` |
| Theorem 2.6(iii), (iv) | `FTN_Topos_NNO_Yoneda.lambek_nat_iso`, `FTN_Synthesis.nno_unique_up_to_unique_iso` |
| Theorem 2.7(iii), (iv) | `FTN_Topos_NNO_Yoneda.omega_subobject_classifier_pullback`, `FTN_Topos_NNO_Yoneda.yoneda_lemma`, `FTN_Topos_NNO_Yoneda.yoneda_preserves_id`, `FTN_Topos_NNO_Yoneda.yoneda_preserves_comp`, `FTN_Topos_NNO_Yoneda.yoneda_full_faithful` |
| Theorem 2.9(iii) | `FTN_Syntactic_Forcing.root_forcing_independent` |
| Theorem 3.2(ii) | `FTN_Omega_Maximality.omega_maximality` |
| Theorem 3.5(iii), (iv) | `FTN_Woodin_Continuum_CH.shoenfield_upward_absoluteness`, `FTN_Woodin_Continuum_CH.shoenfield_downward_absoluteness`, `FTN_Woodin_Continuum_CH.shoenfield_extension_invariance`, `FTN_Woodin_Continuum_CH.cohen_forces_escape_ground` |
| Theorem 3.7(ii) | `FTN_Woodin_Continuum_CH.cohen_support_escape_obstruction` |
| Theorem 3.8(ii), (iii) | `FTN_Woodin_Continuum_CH.ch_strong_implies_lem`, `FTN_Woodin_Continuum_CH.kripke_ch_undecidable_at_every_stage` |
| Theorem 3.10(ii) | `FTN_Woodin_Continuum_CH.cantor_bendixson_perfect_tree_uncountable` |
| Theorem 4.2(iii) | `FTN_RecursiveCompass_Chain.ascending_worm_beats_swapped_compass_by_16` |
| Theorem 4.2(iv), (v) | `FTN_Polarized_Continuum_Pinch.pinch_8d_assoc_explode`, `FTN_Polarized_Continuum_Pinch.pinch_16d_norm_explode` |
| Theorem 4.3 (factors) | `FTN_Continuous_Rigidity.rigid_g0_eq_1`, `FTN_Continuous_Rigidity.rigid_g1_lock` |
| Theorem 4.4(ii) | `FTN_Polarized_Continuum_Pinch.lyapunov_4d_exact_split` |
| Theorem 4.6(v) | `FTN_Bochner_2Cell_Lichnerowicz.q3_bochner_gap_ge_two` |
| Theorem 4.7(ii) | `FTN_Async_T7_T5_Fusion.k4_t7_t5_exact_2343_571`, `FTN_Async_T7_T5_Fusion.k4_t7_t5_fuses_at_five` |
| Theorem 4.8(iv) | `FTN_RVW_163_ContinuumTower.rvw_tower_mitosis_prime_beta6` |
| Theorem 5.3(iii) | `FTN_Universe_Stage2.stage2_ref_rvw`, `FTN_Universe_Stage2.stage2_unified_record`, `FTN_Universe_Stage3.stage3_unified_record` |
| Proposition 5.4 | `FTN_Synthesis.stage0_consistency_shield`, `FTN_Synthesis.stage0_nontrivial_shield` |
| Theorem 5.5 | `FTN_Synthesis.ftn_theorem` |
| Theorem 5.3(v) | `FTN_HQ_Ceiling_Spine.ftn_a4_shell_commutes` |
| Theorem 6.2(i), (ii) | `FTN_HQ_Ceiling_Spine.hq_24cell_unit`, `FTN_HQ_Ceiling_Spine.hq_24cell_integral`, `FTN_HQ_Ceiling_Spine.hq_euclid_1plus3_split`, `FTN_HQ_Ceiling_Spine.hq_minkowski_disc_bridge`, `FTN_HQ_Ceiling_Spine.hq_compass_eq_4space`, `FTN_HQ_Ceiling_Spine.hq_compass_eig_bridge`, `FTN_HQ_Ceiling_Spine.hq_compass_sos` |
| Theorem 6.2(iii), (iv) | `FTN_HQ_Ceiling_Spine.hq_curv_eq_disc`, `FTN_HQ_Ceiling_Spine.hq_s4_amitsur_levitzki`, `FTN_HQ_Ceiling_Spine.hq_comm_ij_nonzero`, `FTN_HQ_Ceiling_Spine.hq_s3_ijk_exact` |
| Theorem 6.2(v)–(vii) | `FTN_HQ_Ceiling_Spine.hq_laver_self_dist`, `FTN_HQ_Ceiling_Spine.hq_hopf_s1_fiber`, `FTN_HQ_Ceiling_Spine.hq_lyap_exact`, `FTN_HQ_Ceiling_Spine.hq_lyap_contraction_sos` |
| Theorem 6.5(i), (ii) | `FTN_NTheory_Ceiling.NDual_involution`, `FTN_NTheory_Ceiling.NPlus_carriers`, `FTN_NTheory_Ceiling.NId`, `FTN_NTheory_Ceiling.NComp`, `FTN_NTheory_Ceiling.NComp_unit_left`, `FTN_NTheory_Ceiling.NComp_unit_right`, `FTN_NTheory_Ceiling.NComp_assoc` |
| Theorem 6.5(iii)–(v) | `FTN_NTheory_Ceiling.NDualHom`, `FTN_NTheory_Ceiling.NLiftHom`, `FTN_NTheory_Ceiling.NLift_commutes_dual`, `FTN_NTheory_Ceiling.NBuild`, `FTN_NTheory_Ceiling.NKill` |
| Theorem 6.5(vi) | `FTN_NTheory_Ceiling.NDual_NTop_eq_NBot`, `FTN_NTheory_Ceiling.NTop_terminal`, `FTN_NTheory_Ceiling.NBot_initial` |
| Theorem 6.5(vii), (viii) | `FTN_NTheory_Ceiling.bool_cases_ceiling`, `FTN_NTheory_Ceiling.unrefutable_u0_proves_pi01`, `FTN_NTheory_Ceiling.inl_ne_inr_ceiling`, `FTN_NTheory_Ceiling.N_generators_irreducible` |
| Theorem 6.7 | `FTN_NTheory_Ceiling.ftn_ceiling_stage6_core` |
| Theorem 6.8 | `FTN_Ceiling_Synthesis.ftn_ceiling_consistent`, `FTN_Ceiling_Synthesis.ftn_ceiling_explosion`, `FTN_Ceiling_Synthesis.ftn_ceiling_theorem` |

### A.1 Version 2 verification and reproduction

Version $2$ adds two source modules and leaves every file of version $1$ unchanged. The scaffold `nc/nt/FTN_v2_Scaffold.n` ($220$ lines) imports `nc/ftn/FTN.n` and the library `nc/lib/n_theory.n` and contains the stage-$5$ space `FTN_V2_HQ_Spine`, the stage-$6$ theory `FTN_V2_NTheory_Core` and the stage-$7$ theory `FTN_V2_Synthesis` of Section 7.1. The certificate `nc/nt/FTN_v2_4Pillar.n` ($988$ lines) imports the scaffold and contains the stage-$8$ theory `FTN_V2_Four_Pillars` of Sections 7.2–7.7. Checking the certificate checks the whole chain: the $302$ declarations and $30$ probes of version $1$, the $32$ declarations and $5$ probes of the scaffold (`𝒩_girard_all_u`, `𝒩_cannot_drop`, `𝒩_lob_stage6`, `ftn_v2_girard_blocked`, `ftn_v2_lob_blocked`), and the $64$ declarations ($60$ theorems and $4$ reflections) and $3$ probes (`girard_frontier`, `cantor_diagonal_fixed`, `strict_stage_frontier`) of stage $8$, for $398$ declarations and $38$ probes. Both the C backend `nc/bin/nc` and the native backend `nc/bin/nc-arm64` report $398$ proved, $38$ probes verified and $0$ unexpected failures, with no `COND-BLK` rejection.

The same exporter that produces `nc/lean_out/FTN.lean` turns the certificate into a single standalone Lean file (1,954,605 bytes) whose first line is `prelude`, with no `import`, no `axiom` and no `sorry`, carrying the $398$ declarations and the $38$ probes as comments. Lean 4.34.1 accepts $391$ of the $398$ declarations, including all $302$ of version $1$, all $32$ of the scaffold, Theorems 7.3, 7.6 and 7.7, and Theorem 7.8(ii), (iii) and (v) and irreflexivity; `#print axioms` reports that `FTN_V2_Synthesis.ftn_v2_theorem`, `fta_existence`, `fta_uniqueness`, `euclid_lemma`, `euclid_gcd_bezout`, `semiring_reflection`, `hilbert_hotel_iso` and `strict_stage_irreflexive` depend on no axiom. Lean rejects the remaining $7$, all stated at an arbitrary level $u$: `zero_ne_truth`, `all_universe_closure`, `downward_pi01_collapse`, `pi01_collapse`, `Decomposition_witness`, `VerticalFrontier_witness` and `ftn_v2_4pillar_theorem`. In $\mathcal{T}$, as in the N1 kernel, universes are cumulative, so $\mathbf{1}$, $\mathbf{0}$ and the identity types $b = \mathsf{t}$ over $\mathbf{2}$ are elements of $U_{u}$ and serve directly as carriers of $\top_u$ and $\bot_u$ and as arguments of $\neg_u$; Lean's `Type 0` is not contained in `Type nu_u`, and the exporter does not yet insert the `NULift` wrappers these seven declarations and the definitions of $\top_u$, $\bot_u$, $\mathsf{Dec}_u$ and the closure require. These seven theorems, and hence Theorem 7.9, are checked by the N1 kernel on both backends; their level-$0$ closure counterparts are the Lean-checked components of Theorems 6.8 and 7.1(iii). The generated version-$2$ Lean file is not committed; `nc/lean_out/FTN.lean` remains the committed Lean artifact.

From the repository root on Apple Silicon macOS, on the commit of this paper, the following commands reproduce every version-$2$ fact stated in Sections 7 and 8. The two native bootstraps run with no C compiler available; the C bootstrap needs `python3` and a C17 compiler.

```bash
CC=/bin/false nc/bootstrap.sh --arm64          # native fixed point from the seed
gzip -dc nc/seed/nc-arm64.gz | cmp - nc/bin/nc-arm64
otool -L nc/bin/nc-arm64                       # lists no library
nc/bootstrap.sh                                # C17 fixed point -> nc/bin/nc
CC=/bin/false nc/bootstrap.sh --arm64 nc/bin/nc   # seed reproduced via C path
gzip -dc nc/seed/nc-arm64.gz | cmp - nc/bin/nc-arm64
nc/bin/nc       check nc/nt/FTN_v2_4Pillar.n   # 398 proved, 38 probes
nc/bin/nc-arm64 check nc/nt/FTN_v2_4Pillar.n   # 398 proved, 38 probes
nc/bin/nc export-lean nc/ftn/FTN.n -o /tmp/FTN.lean
cmp /tmp/FTN.lean nc/lean_out/FTN.lean         # byte-identical
nc/bin/nc export-lean nc/nt/FTN_v2_4Pillar.n -o /tmp/FTNv2.lean
lean /tmp/FTNv2.lean                           # 391 accepted, 7 rejected
nc/tests/verify-arm64.sh
node --test nc/tests/verify-mltt-stage-a.mjs
```

To build and test the native server:

```bash
S=plugins/n1/server
nc/compile-arm64 $S/n1_graph.n $S/n1_render.n $S/n1_graph_cli.n \
  -o nc/bin/n1-graph-native
nc/compile-arm64 $S/n1_json.n $S/n1_graph.n $S/n1_render.n \
  $S/n1_chalkboard.n $S/n1_mcp.n -o nc/bin/n1-mcp-native
node --test plugins/n1/test/n1_mcp_native.test.mjs
```

On a fresh checkout the last test also builds the enforcement hook on first use, which can exceed the test's internal timeout; a second run passes. The version-$1$ pipeline (`nix run .#verify-ftn`, `./nc/verify_ftn.sh`) is unchanged.

Table 2 lists the declarations of version $2$ that establish the results of Section 7 (all in `FTN_V2_Four_Pillars` unless another module is named). The last column records whether standalone Lean 4.34.1 accepts the exported declarations; every row is checked by the N1 kernel on both backends.

Table 2. Declarations of version 2 in `nc/nt/FTN_v2_Scaffold.n` and `nc/nt/FTN_v2_4Pillar.n`.

| Result | Declaration | Lean 4 |
|---|---|---|
| Section 7.1, stage $5$ | `FTN_V2_HQ_Spine.ftn2_s4_refolds`, `FTN_V2_HQ_Spine.ftn2_primes_105`, `FTN_V2_HQ_Spine.ftn2_lyap_cancel`, `FTN_V2_HQ_Spine.ftn2_lyap_sink_sos` | yes |
| Theorem 7.1(i), (ii) | `FTN_V2_NTheory_Core.ftn_v2_stage6_core`; in `FTN_V2_NTheory_Core`: `𝒩∘`, `𝒩↑_commutes_dual`, `𝒩Build`, `𝒩Kill`, `unrefutable_u0_proves_pi01`, `𝒩_generators_irreducible` | yes |
| Theorem 7.1(iii) | `FTN_V2_Synthesis.ftn_v2_consistent`, `FTN_V2_Synthesis.ftn_v2_explosion`, `FTN_V2_Synthesis.ftn_v2_theorem` | yes |
| Theorem 7.3(i)–(iv) | `add_cancel_l`, `mul_cancel_l`, `euclid_div`, `bounded_minimum`, `dec_divides`, `exists_prime_divisor` | yes |
| Theorem 7.3(v)–(viii) | `euclid_gcd_bezout`, `euclid_lemma`, `factor_nonzero`, `fta_existence`, `remove_prime`, `fta_uniqueness`, `prime_non_degeneracy` | yes |
| Theorem 7.6 | `cayley_add_comp`, `cayley_mul_comp`, `cayley_add_reflect`, `cayley_mul_reflect`, `norm_sound`, `semiring_reflection` | yes |
| Theorem 7.7 | `finite_no_self_succ`, `add_cancel_l`, `hilbert_hotel_iso`, `disprove_cardinal_cancellation` | yes |
| Theorem 7.8(i) | `zero_ne_truth`, `all_universe_closure` | N1 only |
| Theorem 7.8(ii), (iii), (v) | `lift_witnesses`, `downward_refutation_collapse`, `asymmetry_cantor_escape`, `strict_stage_irreflexive` | yes |
| Theorem 7.8(iv) | `downward_pi01_collapse`, `pi01_collapse` | N1 only |
| Theorem 7.9 (factors) | `Irreducibility_witness`, `PrimeArithmetic_witness`, `PolynomialReflection_witness`, `PhaseDichotomy_witness` | yes |
| Theorem 7.9 | `Decomposition_witness`, `VerticalFrontier_witness`, `ftn_v2_4pillar_theorem` | N1 only |

## References

[1] S. A. Amitsur and J. Levitzki, Minimal identities for algebras, *Proc. Amer. Math. Soc.* 1 (1950), 449–463.

[2] M. Barr, *\*-Autonomous Categories*, with an appendix by P.-H. Chu, Lecture Notes in Math. 752, Springer, 1979.

[3] P. J. Cohen, The independence of the continuum hypothesis, *Proc. Nat. Acad. Sci. U.S.A.* 50 (1963), 1143–1148.

[4] J.-Y. Girard, *Interprétation fonctionnelle et élimination des coupures de l'arithmétique d'ordre supérieur*, Thèse d'État, Université Paris VII, 1972.

[5] K. Gödel, *The Consistency of the Continuum Hypothesis*, Annals of Mathematics Studies 3, Princeton University Press, 1940.

[6] H. Hopf, Über die Abbildungen der dreidimensionalen Sphäre auf die Kugelfläche, *Math. Ann.* 104 (1931), 637–665.

[7] A. Hurwitz, Über die Composition der quadratischen Formen von beliebig vielen Variablen, *Nachr. Ges. Wiss. Göttingen* (1898), 309–316.

[8] R. Laver, The left distributive law and the freeness of an algebra of elementary embeddings, *Adv. Math.* 91 (1992), 209–231.

[9] F. W. Lawvere, Diagonal arguments and cartesian closed categories, in *Category Theory, Homology Theory and their Applications II*, Lecture Notes in Math. 92, Springer, 1969, 134–145.

[10] A. Lichnerowicz, *Géométrie des groupes de transformations*, Dunod, Paris, 1958.

[11] M. H. Löb, Solution of a problem of Leon Henkin, *J. Symbolic Logic* 20 (1955), 115–118.

[12] P. Martin-Löf, *Intuitionistic Type Theory*, Bibliopolis, Naples, 1984.

[13] O. Reingold, S. Vadhan and A. Wigderson, Entropy waves, the zig-zag graph product, and new constant-degree expanders, *Ann. of Math.* 155 (2002), 157–187.

[14] J. R. Shoenfield, The problem of predicativity, in *Essays on the Foundations of Mathematics*, Magnes Press, Jerusalem, 1961, 132–139.

*Follow your curiosity, quell your pain.*
