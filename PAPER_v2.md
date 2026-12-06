# A Proof of the Mathematical Quasi-Theory of Everything

## Version 2: The Four-Pillar Fundamental Theorem of N

PedroAVJ  
Near Research  
Proved with a very early version of N1  
[Proof sources at 63e5b27](https://github.com/near-research-org/N/tree/63e5b277829b251157bd812f679c4698806c7012)

## Abstract

The Four-Pillar Fundamental Theorem of N gives a constructive foundation of mathematics within predicative Martin-Löf type theory with no added axioms. At each universe level $u$, one proof joins discrete arithmetic in the fixed type of natural numbers to infinite constructions in the polarized Chu algebra. It constructs a prime factorization of every positive natural number and proves that any two such factorizations agree in every multiplicity. For semiring expressions, equal polynomial normal forms give equal values under every natural-number valuation. Addition on natural numbers admits cancellation, while the Hilbert hotel maps give pointwise inverse functions between $\mathbf{1}+\mathbb{N}$ and $\mathbb{N}$.

The five generators of the polarized algebra are top at level zero, duality, tensor, morphism composition and universe lift. A positive point of top and a negative point of its dual, bottom, witness the two polarities. The irreducibility proof also exhibits two distinct positive points of $\top\oplus\top$. Among the Cayley-Dickson algebras of dimensions $2,4,8,16$, only the four-dimensional Hamilton quaternions combine associativity and a multiplicative squared norm with an order-sensitive real part of a triple product. A pair of Hurwitz-order products witnesses this dependence. The stage-$8$ theorem inherits the quaternionic pinch through its stage-$7$ certificate.

We call this a Mathematical Quasi-Theory of Everything because the same foundational rules apply at every level and the cumulative hierarchy has no last universe. For every $u$, the polarized universe object lies in $\mathcal N_{u+1}$ and has positive carrier $U_{u}$. This carrier belongs to $U_{u+1}$ and cannot itself be typed in $U_{u}$. At this vertical frontier witnesses and counter-witnesses lift, and refutations of the lifted negative carrier descend. Universal Boolean tests on the natural numbers are stable under double negation. Within each level, Cantor's diagonal excludes a pointwise enumeration of all Boolean predicates on a type by its own elements. Reflection from stage $s$ to stage $t$ requires $s<t$, so every stage excludes self-reflection. The N1 kernel checks the construction, and standalone Lean 4 verifies the exported theorem without axioms.

## 1. Introduction

The Four-Pillar Fundamental Theorem of N (Theorem 7.9) gives a constructive foundation of mathematics for discrete arithmetic and for infinite and transfinite constructions. The cardinal constructions range from the countable type $\mathbb{N}$ to Cantor space $\mathbb{N}\to\mathbf{2}$, which admits no pointwise enumeration by natural numbers. The universe hierarchy has a separate index $u$. In the fixed type $\mathbb{N}$, induction computes prime factorizations, proves uniqueness of their multiplicities and justifies polynomial reflection. The phase dichotomy makes the passage from finite arithmetic to an infinite type explicit. No natural number equals its successor, and $c+a=c+b$ implies $a=b$. On the type $\mathbb{N}$ itself, reserving $0$ for a new point and moving each $n$ to its successor gives the Hilbert hotel isomorphism $\mathbf{1}+\mathbb{N}\cong\mathbb{N}$.

Hurwitz's theorem restricts the dimension of a positive-definite real composition algebra with unit to $1$, $2$, $4$ or $8$ [7]. In dimension $2$ commutativity makes the real part of a triple product independent of order. In dimension $4$, $\operatorname{Re}((ij)k)=-1$ and $\operatorname{Re}((ji)k)=1$, although the product is associative and its squared norm is multiplicative. The octonions lose associativity, and the sedenions have zero divisors. Theorem 4.2 gives rational polynomial witnesses on both sides of dimension $4$.

We work in Martin-Löf type theory [12]. Lawvere's fixed point argument [9] rules out a pointwise surjection $A\to(A\to\mathbf{2})$ because Boolean negation has no fixed point. For polarized Chu spaces over $\mathbf{0}$, duality interchanges two carriers whose elements cannot coexist. Dualizing twice returns both carriers by reflexivity. For every $P:U_0$, a refutation of $P+\neg P$ would first give $\neg P$ and then contradict that very disjunct (Theorem 2.4). The categorical constructions distinguish equality of arrows in a hom type from pointwise equality of maps between types. A splitting oracle on binary prefixes admits a decoder that recovers each input bit. Diagonalizing against that decoder rules out a pointwise enumeration of the branches (Theorem 3.10).

N is the language in which we construct these witnesses. The Fundamental Theorem of N first appears at stage $4$ as a term in a type in $U_5$. Its components certify the quaternionic pinch and Lyapunov identity, prove double-negated excluded middle, and exhibit $(U_3,U_2,U_1,U_0)$ in the product $U_4\times U_3\times U_2\times U_1$. A universe level bounds the types in a statement. A stage records when a declaration becomes available for reflection, which requires a strict inequality $s<t$.

At stage $5$ the standard polynomial $s_4$ vanishes identically on $\mathbb{H}$, whereas $s_3(i,j,k)=-6$. At stage $6$ a certificate indexed by the stage-$4$ proof is paired with quaternion certificates and an object whose positive carrier is $U_0$. Stage $7$ uses its certificate to prove the next form of the theorem, with a morphism from the bottom polarized object to the top and a refutation of every morphism in the opposite direction. Section 6 gives this construction. Section 7.1 gives the parallel stage-$7$ witness used at stage $8$.

The five generators of the polarized Chu algebra are top at level zero, duality, tensor, composition of morphisms and lift to the next universe. They suffice to define bottom as the dual of top and sum as the dual of the tensor of the duals. The generator certificate at level zero uses the point of top, the counter-witness of bottom and the two distinct injections into the positive carrier of $\top\oplus\top$ (Theorem 7.1(ii)).

The title Mathematical Quasi-Theory of Everything refers to this fixed presentation, the four-dimensional quaternionic pinch and the rules of zero-axiom type theory. These same rules construct, for every $u$, an object of $\mathcal N_{u+1}$ whose positive carrier is $U_{u}$. Universe inversion puts that carrier strictly above level $u$ as a type (Proposition 5.2). Thus the foundation extends through the cumulative hierarchy without a final level. A proof first available at stage $s$ can be reflected only at a later stage.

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

(iii) Take $P(x) := \neg(x \in x)$. Comprehension yields $r$ with $r \in r \leftrightarrow \neg(r \in r)$. If $f:Q\to\neg Q$ and $g:\neg Q\to Q$, put $n(q):=f(q)(q)$. Then $n(g(n)):\mathbf{0}$. ∎

### 2.3 Polarized Chu spaces over the empty type

**Definition 2.3**. A *polarized Chu space over $\mathbf{0}$* is a triple $X = (X^+, X^-, \langle\cdot,\cdot\rangle_X)$ with $X^+, X^- : U_0$ and $\langle\cdot,\cdot\rangle_X : X^+ \to X^- \to \mathbf{0}$. These triples form the type $\mathrm{Chu}(\mathbf{0}) := \Sigma(P : U_0).\,\Sigma(N : U_0).\,(P \to N \to \mathbf{0})$, which lies in $U_1$. Elements of $X^+$ are *witnesses* and elements of $X^-$ are *counter-witnesses*. The *dual* is $X^\perp := (X^-, X^+, \lambda r\,p.\,\langle p, r\rangle_X)$. A *morphism* $X \to Y$ is a pair $f : X^+ \to Y^+$, $b : Y^- \to X^-$ together with $\langle f(p), r\rangle_Y = \langle p, b(r)\rangle_X$ for all $p, r$. This is the Chu construction of Barr and Chu [2] with dualizing object $\mathbf{0}$.

Every small type $A:U_0$ gives the Chu space $\widehat A:=(A,\neg A,\lambda a\,n.\,n(a))$. Its counter-witnesses are refutations of $A$.

**Theorem 2.4**.

(i) For every $X : \mathrm{Chu}(\mathbf{0})$, $(X^{\perp\perp})^+ = X^+$ and $(X^{\perp\perp})^- = X^-$ hold definitionally (and the pairing agrees up to $\eta$-equivalence for functions).

(ii) For $A,B:U_0$, every $f : A \to B$ lifts to a morphism $\widehat{A} \to \widehat{B}$ with backward map the contrapositive $n \mapsto n \circ f$.

(iii) For every $P : U_0$, $\neg(\neg P \times \neg\neg P)$: a refutation and a double negation cannot coexist.

(iv) For every $P : U_0$, $\neg\neg(P + \neg P)$.

*Proof.* (i) Dualizing twice swaps the carriers twice, so the carrier identities hold by reflexivity.

(ii) For $a : A$ and $n : \neg B$ both $\langle f(a), n\rangle$ and $\langle a, n \circ f\rangle$ reduce to $n(f(a))$, so the adjointness identity holds by reflexivity.

(iii) Given $(n, m) : \neg P \times \neg\neg P$, the term $m(n)$ lies in $\mathbf{0}$.

(iv) Let $k : \neg(P + \neg P)$. Then $\lambda p.\,k(\mathrm{inl}\,p) : \neg P$, and $k(\mathrm{inr}(\lambda p.\,k(\mathrm{inl}\,p))) : \mathbf{0}$. ∎

### 2.4 Categorical rigidity

**Definition 2.5**. A *small category* $\mathcal{C}$ has a type of objects in $U_0$, hom types $\mathcal{C}(A,B) : U_0$, identities and composition, with the unit and associativity laws stated as identities in the hom types. An object $T$ is *terminal* if there are maps $!_X : X \to T$ with $f = {!_X}$ for every $f : X \to T$. A type $E : U_0$ is *initial* if there is a map $E \to \mathbf{0}$ (which by $\mathrm{elim}_\mathbf{0}$ is equivalent to admitting a pointwise unique map to every type $X : U_0$). A type $N : U_0$ with $z : N$ and $s : N \to N$ is a *natural numbers object* if for every $X : U_0$, $x_0 : X$ and $\sigma : X \to X$ there is $u : N \to X$ with $u(z) = x_0$ and $u(s(n)) = \sigma(u(n))$, and every $v$ satisfying the same two equations agrees with $u$ pointwise.

**Theorem 2.6**.

(i) Any two terminal objects of a small category have canonical inverse arrows, and the components of any other isomorphism between them equal the canonical arrows.

(ii) Any two initial types $E_1, E_2$ are pointwise isomorphic, and every map $E_1 \to E_2$ agrees pointwise with the canonical one.

(iii) $(\mathbb{N}, 0, \mathrm{succ})$ is a natural numbers object, and $[0, \mathrm{succ}] : \mathbf{1} + \mathbb{N} \to \mathbb{N}$ is a pointwise isomorphism (Lambek).

(iv) Every natural numbers object $(N, z, s)$ has pointwise inverse maps to and from $\mathbb{N}$ preserving zero and successor, and any other maps satisfying those preservation equations agree with them pointwise.

*Proof.* (i) Write $!^j_X:X\to T_j$ for the arrow supplied by terminality of $T_j$. Take $f=!^2_{T_1}$ and $g=!^1_{T_2}$. Both $g\circ f$ and $\mathrm{id}_{T_1}$ equal $!^1_{T_1}$. Similarly $f\circ g=\mathrm{id}_{T_2}$. Terminality at each target identifies the two components of any other inverse pair with $f$ and $g$.

(ii) With $k_i : E_i \to \mathbf{0}$, define $f(x) := \mathrm{elim}_\mathbf{0}(k_1(x))$ and $g(y) := \mathrm{elim}_\mathbf{0}(k_2(y))$. Each required identity concerns an element $x$ of $E_1$ or $E_2$, and $k_i(x) : \mathbf{0}$ proves it.

(iii) The recursor of $\mathbb{N}$ gives $u$; uniqueness follows by induction on $n$, using congruence of $\sigma$ in the successor step. The inverse of $[0, \mathrm{succ}]$ sends $0$ to $\mathrm{inl}(\star)$ and $n + 1$ to $\mathrm{inr}(n)$; both composites are pointwise the identity, by induction on $\mathbb{N}$ and by case analysis on $\mathbf{1} + \mathbb{N}$.

(iv) Let $\phi : \mathbb{N} \to N$ be the recursor of $\mathbb{N}$ at $(z, s)$ and $\psi : N \to \mathbb{N}$ the universal map of $N$ at $(0, \mathrm{succ})$. Induction on $\mathbb{N}$ gives $\psi \circ \phi = \mathrm{id}$ pointwise. The maps $\phi \circ \psi$ and $\mathrm{id}_N$ both satisfy the recursion equations for $(z, s)$ in $N$, so the uniqueness clause of $N$ gives $\phi \circ \psi = \mathrm{id}$ pointwise. The declaration `FTN_Synthesis.nno_unique_up_to_unique_iso` gives the inverse pair. The recursion equations give preservation of zero and successor, and their uniqueness clauses identify any other preserving maps pointwise. ∎

### 2.5 Pullbacks, type-family comprehension, and the Yoneda lemma

Put $\Omega := U_0$, regarded as an element of $U_1$, with $\mathrm{true} : \mathbf{1} \to \Omega$ the constant map with value $\mathbf{1}$. For $P : B \to \Omega$ write $\{B \mid P\} := \Sigma(b : B).\,P(b)$, and for $\chi : B \to \mathbf{2}$ write $\{B \mid \chi\} := \Sigma(b : B).\,\chi(b) = \mathsf{t}$. The pullback of $f : A \to D$ and $g : B \to D$ is $A \times_D B := \Sigma(a : A).\,\Sigma(b : B).\,f(a) = g(b)$.

**Theorem 2.7**.

(i) For small types $A,B,D,X$, every commuting cone $(u,v,h)$ from $X$ over $f:A\to D$ and $g:B\to D$ admits a mediator into $A\times_D B$. Its first two projections are $u$ and $v$ pointwise. Any two mediators over the same $u,v$ therefore agree after either projection.

(ii) For $B:U_0$ and $\chi : B \to \mathbf{2}$, the first projection $\{B \mid \chi\} \to B$ is the equality pullback of $\mathsf{t} : \mathbf{1} \to \mathbf{2}$ along $\chi$ (with mediating maps agreeing pointwise on the $B$-projection).

(iii) (Propext-free type-family comprehension) For $B,X:U_0$ and $P : B \to \Omega$, every $(b, p) : \{B \mid P\}$ satisfies $P(b) \leftrightarrow \mathrm{true}(\star)$; every cone $(u, v)$ with $\Pi(x : X).\,\mathrm{true}(v(x)) \to P(u(x))$ lifts through the first projection $\{B \mid P\} \to B$ with mediators agreeing pointwise on the $B$-projection; and pointwise equivalent predicates $P \leftrightarrow Q$ induce logically equivalent total spaces $\{B \mid P\} \leftrightarrow \{B \mid Q\}$.

(iv) (Yoneda) For a small category $\mathcal{C}$, an object $A$ and a covariant functor $F : \mathcal{C} \to U_0$, natural transformations $\mathcal{C}(A, -) \Rightarrow F$ correspond bijectively, up to pointwise equality of components, to elements of $F(A)$. The contravariant Yoneda embedding $A \mapsto \mathcal{C}(A, -)$ from $\mathcal{C}^{\mathrm{op}}$ to covariant $U_0$-valued functors on $\mathcal{C}$ preserves identities and composition (reversing arrows, sending $f : B \to A$ to $\mathcal{C}(A, -) \Rightarrow \mathcal{C}(B, -)$) and is full and faithful up to pointwise equality of natural transformations.

*Proof.* (i) A cone $(u, v, h)$ from $X$ factors as $x \mapsto (u(x), v(x), h(x))$, and the $A$- and $B$-components of any other mediator agree pointwise with $u$ and $v$ by hypothesis.

(ii) An element $(b, p)$ of $\{B \mid \chi\}$ lies over $b$ with $\chi(b) = \mathsf{t}$, and any cone $(u, v, h)$ with $\chi(u(x)) = \mathsf{t}$ lifts to $x \mapsto (u(x), h(x))$, unique pointwise on the $B$-projection.

(iii) For $(b, p) : \{B \mid P\}$, the maps $\lambda \_.\,\star$ and $\lambda \_.\,p$ witness $P(b) \leftrightarrow \mathbf{1}$. A cone $(u, v)$ with $p_x:\mathrm{true}(v(x)) \to P(u(x))$ for each $x:X$ lifts to $x \mapsto (u(x), p_x(\star))$, and any other lift over $u$ has the same first projection. Pointwise equivalence $P \leftrightarrow Q$ acts fiberwise on second components. Both maps preserve the base point $b$.

(iv) Send $\alpha$ to $\alpha_A(\mathrm{id}_A)$ and $x : F(A)$ to $\alpha^x_X(h) := F(h)(x)$. Then $\alpha^x_A(\mathrm{id}_A) = F(\mathrm{id}_A)(x) = x$ by functoriality, and $\alpha^{\alpha_A(\mathrm{id})}_X(h) = F(h)(\alpha_A(\mathrm{id})) = \alpha_X(h \circ \mathrm{id}) = \alpha_X(h)$ by naturality. With $F = \mathcal{C}(B, -)$, sending $f : \mathcal{C}(B, A)$ to $\alpha^f : \mathcal{C}(A, -) \Rightarrow \mathcal{C}(B, -)$ (precomposition with $f$) is the bijection on hom sets, which gives fullness and faithfulness. The unit and associativity laws give preservation of identities and contravariant composition. ∎

### 2.6 Double negation and forcing on a splitting poset

The double-negation operator $\neg\neg$ is inflationary ($P \to \neg\neg P$), monotone, idempotent ($\neg\neg\neg\neg P \to \neg\neg P$, a consequence of $\neg\neg\neg P \to \neg P$), and preserves conjunction. Its classical laws under double negation include excluded middle $\neg\neg(P + \neg P)$, Peirce's law $\neg\neg(((P \to Q) \to P) \to P)$ and the De Morgan law $\neg(P \times Q) \to \neg\neg(\neg P + \neg Q)$.

**Definition 2.8**. The *splitting poset* $\mathbb{P}$ has three conditions $r$, $\ell$, $\rho$, with order $q \le p$ (read: $q$ extends $p$) defined by a $\mathbf{1}/\mathbf{0}$ lookup table taking value $\mathbf{1}$ when $q = p$ or $p = r$ and $\mathbf{0}$ otherwise. For the atom $G$ put $p \Vdash G$ if and only if $p = \ell$ (again via $\mathbf{1}/\mathbf{0}$), and put $p \Vdash \neg\varphi$ if no $q \le p$ forces $\varphi$.

**Theorem 2.9**.

(i) The order on $\mathbb{P}$ is reflexive and transitive, each order witness type has at most one inhabitant (via $\mathbf{1}$ and $\mathbf{0}$), and $\ell$ and $\rho$ have no common extension.

(ii) Both $p \Vdash G$ and $p \Vdash \neg G$ are downward monotone, and no condition forces both.

(iii) $\ell \Vdash G$ and $\rho \Vdash \neg G$, while $r$ forces neither $G$ nor $\neg G$.

(iv) Every $q \le r$ has an extension forcing $G$ or forcing $\neg G$. Hence $r$ forces $G \vee \neg G$ in the double-negation sense: for every $q \le r$, $\neg\neg\bigl(\Sigma(q' \le q).\,((q' \Vdash G) + (q' \Vdash \neg G))\bigr)$.

(v) As a category, $\mathbb{P}$ is small with terminal object $r$, and $\mathbb{P}^{\mathrm{op}}$ embeds fully and faithfully into covariant $U_0$-valued functors on $\mathbb{P}$ by Theorem 2.7(iv).

*Proof.* (i) is a finite case analysis, using uniqueness of $\star : \mathbf{1}$ and $\mathrm{elim}_\mathbf{0}$ for proof uniqueness. (ii) The only condition forcing $G$ is $\ell$, and the only $q \le \ell$ is $\ell$; negated forcing is monotone by transitivity, and $p \Vdash G$ together with $p \Vdash \neg G$ applied to $q = p$ gives $\mathbf{0}$. (iii) $\ell \Vdash G$ by definition. The sole extension of $\rho$ is $\rho$ itself, where $G$ fails. The root $r$ does not force $G$ since $r \neq \ell$, and it does not force $\neg G$ because its extension $\ell$ forces $G$. (iv) For $q = r$ or $q = \ell$ choose $\ell$; for $q = \rho$ choose $\rho$. The double-negation form follows from $P \to \neg\neg P$. (v) Every condition extends $r$, and order proofs are unique, so $r$ is terminal. ∎

Ordinary Kripke disjunction requires a disjunct at the current condition. At $r$ neither disjunct holds. Double-negation forcing asks for dense extensions, which (iv) supplies.

## 3. $\omega$-maximality, infinite Cohen forcing, and the continuum

### 3.1 Peano arithmetic and the internal $\omega$-rule

Addition and predecessor on $\mathbb{N}$ are defined by recursion. By induction one proves $0 \ne n + 1$, injectivity of the successor, $n + 0 = n$, $m + (n + 1) = (m + n) + 1$, commutativity and associativity of addition, and decidability of equality, $\Pi(a, b : \mathbb{N}).\,(a = b) + \neg(a = b)$.

**Definition 3.1**. A *formula* is an element of $\mathrm{Form} := U_0$. *Internal truth* (written $\mathrm{True}_\mathbb{N}$) is ambient type inhabitation, $\mathrm{True}_\mathbb{N}(\varphi) := \varphi$, and *$\omega$-provability* is $\mathrm{Prov}_\omega(\varphi) := \Pi(k : \mathbb{N}).\,\varphi$. A *theory* is a predicate $T : \mathrm{Form} \to U_0$. It is *sound* if $T(\varphi) \to \mathrm{True}_\mathbb{N}(\varphi)$ and *semantically complete* (called $\omega$-complete in the formalization) if $\mathrm{True}_\mathbb{N}(\varphi) \to T(\varphi)$, for all $\varphi$.

**Theorem 3.2**.

(i) $\mathrm{Prov}_\omega$ satisfies the $\omega$-rule: if $\mathrm{Prov}_\omega(\varphi(n))$ for every $n : \mathbb{N}$, then $\mathrm{Prov}_\omega(\Pi(n : \mathbb{N}).\,\varphi(n))$. It is sound and $\omega$-complete, closed under cut ($\mathrm{Prov}_\omega(\varphi)$ and $\mathrm{Prov}_\omega(\varphi \to \psi)$ give $\mathrm{Prov}_\omega(\psi)$), and consistent: $\neg\mathrm{Prov}_\omega(\mathbf{0})$.

(ii) Every sound theory is contained in $\mathrm{Prov}_\omega$, and no sound theory properly extends $\mathrm{Prov}_\omega$. Any two sound $\omega$-complete theories are pointwise equivalent, and $\mathrm{Prov}_\omega(\varphi) \leftrightarrow \mathrm{True}_\mathbb{N}(\varphi)$.

(iii) For all $a, b : \mathbb{N}$, either $\mathrm{Prov}_\omega(a = b)$ or $\mathrm{Prov}_\omega(\neg(a = b))$.

*Proof.* Evaluation at $0 : \mathbb{N}$ gives $\mathrm{Prov}_\omega(\varphi) \to \varphi$, and constant functions give $\varphi \to \mathrm{Prov}_\omega(\varphi)$, so $\mathrm{Prov}_\omega(\varphi) \leftrightarrow \mathrm{True}_\mathbb{N}(\varphi)$. Soundness, $\omega$-completeness and consistency follow at once. For the $\omega$-rule, given $h : \Pi n.\,\Pi k.\,\varphi(n)$, the term $\lambda k\,n.\,h(n)(k)$ proves the conclusion, and cut is pointwise application. A sound theory $T$ satisfies $T(\varphi) \to \mathrm{True}_\mathbb{N}(\varphi) \to \mathrm{Prov}_\omega(\varphi)$; if a sound $T'$ contains $\mathrm{Prov}_\omega$, then $T'(\varphi) \to \mathrm{True}_\mathbb{N}(\varphi) \to \mathrm{Prov}_\omega(\varphi)$, so the extension is not proper. Two sound $\omega$-complete theories are both equivalent to $\mathrm{True}_\mathbb{N}$. Part (iii) is decidable equality on $\mathbb{N}$ composed with $\varphi \to \mathrm{Prov}_\omega(\varphi)$. ∎

**Remark 3.3**. Here a formula is a small type. Evaluation at $0$ and the constant function identify $\mathrm{Prov}_\omega(\varphi)$ and $\varphi$ up to logical equivalence. Maximality in Theorem 3.2(ii) is therefore relative to inhabitation in the ambient theory. The variable $\varphi$ ranges over small types, and $\mathrm{Prov}_\omega$ takes no argument coding a derivation.

### 3.2 Infinite binary-prefix forcing, constant predicates, and support escape

**Definition 3.4**. Let $\mathrm{lt} : \mathbb{N} \to \mathbb{N} \to \mathbf{2}$ be defined by recursion: $\mathrm{lt}(a, 0) := \mathsf{f}$, $\mathrm{lt}(0, b + 1) := \mathsf{t}$ and $\mathrm{lt}(a + 1, b + 1) := \mathrm{lt}(a, b)$. Put $a < b := (\mathrm{lt}(a, b) = \mathsf{t})$ and $a \le b := a < b + 1$. By induction, $\neg(n < n)$, $n < n + 1$, $a < b \to a < b + 1$, $a < b \le c \to a < c$, $\le$ is transitive, and $a < b \to \Sigma(d : \mathbb{N}).\,d + (a + 1) = b$.

The *infinite binary-prefix preorder* $2^{<\omega}$ has as conditions the pairs $p = (|p|, s) \in \mathbb{N} \times (\mathbb{N} \to \mathbf{2})$, and we write $p(k) := s(k)$; the condition $p$ represents the finite binary prefix $(p(0), \ldots, p(|p| - 1))$ with a specified tail on $k\ge |p|$. The extension relation ignores that tail. The root is $r_0 := (0, \mathrm{const}_\mathsf{f})$. Extension $q \le p$ means $|p| \le |q|$ and $q(k) = p(k)$ for all $k < |p|$. For $b \in \mathbf{2}$, the one-bit extension $p^{\frown} b$ has length $|p| + 1$, agrees with $p$ at every $k < |p|$, and takes the value $b$ at every $k \ge |p|$.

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

*Proof.* (i) Reflexivity uses $|p| < |p| + 1$ and the identity on bits. If $r \le q \le p$, then $|p| \le |r|$ by transitivity of $\le$, and for $k < |p|$ we have $k < |q|$ by $k < |p| \le |q|$, so $r(k) = q(k) = p(k)$. The length condition for $p^{\frown} b \le p$ follows from $|p| < |p| + 2$. For the bit condition, $\mathrm{lt}(k, |p|) = \mathsf{t}$ for $k < |p|$ selects the old bit. Since $\mathrm{lt}(|p|, |p|) = \mathsf{f}$, the bit of $p^{\frown} b$ at $|p|$ is $b$. If $r \le p^{\frown}\mathsf{t}$ and $r \le p^{\frown}\mathsf{f}$, then $|p| < |p| + 1$ gives $\mathsf{t} = r(|p|) = \mathsf{f}$, which is impossible.

(ii) If $q \le p$ and $r \le q$, then $r \le p$ by (i), so the hypothesis at $r$ applies. For excluded middle, let $q \le p$ and let $k$ refute $\Sigma(r \le q).\,(\Phi \vee \neg\Phi)(r)$. Apply $k$ to $q$, with $q \le q$ and the right disjunct $\Pi(r \le q).\,\neg\Phi(r)$; this disjunct holds because $r \le q$ and $\Phi(r)$ would give $k$ the witness $r$ with the left disjunct. Consistency follows from (iii): $\models_\omega \underline{\mathbf{0}}$ gives $r_0 \Vdash \underline{\mathbf{0}}$, hence $\neg\neg\mathbf{0}$, which applied to the identity of $\mathbf{0}$ yields an element of $\mathbf{0}$.

(iii) Given $h : P$, $p$, $q \le p$ and a refutation $k$, apply $k$ to $q$ with $q \le q$ and $h$. Conversely, instantiate $p \Vdash \underline{P}$ at $q=p$. Any refutation of $P$ refutes $\Sigma(r\le p).\,P$ by projection, contrary to the resulting double negation. If $P + \neg P$, then $p \Vdash \underline{P}$ gives $P$: in the right case, $\neg P$ contradicts $\neg\neg P$. Upward forcing then gives $q \Vdash \underline{P}$, and the converse is symmetric.

(iv) Put $q := p^{\frown}\,\overline{g(|p|)}$. Then $q \le p$ by (i), $|p| < |q|$, and $q(|p|) = \overline{g(|p|)} \ne g(|p|)$ since negation on $\mathbf{2}$ has no fixed point. For the forcing statement, given $q \le p$, the condition supplied by the first part at $q$ is an $r \le q$ with $D_g(r)$, which refutes any refutation. ∎

**Remark 3.6**. Shoenfield's theorem concerns $\Sigma^1_2$ formulas of second-order arithmetic with real parameters [14]. In Theorem 3.5(iii) the predicate is constant on the prefix preorder. In fact $p\Vdash\underline P$ is equivalent to $\neg\neg P$ at every prefix. For the converse to (iii), fix $q\le p$. The map $a\mapsto(q,\mathrm{refl}_{\le},a)$ sends $P$ into $\Sigma(r\le q).\,P$, so its double negation sends $\neg\neg P$ to the required forcing witness. Thus prefix invariance holds for every constant predicate. Decidability further identifies this forcing condition with $P$.

Let $I : U_0$ have decidable equality. The *synchronized-prefix multi-index preorder* $\mathcal{M}_I := \mathbb{N} \times (I \to \mathbb{N} \to \mathbf{2})$ has conditions $p = (|p|, s)$, written $p(i, k) := s(i)(k)$, and $q \le p$ means $|p| \le |q|$ and $q(i, k) = p(i, k)$ for all $i : I$ and $k < |p|$. Every condition of length $|p|$ fixes the first $|p|$ bits simultaneously across all $i : I$, so its visible part is a finite string of elements of $\mathbf{2}^I$. The raw condition also carries an unused tail. In finite-support forcing $\mathrm{Fn}(I\times\omega,2)$ only finitely many coordinates are specified. For $i_0 : I$ and $b_h, b_o \in \mathbf{2}$, let $p^{\frown}_{i_0}(b_h, b_o)$ have length $|p| + 1$, agree with $p$ at every $k < |p|$, and at $k \ge |p|$ take the value $b_h$ at index $i_0$ and $b_o$ at every index $i \ne i_0$; the case split uses decidable equality on $I$. As in Theorem 3.5(i), $p^{\frown}_{i_0}(b_h, b_o) \le p$ and its bit at $(i_0, |p|)$ is $b_h$. A map $F : \mathcal{M}_I \to \mathbb{N} \to \mathbf{2}$ is *supported on* $J : I \to U_0$ if, whenever $|p_1| = |p_2|$ and $p_1(j, k) = p_2(j, k)$ for all $j$ with $J(j)$ and all $k : \mathbb{N}$, we have $F(p_1, n) = F(p_2, n)$ for all $n : \mathbb{N}$.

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

**Definition 3.9**. A *decidable prefix predicate* is a map $T : 2^{<\omega} \to \mathbf{2}$, and $p \in T$ means $T(p) = \mathsf{t}$ ($T$ may depend on the stored tail and need not be prefix closed). A *splitting oracle* for $T$ is a pair of maps $L, R : 2^{<\omega} \to 2^{<\omega}$ such that $r_0 \in T$ and, for every $p \in T$, $L(p) \in T$ with $L(p) \le p^{\frown}\mathsf{f}$ and $R(p) \in T$ with $R(p) \le p^{\frown}\mathsf{t}$. At each step the next bit selects one of these two specified extensions. The set of *infinite branches* $[T] : 2^{\mathbb{N}} \to U_0$ asks for arbitrarily long $p \in T$ matching $y$ below $|p|$:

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

(ii) Let $e$ be a pointwise enumeration of $[T]$. Put $z(k) := \overline{\Psi(e(k))(k)}$ and $y := \Phi(z)$. By (i), $y \in [T]$, so there is $n$ with $e(n)(k) = y(k)$ for all $k$. The decoder reads only values of its argument, so induction on $k$ gives $u(e(n), k) = u(y, k)$, and therefore $\Psi(e(n))(n) = \Psi(y)(n) = z(n) = \overline{\Psi(e(n))(n)}$, which is impossible. ∎

## 4. The quaternionic pinch, metric rigidity, and polynomial dynamics

In this section, $\mathbb{H}$ is the Hamilton quaternion algebra with basis $1, i, j, k$, $i^2 = j^2 = k^2 = ijk = -1$, and coefficients in $\mathbb{Q}$. Polynomial identities extend to $\mathbb{R}$ coefficientwise, and the same sums of squares remain nonnegative there. For $q = w + xi + yj + zk$ put $\bar q := w - xi - yj - zk$, $\operatorname{Re} q := w$, $\|q\|^2 := w^2 + x^2 + y^2 + z^2$ (the reduced, or squared Euclidean, norm) and $\langle p, q\rangle := \operatorname{Re}(p\bar q)$. A quaternion is *pure* if $\operatorname{Re} q = 0$. The Hurwitz order of integral quaternions in $\mathbb{H}$ contains $P_3 := 1 + i + j$, $P_5 := 2 + i$ and $P_7 := 2 + i + j + k$, of squared norms $3$, $5$ and $7$. The formal certificates in this section concern polynomial identities and inequalities over $\mathbb{Q}$. Reflective normalization verifies the identities. For inequalities on semialgebraic sets, the certificate expresses the difference, modulo the defining equations, as a sum of squares with nonnegative rational weights and terms that are nonnegative under the stated hypotheses.

### 4.1 Monotone potential and directed cost

**Proposition 4.1**. Let $\phi_A \ge \phi_B \ge \phi_C$ and $\varepsilon \ge 0$ be rational, and put $e(X, Y) := \phi_X - \phi_Y$. Then $e(A, B) \ge 0$, $e(A, C) = e(A, B) + e(B, C)$ and $e(A, A) = 0$, and $-(1 + \varepsilon) \ge 0$ fails.

*Proof.* Subtract consecutive potentials and telescope. The last inequality fails at every point since $1+\varepsilon\ge1$. ∎

The cost $e$ is nonnegative along every chain $A \to B \to C$ and additive under composition. If a step $A \to B$ carries strictly positive cost $1 + \varepsilon$ ($\varepsilon \ge 0$), additivity $e(A, B) + e(B, A) = e(A, A) = 0$ forces $e(B, A) = -(1 + \varepsilon)$, which is strictly negative. An inverse step therefore lies outside the nonnegative-cost relation.

### 4.2 The two-sided pinch at dimension four

The complex slice is $\{w+xi:w,x\in\mathbb{Q}\}$ over $\mathbb{Q}$ and identifies with $\mathbb{C}$ after extension to $\mathbb{R}$. Octonions are pairs $(a_L, a_R) \in \mathbb{H}^2$ with the Cayley-Dickson product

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

Among the Cayley-Dickson algebras of dimension $2$, $4$, $8$ and $16$, only $\mathbb{H}$ is associative, has multiplicative squared norm and has a three-step real-part trace $\operatorname{Re}((ab)c)$ that depends on the order of its factors.

### 4.3 Metric rigidity

**Theorem 4.3**. Let $g_0, g_1, g_2, g_3 \ge 0$ and $N_g(q) := g_0 w^2 + g_1 x^2 + g_2 y^2 + g_3 z^2$. Suppose $g_0$ is invertible (excluding the trivial zero form) and $N_g$ is multiplicative on the five basis products $1 \cdot 1$, $i \cdot i$, $j \cdot j$, $k \cdot k$ and $i \cdot j = k$, that is,

$$
g_0^2 = g_0, \quad g_1^2 = g_2^2 = g_3^2 = g_0, \quad g_1 g_2 = g_3 .
$$

Then $g_0 = g_1 = g_2 = g_3 = 1$. Thus the squared Euclidean norm is the unique nondegenerate nonnegative diagonal form in the Hamilton basis satisfying the five equations.

*Proof.* Multiplying $g_0^2=g_0$ by the inverse of $g_0$ gives $g_0=1$. For $m=1,2,3$ the certificates give $(g_m-1)(g_m+1)=0$ and $g_m+1\ge1$. Cancelling the positive factor yields $g_m=1$. ∎

The rational constant in Theorem 4.6(ii) is the unique solution $\mu=\tfrac43$ of $\tfrac94\mu=3$.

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

Away from $q=0$ the derivative is strictly negative for $\gamma>0$, zero for $\gamma=0$, and strictly positive for the anti-damped field. At the origin it vanishes in all three cases.

### 4.5 Compass shells and auxiliary discrete estimates

Let $A_4$ act on pure quaternions as the rotation group of the tetrahedron, that is, by cyclic permutations of $(x, y, z)$ combined with an even number of sign changes. For $q = w + \vec u$ write $q_g := w + g\vec u$ and define the *compass operator*

$$
C_q(v) := \frac{1}{12}\sum_{g \in A_4} q_g\, v\, \bar q_g \qquad (v \text{ pure}).
$$

**Lemma 4.5**. $C_q(v) = \lambda(q)\,v$ for every pure $v$.

*Proof.* For $q = w + \vec u$, $q v \bar q = (w^2 - |\vec u|^2)v + 2(\vec u \cdot v)\vec u + 2w\,\vec u \times v$. The even sign changes cancel each coordinate in the average of $g\vec u$ and each off-diagonal entry in the average of $(g\vec u)(g\vec u)^{\mathsf T}$. Cyclic permutations make the diagonal entries equal. Their sum is $|\vec u|^2$, so the second average equals $\tfrac13|\vec u|^2I$. So $C_q(v) = (w^2 - \tfrac13|\vec u|^2)v = \lambda(q)v$. ∎

**Theorem 4.6** (Compass shells and discrete Dirichlet-energy bounds). Let $p, q \in \mathbb{H}$, $v$ pure, and let $f = (f_1, f_2, f_3, f_4)$ be a real-valued function on the vertices of $K_4$ with $\sum f_i = 0$ and $\sum f_i^2 = 1$. Write the Dirichlet energy on $K_4$ as $\mathcal{E}_{K_4}(f) := \sum_{a < b}(f_a - f_b)^2$.

(i) $C_p C_q = C_q C_p$. If $q^{(0)}, \ldots, q^{(3)}$ are the four cyclic permutations of the coordinates $(w, x, y, z)$ of $q$, then $\sum_m \lambda(q^{(m)}) = 0$ and $\sum_m C_{q^{(m)}}(v) = 0$.

(ii) If $\|q\|^2 = 1$, then $-\tfrac13 \le \lambda(q) \le 1$. For the non-unit pure quaternion $q = i + j + k$ (which has $\|q\|^2 = 3$ and $\lambda(q) = -1$), the normalized gap $1 - \lambda(q)/\|q\|^2 = 1 - \lambda(q)/3$ equals $\tfrac43$, and $\tfrac94\cdot\tfrac43=3$. Over $\mathbb{R}$ the unit quaternion $q/\sqrt3$ gives the same gap, $1-\lambda(q/\sqrt3)=\tfrac43$.

(iii) $\mathcal{E}_{K_4}(f) = 4$. Hence $\beta\,\mathcal{E}_{K_4}(f) \ge 9$ for every $\beta \ge \tfrac94$, while $2\,\mathcal{E}_{K_4}(f) - 9 \ge 0$ fails.

(iv) For $c \ge 0$, $c(a^2 + b^2) \pm 2cab \ge 0$.

(v) On the cube $Q_3$, every real-valued function $f$ with zero mean satisfies $\mathcal{E}_{Q_3}(f) \ge 2\|f\|^2$, where $\|f\|^2 := \sum_{u \in Q_3} f(u)^2$ and $\mathcal{E}_{Q_3}(f)$ sums $(f(u) - f(u'))^2$ over the $12$ edges.

(vi) If $\kappa, d \ge 0$, $\mu = \kappa + d$ and $\beta\kappa = 3 + d'$ with $\beta, d' \ge 0$, then $\mu^2 - \kappa\mu = \mu(\mu - \kappa)$, $\mu \ge \kappa$ and $\beta\mu \ge 3$. The $2$-skeleton of the tetrahedral prism $\Delta^3\times[0,1]$ has $8$ vertices and $16$ edges. Its two end tetrahedra contribute eight triangular faces, and the six edges of $\Delta^3$ sweep out six squares. Thus its Euler characteristic is $8-16+14=6$.

(vii) For $v_A, v_B, \beta, w \ge 0$,

$$
(v_A + v_B)^3 - \bigl(v_A^3 + v_B^3 + \beta(v_A + v_B)^2 w\bigr) = 3v_Av_B(v_A + v_B) - \beta(v_A + v_B)^2 w,
$$

which at $v_A = v_B = V$ equals $2V^2(3V - 2\beta w)$.

*Proof.* (i) By Lemma 4.5 each $C_q$ is a scalar. The sum of $4w^2$ over the four cyclic permutations is $4\|q\|^2$, which cancels $4\|q\|^2$.

(ii) $\lambda(q) = \tfrac13(4w^2 - 1)$ with $0 \le w^2 \le 1$; for $q = i + j + k$, $\|q\|^2 = 3$ and $\lambda(q) = -1$, so $1 - \lambda(q)/\|q\|^2 = 1 + \tfrac13 = \tfrac43$.

(iii) $\sum_{a<b}(f_a - f_b)^2 = 4\sum f_a^2 - (\sum f_a)^2 = 4$.

(iv) The left side is $c(a \pm b)^2$.

(v) Expand $f = \sum_{\emptyset \ne S \subseteq \{1,2,3\}} c_S \chi_S$ in the seven nonconstant Walsh characters, a basis of the zero-mean subspace on $Q_3$. The certificate gives the sum of squares directly in the Walsh coordinates $c_S$. Then $\|f\|^2 = 8\sum c_S^2$ and $\mathcal{E}_{Q_3}(f) = 16\sum |S|\,c_S^2$, so $\mathcal{E}_{Q_3}(f) - 2\|f\|^2 = 16\sum(|S| - 1)c_S^2 \ge 0$.

(vi) $\beta\mu - 3 = \beta d + d' \ge 0$; the rest is arithmetic.

(vii) $(v_A + v_B)^3 - v_A^3 - v_B^3 = 3v_Av_B(v_A + v_B)$. ∎

The energy bound on $Q_3$ is attained by any Walsh character with $|S|=1$. Thus the gaps are exactly $2$ on $Q_3$ and $4$ on $K_4$. The scalar comparison in (vi) uses $\mu-\kappa=d\ge0$ and $\beta\kappa-3=d'\ge0$. These scalar hypotheses give the comparison with Lichnerowicz's curvature bound [10].

For $v_A, v_B, w > 0$ the bridge term of Theorem 4.6(vii) is $B_\beta := 3v_Av_B(v_A + v_B) - \beta(v_A + v_B)^2 w$. It is nonpositive exactly when $\beta \ge \beta_\ast$, where

$$
\beta_\ast(v_A, v_B, w) := \frac{3v_Av_B}{(v_A + v_B)\,w}.
$$

We say that the pair *fuses* at $\beta$ if $\beta \ge \beta_\ast$ and *splits* otherwise.

**Theorem 4.7** (Algebraic fusion thresholds).

(i) Let $d \ge g \ge 0$ and $x, y \in \mathbb{R}$, and put $\mathcal{V} := d(x^2 + y^2) + 2gxy$ and $\mathcal{X} := (dx + gy)(dy + gx)$. Then $(d + g)\mathcal{V} - 2\mathcal{X} = d(d - g)(x - y)^2 \ge 0$, and the left side vanishes identically when $g = d$.

(ii) (Designated $T_7/T_5$ input pair) For the rational inputs $x = \tfrac37$, $y = \tfrac1{15}$, $v_A = 3x^2 + xy$, $v_B = 3y^2 + xy$ and $w = xy$, we have $\beta_\ast = \tfrac{2343}{571} < 5$, so the pair fuses at $\beta = 5$.

(iii) (Symmetric input pair) At $v_A = v_B = 4$ and $w = 1$, $\beta_\ast = \tfrac{3 \cdot 4 \cdot 4}{(4 + 4) \cdot 1} = 6$. At $\beta = 5$, $B_5 = 8^3 - (4^3 + 4^3 + 5 \cdot 8^2) = 64 > 0$, so the pair splits.

*Proof.* (i) Expanding, the left side is $d(d - g)x^2 + d(d - g)y^2 - 2d(d - g)xy = d(d - g)(x - y)^2$, and $d(d - g) \ge 0$. (ii) The equation $571 \cdot 3v_Av_B = 2343\,(v_A + v_B)w$ is an identity of rational numbers, and $5 \cdot 571 = 2855 > 2343$. (iii) $\beta_\ast = 3 \cdot 16 / 8 = 6$, and $B_5 = 3 \cdot 16 \cdot 8 - 5 \cdot 64 = 64$. ∎

**Theorem 4.8** (An RVW-inspired scalar recurrence at $q = 163$). Let $s_G, d_G, d_H \ge 0$, $B := s_G + d_G$ and $s_H := B^2 - d_H$.

(i) Put $s(q) := 10/q$, where $10 = 2(2(1 + 1) + 1)$. Then $s(q) \le \tfrac1{16}$ for $q \ge 160$.

(ii) At $q = 163$ (the least prime $\ge 160$), $\tfrac{10}{163} \le \tfrac1{16}$ and $\bigl(\tfrac{10}{163}\bigr)^2 \le \tfrac14$; the quadratic map $s \mapsto 4s^2$ fixes $\tfrac14$.

(iii) $4B^2 - 2(s_G^2 + s_H) \ge 0$.

(iv) For $\mu := 1 - \tfrac12 = \tfrac12$, the threshold inequality $\beta\mu \ge 3$ holds for every $\beta \ge 6$ and fails at $\beta = 5$.

*Proof.* (i), (ii) and (iv) are rational arithmetic. For (iii), $4B^2 - 2s_G^2 - 2s_H = 2B^2 - 2s_G^2 + 2d_H = 2d_G^2 + 4s_Gd_G + 2d_H \ge 0$. ∎

The recurrence in Theorem 4.8 is a scalar estimate inspired by the zig-zag graph product of Reingold, Vadhan and Wigderson [13].

## 5. Stratified universe tower and the Fundamental Theorem of N

### 5.1 Stages and reflection

**Definition 5.1**. A *stratified development* has stages indexed by $0,\ldots,m$ for some $m:\mathbb{N}$. A stage may use its own previously checked declarations. An explicit *cross-stage reflection* from $s$ into $t$ introduces a binding to a previously verified declaration and requires $s<t$. The universe rules are $U_{k}:U_{k+1}$ and $U_{k}\subseteq U_{k+1}$. Version 1 uses $m=7$ and version 2 uses $m=8$.

For a checked polynomial declaration with exported proposition $P$, the Lean type `N1.PropLift` at level $0$ stores a proof of $P$. The quantifiers and hypotheses of $P$ come from the source declaration. These small types can occur in dependent sums alongside certificates of earlier theorems.

**Proposition 5.2** (Metatheoretic universe and reflection discipline).

(i) For every $k$, the judgment $U_{k} : U_{k}$ is not derivable in $\mathcal{T}$.

(ii) No stage issues a cross-stage reflection of a theorem of its own stage.

*Proof.* (i) By universe inversion (together with the fact that distinct universe levels are not definitionally equal under conversion), the universe rule first assigns $U_{j}$ to $U_{j+1}$, and cumulativity may raise this level. Thus every derivable judgment $U_{j}:U_{k}$ has $j<k$. (ii) Explicit reflection from $s$ to $t$ requires $s < t$, and $<$ is irreflexive. ∎

Universe inversion is a statement about derivations. The native checker also rejects individual instances of self-typing and same-stage reflection. Girard's paradox concerns self-typing [4]. Löb's theorem concerns a provability predicate and its derivability conditions [11]. Here the restriction on reflection is the numerical test $s<t$. The universe rule applies at each level $k$. The closed stage-$4$ result uses universes through $U_5$, and the polymorphic constructions of Section 6 use $U_{u}$, $U_{u+1}$ and $U_{u+2}$.

**Theorem 5.3** (The tower).

(i) (Stage $0$) Stage $0$ proves Theorem 2.2, the internal statements of Section 3, and the polynomial claims underlying Section 4. It also checks $U_0:U_1$, $U_1:U_2$ and $U_0:U_2$.

(ii) (Stage $1$) Stage $1$ proves Theorems 2.6(i), (iii), 2.7 and 2.9, and reflects the surjectivity forms of Lawvere's and Cantor's theorems from stage $0$. Here $U_2:U_3$ and $(U_0,U_1,U_2):U_1\times U_2\times U_3$ in $U_4$. Let $S_0:U_0$ be the product of the directed-cost, compass, energy, fusion and recurrence certificates selected in `FTN_Universe_Tower`. The record $R_1:=\Sigma(B:U_1).\,S_0\times(\Pi(A:U_0).\,A\to A)$ in $U_2$ has inhabitant $(U_0,s_0,\lambda A\,a.\,a)$, where $s_0$ is the tuple of their proofs.

(iii) (Stages $2$ and $3$) Stage $2$ reflects $R_1$ and the stage-$1$ binding for the scalar recurrence, and pairs the inhabitant of $R_1$ with its certificate in a record of type $R_2:U_3$. Stage $3$ uses the inhabitant of $R_2$ and its certificate to construct a record of type $R_3:U_4$.

(iv) (Stage $4$) Stage $4$ reflects declarations from stages $0$, $1$ and $3$. It proves Theorem 2.4, Theorem 2.6(ii), (iv), and Proposition 5.4.

(v) (Stages $5$, $6$ and $7$) Stage $5$ reflects compass-shell commutation from stage $0$ and proves Theorem 6.2. Stage $6$ reflects Theorem 5.5 from stage $4$ and the quaternion certificates specified in Section 6.3 from stage $5$. It proves Theorems 6.5 and 6.7. Stage $7$ reflects Theorem 6.7 and proves Theorem 6.8.

*Proof.* At stage $1$ the chosen value of $B$ is $U_0$. At stage $2$ we take $U_1$ together with the stage-$1$ record and its certificate. At stage $3$ we take $U_2$ together with the stage-$2$ record and its certificate. The indicated universe memberships follow from $U_{k}:U_{k+1}$. Each reflection has a strictly smaller source stage. ∎

**Proposition 5.4** (Two internal base-stage refutations). At stage $4$, for the base-stage types $\mathbf{1}, \mathbf{0}, \mathbf{2} : U_0$, we have $\neg(\mathbf{1} \to \mathbf{0})$ and $\neg(\mathbf{1} \to \mathsf{t} = \mathsf{f})$.

*Proof.* If $f:\mathbf{1}\to\mathbf{0}$, then $f(\star):\mathbf{0}$. If $g:\mathbf{1}\to(\mathsf t=\mathsf f)$, use $g(\star)$ to transport $\star$ in the Boolean family whose values at $\mathsf t$ and $\mathsf f$ are $\mathbf{1}$ and $\mathbf{0}$. ∎

### 5.2 The Fundamental Theorem of N

Let $\mathsf{Pinch} : U_0$ be the conjunction of five polynomial certificates from Section 4: norm multiplicativity in $\mathbb{H}$ (Theorem 4.2(i)), the compass shift $16$ of the Hurwitz triple product (Theorem 4.2(iii)), the sedenion defect $-4$ (Theorem 4.2(v)), the octonion associator identity (Theorem 4.2(iv)) and the polynomial Lyapunov identity (Theorem 4.4(ii)). Let $\mathsf{Doll} := U_4 \times U_3 \times U_2 \times U_1$, a type in $U_5$.

**Theorem 5.5** (The Fundamental Theorem of N). In $U_5$ the type

$$
\mathsf{Pinch} \;\times\; \bigl(\Pi(P : U_0).\,\neg\neg(P + \neg P)\bigr) \;\times\; \mathsf{Doll}
$$

has an explicit inhabitant in $\mathcal{T}$, constructed without axioms.

*Proof.* The first component consists of the proofs from Theorems 4.2 and 4.4, lifted to $U_0$ and reflected across $0 < 4$. The second is Theorem 2.4(iv). The third is $(U_3, U_2, U_1, U_0)$, which inhabits $\mathsf{Doll}$ because $U_{k} : U_{k+1}$. ∎

Stage $6$ uses the certificate of Theorem 5.5 across $4<6$. Its type records the particular stage-$4$ term, as described in Section 6.3.

## 6. The Fundamental Theorem of N at stages 5, 6 and 7

The degree-$4$ standard polynomial vanishes on $\mathbb{H}$. At stage $5$ this identity belongs to the same quaternion calculus as the commutator and the Lyapunov derivative. At stage $6$ its certificate enters a product with the stage-$4$ certificate and a polarized universe object. Stage $7$ constructs a morphism $\bot\to\top$ and refutes $\mathrm{Hom}_0(\top,\bot)$.

### 6.1 Quaternion identities at stage 5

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

**Theorem 6.2** (Stage-$5$ quaternion identities). For all $a, b, c, d, p, q \in \mathbb{H}$ and all pure $u, w \in \mathbb{H}$:

(i) (Hurwitz unit) $\|\omega_\mathbb{H}\|^2 = 1$ and $\omega_\mathbb{H}^2 = \omega_\mathbb{H} - 1$.

(ii) ($1 + 3$ split and discriminant bridges) $\|q\|^2 = \tau(q) + \sigma(q)$, $\mathrm{ds}^2(q) = \|q\|^2 - \tfrac12\Delta(q)$, $\Delta(q) = 4\sigma(q)$, $\Delta(q) = 3\bigl(\|q\|^2 - \lambda(q)\bigr)$ with $\lambda$ the compass eigenvalue of Section 4, and $\Delta(q) \ge 0$.

(iii) (Commutator curvature) $\|uw - wu\|^2 = \Delta(uw)$.

(iv) (Degree-$4$ bound) $s_4(a, b, c, d) = 0$, while $\|ij - ji\|^2 = 4$ and $\operatorname{Re} s_3(i, j, k) = -6$. In particular neither $ab = ba$ nor $\operatorname{Re} s_3(a, b, c) = 0$ holds identically.

(v) (Self-distributivity of spin conjugation) $\mathrm{spin}(\mathrm{spin}(a, b), \mathrm{spin}(a, c)) = \|a\|^4\,\mathrm{spin}(a, \mathrm{spin}(b, c))$.

(vi) (Hopf phase fiber) Let $z_p := \operatorname{Re} p + x_p\, i \in \mathbb{C}$, where $x_p$ is the $i$-coordinate of $p$. Then $\mathrm{spin}(q z_p, i) = \|z_p\|^2\,\mathrm{spin}(q, i)$.

(vii) (Lyapunov sink) For $F(q) := -\tfrac43 q + (uq - qu)$ and $\dot V := 2\langle q, F(q)\rangle$, the exact dissipation identity $\dot V = -\tfrac83\|q\|^2$ holds, and $-\dot V \ge 0$.

*Proof.* (i) $\|\omega_\mathbb{H}\|^2 = 4 \cdot \tfrac14 = 1$. Since $(i + j + k)^2 = -3$, $\omega_\mathbb{H}^2 = \tfrac14\bigl(1 + 2(i + j + k) - 3\bigr) = -\tfrac12 + \tfrac12(i + j + k) = \omega_\mathbb{H} - 1$.

(ii) The first identity is the definition of $\|q\|^2$. Then $\Delta(q) = 4(w^2 + \sigma(q)) - 4w^2 = 4\sigma(q)$, a sum of squares with weight $4$, and $\|q\|^2 - \tfrac12\Delta(q) = w^2 + \sigma(q) - 2\sigma(q) = \mathrm{ds}^2(q)$. With $\lambda(q) = \tfrac13(4w^2 - \|q\|^2)$, $3(\|q\|^2 - \lambda(q)) = 4\|q\|^2 - 4w^2 = \Delta(q)$.

(iii) For pure $u, w$, $uw = -u \cdot w + u \times w$ and $wu = -u \cdot w - u \times w$, so $uw - wu = 2\,u \times w$ and $\|uw - wu\|^2 = 4\|u \times w\|^2$. By (ii), $\Delta(uw) = 4\sigma(uw) = 4\|u \times w\|^2$.

(iv) The identity $s_4 = 0$ is a polynomial identity in the sixteen coordinates of $a, b, c, d$, certified by reflective normalization. The classical proof extends scalars to $\mathbb{C}$. The algebra $\mathbb{H}\otimes_\mathbb{Q}\mathbb{C}$ is $M_2(\mathbb{C})$, where $s_4$ vanishes by the Amitsur-Levitzki theorem [1]. Restriction gives the identity on $\mathbb{H}$. At $(a, b, c) = (i, j, k)$ every one of the six terms of $s_3$ equals $-1$, so $\operatorname{Re} s_3(i, j, k) = -6$, and $ij - ji = 2k$ has squared norm $4$.

(v) Since $a\bar a = \|a\|^2$ is real and central and $\overline{ab\bar a} = a\bar b\bar a$,

$$
(ab\bar a)(ac\bar a)(a\bar b\bar a) = \|a\|^4\, a\,(bc\bar b)\,\bar a .
$$

(vi) $z_p$ lies in $\mathbb{C}$ and so commutes with $i$, hence $(q z_p)\, i\, \overline{q z_p} = q\, i\, z_p \bar z_p\, \bar q = \|z_p\|^2\, q i \bar q$.

(vii) By Theorem 4.4(i), $\langle q, uq\rangle = 0$, and $\langle q, qu\rangle = \operatorname{Re}(q\bar u\bar q) = \|q\|^2 \operatorname{Re}\bar u = 0$. Hence $\dot V = 2\langle q, -\tfrac43 q\rangle = -\tfrac83\|q\|^2$, which the formal development certifies as an exact polynomial identity, and $-\dot V = \tfrac83\|q\|^2$ is certified as a sum of squares with nonnegative rational weights. ∎

**Remark 6.3**. The exact values in (iv) distinguish $s_2$ and $s_3$ from $s_4$. Over the infinite field $\mathbb{Q}$, a polynomial identity remains an identity after scalar extension to $\mathbb{C}$, by comparing coefficients in quaternion coordinates. Since $\mathbb{H}\otimes_\mathbb{Q}\mathbb{C}\cong M_2(\mathbb{C})$, the classical minimal-degree theorem for matrices gives the lower bound $4$ for any nonzero polynomial identity [1]. The checked statements are the vanishing of $s_4$ and the displayed values for $s_2$ and $s_3$.

For unit quaternions, (v) reduces to the left self-distributive law studied by Laver [8]. Over $\mathbb{R}$, the Hopf map $q\mapsto qi\bar q$ on $S^3$ is constant on $qS^1$ by (vi) [6]. The perturbation $q\mapsto uq-qu$ in (vii) is tangent to every sphere, so the derivative of the squared norm is the same as for the damped field of Theorem 4.4(iii). The element $\omega_\mathbb{H}$ in (i) is one of the $24$ Hurwitz units. Its equation $t^2-t+1=0$ makes it a primitive sixth root of unity.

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

the *duality* $X^\perp := (X^-, X^+, \lambda r\,p.\,\langle p, r\rangle_X)$, the derived sum $X \oplus Y := (X^\perp \otimes Y^\perp)^\perp$, the identities $\mathrm{id}_X := (\lambda p.\,p, \lambda r.\,r)$ and the composition of morphisms (Theorem 6.5(ii)). Tensor, duality and lift act on every $X:\mathcal N_u$. The lift tags each element of either carrier with a type $A:U_{u}$. The *constructive spectrum* consists of the objects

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

(iv) (Commutation of lift and duality) ${\uparrow}(X^\perp) = ({\uparrow} X)^\perp$ in $\mathcal{N}_{u+1}$, by reflexivity.

(v) (Dual transport) Every morphism $(f, b) : \mathrm{Hom}_u(X, Y)$ transports witnesses forward, $X^+ \to Y^+$, and refutations backward, $Y^- \to X^-$.

At the base level $u = 0$:

(vi) (Duality of the generators and universal maps) $\top^\perp = \bot$ in $\mathcal{N}_0$, by reflexivity. For every $X : \mathcal{N}_0$ there are morphisms $X \to \top$ and $\bot \to X$.

(vii) (Markov-free $\Pi^0_1$ boundary) For every $f : \mathbb{N} \to \mathbf{2}$, $\neg\bigl(\Sigma(n : \mathbb{N}).\,f(n) = \mathsf{f}\bigr) \to \Pi(n : \mathbb{N}).\,f(n) = \mathsf{t}$.

(viii) (Generator irreducibility) The points of $\top^+$ and $\bot^-$ give $\neg(\neg\top^+ \times \neg\top^-)$ and $\neg\neg\bot^-$, respectively. The positive carrier of $\mathsf{N}_2=\top\oplus\top$ contains the distinct points $\mathrm{inl}\,\star$ and $\mathrm{inr}\,\star$.

*Proof.* (i) Dualizing twice swaps the carriers twice; this is Theorem 2.4(i) at every level $u$. The positive carrier of $(X^\perp \otimes Y^\perp)^\perp$ is the negative carrier $X^+ + Y^+$ of $X^\perp \otimes Y^\perp$, and its negative carrier is $X^- \times Y^-$; both identities hold by reflexivity.

(ii) The adjointness equation of $\mathrm{id}_X$ holds by reflexivity. The adjointness equation of the composite is an identity in $\mathbf{0}$ between two elements of $\mathbf{0}$, and $\langle p, b(c(r))\rangle_X : \mathbf{0}$ proves it by $\mathrm{elim}_\mathbf{0}$. For a unit law, both forward maps reduce to that of the given morphism, and both backward maps do likewise. For associativity, both forward composites apply the maps of $k,m,n$ in that order. The backward composites apply their maps in reverse order. Reflexivity proves all the pointwise identities.

(iii) In both cases the adjointness equation is an identity in $\mathbf{0}$, proved by $\mathrm{elim}_\mathbf{0}$ from $\langle p, b(r)\rangle_X : \mathbf{0}$.

(iv) Both sides have carriers $U_{u} \times X^-$ and $U_{u} \times X^+$, and both pairings send $(A, r)$ and $(B, p)$ to $\langle p, r\rangle_X$; the two terms are convertible.

(v) The two transports are the projections $f$ and $b$.

(vi) $\top^\perp = (\mathbf{0}, \mathbf{1}, \lambda r\,p.\,\langle p, r\rangle_\top)$, and $\langle p, r\rangle_\top$ reduces to $r$, so $\top^\perp$ and $\bot$ are convertible. The morphism $X \to \top$ has forward map $\lambda \_.\,\star$ and backward map $\mathrm{elim}_\mathbf{0}$; the morphism $\bot \to X$ has forward map $\mathrm{elim}_\mathbf{0}$ and backward map $\lambda \_.\,\star$; in both cases the adjointness equation is quantified over an element of $\mathbf{0}$ and holds by $\mathrm{elim}_\mathbf{0}$.

(vii) Let $h$ refute $\Sigma(n : \mathbb{N}).\,f(n) = \mathsf{f}$ and let $n : \mathbb{N}$. Boolean case analysis gives $f(n) = \mathsf{t}$ or $f(n) = \mathsf{f}$. The first case gives the required equality. In the second case, $e:f(n)=\mathsf f$ would give $h(n,e):\mathbf{0}$.

(viii) $\star : \mathbf{1} = \top^+$ refutes $\neg\top^+$, and $\star : \mathbf{1} = \bot^-$ refutes $\neg\bot^-$. A subsingleton proof for $(\top \oplus \top)^+ = \mathbf{1} + \mathbf{1}$ would give $\mathrm{inl}\,\star = \mathrm{inr}\,\star$; transport of $\star$ along this identity in the family sending $\mathrm{inl}$ to $\mathbf{1}$ and $\mathrm{inr}$ to $\mathbf{0}$ yields an element of $\mathbf{0}$. ∎

**Remark 6.6**. The morphisms in (vi) give the existence clauses of terminality and initiality. In (vii), fixing $n$ reduces the argument to the two possible values of $f(n)$. Markov's principle would instead extract an index $n$ from $\neg\neg\,\Sigma(n:\mathbb{N}).\,f(n)=\mathsf f$. The positive carriers of $\mathsf N_2$, $\mathsf N_\omega$ and $\mathsf N_{\mathfrak c}$ are $\mathbf{1}+\mathbf{1}$, $\mathbb{N}$ and $2^{\mathbb{N}}$. Theorem 3.8(i) separates the latter two by Cantor's diagonal. The universe object has positive carrier $U_{u}$ and belongs to $\mathcal N_{u+1}$.

### 6.3 The Fundamental Theorem of N at stage 7

For a declaration $D$ checked at stage $s$, let $\mathsf{Cert}(D):U_0$ denote its certificate type. For a polynomial proposition $P$, the Lean type `N1.PropLift` at level $0$ stores a proof of $P$. For a term $D:A$, the type `N1.PropWitness.{_, 0} D` has one constructor and carries $D$ as an index. Lean infers $A$ from $D$. This is how `FTN_Synthesis.ftn_theorem` occurs in the type of the stage-$6$ core and `FTN_NTheory_Ceiling.ftn_ceiling_stage6_core` in the type of the stage-$7$ theorem. The compiler admits the certificate type and its inhabitant (`cad_prop` and `cad_wit`) at every stage $t\ge s$. An explicit `reflect` binding requires $s<t$. The certificates used below have such bindings.

Let $\mathsf{HQ}:U_0$ be the product of the certificate types in Theorem 6.2(iii) through (vii) for commutator curvature, $s_4=0$, scaled self-distributivity, Hopf phase invariance and $-\dot V\ge0$, respectively.

**Theorem 6.7** (The stage-$6$ core). At stage $6$ the type

$$
\mathsf{Cert}(\text{Theorem 5.5}) \;\times\; \mathsf{HQ} \;\times\; \Sigma(Y : \mathcal{N}_1).\,\bigl(Y^+ =_{U_1} U_0\bigr)
$$

has an explicit inhabitant in $\mathcal{T}$, constructed without axioms.

*Proof.* The first component is the canonical certificate indexed by the witness of Theorem 5.5. The next component consists of the five quaternion certificates reflected across $5<6$. For the last take $(\mathsf N_{U_0},\mathrm{refl})$, since $\mathsf N_{U_0}^+$ reduces to $U_0$. This choice fixes the carrier by definitional equality. ∎

**Theorem 6.8** (The Fundamental Theorem of N, stage $7$). At stage $7$ the type

$$
\mathsf{Cert}(\text{Theorem 6.7}) \;\times\; \neg\,\mathrm{Hom}_0(\top, \bot) \;\times\; \mathrm{Hom}_0(\bot, \top)
$$

has an explicit inhabitant in $\mathcal{T}$, constructed without axioms.

*Proof.* Use the canonical certificate indexed by Theorem 6.7 across $6<7$. A morphism $\top\to\bot$ has a forward map $f:\mathbf{1}\to\mathbf{0}$, so $f(\star):\mathbf{0}$. For $\bot\to\top$, both component maps have domain $\mathbf{0}$. Empty elimination gives these maps and the adjointness equation, which is quantified over $p:\mathbf{0}$. ∎

**Remark 6.9**. The path $4<6<7$ records the successive certificate dependencies. The two morphism statements at stage $7$ concern $\mathcal N_0$. Section 7.1 constructs the stage-$7$ certificate that occurs in the four-pillar theorem.

## 7. The Four-Pillar Fundamental Theorem of N

The stage-$8$ decomposition factor contains a certificate of the stage-$7$ synthesis. Its arithmetic factors live in $U_0$. Quantification over small types in the phase dichotomy raises its level to $U_1$, and quantification over polarized objects at level $u$ places the vertical frontier in $U_{u+1}$.

### 7.1 The version-2 synthesis at stages 5, 6 and 7

At stage $5$ the quaternion variables range over $\mathbb{H}$, with $u,w,\omega$ pure. The identities of Theorem 6.2 give the Euclidean split, the signed-form bridge and $\Delta(q)=4\sigma(q)\ge0$. The scaffold also verifies the pure commutator formula, $s_4=0$, scaled spin self-distributivity, phase invariance and $\|(P_3P_5)P_7\|^2=105$. For $\dot V(q,F)=2\langle q,F\rangle$ and $F_\pm(q)=\pm\tfrac43q+\omega q$, it proves $\dot V(q,F_-)+\dot V(q,F_+)=0$ and $-\dot V(q,F_-)\ge0$. It reflects compass-shell commutation across $0<5$.

Let $\mathsf{HQ}_2:U_0$ be the product of the stage-$0$ certificate for the bound in Theorem 4.6(iii) and the stage-$5$ certificates for $\Delta\ge0$, $s_4=0$, scaled spin self-distributivity, Hopf phase invariance and $-\dot V(q,F_-)\ge0$.

**Theorem 7.1** (The version-2 synthesis).

(i) At stage $6$ the type $\mathsf{Cert}(\text{Theorem 5.5}) \times \mathsf{HQ}_2 \times \mathcal{N}_1$ has an explicit inhabitant, whose third component is the universe object $\mathsf{N}_{U_0}$ of Definition 6.4.

(ii) At stage $6$, for each $u$, morphisms of $\mathcal N_u$ compose, and the two carriers of $\uparrow(X^\perp)$ agree by reflexivity with the corresponding carriers of $(\uparrow X)^\perp$. Given $m:X\to Y$ and $\neg\neg X^+$, we have $\neg Y^-$. If also $\neg\neg Y^+\to Y^+$, we have $Y^+$. For $c:\mathbb{N}\to\mathbf{2}$ and $Q:U_{u}$, write $E_c:=\Sigma(n:\mathbb{N}).\,c(n)=\mathsf f$. Given $E_c\to Q$ and $\neg Q$, we have $\Pi(n:\mathbb{N}).\,c(n)=\mathsf t$. At level $0$, the generator certificate refutes joint emptiness of the carriers of $\top$, pure positivity of $\bot$, and the assertion that both carriers of $\top\oplus\top$ are subsingletons.

(iii) At stage $7$ the type

$$
\mathsf{Cert}(\text{(i)}) \;\times\; \neg\,\mathrm{Hom}_0(\top, \bot) \;\times\; \mathrm{Hom}_0(\bot, \top)
$$

has an explicit inhabitant in $\mathcal{T}$, constructed without axioms.

*Proof.* (i) Take the certificate indexed by Theorem 5.5, the tuple of certificates defining $\mathsf{HQ}_2$, and $\mathsf N_{U_0}$. The first certificate comes from stage $4$. The bound on $K_4$ comes directly from stage $0$, and the other quaternion certificates come from stage $5$.

(ii) Compose the forward maps in order and the backward maps in reverse order. The two identities of carriers reduce to reflexivity. Write $f$ for the forward map of $m$ and $h$ for the given double negation. A counter-witness $r:Y^-$ gives the contradiction $h(\lambda p.\,\langle f(p),r\rangle_Y)$. For $k:\neg Y^+$, the term $h(k\circ f)$ gives $\mathbf{0}$, hence $\neg\neg Y^+$ and, by stability, $Y^+$. Composing $E_c\to Q$ with $\neg Q$ refutes $E_c$. A false value of $c(n)$ would inhabit $E_c$, so Boolean case analysis gives the result for each $n$. The points $\star:\top^+$ and $\star:\bot^-$ prove the first two generator separations. For the last, the two injections of $\star$ into $(\top\oplus\top)^+$ are distinct.

(iii) Use the certificate of (i) across $6<7$. A morphism $\top\to\bot$ sends $\star$ into $\mathbf{0}$. Empty elimination gives the two maps and the pairing law for $\bot\to\top$. ∎

Theorems 6.7 and 7.1(i) choose the same object $\mathsf N_{U_0}$. The first packages it with the equation on its positive carrier. In the second the factor has type $\mathcal N_1$.

### 7.2 Arithmetic, divisibility and primes in $\mathbb{N}$

**Definition 7.2**. Addition and multiplication on $\mathbb{N}$ are defined by recursion on the first argument: $0 + b := b$, $(a + 1) + b := (a + b) + 1$, $0 \cdot b := 0$ and $(a + 1) \cdot b := b + a \cdot b$. Put

$$
a \le b := \Sigma(k : \mathbb{N}).\,k + a = b, \qquad a < b := \Sigma(g : \mathbb{N}).\,(g + a) + 1 = b, \qquad d \mid n := \Sigma(q : \mathbb{N}).\,q \cdot d = n,
$$

$$
\mathrm{Prime}(p) := (2 \le p) \times \Pi(d : \mathbb{N}).\,d \mid p \to (d = 1) + (d = p).
$$

Let $\mathrm{Vec}(0) := \mathbf{1}$ and $\mathrm{Vec}(l + 1) := \mathbb{N} \times \mathrm{Vec}(l)$. For $v : \mathrm{Vec}(l)$ define the product $\pi(\star) := 1$, $\pi((h, v)) := \pi(v) \cdot h$, the predicate $\mathrm{AllPrime}$ asserting $\mathrm{Prime}$ of every entry, and, for $t : \mathbb{N}$, the multiplicity $\#_t(v)$, which adds $1$ for each entry equal to $t$ (using decidable equality on $\mathbb{N}$). A *prime factorization* of $n$ is a triple $(l, v, h)$ with $v : \mathrm{Vec}(l)$ and $h : \mathrm{AllPrime}(v) \times (\pi(v) = n)$. Two vectors $v : \mathrm{Vec}(l)$ and $w : \mathrm{Vec}(m)$ have the *same multiset* if $\Pi(t : \mathbb{N}).\,\#_t(v) = \#_t(w)$.

A proof of $d\mid n$ supplies the quotient. A proof of $\mathrm{Prime}(p)$ supplies $k+2=p$ and, given a divisor with its quotient, identifies that divisor as $1$ or $p$. For course-of-values induction, ordinary induction on $k$ builds a function giving the required value at each $i<k$. The same recursor proves bounded minimum: for decidable $P:\mathbb{N}\to U_0$, either some least $i\le n$ satisfies $P(i)$, or every $i\le n$ satisfies $\neg P(i)$.

### 7.3 The constructive Fundamental Theorem of Arithmetic

**Theorem 7.3** (Constructive Fundamental Theorem of Arithmetic). For the arithmetic of Definition 7.2 the following hold.

(i) (Cancellation) For all $a, b, c : \mathbb{N}$, $c + a = c + b \to a = b$ and $(c + 1) \cdot a = (c + 1) \cdot b \to a = b$.

(ii) (Division with remainder) For all $a, d : \mathbb{N}$ there are $q, r, g : \mathbb{N}$ with $a = q \cdot (d + 1) + r$ and $r + g = d$.

(iii) (Decidable divisibility) For all $d, n : \mathbb{N}$, $(d \mid n) + \neg(d \mid n)$.

(iv) (Prime divisors) For every $k : \mathbb{N}$ there is $p$ with $\mathrm{Prime}(p)$ and $p \mid k + 2$.

(v) (Greatest common divisor with Bézout witness) For all $a, b : \mathbb{N}$ there is $g$ with $g \mid a$ and $g \mid b$, such that every common divisor of $a$ and $b$ divides $g$, together with $u, v : \mathbb{N}$ satisfying $u \cdot a = v \cdot b + g$ or $v \cdot b = u \cdot a + g$.

(vi) (Euclid's lemma) If $\mathrm{Prime}(p)$ and $p \mid a \cdot b$, then $(p \mid a) + (p \mid b)$.

(vii) (Existence) Every $k + 1$ has a prime factorization.

(viii) (Uniqueness) If $v : \mathrm{Vec}(l)$ and $w : \mathrm{Vec}(m)$ satisfy $\mathrm{AllPrime}(v)$, $\mathrm{AllPrime}(w)$ and $\pi(v) = \pi(w)$, then $v$ and $w$ have the same multiset.

Moreover every prime satisfies $p \ne 0$ and $p \ne 1$.

*Proof.* (i) Additive cancellation is induction on $c$, applying the predecessor to an equality of successors. Multiplicative cancellation is induction on $a$ and then on $b$: the mixed cases contradict $0 \ne n + 1$, and the step cancels one copy of $c + 1$ by additive cancellation.

(ii) Induction on $a$, keeping the invariant $a = q(d + 1) + r$, $r + g = d$. At $a = 0$ take $(0, 0, d)$. Given $(q, r, g)$ for $a$: if $g = g' + 1$, then $(q, r + 1, g')$ works for $a + 1$; if $g = 0$, then $r = d$, so $a + 1 = (q + 1)(d + 1) + 0$ and $(q + 1, 0, d)$ works.

(iii) For $d = 0$, $0 \mid n$ holds exactly when $n = 0$, which is decidable. For $d = k + 1$, every quotient $q$ with $q(k + 1) = n$ satisfies $q \le n$, so the bounded least-number principle, applied to the decidable predicate $q \mapsto (q(k + 1) = n)$ with bound $n$, either finds a quotient or refutes all of them.

(iv) Apply the bounded least-number principle to the decidable predicate $i \mapsto (i + 2 \mid k + 2)$ with bound $k$; it holds at $i = k$, so a least $i$ exists. Put $p := i + 2$. A divisor $d$ of $p$ is not $0$, since $q \cdot 0 = 0 \ne p$. Since $p>0$, the quotient in $p=qd$ satisfies $q\ge1$, hence $d\le p$. If $d=1$ or $d=p$ the desired disjunction holds. In the remaining case $d=j+2<p$, so $j < i$, and $j + 2 \mid p \mid k + 2$ contradicts the minimality of $i$. Hence $\mathrm{Prime}(p)$.

(v) Use course-of-values induction on $b$, uniformly in $a$. At $b=0$ take $g=a$, $u=1$, $v=0$. Otherwise write $a=qb+r$ with $r<b$, and apply the induction hypothesis to $(b,r)$. Its common divisor $g$ divides both $b$ and $r$, hence $qb+r=a$. If $ub=vr+g$, then $(vq+u)b=va+g$. If $vr=ub+g$, then $va=(vq+u)b+g$. In either case $(v,vq+u)$ gives the required coefficients for $(a,b)$. Every common divisor $e$ of $a,b$ divides both terms in this new identity. If $e=0$, both terms vanish and $g=0$. For $e>0$, write the larger and smaller terms as $ke$ and $je$. Then $j\le k$, and cancelling $je$ gives $g=(k-j)e$.

(vi) Let $g$ be the greatest common divisor of $p$ and $a$ from (v). Since $g \mid p$, primality gives $g = 1$ or $g = p$. If $g = p$, then $p \mid a$. If $g = 1$, multiply the Bézout witness $u p = v a + 1$ (or $v a = u p + 1$) by $b$; $p$ divides $u p b$ and $v (a b)$, hence their difference $b$.

(vii) Course-of-values induction on $n = k + 1$. For $n = 1$ the empty vector has product $1$. For $n = j + 2$, (iv) gives a prime $p$ and a quotient $q$ with $q p = n$; $q \ne 0$, and $q < n$ because $p \ge 2$. A factorization $v$ of $q$ extends to the factorization $(p, v)$ of $n$, since $\pi((p, v)) = \pi(v) \cdot p = q p = n$.

(viii) Induction on $l$. If $l = 0$, then $\pi(w) = 1$; a nonempty $w$ would give a prime dividing $1$, which is impossible, so $w$ is empty and all multiplicities vanish. If $v = (p, v')$, then $p \mid \pi(v) = \pi(w)$. By Euclid's lemma (vi), iterated along $w$ by induction on $m$, either $p$ divides the product of the tail or $p$ divides the head $h$; in the second case primality of $h$ and $p \ne 1$ give $p = h$. This removes one occurrence of $p$ from $w$, producing $w'$ with $\pi(w) = \pi(w') \cdot p$, $\mathrm{AllPrime}(w')$ and $\#_t(w) = [t = p] + \#_t(w')$ for every $t$. Cancelling the positive factor $p$ by (i) gives $\pi(v') = \pi(w')$, the induction hypothesis gives $\#_t(v') = \#_t(w')$, and $\#_t(v) = [t = p] + \#_t(v')$ closes the step.

Finally, $\mathrm{Prime}(p)$ provides $k$ with $k + 2 = p$, and $k + 2$ is neither $0$ nor $1$. ∎

**Remark 7.4**. The least-divisor construction computes a vector of prime factors. Uniqueness compares the multiplicities in two vectors of possibly different lengths, one natural number $t$ at a time. For the Hurwitz product in Section 4, the squared norm factors as $105=3\cdot5\cdot7$. Interchanging $P_3$ and $P_5$ preserves this integer and changes the compass value by $16$.

### 7.4 Polynomial reflection

**Definition 7.5**. Let $\mathrm{Atom} := \mathbf{2} + \mathbb{N}$, read as the constants $1$ ($\mathsf{t}$) and $0$ ($\mathsf{f}$) and the variables $x_i$ ($i : \mathbb{N}$). Expressions of depth at most $n$ are $\mathrm{Expr}(0) := \mathrm{Atom}$ and $\mathrm{Expr}(n + 1) := \mathrm{Atom} + \bigl(\mathrm{Expr}(n)^2 + \mathrm{Expr}(n)^2\bigr)$, the two binary summands being sums and products. For a valuation $\rho : \mathbb{N} \to \mathbb{N}$, $\mathrm{eval}_\rho$ interprets atoms by $1$, $0$ and $\rho(i)$ and the two node kinds by $+$ and $\cdot$. Here $A^2$ in the binary node type abbreviates $A\times A$. For lists, write $A^0:=\mathbf{1}$ and $A^{n+1}:=A\times A^n$. Put $\mathrm{List}(A) := \Sigma(n : \mathbb{N}).\,A^n$, $\mathrm{Mono} := \mathrm{List}(\mathbb{N})$ and $\mathrm{Poly} := \mathrm{List}(\mathrm{Mono})$. A monomial is a list of variable indices, repeated according to exponent, and evaluates to the product of the $\rho(i)$; a polynomial is a list of monomials, repeated according to coefficient, and evaluates to the sum of its monomials. Monomials are multiplied by merging their index lists, polynomials are added by merging their monomial lists, and polynomials are multiplied by distributing monomials over the second factor; all merges insert with respect to fixed Boolean comparisons. The normalizer $\mathrm{norm} : \mathrm{Expr}(n) \to \mathrm{Poly}$ sends $1$, $0$ and $x_i$ to $[[\,]]$, $[\,]$ and $[[i]]$ and interprets the two node kinds by polynomial addition and multiplication. Finally, the Cayley representations of $a : \mathbb{N}$ are $\mathrm{CayleyAdd}(a) := (x \mapsto a + x)$ and $\mathrm{CayleyMul}(a) := (x \mapsto a \cdot x)$.

**Theorem 7.6** (Commutative-semiring reflection). Let expressions and valuations be as in Definition 7.5.

(i) (Cayley representations) For all $a, b, x : \mathbb{N}$, $(a + b) + x = a + (b + x)$ and $(a \cdot b) \cdot x = a \cdot (b \cdot x)$. If $a + x = b + x$ for every $x$, or $a \cdot x = b \cdot x$ for every $x$, then $a = b$.

(ii) (Soundness) For every $\rho : \mathbb{N} \to \mathbb{N}$, $n : \mathbb{N}$ and $e : \mathrm{Expr}(n)$, the normal form $\mathrm{norm}(e)$ evaluates under $\rho$ to $\mathrm{eval}_\rho(e)$.

(iii) (Reflection) For $e : \mathrm{Expr}(i)$ and $f : \mathrm{Expr}(j)$, if $\mathrm{norm}(e) = \mathrm{norm}(f)$ in $\mathrm{Poly}$, then $\mathrm{eval}_\rho(e) = \mathrm{eval}_\rho(f)$ for every $\rho : \mathbb{N} \to \mathbb{N}$.

*Proof.* (i) The composition laws are associativity of $+$ and $\cdot$. Evaluating the pointwise hypothesis at $x = 0$, respectively $x = 1$, and using $a + 0 = a$ and $a \cdot 1 = a$, gives $a = b$.

(ii) Insertion of an element $x$ into a list $s$ evaluates to $x \circ \mathrm{ev}(s)$ for any binary operation $\circ$ satisfying the exchange law $x \circ (y \circ z) = y \circ (x \circ z)$. Induct on $s$. Inserting at the head gives the formula by definition. Inserting in the tail uses the induction hypothesis and the exchange law. Merging two lists then evaluates to the operation applied to their values, using in addition the left unit and associativity. Addition on $\mathbb{N}$ with unit $0$ and multiplication with unit $1$ satisfy all three laws, by associativity and commutativity. Hence monomial multiplication, polynomial addition, monomial-by-polynomial multiplication and polynomial multiplication are sound, the last by distributivity. Induction on the depth $n$ and case analysis on the node kind give (ii).

(iii) Both sides equal the evaluations of equal normal forms, by (ii) and congruence. ∎

The proof of insertion soundness works for either outcome of the comparison. The reflection test thus requires only equality of the two lists of monomials. Equality of the output lists is decidable even for expressions containing variables. Each variable contributes its natural-number index, so list recursion and decidable equality on $\mathbb{N}$ suffice.

### 7.5 The phase dichotomy

For a universe level $u$ and $A, B : U_{u}$, write $A \cong B$ for the type of pointwise inverse pairs

$$
\Sigma(f : A \to B).\,\Sigma(g : B \to A).\,\bigl(\Pi(a : A).\,g(f(a)) = a\bigr) \times \bigl(\Pi(b : B).\,f(g(b)) = b\bigr),
$$

in $U_{u}$.

**Theorem 7.7** (Phase dichotomy).

(i) (Finite non-absorption) For every $n : \mathbb{N}$, $\mathrm{succ}(n)\ne n$; and for all $a, b, c : \mathbb{N}$, $c + a = c + b \to a = b$.

(ii) (Hilbert's hotel) $[0, \mathrm{succ}] : \mathbf{1} + \mathbb{N} \to \mathbb{N}$ and its inverse form an element of $\mathbf{1} + \mathbb{N} \cong \mathbb{N}$.

(iii) (Failure of cardinal cancellation) $\neg\,\Pi(X : U_0).\,\neg(\mathbf{1} + X \cong X)$, a statement in $U_1$.

*Proof.* (i) Induction on $n$: $1 \ne 0$ by large elimination on $\mathbb{N}$, and $n + 2 = n + 1$ gives $n + 1 = n$ by injectivity of the successor. The second statement is Theorem 7.3(i). (ii) The inverse sends $0$ to $\mathrm{inl}(\star)$ and $n + 1$ to $\mathrm{inr}(n)$; both round trips are the identity, by case analysis on $\mathbf{1} + \mathbb{N}$ and induction on $\mathbb{N}$, as in the Lambek isomorphism of Theorem 2.6(iii). (iii) Apply the hypothesis at $X := \mathbb{N}$ to (ii). ∎

### 7.6 The vertical frontier

For a level $u$, write $\top_u := (\mathbf{1}, \mathbf{0}, \lambda \_\,e.\,e)$ and $\bot_u := (\mathbf{0}, \mathbf{1}, \lambda e\,\_.\,e)$ in $\mathcal{N}_u$ (by cumulativity $\mathbf{1}, \mathbf{0} : U_{u}$), so that $\top_0 = \top$ and $\bot_0 = \bot$ in Definition 6.4, and let ${\uparrow} : \mathcal{N}_u \to \mathcal{N}_{u+1}$ be the universe lift of Definition 6.4. Negations are taken at the level indicated by a subscript, $\neg_u P := P \to \mathbf{0}$ for $P : U_{u}$.

**Theorem 7.8** (Vertical frontier). For every universe level $u$:

(i) (Separation and closure) $\bot_u \ne \top_u$ in $\mathcal{N}_u$, and $\neg\,\mathrm{Hom}_u(\top_u, \bot_u) \times \mathrm{Hom}_u(\bot_u, \top_u)$.

(ii) (Witness lift) For every $X : \mathcal{N}_u$ there are maps $X^+ \to ({\uparrow}X)^+$ and $X^- \to ({\uparrow}X)^-$.

(iii) (Refutation descent) For every $X : \mathcal{N}_u$, $\neg_{u+1}({\uparrow}X)^- \to \neg_u X^-$.

(iv) ($\Pi^0_1$ collapse) For every $c : \mathbb{N} \to \mathbf{2}$, $\neg_u\neg_u\,\Pi(n : \mathbb{N}).\,c(n) = \mathsf{t}$ implies $\Pi(n : \mathbb{N}).\,c(n) = \mathsf{t}$.

(v) (Cantor escape) For every $A : U_{u}$ and $f : A \to (A \to \mathbf{2})$, $\neg_u\,\Pi(g : A \to \mathbf{2}).\,\Sigma(a : A).\,\Pi(x : A).\,f(a)(x) = g(x)$.

Moreover, the strict stage order is irreflexive: $\neg(s < s)$ for every $s : \mathbb{N}$.

*Proof.* (i) Transport the map $\mathrm{id} : \bot_u^+ \to \mathbf{0}$ along $\bot_u = \top_u$ in the family $X \mapsto (X^+ \to \mathbf{0})$, and apply the result to $\star : \top_u^+$. The closure is the argument of Theorem 6.8 at level $u$: a forward map $\mathbf{1} \to \mathbf{0}$ applied to $\star$ lands in $\mathbf{0}$, and every component of $\bot_u \to \top_u$ is given by $\mathrm{elim}_\mathbf{0}$. (ii) Tag each witness and counter-witness with the element $X^+$ of $U_{u}$. (iii) Given $k : \neg_{u+1}({\uparrow}X)^-$ and $r : X^-$, apply $k$ to $(X^+, r)$. (iv) It suffices to prove $\neg_u\neg_u(b = \mathsf{t}) \to b = \mathsf{t}$ for each $b : \mathbf{2}$, and to apply it at $b := c(n)$, where the double negation of $c(n) = \mathsf{t}$ follows from that of the universal statement by instantiation. For $b = \mathsf{t}$ use $\mathrm{refl}$. For $b = \mathsf{f}$, the double negation applied to the refutation of $\mathsf{f} = \mathsf{t}$ by large elimination on $\mathbf{2}$ gives an element of $\mathbf{0}$. (v) This is Theorem 2.2(ii) at level $u$: the diagonal $x \mapsto \overline{f(x)(x)}$ would be hit by some $a$, and at $x = a$ Boolean negation would have a fixed point. To prove irreflexivity, induct on $s$. A witness of $0<0$ would give $g:\mathbb{N}$ with $g+1=0$. From a witness of $s+1<s+1$, the recursion equations for addition and successor injectivity give a witness of $s<s$. ∎

Refutation descent in (iii) is precomposition with the lift on negative carriers. In (iv) decidable Boolean equality makes each test stable. The order in the last assertion is the natural-number relation of Definition 7.2. The compiler's reflection rule is an external use of the same strict inequality on stage indices.

### 7.7 The four pillars

Let $\mathsf{Irr} : U_0$, $\mathsf{Dec}_u : U_{u+1}$, $\mathsf{Phase} : U_1$ and $\mathsf{Front}_u : U_{u+1}$ be the following conjunctions. Products associate to the right.

- $\mathsf{Irr} := \mathsf{Cert}(\text{generator separation}) \times \Pi(p : \mathbb{N}).\,\mathrm{Prime}(p) \to (p \ne 0) \times (p \ne 1)$, where the certificate is that of the stage-$6$ generator separation of Theorem 7.1(ii).

- $\mathsf{Dec}_u := \mathsf{Arith} \times \mathsf{Refl} \times \mathsf{Cert}(\text{Theorem 7.1(iii)}) \times (\bot_u \ne \top_u) \times \bigl(\neg\,\mathrm{Hom}_u(\top_u, \bot_u) \times \mathrm{Hom}_u(\bot_u, \top_u)\bigr)$, where $\mathsf{Arith}$ lists the conclusions of Theorem 7.3(i)–(viii), with a factor for each cancellation law. In $\mathsf{Refl}$ the additive and multiplicative composition laws precede their two pointwise converses, then come soundness and reflection as in Theorem 7.6.

- $\mathsf{Phase}$ pairs successor non-absorption with additive cancellation, the hotel isomorphism and the refutation in Theorem 7.7(iii), in that order.

- $\mathsf{Front}_u$ has as factors, in order, witness lift, $\Pi^0_1$ collapse, refutation descent and Cantor escape from Theorem 7.8, followed by irreflexivity of $<$.

**Theorem 7.9** (The Four-Pillar Fundamental Theorem of N). At stage $8$, for every universe level $u$, the type

$$
\mathsf{Irr} \;\times\; \mathsf{Dec}_u \;\times\; \mathsf{Phase} \;\times\; \mathsf{Front}_u,
$$

which lies in $U_{u+1}$, has an explicit inhabitant in $\mathcal{T}$, constructed without axioms.

*Proof.* Pair the stage-$6$ generator certificate with prime non-degeneracy to obtain $\mathsf{Irr}$. For $\mathsf{Dec}_u$ take the arithmetic and reflection tuples, the stage-$7$ certificate, and the separation and closure terms of Theorem 7.8(i). Theorem 7.7 supplies $\mathsf{Phase}$. Pair the lift maps with the collapse, descent, diagonal and irreflexivity proofs in the indicated order to obtain $\mathsf{Front}_u$. The four terms have a common universe bound $U_{u+1}$ by cumulativity. ∎

**Remark 7.10**. The dependency on stage $4$ passes through the stage-$6$ core and the stage-$7$ synthesis. Stage $8$ also reflects commutation of the lift with duality on carriers and the counterexample criterion of Theorem 7.1(ii). The declaration `FTN_V2_Four_Pillars.scaffold_witnesses` collects these certificates with the generator and synthesis certificates. The four-pillar product uses the latter two directly.

## 8. The verifying machine

The compiler `nc` checks terms of $\mathcal T$ by bidirectional type checking. For quaternion claims it checks polynomial normalization, sums of squares or ideal membership. The C17 and Darwin ARM64 backends run the same checker. The Lean exporter provides a second check of the positive declarations. Negative probes test the native rules and appear as comments in the export.

### 8.1 A self-hosted direct Darwin ARM64 Mach-O compiler

The module `nc/src/10_arm64_macho.n` translates the N program into AArch64 instructions, resolves branch targets and literals, and emits the Mach-O header and load commands. The runtime in `nc/src/09_runtime_n1.n` obtains its arguments from `dyld` and uses Darwin system calls for allocation and file I/O. The compiler command `compile-arm64` signs the completed image ad hoc, verifies the signature, and renames it to the output path. For the native compiler, `otool -L` lists no imported dynamic library.

Starting from the signed seed, we compile the compiler sources and let each resulting executable compile the same sources once more. The first, second and third signed images agree byte for byte with the decompressed seed. Starting from the C17 compiler gives the same native fixed point. Both native runs use `CC=/bin/false`. The C bootstrap separately compares three generations of C source within the same checkout, since the generated include names its runtime header by absolute path. Appendix A.1 gives the commands and the native image digests.

Both executables check `nc/nt/FTN_v2_4Pillar.n`. For the failed three-step trace identity of Theorem 4.2(iii), they agree on the polynomial and its verdict. The diagnostic includes a floating-point sample. The exact witness $(i,j,k)$ in the proof gives a trace difference of $-2$ independently of sampling.

The native N1 server `plugins/n1/server/n1_mcp.n` uses the same backend. It serves graph inspection and the chalkboard interface over standard input and output, with JSONL or Content-Length framing. The JavaScript launcher supplies additional operations, including Lean export and compilation checks for edits.

### 8.2 The Stage-A+ prover

A proof term may contain `auto` wherever the checker has an expected type. For a $\Pi$-goal the search introduces a variable. For an identity goal it tries conversion and typed congruence closure. It can supply the unit element, use a certificate proved at an earlier stage, and construct a nondependent pair component by component. It then tries local hypotheses, empty elimination, and a witness paired with a refutation. Further search in the local context has a depth bound of four. The kernel checks the resulting term against the original goal.

For a goal $l=_A r$, `t_cc_solve` starts with both endpoints and the sides of the identity hypotheses. Its graph includes the arguments of applications, successors, pairs, projections and injections. A hypothesis identifies its endpoints. Conversion identifies further nodes, and congruence proposes an identification when two terms of convertible types have the same head and their arguments are already identified. The proposed proof transports along the argument paths. In a dependent family the intermediate motives must type-check, so the procedure checks the proof before merging the classes. It names each derived edge with a `let` and checks the final path from $l$ to $r$. With $n$ nodes there are at most $n-1$ successful merges and at most $O(n^2)$ pair comparisons per pass. These bounds count comparisons, independently of the cost of conversion.

For a declaration marked `unconditional thm`, the checker also examines the leading $\Pi$-binders in weak head normal form. It inspects at most $64$ binders. The domain test recognizes $\mathbb{N}$, $\mathbf{2}$, $\mathbf{1}$ and certificate types, and recurses through sums and dependent pairs with initial fuel $32$. A domain that fails this test counts as a hypothesis. A marked declaration with such a binder receives `COND-BLK`. For an unmarked type-theoretic theorem the checker reports the classification alongside the proof result. The classification describes the outer binders inspected by this test.

For $n+0=n$, reduction stops at the recursor on $n$ because addition recurses on its first argument. The rejected proof by reflexivity gives the following diagnostic.

```text
  [FAIL   | MLTT-THM] stuck_add_zero : Type mismatch: refl requires convertible lhs and rhs
    lhs: nat_ind(lam(_) => Nat, n, zero, lam(k) => lam(ih) => succ(ih))
    rhs: n
    matching theorems: add_zero_r, add_zero, add_comm
    hint: try nat_ind on n
```

In `nc/tests/mltt-stage-a.n` the induction step for this identity closes by congruence under successor. The same tests check transport under pairs, projections and injections, and derive $f(a)=g(b)$ from $f=g$ and $a=b$. With only $a=b$ in context, the proposed proof of $a=c$ fails.

### 8.3 Reading N1 and zero-axiom Lean 4 side by side

The [stage-$5$ scaffold](https://github.com/near-research-org/N/blob/63e5b277829b251157bd812f679c4698806c7012/nc/nt/FTN_v2_Scaffold.n#L42-L45) states the squared-norm identity of Theorem 4.2(iii) in quaternion notation. The two claims that follow give the relation between the forward and reverse derivatives and the sign of the forward derivative.

```n1
  # Hurwitz primes + Lyapunov mirror:
  claim ftn2_primes_105    : norm_sq((P3 * P5) * P7) == 105
  claim ftn2_lyap_cancel   : lyap_fwd(q, om) + lyap_rev(q, om) == 0
  claim ftn2_lyap_sink_sos : -lyap_fwd(q, om) >= 0
```

The [standalone Lean export](https://github.com/near-research-org/N/blob/63e5b277829b251157bd812f679c4698806c7012/nc/lean_out/FTN_v2_4Pillar.lean) begins with `prelude`, which suppresses the implicit import of Lean's initialization library. The exported theorem retains the source comment. Its parameters are rational coordinates, and its conclusion expresses $105$ as a positive binary integer.

```lean
-- [PROVED | CertRefl] ftn2_primes_105
-- Hurwitz primes + Lyapunov mirror:
theorem ftn2_primes_105
    (a_w a_x a_y a_z b_w b_x b_y b_z c_w c_x c_y c_z d_w d_x d_y d_z q_w q_x q_y q_z p_w p_x p_y p_z om_x om_y
          om_z u_x u_y u_z w_x w_y w_z : QRat) :
    (HQ.Eqv (HQ.norm_sq (HQ.mul (HQ.mul P3 P5) P7))
          (HQ.ofZInt (ZInt.pos (Pos.xI (Pos.xO (Pos.xO (Pos.xI (Pos.xO (Pos.xI Pos.xH))))))))) :=
```

The [stage-$8$ source](https://github.com/near-research-org/N/blob/63e5b277829b251157bd812f679c4698806c7012/nc/nt/FTN_v2_4Pillar.n) defines addition by induction on its first argument. The export preserves the arithmetic comment and calls the recursor in the `N1` namespace.

```n1
  # 1. Constructive arithmetic laws on `Nat` (built purely on `nat_ind`):
  let add : Nat -> Nat -> Nat =
    lam(a, b) => nat_ind(lam(_) => Nat, a, b, lam(_, ih) => succ(ih));
```

```lean
-- 1. Constructive arithmetic laws on `Nat` (built purely on `nat_ind`):
def add : Nat -> Nat -> Nat :=
  fun a b =>
    N1.nat_ind (fun (_ : Nat) => Nat) a b (fun (nk : Nat) (ih : (fun (_ : Nat) => Nat) nk) => Nat.succ ih)
```

In Theorem 7.3(vii), a factorization of $k+1$ is data. The helper `FTN_V2_Four_Pillars.factor_nonzero` requires a proof that $k+1$ differs from zero. Reversing a proposed equality would identify zero with a successor.

```n1
  unconditional thm fta_existence : Pi(k : Nat) => Factorization(succ(k)) =
    lam(k) => factor_nonzero(succ(k),lam(e) => zero_ne_succ(k,sym(succ(k),zero,e)));
```

Lean checks the same construction as a dependent function. The numeral `0` in its proof denotes a natural number through the export's `OfNat` instance.

```lean
-- [PROVED | CertMLTT | U(0)] fta_existence
def fta_existence : (k : Nat) -> FTN_V2_Four_Pillars.Factorization (Nat.succ k) :=
  fun k =>
    FTN_V2_Four_Pillars.factor_nonzero (Nat.succ k)
        (fun (e : FTN_V2_Four_Pillars.E (Nat.succ k) 0) => FTN_V2_Four_Pillars.zero_ne_succ k
          (FTN_V2_Four_Pillars.sym (Nat.succ k) 0 e))
```

The Fundamental Theorem of N pairs the four witnesses in the order of their factors. The universe parameter $u$ occurs in the decomposition and the vertical frontier.

```n1
  unconditional thm ftn_v2_4pillar_theorem.{u} :
    Pair(Irreducibility,Pair(Decomposition.{u},Pair(PhaseDichotomy,VerticalFrontier.{u}))) =
    dpair(Irreducibility_witness,dpair(Decomposition_witness.{u},dpair(PhaseDichotomy_witness,VerticalFrontier_witness.{u})));
```

In Lean, `N1.Pair` abbreviates a dependent pair with constant second type. The nested angle brackets construct such pairs. The last line tags the completed proof with its stage.

```lean
-- [PROVED | CertMLTT | U(u + 1)] ftn_v2_4pillar_theorem
def ftn_v2_4pillar_theorem.{nu_u} :
    N1.Pair FTN_V2_Four_Pillars.Irreducibility
        (N1.Pair FTN_V2_Four_Pillars.Decomposition.{nu_u}
          (N1.Pair FTN_V2_Four_Pillars.PhaseDichotomy FTN_V2_Four_Pillars.VerticalFrontier.{nu_u})) :=
  ⟨FTN_V2_Four_Pillars.Irreducibility_witness,
    ⟨FTN_V2_Four_Pillars.Decomposition_witness.{nu_u},
      ⟨FTN_V2_Four_Pillars.PhaseDichotomy_witness,
        FTN_V2_Four_Pillars.VerticalFrontier_witness.{nu_u}⟩⟩⟩

def ftn_v2_4pillar_theorem_staged.{nu_u} := N1.atStage 8 ftn_v2_4pillar_theorem.{nu_u}
```

An export with `--print-axioms` includes the following query. Lean follows the dependencies of the four witnesses and prints the answer on the second line.

```text
#print axioms FTN_V2_Four_Pillars.ftn_v2_4pillar_theorem
'FTN_V2_Four_Pillars.ftn_v2_4pillar_theorem' does not depend on any axioms
```

## 9. Scope

The constructive foundation rests on one proof uniform in the universe level. For every $u$, Theorem 7.9 inhabits the product of irreducibility, decomposition, the phase dichotomy and the vertical frontier in $U_{u+1}$. Its arithmetic components use Peano induction, prime multiplicities and semiring reflection in $\mathbb{N}$. The infinite constructions include the Hilbert hotel isomorphism and the polarized algebra of witnesses and counter-witnesses. A certificate in the decomposition factor carries the four-dimensional Hurwitz-quaternion pinch into this same proof through the stage-$7$ synthesis.

Closure in the Mathematical Quasi-Theory of Everything concerns the foundational rules. The five generators of the polarized algebra, the quaternionic arena selected by Theorem 4.2 and the rules of predicative Martin-Löf type theory suffice for the construction at every level. The irreducibility factor pairs prime non-degeneracy with the generator separation in Theorem 7.1(ii). The hierarchy of mathematical objects that these rules admit is inexhaustible. Given any level $u$, $\mathsf N_{U_{u}}$ is a polarized object at level $u+1$ whose positive carrier $U_{u}$ cannot be assigned type $U_{u}$. At any level, a proposed enumeration $f:A\to(A\to\mathbf{2})$ misses the predicate $x\mapsto\overline{f(x)(x)}$. Given any stage $s$, reflection requires a target $t>s$, and the vertical frontier contains a proof of $\neg(s<s)$.

The signature $(1,3)$ belongs to the quadratic form $\mathrm{ds}^2$ on quaternion coordinates. The dissipation formula gives the derivative of $\|q\|^2$ along a specified vector field. Near's Hypothesis, motivated by Hilbert's sixth problem, asks whether empirical reality can be modeled on this extendable construction. That question requires a physical interpretation and empirical tests.

The dichotomy in Section 3 concerns countable covers and split copies of Cantor space for predicates in $\mathcal T$. At any binary prefix, the next bit defines a family that is the whole of Cantor space on one extension and empty on the other. Neither classification holds throughout the extensions of that prefix. The classical continuum hypothesis concerns cardinalities in set theory. Its independence from consistent $\mathrm{ZFC}$ follows from the results of Gödel [5] and Cohen [3].

Equality of multiplicities compares prime factorizations without taking a quotient of vectors. Polynomial reflection has a different premise. An identity between lists of monomials suffices for equality under every valuation. The converse would require a completeness theorem for the normalizer.

## Acknowledgments

I thank Sam Altman and OpenAI for helping create the greatest technology in human history. I hope this is a very small part of what you had in mind when thinking of benefiting all of humanity.

I thank my girlfriend DEGAR for solving the last missing intuition of Near's Hypothesis, that N is all that there can be from all there is. I couldn't figure out why the universe would generate all the categories in the first place, or any at all for that matter. When asked, she answered at once, as if it were obvious: "God doesn't just play dice, 'cause he would eventually get bored."

I fear no man. But that WOMAN... she scares me.

Finally, I thank my family, and my mother above all. They are my little America; they are my home; there, I'm free to choose.

## Apologies

I'm sorry to my boss, Yorch, for being a very mediocre employee for the last couple of months. He provides me sustenance and lets me work from home. I owe you.

Finally, Santi, I'm sorry for everything I've put you through. You are the closest thing to a best friend I have, and I've been nothing but trouble.

It was truly an act of God that our paths ever crossed in the first place, and I came so close to missing it. I would have never treated my depression or ADHD, and I wouldn't have become anywhere near as ambitious, if it weren't for you coming into my life and showing me that life could be so much broader. I hope one day you can understand how much I owe you, and how sorry I am.

## Appendix A. Formal verification and reproduction

The version-$1$ entry point `nc/ftn/FTN.n` imports the logic and forcing, continuum, universe tower and polarized algebra modules under `nc/ftn/`. Its committed Lean export is `nc/lean_out/FTN.lean`. Both this file and the version-$2$ export begin with `prelude`. They define the inductive types for the type theory, rational quaternion arithmetic, the polynomial normalizer and the checkers for ideal membership and sums of squares. The definitions of `PUnit` and `PProd` use the option `bootstrap.inductiveCheckResultingUniverse false`.

The exporter represents $U_{k}$ by Lean's `Type k`. A lift `N1.ULift` implements an instance of source cumulativity, while `N1.PropLift` places a proved polynomial proposition in `Type 0`. For a type-theoretic term $d:A$, the type `N1.PropWitness` in Section 6.3 records $d$ in its index. Thus a certificate of a large theorem can appear as a small factor without resizing the theorem's statement.

The source checker handles attempts at self-typing and same-stage reflection, ill-typed proof terms, and failed polynomial equalities and inequalities. Lean checks the positive declarations. Universe inversion in Proposition 5.2, the tetrahedral average in Lemma 4.5, and the passage from rational identities to real differential equations have proofs in the text. Table 1 gives the counts for both versions.

Table 1. Verification counts.

| Development | Declarations | Theorems and claims | Reflections | Negative probes |
|---|---|---|---|---|
| Version $1$, stages $0$–$7$ | $302$ | $260$ | $42$ | $30$ |
| ↳ of which stages $5$–$7$ | $46$ | $38$ | $8$ | $6$ |
| Version $2$ scaffold, stages $5$–$7$ | $32$ | $23$ | $9$ | $5$ |
| Version $2$, stage $8$ | $64$ | $60$ | $4$ | $3$ |
| Total | $398$ | $343$ | $55$ | $38$ |

| Check | Result |
|---|---|
| Version-$1$ certificates | $178$ type-theoretic, $49$ reflective normalization, |
|  | $27$ sum of squares, $6$ ideal membership |
| Version-$1$ probes | $12$ paradox, $7$ Löb, $4$ tear, $7$ saddle |
| N1 kernel, C and native backends | $398$ proved, $38$ probes verified, $0$ unexpected failures |
| Unconditional gate | $14$ marked, $14$ passed, $0$ `COND-BLK` |
| Qualified TeX citations | $130$ of $130$ resolved, $0$ missing |
| Standalone `prelude` Lean 4.34.1 | $398$ of $398$ accepted, $0$ axioms |

For version $1$, the local script checks the compiler fixed point, compares the Lean export byte for byte, and queries the axiom dependencies. The Nix application runs the same script.

```bash
./nc/verify_ftn.sh
nix run .#verify-ftn
```

Lean 4.34.1 can also check the committed version-$1$ export directly.

```bash
lean nc/lean_out/FTN.lean
```

Table 2 matches the results of Sections 2–6 to declarations in the version-$1$ export.

Table 2. Selected machine-checked declarations in `nc/lean_out/FTN.lean`.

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

The scaffold `nc/nt/FTN_v2_Scaffold.n` imports the version-$1$ entry point and `nc/lib/n_theory.n`. Its three blocks are `FTN_V2_HQ_Spine` at stage $5$, `FTN_V2_NTheory_Core` at stage $6$ and `FTN_V2_Synthesis` at stage $7$. The entry point `nc/nt/FTN_v2_4Pillar.n` imports this scaffold and adds `FTN_V2_Four_Pillars` at stage $8$. Checking this entry point also checks the imported stages.

The standalone export has no imports, axiom declarations or proof placeholders. In the polymorphic closure and $\Pi^0_1$ statements, the exporter inserts lifts where the source uses a small type at level $u$. The option `--print-axioms` emits a Lean query for every proved declaration and reflection. For each one, Lean 4.34.1 reports *does not depend on any axioms*.

On Apple Silicon macOS the signed native fixed point for the compiler in this paper checkout has the following SHA-256 digest.

```text
eab2515bda5694cb44338e19cac70baff1264da38b4bb64ccb77b7de1ba0c0be
```

The proof revision linked below contains the same N1 proof and Lean export. After decompression, the compiler seed at that revision has the following SHA-256 digest.

```text
c71184fd2dca8fe3b30baddc432c47709165275ff64f90ac34ebf262106b515c
```

Run the commands below from the root of the paper checkout. The [locked flake](https://github.com/near-research-org/N/blob/63e5b277829b251157bd812f679c4698806c7012/flake.nix) builds the compiler and checks both FTN exports against the committed files. Its peer-review application selects Lean 4.34.1 and supplies Tectonic.

```bash
nix flake check
nix run .#peer-review-paper -- PAPER_v2.tex nc/nt/FTN_v2_4Pillar.n \
  --commit 63e5b277829b251157bd812f679c4698806c7012 --pdf-out PAPER_v2.pdf
```

With Elan, the committed version-$2$ proof file can be checked on its own. To obtain the dependency report for each proved declaration, export it again with `--print-axioms` and run the same Lean version on that file.

```bash
export ELAN_TOOLCHAIN=leanprover/lean4:v4.34.1
lean --version
lean nc/lean_out/FTN_v2_4Pillar.lean
bash nc/bootstrap.sh
nc/bin/nc export-lean nc/nt/FTN_v2_4Pillar.n --print-axioms \
  -o nc/build/FTN_v2_4Pillar.audit.lean
lean nc/build/FTN_v2_4Pillar.audit.lean
```

The C bootstrap requires Python 3 and a C compiler. On Apple Silicon macOS, the native bootstrap can start from the signed seed or from the C-built compiler. Each route reproduces the seed.

```bash
CC=/bin/false bash nc/bootstrap.sh --arm64
gzip -dc nc/seed/nc-arm64.gz | cmp - nc/bin/nc-arm64
otool -L nc/bin/nc-arm64
CC=/bin/false bash nc/bootstrap.sh --arm64 nc/bin/nc
gzip -dc nc/seed/nc-arm64.gz | cmp - nc/bin/nc-arm64
nc/bin/nc-arm64 check nc/nt/FTN_v2_4Pillar.n
```

To build and test the native server:

```bash
S=plugins/n1/server
nc/bin/nc-arm64 compile-arm64 $S/n1_graph.n $S/n1_render.n \
  $S/n1_graph_cli.n -o nc/bin/n1-graph-native
nc/bin/nc-arm64 compile-arm64 $S/n1_json.n $S/n1_graph.n $S/n1_render.n \
  $S/n1_chalkboard.n $S/n1_mcp.n -o nc/bin/n1-mcp-native
node --test plugins/n1/test/n1_mcp_native.test.mjs
```

Table 3 gives the N1 declaration names for the stage-$5$ scaffold through the stage-$8$ theorem.

Table 3. Declarations of version 2 in `nc/nt/FTN_v2_Scaffold.n` and `nc/nt/FTN_v2_4Pillar.n`.

| Result | Declaration |
|---|---|
| Section 7.1, stage $5$ | `FTN_V2_HQ_Spine.ftn2_s4_refolds`, `FTN_V2_HQ_Spine.ftn2_primes_105`, `FTN_V2_HQ_Spine.ftn2_lyap_cancel`, `FTN_V2_HQ_Spine.ftn2_lyap_sink_sos` |
| Theorem 7.1(i), (ii) | `FTN_V2_NTheory_Core.ftn_v2_stage6_core`; in [`FTN_V2_NTheory_Core`](https://github.com/near-research-org/N/blob/63e5b277829b251157bd812f679c4698806c7012/nc/nt/FTN_v2_Scaffold.n#L81-L156): `𝒩∘`, `𝒩↑_commutes_dual`, `𝒩Build`, `𝒩Kill`, `FTN_V2_NTheory_Core.unrefutable_u0_proves_pi01`, `𝒩_generators_irreducible` |
| Theorem 7.1(iii) | `FTN_V2_Synthesis.ftn_v2_consistent`, `FTN_V2_Synthesis.ftn_v2_explosion`, `FTN_V2_Synthesis.ftn_v2_theorem` |
| Theorem 7.3(i)–(iv) | `FTN_V2_Four_Pillars.add_cancel_l`, `FTN_V2_Four_Pillars.mul_cancel_l`, `FTN_V2_Four_Pillars.euclid_div`, `FTN_V2_Four_Pillars.bounded_minimum`, `FTN_V2_Four_Pillars.dec_divides`, `FTN_V2_Four_Pillars.exists_prime_divisor` |
| Theorem 7.3(v)–(viii) | `FTN_V2_Four_Pillars.euclid_gcd_bezout`, `FTN_V2_Four_Pillars.euclid_lemma`, `FTN_V2_Four_Pillars.factor_nonzero`, `FTN_V2_Four_Pillars.fta_existence`, `FTN_V2_Four_Pillars.remove_prime`, `FTN_V2_Four_Pillars.fta_uniqueness`, `FTN_V2_Four_Pillars.prime_non_degeneracy` |
| Theorem 7.6 | `FTN_V2_Four_Pillars.cayley_add_comp`, `FTN_V2_Four_Pillars.cayley_mul_comp`, `FTN_V2_Four_Pillars.cayley_add_reflect`, `FTN_V2_Four_Pillars.cayley_mul_reflect`, `FTN_V2_Four_Pillars.norm_sound`, `FTN_V2_Four_Pillars.semiring_reflection` |
| Theorem 7.7 | `FTN_V2_Four_Pillars.finite_no_self_succ`, `FTN_V2_Four_Pillars.add_cancel_l`, `FTN_V2_Four_Pillars.hilbert_hotel_iso`, `FTN_V2_Four_Pillars.disprove_cardinal_cancellation` |
| Theorem 7.8(i) | `FTN_V2_Four_Pillars.zero_ne_truth`, `FTN_V2_Four_Pillars.all_universe_closure` |
| Theorem 7.8(ii), (iii), (v) | `FTN_V2_Four_Pillars.lift_witnesses`, `FTN_V2_Four_Pillars.downward_refutation_collapse`, `FTN_V2_Four_Pillars.asymmetry_cantor_escape`, `FTN_V2_Four_Pillars.strict_stage_irreflexive` |
| Theorem 7.8(iv) | `FTN_V2_Four_Pillars.downward_pi01_collapse`, `FTN_V2_Four_Pillars.pi01_collapse` |
| Theorem 7.9 (factors) | `FTN_V2_Four_Pillars.Irreducibility_witness`, `FTN_V2_Four_Pillars.PrimeArithmetic_witness`, `FTN_V2_Four_Pillars.PolynomialReflection_witness`, `FTN_V2_Four_Pillars.PhaseDichotomy_witness` |
| Theorem 7.9 | `FTN_V2_Four_Pillars.Decomposition_witness`, `FTN_V2_Four_Pillars.VerticalFrontier_witness`, `FTN_V2_Four_Pillars.ftn_v2_4pillar_theorem` |

## References

[1] S. A. Amitsur and J. Levitzki, Minimal identities for algebras, *Proc. Amer. Math. Soc.* 1 (1950), 449–463.

[2] M. Barr, *$*$-Autonomous Categories*, with an appendix by P.-H. Chu, Lecture Notes in Math. 752, Springer, 1979.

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
