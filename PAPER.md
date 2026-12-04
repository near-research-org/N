# A Proof of the Mathematical Quasi-Theory of Everything

PedroAVJ  
Near Research  
Proved with a very early version of N1  
https://github.com/near-research-org/N

## Abstract

We construct, in a predicative dependent type theory with no axioms, one proof that joins a logical foundation to the algebra and dynamics of the Hurwitz quaternions $\mathbb{H}$. Propositional extensionality, quotients and choice are not assumed; their role is taken by the structural inference rules of categories given by universal properties. The foundation is unique: the initial object $\mathbf{0}$, the terminal object $\mathbf{1}$, the natural numbers object $\mathbb{N}$ with Lambek isomorphism $\mathbf{1} + \mathbb{N} \cong \mathbb{N}$, and the sound $\omega$-complete theory of $\mathbb{N}$ are each determined up to unique isomorphism or pointwise equivalence. It is constructively complete: in Chu spaces over $\mathbf{0}$ the duality $X \mapsto X^\perp$ is an involution, every proposition $P$ satisfies $\neg\neg(P \vee \neg P)$, and no proposition has a third witness beside a proof and a refutation. Among the Cayley-Dickson algebras of dimensions $2$, $4$, $8$ and $16$, only $\mathbb{H}$ is associative with multiplicative norm and a nonvanishing three-step chiral trace; the octonion associator has squared norm $4\|r\|^2$ and the sedenions have zero divisors. The structure is rigid, since a diagonal metric compatible with the quaternion product has no continuous deformation parameters, and the flow $\dot q = -\gamma q + \omega q$ with $\omega$ pure satisfies $\dot V = -2\gamma\|q\|^2$. Consistency holds at the base stage, where $\mathbf{1} \to \mathbf{0}$ is refuted. The hierarchy $U_0 : U_1 : U_2 : U_3 : U_4$ is strictly extendable: each stage is completely defined, and the tower extends without a top stage, because $U_k : U_k$ is underivable and results pass only from a stage $s$ to a stage $t$ with $s < t$. In particular no stage reflects itself, which excludes Girard's paradox and Löb collapse. The Fundamental Theorem of N asserts an explicit inhabitant of a type in $U_5$ that collects these results. The entire proof is machine-checked in standalone Lean 4 with zero axioms and no imports. The theory is called a quasi-theory because the paper establishes only its pure mathematical foundation, as a first step toward Hilbert's sixth problem; whether empirical physics realizes this construction, which is the content of Near's Hypothesis, is left to separate work.

## 1. Introduction

Hurwitz proved in 1898 that a real normed division algebra has dimension $1$, $2$, $4$ or $8$ [3]. The quaternions $\mathbb{H}$ are the largest of these that is still associative, and the Cayley-Dickson doubling that produces the octonions $\mathbb{O}$ and then the sedenions $\mathbb{S}$ loses associativity at dimension $8$ and the multiplicativity of the norm at dimension $16$. In dimension $2$ the complex numbers are commutative, so every trace of a product is independent of the order of its factors. Dimension $4$ is therefore pinched from both sides, and this paper makes that pinch explicit with polynomial identities over $\mathbb{Q}$.

On the logical side, Lawvere's fixed point theorem [4] derives the theorems of Cantor and Russell from one diagonal argument in a cartesian closed category. Dependent type theory [7] gives these arguments a constructive reading, and it also carries topos-theoretic structure: a subobject classifier, a natural numbers object, the Yoneda lemma, and forcing over a poset. Formal developments of this material usually rely on function extensionality, propositional extensionality, quotients or choice, and the development here uses none of them.

Each type former is fixed by a universal property. $\mathbf{0}$ and $\mathbf{1}$ are the initial and terminal objects, $A \times B$ and $A + B$ are the product and coproduct, $\Sigma$ and $\Pi$ are the left and right adjoints of substitution along a projection, and $\mathbb{N}$ is the natural numbers object. A universal property amounts to an introduction rule and an elimination rule, so a fact that a formal library would postulate is here either derived from these rules or stated as an explicit hypothesis of the theorem that uses it. The construction has no final stage. Negation on $\mathbf{2}$ has no fixed point, so by Lawvere's theorem no object $A$ maps pointwise surjectively onto $\mathbf{2}^A$, and a closed category cannot enumerate its own predicates internally. Girard's paradox [2] excludes a universe that contains itself, and Löb's theorem [6] constrains a stage that reflects its own provability. Each of these obstructions is resolved at a larger stage. Cohen forcing has the same shape: every finite condition has proper extensions, and every dense requirement is met by a further extension.

The title refers to the following mathematical statement, which is Theorem 5.5, the Fundamental Theorem of N. In a predicative type theory with a cumulative hierarchy of universes and no axioms, there is a single term in $U_5$ whose type records (a) the norm multiplicativity and chiral ordering of $\mathbb{H}$ together with its failure in dimensions $8$ and $16$ and the exact Lyapunov law of the quaternionic flow, (b) double-negation completeness $\Pi(P : U_0).\,\neg\neg(P + \neg P)$, and (c) the stratified tower $U_4 \times U_3 \times U_2 \times U_1$. Every component is proved in the earlier sections, and the universe tower is arranged so that a result proved at stage $s$ is used only at stages $t > s$. Section 6 states the scope of the theorem.

Section 2 treats polarized Chu duality, categorical rigidity, the subobject classifier, the Yoneda lemma and forcing on a three-element poset. Section 3 proves the uniqueness of the sound $\omega$-complete theory of $\mathbb{N}$. It then develops double-negation forcing and absoluteness over the infinite Cohen poset $2^{<\omega}$, and support escape for fresh coordinates in the multi-index poset $\mathrm{Fn}(I \times \mathbb{N}, 2)$. It shows that a strong constructive form of the Continuum Hypothesis implies excluded middle and that the Continuum Hypothesis is Kripke-undecidable at every finite stage. It ends with a Cantor-Bendixson theorem: the set of branches of a perfect pruned binary tree is uncountable. Section 4 contains the algebra and dynamics of $\mathbb{H}$, and Section 5 builds the universe tower and proves the Fundamental Theorem of N. Appendix A describes the formal verification.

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

**Definition 2.3**. A *polarized Chu space over $\mathbf{0}$* is a triple $X = (X^+, X^-, \langle\cdot,\cdot\rangle_X)$ with $X^+, X^- : U_0$ and $\langle\cdot,\cdot\rangle_X : X^+ \to X^- \to \mathbf{0}$. These triples form the type $\mathrm{Chu}(\mathbf{0}) := \Sigma(P : U_0).\,\Sigma(N : U_0).\,(P \to N \to \mathbf{0})$, which lies in $U_1$. Elements of $X^+$ are *witnesses* and elements of $X^-$ are *counter-witnesses*. The *dual* is $X^\perp := (X^-, X^+, \lambda r\,p.\,\langle p, r\rangle_X)$. A *morphism* $X \to Y$ is a pair $f : X^+ \to Y^+$, $b : Y^- \to X^-$ together with $\langle f(p), r\rangle_Y = \langle p, b(r)\rangle_X$ for all $p, r$.

Every type $A$ gives the Chu space $\widehat{A} := (A, \neg A, \lambda a\,n.\,n(a))$, whose counter-witnesses are refutations of $A$.

**Theorem 2.4**.

(i) For every $X : \mathrm{Chu}(\mathbf{0})$, $(X^{\perp\perp})^+ = X^+$ and $(X^{\perp\perp})^- = X^-$ hold definitionally.

(ii) Every $f : A \to B$ lifts to a morphism $\widehat{A} \to \widehat{B}$ with backward map the contrapositive $n \mapsto n \circ f$.

(iii) For every $P : U_0$, $\neg(\neg P \times \neg\neg P)$; no proposition has a third witness beside a proof and a refutation.

(iv) For every $P : U_0$, $\neg\neg(P + \neg P)$.

*Proof.* (i) Dualizing twice swaps the carriers twice, so the identities hold by reflexivity.
(ii) For $a : A$ and $n : \neg B$ both $\langle f(a), n\rangle$ and $\langle a, n \circ f\rangle$ reduce to $n(f(a))$, so the adjointness identity holds by reflexivity.
(iii) Given $(n, m) : \neg P \times \neg\neg P$, the term $m(n)$ lies in $\mathbf{0}$.
(iv) Let $k : \neg(P + \neg P)$. Then $\lambda p.\,k(\mathrm{inl}\,p) : \neg P$, and $k(\mathrm{inr}(\lambda p.\,k(\mathrm{inl}\,p))) : \mathbf{0}$. ∎

### 2.4 Categorical rigidity

**Definition 2.5**. A *small category* $\mathcal{C}$ has a type of objects in $U_0$, hom types $\mathcal{C}(A,B) : U_0$, identities and composition, with the unit and associativity laws stated as identities in the hom types. An object $T$ is *terminal* if there are maps $!_X : X \to T$ with $f = {!_X}$ for every $f : X \to T$. A type $E : U_0$ is *initial* if there is a map $E \to \mathbf{0}$. A type $N : U_0$ with $z : N$ and $s : N \to N$ is a *natural numbers object* if for every $X : U_0$, $x_0 : X$ and $\sigma : X \to X$ there is $u : N \to X$ with $u(z) = x_0$ and $u(s(n)) = \sigma(u(n))$, and every $v$ satisfying the same two equations agrees with $u$ pointwise.

**Theorem 2.6**.

(i) Any two terminal objects of a small category are isomorphic, and any isomorphism between them equals the canonical one.

(ii) Any two initial types $E_1, E_2$ are isomorphic, and every map $E_1 \to E_2$ agrees pointwise with the canonical one.

(iii) $(\mathbb{N}, 0, \mathrm{succ})$ is a natural numbers object, and $[0, \mathrm{succ}] : \mathbf{1} + \mathbb{N} \to \mathbb{N}$ is an isomorphism (Lambek).

(iv) Every natural numbers object $(N, z, s)$ is isomorphic to $\mathbb{N}$ by maps preserving zero and successor, and these maps are the unique such maps.

*Proof.* (i) Let $T_1, T_2$ be terminal, $f := {!_{T_1}} : T_1 \to T_2$ and $g := {!_{T_2}} : T_2 \to T_1$. Then $g \circ f$ and $\mathrm{id}_{T_1}$ are both maps into the terminal object $T_1$, hence both equal ${!_{T_1}}$, so $g \circ f = \mathrm{id}$, and symmetrically $f \circ g = \mathrm{id}$. The components of any other isomorphism are maps into a terminal object and so equal $f$ and $g$.
(ii) With $k_i : E_i \to \mathbf{0}$, define $f(x) := \mathrm{elim}_\mathbf{0}(k_1(x))$ and $g(y) := \mathrm{elim}_\mathbf{0}(k_2(y))$. Each required identity concerns an element $x$ of $E_1$ or $E_2$, and $k_i(x) : \mathbf{0}$ proves it.
(iii) The recursor of $\mathbb{N}$ gives $u$; uniqueness follows by induction on $n$, using congruence of $\sigma$ in the successor step. The inverse of $[0, \mathrm{succ}]$ sends $0$ to $\mathrm{inl}(\star)$ and $n + 1$ to $\mathrm{inr}(n)$; both composites are the identity, by induction on $\mathbb{N}$ and by case analysis on $\mathbf{1} + \mathbb{N}$.
(iv) Let $\phi : \mathbb{N} \to N$ be the recursor of $\mathbb{N}$ at $(z, s)$ and $\psi : N \to \mathbb{N}$ the universal map of $N$ at $(0, \mathrm{succ})$. Induction on $\mathbb{N}$ gives $\psi \circ \phi = \mathrm{id}$. The maps $\phi \circ \psi$ and $\mathrm{id}_N$ both satisfy the recursion equations for $(z, s)$ in $N$, so the uniqueness clause of $N$ gives $\phi \circ \psi = \mathrm{id}$ pointwise. The same uniqueness clauses, for $N$ and for $\mathbb{N}$, show that $\psi$ and $\phi$ are the only maps preserving zero and successor. ∎

### 2.5 The subobject classifier and the Yoneda lemma

Put $\Omega := U_0$, regarded as an element of $U_1$, with $\mathrm{true} : \mathbf{1} \to \Omega$ the constant map with value $\mathbf{1}$. For $P : B \to \Omega$ write $\{B \mid P\} := \Sigma(b : B).\,P(b)$, and for $\chi : B \to \mathbf{2}$ write $\{B \mid \chi\} := \Sigma(b : B).\,\chi(b) = \mathsf{t}$. The pullback of $f : A \to D$ and $g : B \to D$ is $A \times_D B := \Sigma(a : A).\,\Sigma(b : B).\,f(a) = g(b)$.

**Theorem 2.7**.

(i) $A \times_D B$ has the universal property of the pullback: every commuting cone from $X$ factors through it, and any two factorizations agree pointwise in both components.

(ii) For $\chi : B \to \mathbf{2}$, the first projection $\{B \mid \chi\} \to B$ is the pullback of $\mathsf{t} : \mathbf{1} \to \mathbf{2}$ along $\chi$.

(iii) For $P : B \to \Omega$, the first projection $\{B \mid P\} \to B$ is the pullback of $\mathrm{true}$ along $P$, and pointwise equivalent predicates $P \leftrightarrow Q$ classify equivalent subobjects $\{B \mid P\} \leftrightarrow \{B \mid Q\}$.

(iv) (Yoneda) For a small category $\mathcal{C}$, an object $A$ and a functor $F : \mathcal{C} \to U_0$, natural transformations $\mathcal{C}(A, -) \Rightarrow F$ correspond bijectively, up to pointwise equality of components, to elements of $F(A)$. The Yoneda embedding $A \mapsto \mathcal{C}(A, -)$ preserves identities and composition and is full and faithful.

*Proof.* (i) A cone $(u, v, h)$ from $X$ factors as $x \mapsto (u(x), v(x), h(x))$, and the components of any other factorization agree with $u$ and $v$ by hypothesis.
(ii) and (iii) An element $(b, p)$ of the subobject lies over $b$, and $p$ witnesses that $\chi(b)$, respectively $P(b)$, agrees with the value of $\mathsf{t}$, respectively $\mathrm{true}$. A cone $(u, v)$ with $\mathrm{true}(v(x)) \to P(u(x))$ factors as $x \mapsto (u(x), p_x)$, and the projection of any factorization equals $u$. Equivalence of $P$ and $Q$ acts on second components.
(iv) Send $\alpha$ to $\alpha_A(\mathrm{id}_A)$ and $x : F(A)$ to $\alpha^x_X(h) := F(h)(x)$. Then $\alpha^x_A(\mathrm{id}_A) = F(\mathrm{id}_A)(x) = x$ by functoriality, and $\alpha^{\alpha_A(\mathrm{id})}_X(h) = F(h)(\alpha_A(\mathrm{id})) = \alpha_X(h \circ \mathrm{id}) = \alpha_X(h)$ by naturality. With $F = \mathcal{C}(B, -)$ the bijection is the action of the embedding on hom sets, which gives fullness and faithfulness; preservation of identities and composition comes from the unit and associativity laws. ∎

### 2.6 Double negation and forcing on a splitting poset

The double-negation operator $\neg\neg$ is a monad on propositions. It is inflationary ($P \to \neg\neg P$), monotone, idempotent ($\neg\neg\neg\neg P \to \neg\neg P$, a consequence of $\neg\neg\neg P \to \neg P$), and it preserves conjunction. It validates excluded middle, Peirce's law $\neg\neg(((P \to Q) \to P) \to P)$ and the De Morgan law $\neg(P \times Q) \to \neg\neg(\neg P + \neg Q)$. Each of these is a short $\lambda$-term in $\mathcal{T}$.

**Definition 2.8**. The *splitting poset* $\mathbb{P}$ has three conditions $r$, $\ell$, $\rho$, ordered by $q \le p$ (read: $q$ extends $p$) when $q = p$ or $p = r$. For the atom $G$ put $p \Vdash G$ if and only if $p = \ell$, and put $p \Vdash \neg\varphi$ if no $q \le p$ forces $\varphi$.

**Theorem 2.9**.

(i) The order on $\mathbb{P}$ is reflexive and transitive, its proofs are unique, and $\ell$ and $\rho$ have no common extension.

(ii) Both $p \Vdash G$ and $p \Vdash \neg G$ are downward monotone, and no condition forces both.

(iii) $\ell \Vdash G$ and $\rho \Vdash \neg G$, while $r$ forces neither $G$ nor $\neg G$.

(iv) Every $q \le r$ has an extension forcing $G$ or forcing $\neg G$. Hence $r$ forces $G \vee \neg G$ in the double-negation sense: for every $q \le r$, $\neg\neg\,\Sigma(q' \le q).\,(q' \Vdash G) + (q' \Vdash \neg G)$.

(v) As a category, $\mathbb{P}$ is small with terminal object $r$, and it embeds fully and faithfully into $U_0$-valued functors by Theorem 2.7(iv).

*Proof.* (i) is a finite case analysis. (ii) The only condition forcing $G$ is $\ell$, and the only $q \le \ell$ is $\ell$; negated forcing is monotone by transitivity, and $p \Vdash G$ together with $p \Vdash \neg G$ applied to $q = p$ gives $\mathbf{0}$. (iii) $\ell \Vdash G$ by definition. The extensions of $\rho$ are $\rho$ alone, which does not force $G$. The root $r$ does not force $G$ since $r \neq \ell$, and it does not force $\neg G$ because its extension $\ell$ forces $G$. (iv) For $q = r$ or $q = \ell$ choose $\ell$; for $q = \rho$ choose $\rho$. The double-negation form follows from $P \to \neg\neg P$. (v) Every condition extends $r$, and order proofs are unique, so $r$ is terminal. ∎

Theorem 2.9(iii) and (iv) together say that $G$ is independent at the root while excluded middle for $G$ is forced there.

## 3. $\omega$-maximality, infinite Cohen forcing, and the continuum

### 3.1 Peano arithmetic and the internal $\omega$-rule

Addition and predecessor on $\mathbb{N}$ are defined by recursion. By induction one proves $0 \ne n + 1$, injectivity of the successor, $n + 0 = n$, $m + (n + 1) = (m + n) + 1$, commutativity and associativity of addition, and decidability of equality, $\Pi(a, b : \mathbb{N}).\,(a = b) + \neg(a = b)$.

**Definition 3.1**. A *formula* is an element of $\mathrm{Form} := U_0$. *Truth in $\mathbb{N}$* is inhabitation, $\mathrm{True}_{\mathbb{N}}(\varphi) := \varphi$, and *$\omega$-provability* is $\mathrm{Prov}_\omega(\varphi) := \Pi(k : \mathbb{N}).\,\varphi$. A *theory* is a predicate $T : \mathrm{Form} \to U_0$. It is *sound* if $T(\varphi) \to \mathrm{True}_{\mathbb{N}}(\varphi)$ and *$\omega$-complete* if $\mathrm{True}_{\mathbb{N}}(\varphi) \to T(\varphi)$, for all $\varphi$.

**Theorem 3.2**.

(i) $\mathrm{Prov}_\omega$ satisfies the $\omega$-rule: if $\mathrm{Prov}_\omega(\varphi(n))$ for every $n : \mathbb{N}$, then $\mathrm{Prov}_\omega(\Pi(n : \mathbb{N}).\,\varphi(n))$. It is sound and $\omega$-complete, closed under cut ($\mathrm{Prov}_\omega(\varphi)$ and $\mathrm{Prov}_\omega(\varphi \to \psi)$ give $\mathrm{Prov}_\omega(\psi)$), and consistent: $\neg\mathrm{Prov}_\omega(\mathbf{0})$.

(ii) Every sound theory is contained in $\mathrm{Prov}_\omega$, and no sound theory properly extends $\mathrm{Prov}_\omega$. Any two sound $\omega$-complete theories are pointwise equivalent, and $\mathrm{Prov}_\omega(\varphi) \leftrightarrow \mathrm{True}_{\mathbb{N}}(\varphi)$.

(iii) For all $a, b : \mathbb{N}$, either $\mathrm{Prov}_\omega(a = b)$ or $\mathrm{Prov}_\omega(\neg(a = b))$.

*Proof.* Evaluation at $0 : \mathbb{N}$ gives $\mathrm{Prov}_\omega(\varphi) \to \varphi$, and constant functions give $\varphi \to \mathrm{Prov}_\omega(\varphi)$, so $\mathrm{Prov}_\omega(\varphi) \leftrightarrow \mathrm{True}_{\mathbb{N}}(\varphi)$. Soundness, $\omega$-completeness and consistency follow at once. For the $\omega$-rule, given $h : \Pi n.\,\Pi k.\,\varphi(n)$, the term $\lambda k\,n.\,h(n)(k)$ proves the conclusion, and cut is pointwise application. A sound theory $T$ satisfies $T(\varphi) \to \mathrm{True}_{\mathbb{N}}(\varphi) \to \mathrm{Prov}_\omega(\varphi)$; if a sound $T'$ contains $\mathrm{Prov}_\omega$, then $T'(\varphi) \to \mathrm{True}_{\mathbb{N}}(\varphi) \to \mathrm{Prov}_\omega(\varphi)$, so the extension is not proper. Two sound $\omega$-complete theories are both equivalent to $\mathrm{True}_{\mathbb{N}}$. Part (iii) is decidable equality on $\mathbb{N}$ composed with $\varphi \to \mathrm{Prov}_\omega(\varphi)$. ∎

**Remark 3.3**. $\mathrm{Prov}_\omega$ is truth in $\mathbb{N}$ presented as a predicate on formulas. It is not a recursively axiomatized theory, so Theorem 3.2 is compatible with Gödel's incompleteness theorems.

### 3.2 Infinite Cohen forcing, absoluteness, and support escape

**Definition 3.4**. Let $\mathrm{lt} : \mathbb{N} \to \mathbb{N} \to \mathbf{2}$ be defined by recursion: $\mathrm{lt}(a, 0) := \mathsf{f}$, $\mathrm{lt}(0, b + 1) := \mathsf{t}$ and $\mathrm{lt}(a + 1, b + 1) := \mathrm{lt}(a, b)$. Put $a < b := (\mathrm{lt}(a, b) = \mathsf{t})$ and $a \le b := a < b + 1$. By induction, $\neg(n < n)$, $n < n + 1$, $a < b \to a < b + 1$, $a < b \le c \to a < c$, $\le$ is transitive, and $a < b \to \Sigma(d : \mathbb{N}).\,d + (a + 1) = b$.

The *infinite Cohen poset* $2^{<\omega}$ has as conditions the pairs $p = (|p|, s) \in \mathbb{N} \times (\mathbb{N} \to \mathbf{2})$, and we write $p(k) := s(k)$; the condition $p$ represents the finite binary prefix $(p(0), \ldots, p(|p| - 1))$. The root is $r_0 := (0, \mathrm{const}_\mathsf{f})$. Extension $q \le p$ means $|p| \le |q|$ and $q(k) = p(k)$ for all $k < |p|$. For $b \in \mathbf{2}$, the one-bit extension $p^{\frown} b$ has length $|p| + 1$, agrees with $p$ at every $k < |p|$, and takes the value $b$ at every $k \ge |p|$.

For predicates $\Phi, \Psi : 2^{<\omega} \to U_0$ define

$$
(\neg\Phi)(p) := \Pi(q \le p).\,\neg\Phi(q), \qquad (\Phi \vee \Psi)(p) := \Phi(p) + \Psi(p),
$$

$$
p \Vdash \Phi := \Pi(q \le p).\,\neg\neg\,\Sigma(r \le q).\,\Phi(r), \qquad \models_\omega \Phi := \Pi(p : 2^{<\omega}).\,p \Vdash \Phi.
$$

For $P : U_0$, let $\underline{P}$ denote the constant predicate with value $P$.

**Theorem 3.5**. Over the infinite Cohen poset $2^{<\omega}$ the following hold.

(i) (Order and atomless splitting) Extension $\le$ is reflexive and transitive. For every $p$ and $b$, $p^{\frown} b \le p$ and $(p^{\frown} b)(|p|) = b$, and $p^{\frown}\mathsf{t}$ and $p^{\frown}\mathsf{f}$ have no common extension.

(ii) (Forcing laws and consistency) If $q \le p$ and $p \Vdash \Phi$, then $q \Vdash \Phi$. For every $p$ and $\Phi$, $p \Vdash (\Phi \vee \neg\Phi)$. Moreover $\neg(\models_\omega \underline{\mathbf{0}})$.

(iii) (Absoluteness for constant predicates) For $P : U_0$ and $p : 2^{<\omega}$, $P \to (\models_\omega \underline{P})$ and $(p \Vdash \underline{P}) \to \neg\neg P$. If $P + \neg P$, then $(p \Vdash \underline{P}) \leftrightarrow (q \Vdash \underline{P})$ for all $p, q \in 2^{<\omega}$.

(iv) (Dense escape from ground-model reals) For $g : 2^{\mathbb{N}}$ put $D_g(p) := \Sigma(n : \mathbb{N}).\,(n < |p|) \times (p(n) \ne g(n))$. For every $g : 2^{\mathbb{N}}$ and $p \in 2^{<\omega}$ there is $q \le p$ with $D_g(q)$. Consequently $p \Vdash D_g$ for all $p \in 2^{<\omega}$.

*Proof.* (i) Reflexivity uses $|p| < |p| + 1$ and the identity on bits. If $r \le q \le p$, then $|p| \le |r|$ by transitivity of $\le$, and for $k < |p|$ we have $k < |q|$ by $k < |p| \le |q|$, so $r(k) = q(k) = p(k)$. For $p^{\frown} b \le p$, note $|p| < |p| + 1$ gives $|p| \le |p| + 1$, and $\mathrm{lt}(k, |p|) = \mathsf{t}$ for $k < |p|$ selects the old bit. Since $\mathrm{lt}(|p|, |p|) = \mathsf{f}$, the bit of $p^{\frown} b$ at $|p|$ is $b$. If $r \le p^{\frown}\mathsf{t}$ and $r \le p^{\frown}\mathsf{f}$, then $|p| < |p| + 1$ gives $\mathsf{t} = r(|p|) = \mathsf{f}$, which is impossible.

(ii) If $q \le p$ and $r \le q$, then $r \le p$ by (i), so the hypothesis at $r$ applies. For excluded middle, let $q \le p$ and let $k$ refute $\Sigma(r \le q).\,(\Phi \vee \neg\Phi)(r)$. Apply $k$ to $q$, with $q \le q$ and the right disjunct $\Pi(r \le q).\,\neg\Phi(r)$; this disjunct holds because $r \le q$ and $\Phi(r)$ would give $k$ the witness $r$ with the left disjunct. Consistency follows from (iii): $\models_\omega \underline{\mathbf{0}}$ gives $r_0 \Vdash \underline{\mathbf{0}}$, hence $\neg\neg\mathbf{0}$, which applied to the identity of $\mathbf{0}$ yields an element of $\mathbf{0}$.

(iii) Given $h : P$, $p$, $q \le p$ and a refutation $k$, apply $k$ to $q$ with $q \le q$ and $h$. Given $p \Vdash \underline{P}$ and $\neg P$, instantiate at $q = p$; the resulting $\neg\neg\,\Sigma(r \le p).\,P$ is refuted by projecting out the element of $P$. If $P + \neg P$, then $p \Vdash \underline{P}$ gives $P$: in the right case, $\neg P$ contradicts $\neg\neg P$. Upward absoluteness then gives $q \Vdash \underline{P}$, and the converse is symmetric.

(iv) Put $q := p^{\frown}\,\overline{g(|p|)}$. Then $q \le p$ by (i), $|p| < |q|$, and $q(|p|) = \overline{g(|p|)} \ne g(|p|)$ since negation on $\mathbf{2}$ has no fixed point. For the forcing statement, given $q \le p$, the condition supplied by the first part at $q$ is an $r \le q$ with $D_g(r)$, which refutes any refutation. ∎

**Remark 3.6**. Shoenfield's theorem [9] asserts that $\Sigma^1_2$ statements are absolute between the universe and its forcing extensions. Theorem 3.5(iii) is the analogue for statements that do not mention the generic condition: a ground statement is forced exactly when it holds up to double negation, and for decidable statements the forcing relation does not depend on the condition.

Let $I : U_0$ have decidable equality. The conditions of $\mathrm{Fn}(I \times \mathbb{N}, 2)$ are the pairs $p = (|p|, s) \in \mathbb{N} \times (I \to \mathbb{N} \to \mathbf{2})$, written $p(i, k) := s(i)(k)$, and $q \le p$ means $|p| \le |q|$ and $q(i, k) = p(i, k)$ for all $i : I$ and $k < |p|$. For $i_0 : I$ and $b_h, b_o \in \mathbf{2}$, let $p^{\frown}_{i_0}(b_h, b_o)$ have length $|p| + 1$, agree with $p$ at every $k < |p|$, and at $k \ge |p|$ take the value $b_h$ at index $i_0$ and $b_o$ at every index $i \ne i_0$; the case split uses decidable equality on $I$. As in Theorem 3.5(i), $p^{\frown}_{i_0}(b_h, b_o) \le p$ and its bit at $(i_0, |p|)$ is $b_h$. A map $F : \mathrm{Fn}(I \times \mathbb{N}, 2) \to \mathbb{N} \to \mathbf{2}$ is *supported on* $J : I \to U_0$ if, whenever $|p_1| = |p_2|$ and $p_1(j, k) = p_2(j, k)$ for all $j$ with $J(j)$ and all $k : \mathbb{N}$, we have $F(p_1, n) = F(p_2, n)$ for all $n : \mathbb{N}$.

**Theorem 3.7** (Multi-index Cohen forcing and support escape). Let $I : U_0$ have decidable equality.

(i) (Distinct generics) For $i, j : I$ with $j \ne i$ and any condition $p$, there are $q \le p$ and $n < |q|$ with $q(i, n) \ne q(j, n)$.

(ii) (Fresh-coordinate support escape) Let $J : I \to U_0$, let $F$ be supported on $J$, and let $i_\ast : I$ satisfy $\neg J(i_\ast)$. For every condition $p$ there are $q \le p$ and $n < |q|$ with $q(i_\ast, n) \ne F(q, n)$.

*Proof.* (i) Put $q := p^{\frown}_{i}(\mathsf{t}, \mathsf{f})$ and $n := |p| < |q|$. Then $q(i, n) = \mathsf{t}$, and since $j \ne i$ the decision of $j = i$ falls in the negative case, so $q(j, n) = \mathsf{f}$.

(ii) Put $q_0 := p^{\frown}_{i_\ast}(\mathsf{f}, \mathsf{f})$, $b := \overline{F(q_0, |p|)}$ and $q := p^{\frown}_{i_\ast}(b, \mathsf{f})$. Then $q \le p$ and $|q| = |q_0|$. Let $j$ satisfy $J(j)$. If $j = i_\ast$ then $J(i_\ast)$, contrary to hypothesis, so $j \ne i_\ast$; hence $q(j, k) = q_0(j, k)$ for all $k$, both being $p(j, k)$ for $k < |p|$ and $\mathsf{f}$ otherwise. Support on $J$ gives $F(q, |p|) = F(q_0, |p|)$, while $q(i_\ast, |p|) = b \ne F(q_0, |p|)$. Take $n := |p| < |q|$. ∎

### 3.3 Constructive continuum theorems and Cantor-Bendixson

Set $2^{\mathbb{N}} := \mathbb{N} \to \mathbf{2}$. A predicate $S : 2^{\mathbb{N}} \to U_0$ is *enumerable* if

$$
\Sigma(e : \mathbb{N} \to 2^{\mathbb{N}}).\,\Pi(p : 2^{\mathbb{N}}).\,S(p) \to \Sigma(n : \mathbb{N}).\,e(n) = p,
$$

and has a *perfect kernel* if

$$
\Sigma(\iota, \delta : 2^{\mathbb{N}} \to 2^{\mathbb{N}}).\,\bigl(\Pi p.\,S(\iota(p))\bigr) \times \bigl(\Pi p.\,\delta(\iota(p)) = p\bigr).
$$

**Theorem 3.8**.

(i) (Cantor diagonalization and exclusivity) For every $f : \mathbb{N} \to 2^{\mathbb{N}}$, the sequence $d(n) := \overline{f(n)(n)}$ differs from every $f(n)$, so there is no surjection $\mathbb{N} \to 2^{\mathbb{N}}$. No $S : 2^{\mathbb{N}} \to U_0$ is both enumerable and has a perfect kernel.

(ii) (Strong constructive CH implies excluded middle) If every $S : 2^{\mathbb{N}} \to U_0$ is enumerable or has a perfect kernel, then $\Pi(P : U_0).\,P + \neg P$.

(iii) (Stagewise undecidability and branching) For $n : \mathbb{N}$ and $q \in 2^{<\omega}$ let $G_n(q)(x) := (n < |q|) \times (q(n) = \mathsf{t})$. Call $G_n$ *Kripke-enumerable* at $p$ if $G_n(q)$ is enumerable for every $q \le p$, and *Kripke-perfect* at $p$ if $G_n(q)$ has a perfect kernel for every $q \le p$. For every $p \in 2^{<\omega}$, $G_{|p|}(p^{\frown}\mathsf{t})$ has a perfect kernel, $G_{|p|}(p^{\frown}\mathsf{f})$ is enumerable, and $G_{|p|}$ is neither Kripke-enumerable nor Kripke-perfect at $p$.

*Proof.* (i) If $f(n) = d$, evaluation at $n$ gives $f(n)(n) = \overline{f(n)(n)}$, and negation on $\mathbf{2}$ has no fixed point. Given a surjection, apply it to $d$. Given an enumeration $e$ of $S$ and a perfect kernel $(\iota, \delta)$, let $w$ be the diagonal of $n \mapsto \delta(e(n))$. Since $S(\iota(w))$, there is $m$ with $e(m) = \iota(w)$, so $\delta(e(m)) = \delta(\iota(w)) = w$, which contradicts the choice of $w$.

(ii) Apply the hypothesis to the constant predicate $S(x) := P$. If $S$ is enumerable by $e$, then every element of $P$ makes $e$ a surjection $\mathbb{N} \to 2^{\mathbb{N}}$, so $\neg P$ by (i). If $(\iota, \delta)$ is a perfect kernel, then $S(\iota(\mathrm{const}_\mathsf{f}))$ is an element of $P$.

(iii) By Theorem 3.5(i), $p^{\frown}\mathsf{t} \le p$ and $p^{\frown}\mathsf{f} \le p$. Every $x$ satisfies $G_{|p|}(p^{\frown}\mathsf{t})(x)$, since $|p| < |p| + 1$ and $(p^{\frown}\mathsf{t})(|p|) = \mathsf{t}$, so $\iota = \delta = \mathrm{id}$ is a perfect kernel. No $x$ satisfies $G_{|p|}(p^{\frown}\mathsf{f})(x)$, since that would give $\mathsf{t} = \mathsf{f}$, so the constant enumeration with value $\mathrm{const}_\mathsf{f}$ is vacuously an enumeration. If $G_{|p|}$ were Kripke-enumerable at $p$, then $G_{|p|}(p^{\frown}\mathsf{t})$ would be enumerable and have a perfect kernel, contrary to (i). If it were Kripke-perfect at $p$, then taking $q = p$ and applying $\iota$ to $\mathrm{const}_\mathsf{f}$ would give $|p| < |p|$, which is false. ∎

**Definition 3.9**. A *decidable binary tree* is a map $T : 2^{<\omega} \to \mathbf{2}$, and $p \in T$ means $T(p) = \mathsf{t}$. A *splitting oracle* for $T$ is a pair of maps $L, R : 2^{<\omega} \to 2^{<\omega}$ such that $r_0 \in T$ and, for every $p \in T$, $L(p) \in T$ with $L(p) \le p^{\frown}\mathsf{f}$ and $R(p) \in T$ with $R(p) \le p^{\frown}\mathsf{t}$. The set of *infinite branches* $[T] : 2^{\mathbb{N}} \to U_0$ is

$$
y \in [T] \;:=\; \Pi(m : \mathbb{N}).\,\Sigma(p \in 2^{<\omega}).\,(p \in T) \times (m < |p|) \times \Pi(j < |p|).\,y(j) = p(j).
$$

A predicate $S : 2^{\mathbb{N}} \to U_0$ is *pointwise enumerable* if there is $e : \mathbb{N} \to 2^{\mathbb{N}}$ such that every $y$ with $S(y)$ satisfies $\Sigma(n : \mathbb{N}).\,\Pi(k : \mathbb{N}).\,e(n)(k) = y(k)$.

**Theorem 3.10** (Cantor-Bendixson). Let $T : 2^{<\omega} \to \mathbf{2}$ admit a splitting oracle $(L, R)$.

(i) There are explicit maps $\Phi, \Psi : 2^{\mathbb{N}} \to 2^{\mathbb{N}}$ such that $\Phi(x) \in [T]$ and $\Psi(\Phi(x))(k) = x(k)$ for every $x \in 2^{\mathbb{N}}$ and $k \in \mathbb{N}$.

(ii) $[T]$ is not pointwise enumerable.

*Proof.* (i) Define the oracle walk by $w(x, 0) := r_0$ and $w(x, n + 1) := R(w(x, n))$ if $x(n) = \mathsf{t}$, $w(x, n + 1) := L(w(x, n))$ if $x(n) = \mathsf{f}$. By induction on $n$: $w(x, n) \in T$; $w(x, n + 1) \le w(x, n)^{\frown} x(n)$, hence $w(x, n + 1) \le w(x, n)$ and $|w(x, n)| + 1 \le |w(x, n + 1)|$; and so $n \le |w(x, n)|$. Induction on $d$ gives $w(x, d + n) \le w(x, n)$.

Put $\Phi(x)(m) := w(x, m + 1)(m)$. We claim $\Phi(x)(m) = w(x, n)(m)$ whenever $m < |w(x, n)|$. Decide $m < n$. If $m < n$, write $n = d + (m + 1)$, so $w(x, n) \le w(x, m + 1)$, and $m < m + 1 \le |w(x, m + 1)|$ gives agreement at $m$. Otherwise $\mathrm{lt}(m, n) = \mathsf{f}$, so $n < m + 1$; write $m + 1 = d + (n + 1)$. Then $w(x, m + 1) \le w(x, n + 1) \le w(x, n)$, and agreement at $m < |w(x, n)|$ follows. For $m : \mathbb{N}$, the condition $w(x, m + 1) \in T$ has $m < |w(x, m + 1)|$ and agrees with $\Phi(x)$ below its length, so $\Phi(x) \in [T]$.

Applying the claim at $n = j + 1$ and position $|w(x, j)| < |w(x, j + 1)|$, together with $w(x, j + 1) \le w(x, j)^{\frown} x(j)$, gives $\Phi(x)(|w(x, j)|) = x(j)$. Define the decoder state by $u(y, 0) := r_0$ and $u(y, k + 1) := R(u(y, k))$ if $y(|u(y, k)|) = \mathsf{t}$, $u(y, k + 1) := L(u(y, k))$ otherwise, and put $\Psi(y)(k) := y(|u(y, k)|)$. By induction on $k$, using the previous identity at each step, $u(\Phi(x), k) = w(x, k)$. Hence $\Psi(\Phi(x))(k) = \Phi(x)(|w(x, k)|) = x(k)$.

(ii) Let $e$ be a pointwise enumeration of $[T]$. Put $z(k) := \overline{\Psi(e(k))(k)}$ and $y := \Phi(z)$. By (i), $y \in [T]$, so there is $n$ with $e(n)(k) = y(k)$ for all $k$. The decoder reads only values of its argument, so induction on $k$ gives $u(e(n), k) = u(y, k)$, and therefore $\Psi(e(n))(n) = \Psi(y)(n) = z(n) = \overline{\Psi(e(n))(n)}$, which is impossible. The argument uses only pointwise agreement $e(n)(k) = y(k)$ and no equality of functions, so function extensionality is not needed. ∎

## 4. The Hurwitz quaternionic pinch, metric rigidity, and Lyapunov flow

Throughout, $\mathbb{H}$ is the quaternion algebra with basis $1, i, j, k$, $i^2 = j^2 = k^2 = ijk = -1$, and coefficients in $\mathbb{Q}$ or $\mathbb{R}$. For $q = w + xi + yj + zk$ put $\bar q := w - xi - yj - zk$, $\operatorname{Re} q := w$, $\|q\|^2 := w^2 + x^2 + y^2 + z^2$ and $\langle p, q\rangle := \operatorname{Re}(p\bar q)$. A quaternion is *pure* if $\operatorname{Re} q = 0$. The Hurwitz order of $\mathbb{H}$ contains $P_3 := 1 + i + j$, $P_5 := 2 + i$ and $P_7 := 2 + i + j + k$, of norms $3$, $5$ and $7$. Every statement in this section is a polynomial identity, or a polynomial inequality on a semialgebraic set, with rational coefficients. Identities are proved by expansion and normalization; inequalities are proved by exhibiting the difference as a sum of squares with nonnegative rational weights, modulo the defining equations.

### 4.1 Monotone potential and the arrow of time

**Proposition 4.1**. Let $\phi_A \ge \phi_B \ge \phi_C$ and $\varepsilon \ge 0$ be rational, and put $e(X, Y) := \phi_X - \phi_Y$. Then $e(A, B) \ge 0$, $e(A, C) = e(A, B) + e(B, C)$ and $e(A, A) = 0$, and $-(1 + \varepsilon) \ge 0$ fails.

*Proof.* Each claim is linear arithmetic; the last fails at every point since $1 + \varepsilon \ge 1$. ∎

The cost $e$ is nonnegative along every chain $A \to B \to C$ and additive under composition. If steps $A \to B$ and $B \to A$ were mutually inverse, additivity would give $e(A, B) + e(B, A) = e(A, A) = 0$, so a step of cost $1 + \varepsilon$ cannot be inverted by a step of nonnegative cost; this is the content of the last item.

### 4.2 The two-sided pinch at dimension four

Octonions are pairs $(a_L, a_R) \in \mathbb{H}^2$ with the Cayley-Dickson product

$$
(a_L, a_R)(b_L, b_R) = \bigl(a_L b_L - \bar b_R a_R,\; b_R a_L + a_R \bar b_L\bigr),
$$

and sedenions are pairs of octonions with the same doubling formula, written as quadruples in $\mathbb{H}^4$. The norm on each is the sum of the quaternion norms of the components. For $q = w + xi + yj + zk$ put

$$
\lambda(q) := \tfrac{1}{3}\bigl(4w^2 - \|q\|^2\bigr).
$$

**Theorem 4.2** (Two-sided pinch).

(i) (Dimension $4$) For all $a, b, c \in \mathbb{H}$, $\|ab\|^2 = \|a\|^2\|b\|^2$ and $(ab)c = a(bc)$.

(ii) (Dimension $2$) For all $z_1, z_2, z_3 \in \mathbb{C}$, $\operatorname{Re}((z_1 z_2) z_3) = \operatorname{Re}((z_2 z_1) z_3)$.

(iii) (Chirality in dimension $4$) For all $a, b \in \mathbb{H}$, $\operatorname{Re}(ab) = \operatorname{Re}(ba)$ and $\lambda(ab) = \lambda(ba)$. The identities $\operatorname{Re}((ab)c) = \operatorname{Re}((ba)c)$ and $\operatorname{Re}\bigl(\sum_{\sigma \in S_3} \operatorname{sgn}(\sigma)\, (a_{\sigma 1} a_{\sigma 2}) a_{\sigma 3}\bigr) = 0$ fail. For the primes $P_3, P_5, P_7$,

$$
\|(P_3 P_5) P_7\|^2 = \|(P_5 P_3) P_7\|^2 = 105,
\qquad
\lambda((P_5 P_3) P_7) - \lambda((P_3 P_5) P_7) = 16.
$$

(iv) (Dimension $8$) Let $A = (i, 0)$, $B = (j, 0)$ and $C = (0, r)$ with $r \in \mathbb{H}$. The associator $(AB)C - A(BC) = (o_L, o_R)$ satisfies $\|o_L\|^2 + \|o_R\|^2 = 4\|r\|^2$, and $o_R$ is not identically zero.

(v) (Dimension $16$) For $X = (k, 0, j, 0)$ and $Y = (0, j, 0, -k)$ in $\mathbb{H}^4$, $\|XY\|^2 - \|X\|^2\|Y\|^2 = -4$. Since $\|X\|^2 = \|Y\|^2 = 2$, this gives $XY = 0$.

*Proof.* (i) Norm multiplicativity is Euler's four-square identity, and associativity is checked on coefficients.
(ii) $\mathbb{C}$ is commutative.
(iii) Write $a = a_0 + \vec a$ and so on. Then $\operatorname{Re}(ab) = a_0 b_0 - \vec a \cdot \vec b$ is symmetric, and $\|ab\| = \|ba\|$ by (i), so $\lambda(ab) = \lambda(ba)$. Since $ab - ba = 2\,\vec a \times \vec b$, we get $\operatorname{Re}((ab)c) - \operatorname{Re}((ba)c) = -2\,(\vec a \times \vec b) \cdot \vec c$, which is $-2$ at $(a,b,c) = (i,j,k)$; at the same point the alternating sum has real part $-6$. Next, $P_3P_5 = 1 + 3i + 2j - k$ and $P_5 P_3 = 1 + 3i + 2j + k$, and multiplying by $P_7$ gives real parts $-2$ and $-4$. Both triple products have norm $3 \cdot 5 \cdot 7 = 105$ by (i), so the difference of $\lambda$ values is $\tfrac{4}{3}(16 - 4) = 16$.
(iv) $AB = (k, 0)$, $(AB)C = (0, rk)$, $BC = (0, rj)$ and $A(BC) = (0, rji) = (0, -rk)$. So $(o_L, o_R) = (0, 2rk)$ and $\|o_R\|^2 = 4\|r\|^2$; at $r = 1$, $o_R = 2k \ne 0$.
(v) Expanding the doubling formula gives the stated value; a quaternion vector of norm $0$ is zero. ∎

So among the Cayley-Dickson algebras of dimension $2$, $4$, $8$ and $16$, only $\mathbb{H}$ is associative, has multiplicative norm and has a three-step trace that depends on the order of its factors.

### 4.3 Metric rigidity

**Theorem 4.3**. Let $g_0, g_1, g_2, g_3 \ge 0$ and $N_g(q) := g_0 w^2 + g_1 x^2 + g_2 y^2 + g_3 z^2$. Suppose $g_0$ is invertible and $N_g$ is multiplicative on the products $1 \cdot 1$, $i \cdot i$, $j \cdot j$, $k \cdot k$ and $i \cdot j = k$, that is,

$$
g_0^2 = g_0, \quad g_1^2 = g_2^2 = g_3^2 = g_0, \quad g_1 g_2 = g_3 .
$$

Then $g_0 = g_1 = g_2 = g_3 = 1$. Consequently the diagonal metrics compatible with the quaternion product form a single point, with no continuous deformation parameters. Moreover the equation $\tfrac{9}{4}\mu = 3$ has the unique solution $\mu = \tfrac{4}{3}$.

*Proof.* Multiplying $g_0^2 = g_0$ by the inverse of $g_0$ gives $g_0 = 1$. Then $(g_m - 1)(g_m + 1) = g_m^2 - 1 = 0$ for $m = 1, 2, 3$, and $g_m + 1 \ge 1$ since $g_m \ge 0$, so $g_m = 1$. The last claim is division by $\tfrac{9}{4}$. ∎

### 4.4 The Lyapunov law and its boundaries

Let $q \in \mathbb{H}$, let $\omega$ be pure and $\gamma \ge 0$, and consider

$$
\dot q = -\gamma q + \omega q, \qquad V(q) := \|q\|^2, \qquad \dot V = 2\langle q, \dot q\rangle .
$$

**Theorem 4.4**.

(i) ($\mathrm{SU}(2)$ boundary) $\langle q, \omega q\rangle = 0$, so left multiplication by a pure quaternion is tangent to the sphere $\|q\| = \mathrm{const}$.

(ii) (Lyapunov law) $\dot V = -2\gamma\|q\|^2$.

(iii) At $\gamma = \tfrac43$, $-\dot V = \tfrac{8}{3}\|q\|^2 \ge 0$, so $V$ contracts. For the reversed flow $\dot q = \tfrac43 q + \omega q$, $\dot V \ge 0$, and $-\dot V \ge 0$ fails.

(iv) (Hopf cycle) For $r \in \mathbb{R}$ and $\mu \ge 0$, $4r^2(r^2 - \mu)^2 \ge 0$. This is the dissipation of $W := (r^2 - \mu)^2$ along $\dot r = r(\mu - r^2)$, where $\dot W = -4r^2(r^2 - \mu)^2$; it vanishes exactly on $r = 0$ and on the limit cycle $r^2 = \mu$.

(v) (Hyperbolic saddle) For $\dot x = -x$, $\dot y = y$ and $V = x^2 + y^2$, $\dot V = 2(y^2 - x^2)$. Neither $\dot V \le 0$ nor $\dot V \ge 0$ holds on $\mathbb{R}^2$. On the stable branch $y = 0$, $-\dot V = 2x^2 \ge 0$, and on the unstable branch $x = 0$, $\dot V = 2y^2 \ge 0$.

*Proof.* (i) $\langle q, \omega q\rangle = \operatorname{Re}(q\,\bar q\,\bar \omega) = \|q\|^2 \operatorname{Re}\bar\omega = 0$.
(ii) $\dot V = 2\langle q, -\gamma q\rangle + 2\langle q, \omega q\rangle = -2\gamma\|q\|^2$ by (i).
(iii) Substitute $\gamma = \pm\tfrac43$ in (ii); $-\tfrac83\|q\|^2 \ge 0$ fails at $q = 1$.
(iv) $\dot W = 2(r^2 - \mu)\cdot 2r\dot r = -4r^2(r^2 - \mu)^2$, a negated square.
(v) $\dot V = 2x\dot x + 2y\dot y$. At $(1, 0)$ the value is $-2$ and at $(0, 1)$ it is $2$. ∎

Theorem 4.4 gives three regimes: contraction for $\gamma > 0$, rotation on spheres for $\gamma = 0$, and expansion when the sign of $\gamma$ is reversed. The Hopf cycle and the saddle are the two nonlinear boundary cases.

### 4.5 The discrete spectral spine

Let $A_4$ act on pure quaternions as the rotation group of the tetrahedron, that is, by cyclic permutations of $(x, y, z)$ combined with an even number of sign changes. For $q = w + \vec u$ write $q_g := w + g\vec u$ and define the *compass operator*

$$
C_q(v) := \frac{1}{12}\sum_{g \in A_4} q_g\, v\, \bar q_g \qquad (v \text{ pure}).
$$

**Lemma 4.5**. $C_q(v) = \lambda(q)\,v$ for every pure $v$.

*Proof.* For $q = w + \vec u$, $q v \bar q = (w^2 - |\vec u|^2)v + 2(\vec u \cdot v)\vec u + 2w\,\vec u \times v$. The average of $g\vec u$ over $A_4$ is an $A_4$-fixed vector, hence $0$, and the average of $(g\vec u)(g\vec u)^{\mathsf T}$ is an $A_4$-invariant symmetric matrix of trace $|\vec u|^2$, hence $\tfrac13|\vec u|^2 I$, because the three-dimensional representation of $A_4$ is absolutely irreducible. So $C_q(v) = (w^2 - \tfrac13|\vec u|^2)v = \lambda(q)v$. ∎

**Theorem 4.6** (Compass shells and Bochner bounds). Let $p, q \in \mathbb{H}$, $v$ pure, and let $f = (f_1, f_2, f_3, f_4)$ be a function on the vertices of $K_4$ with $\sum f_i = 0$ and $\sum f_i^2 = 1$. Write $\Delta_{K_4} f := \sum_{a < b}(f_a - f_b)^2$.

(i) $C_p C_q = C_q C_p$. If $q^{(0)}, \ldots, q^{(3)}$ are the four cyclic permutations of the coordinates $(w, x, y, z)$ of $q$, then $\sum_m \lambda(q^{(m)}) = 0$ and $\sum_m C_{q^{(m)}}(v) = 0$.

(ii) If $\|q\| = 1$, then $-\tfrac13 \le \lambda(q) \le 1$. For $q = i + j + k$, the gap $1 - \tfrac13\lambda(q)$ equals $\tfrac43$, and $\tfrac94 \cdot \tfrac43 = 3$.

(iii) $\Delta_{K_4} f = 4$. Hence $\beta\,\Delta_{K_4} f \ge 9$ for every $\beta \ge \tfrac94$, while $2\,\Delta_{K_4} f - 9 \ge 0$ fails.

(iv) For $c \ge 0$, $c(a^2 + b^2) \pm 2cab \ge 0$.

(v) On the cube $Q_3$, every function $f$ with zero mean satisfies $\Delta_{Q_3} f \ge 2\|f\|^2$, where $\Delta_{Q_3} f$ sums $(f(u) - f(u'))^2$ over the $12$ edges.

(vi) If $\kappa, d \ge 0$, $\mu = \kappa + d$ and $\beta\kappa = 3 + d'$ with $\beta, d' \ge 0$, then $\mu^2 - \kappa\mu = \mu(\mu - \kappa)$, $\mu \ge \kappa$ and $\beta\mu \ge 3$. The prism complex over $K_4$, with $8$ vertices, $16$ edges and $14 = 8 + 6$ two-cells, has Euler characteristic $8 - 16 + 14 = 6$.

(vii) For $v_A, v_B, \beta, w \ge 0$,

$$
(v_A + v_B)^3 - \bigl(v_A^3 + v_B^3 + \beta(v_A + v_B)^2 w\bigr) = 3v_Av_B(v_A + v_B) - \beta(v_A + v_B)^2 w,
$$

which at $v_A = v_B = V$ equals $2V^2(3V - 2\beta w)$.

*Proof.* (i) By Lemma 4.5 each $C_q$ is a scalar. The sum of $4w^2$ over the four cyclic permutations is $4\|q\|^2$, which cancels $4\|q\|^2$.
(ii) $\lambda(q) = \tfrac13(4w^2 - 1)$ with $0 \le w^2 \le 1$; for $q = i + j + k$, $\lambda(q) = -1$.
(iii) $\sum_{a<b}(f_a - f_b)^2 = 4\sum f_a^2 - (\sum f_a)^2 = 4$.
(iv) The left side is $c(a \pm b)^2$.
(v) Expand $f = \sum_{\emptyset \ne S \subseteq \{1,2,3\}} c_S \chi_S$ in the seven nonconstant Walsh characters. Then $\|f\|^2 = 8\sum c_S^2$ and $\Delta_{Q_3} f = 16\sum |S|\,c_S^2$, so $\Delta_{Q_3} f - 2\|f\|^2 = 16\sum(|S| - 1)c_S^2 \ge 0$.
(vi) $\beta\mu - 3 = \beta d + d' \ge 0$; the rest is arithmetic.
(vii) $(v_A + v_B)^3 - v_A^3 - v_B^3 = 3v_Av_B(v_A + v_B)$. ∎

The value $\beta = \tfrac94$ in (iii) is the threshold at which the $K_4$ bound reaches $9$, and by (ii) the tetrahedral compass produces the same constant $3 = \tfrac94 \cdot \tfrac43$. Items (iii) to (vi) are discrete Bochner and Lichnerowicz estimates [5]: $K_4$ has spectral gap $4$, $Q_3$ has spectral gap $2$, and a curvature bound $\kappa$ with $\beta\kappa \ge 3$ persists to every gap $\mu \ge \kappa$.

For $v_A, v_B, w > 0$ the bridge term of Theorem 4.6(vii) is $B_\beta := 3v_Av_B(v_A + v_B) - \beta(v_A + v_B)^2 w$. It is nonpositive exactly when $\beta \ge \beta_\ast$, where

$$
\beta_\ast(v_A, v_B, w) := \frac{3v_Av_B}{(v_A + v_B)\,w}.
$$

We say that the pair *fuses* at $\beta$ if $\beta \ge \beta_\ast$ and *splits* otherwise.

**Theorem 4.7** (Asynchronous fusion).

(i) Let $d \ge g \ge 0$ and $x, y \in \mathbb{R}$, and put $\mathcal{V} := d(x^2 + y^2) + 2gxy$ and $\mathcal{X} := (dx + gy)(dy + gx)$. Then $(d + g)\mathcal{V} - 2\mathcal{X} = d(d - g)(x - y)^2 \ge 0$, and the left side vanishes identically when $g = d$.

(ii) (Asynchronous $T_7/T_5$ pair) Let $x = \tfrac37$, $y = \tfrac1{15}$, $v_A = 3x^2 + xy$, $v_B = 3y^2 + xy$ and $w = xy$. Then $\beta_\ast = \tfrac{2343}{571} < 5$, so the pair fuses at $\beta = 5$.

(iii) (Synchronous pair) At $v_A = v_B = 4$ and $w = 1$, $\beta_\ast = \tfrac{3(3+1)}{2} = 6$. At $\beta = 5$, $B_5 = 8^3 - (4^3 + 4^3 + 5 \cdot 8^2) = 64 > 0$, so the pair splits.

*Proof.* (i) Expanding, the left side is $d(d - g)x^2 + d(d - g)y^2 - 2d(d - g)xy = d(d - g)(x - y)^2$, and $d(d - g) \ge 0$. (ii) The equation $571 \cdot 3v_Av_B = 2343\,(v_A + v_B)w$ is an identity of rational numbers, and $5 \cdot 571 = 2855 > 2343$. (iii) $\beta_\ast = 3 \cdot 16 / 8 = 6$, and $B_5 = 3 \cdot 16 \cdot 8 - 5 \cdot 64 = 64$. ∎

**Theorem 4.8** (The $q = 163$ expander recurrence). Let $s_G, d_G, d_H \ge 0$, $B := s_G + d_G$ and $s_H := B^2 - d_H$.

(i) Put $s(q) := 10/q$, where $10 = 2(2(1 + 1) + 1)$. Then $s(q) \le \tfrac1{16}$ for $q \ge 160$.

(ii) At $q = 163$, $\tfrac{10}{163} \le \tfrac1{16}$ and $\bigl(\tfrac{10}{163}\bigr)^2 \le \tfrac14$; the map $s \mapsto 4s^2$ fixes $\tfrac14$.

(iii) $4B^2 - 2(s_G^2 + s_H) \ge 0$, so the recurrence preserves the invariant region.

(iv) The limiting Laplacian gap is $\mu = 1 - \tfrac12 = \tfrac12$, so the mitosis condition $\beta\mu \ge 3$ holds for every $\beta \ge 6$ and fails at $\beta = 5$.

*Proof.* (i), (ii) and (iv) are rational arithmetic. For (iii), $4B^2 - 2s_G^2 - 2s_H = 2B^2 - 2s_G^2 + 2d_H = 2d_G^2 + 4s_Gd_G + 2d_H \ge 0$. ∎

The recurrence follows the shape of the zig-zag product of Reingold, Vadhan and Wigderson [8], with every constant rational, and Theorem 4.8 concerns only this recurrence.

## 5. Stratified universe tower and the Fundamental Theorem of N

### 5.1 Stages and reflection

**Definition 5.1**. A *stratified development* is a finite sequence of stages indexed by $s \in \{0, 1, 2, 3, 4\}$. Each stage is a list of definitions and theorems in $\mathcal{T}$. A theorem proved at stage $s$ may be *reflected*, that is, cited as a hypothesis-free lemma, at stage $t$ only when $s < t$. The universe rules are $U_{k} : U_{k+1}$ and $U_{k} \subseteq U_{k+1}$.

Each algebraic statement of Section 4 is a proposition about polynomials with rational coefficients. We regard it as a type in $U_0$ whose elements are its proofs, so these statements can be collected into $\Sigma$-types and reflected like any other theorem.

**Proposition 5.2**.

(i) For every $k$, the judgment $U_{k} : U_{k}$ is not derivable.

(ii) No stage reflects a theorem of its own stage.

*Proof.* (i) By induction on derivations, every derivable judgment $U_{j} : U_{k}$ has $j < k$: the universe rule gives $k = j + 1$, and cumulativity only raises $k$. (ii) Reflection from $s$ to $t$ requires $s < t$, and $<$ is irreflexive. ∎

By Girard's paradox [2], a single universe containing itself would make $\mathbf{0}$ inhabited, and same-stage reflection is the form of self-reference that Löb's theorem [6] constrains. Proposition 5.2 excludes both. Since the rule $U_{k} : U_{k+1}$ applies at every $k$, there is no top stage; the development below uses stages $0$ to $4$ and the universe $U_5$.

**Theorem 5.3** (The tower).

(i) (Stage $0$) Theorem 2.2, all of Section 3 and all of Section 4 are proved at stage $0$, together with $U_0 : U_1$, $U_1 : U_2$ and $U_0 : U_2$.

(ii) (Stage $1$) Theorems 2.6(i), (iii), 2.7 and 2.9 are proved at stage $1$, with Theorem 2.2(i) and (ii) reflected across $0 < 1$. Also $U_2 : U_3$, and $(U_0, U_1, U_2)$ is an element of $U_1 \times U_2 \times U_3$, a type in $U_4$. Eighteen statements from Proposition 4.1 and Theorems 4.6, 4.7 and 4.8 form a conjunction $S_0 : U_0$, and the record $R_1 := \Sigma(B : U_1).\,S_0 \times \Pi(A : U_0).\,(A \to A)$ in $U_2$ is inhabited by $(U_0, s_0, \lambda A\,a.\,a)$, where $s_0$ is the tuple of their proofs. One statement from each of these four results and from Proposition 4.1 is reflected across $0 < 1$.

(iii) (Stages $2$ and $3$) Reflecting $R_1$ across $1 < 2$ gives an inhabited record $R_2$ in $U_3$, and reflecting $R_2$ across $2 < 3$ gives an inhabited record $R_3$ in $U_4$.

(iv) (Stage $4$) Twenty-four results of stages $0$, $1$ and $3$ are reflected across $0 < 4$, $1 < 4$ and $3 < 4$. Theorem 2.4, Theorem 2.6(ii) and (iv), and Proposition 5.4 below are proved at this stage.

*Proof.* Each item is the construction it describes; every reflection satisfies $s < t$, so Definition 5.1 admits it. ∎

**Proposition 5.4** (Base-stage consistency). $\neg(\mathbf{1} \to \mathbf{0})$ and $\neg(\mathbf{1} \to \mathsf{t} = \mathsf{f})$.

*Proof.* Apply a map $\mathbf{1} \to \mathbf{0}$ to $\star$. For the second, transport $\star : \mathbf{1}$ along $\mathsf{t} = \mathsf{f}$ in the family that sends $\mathsf{t}$ to $\mathbf{1}$ and $\mathsf{f}$ to $\mathbf{0}$. ∎

These are internal statements. If $\mathcal{T}$ is consistent, Gödel's second incompleteness theorem prevents $\mathcal{T}$ from proving its own consistency, so Proposition 5.4 is weaker than a consistency proof.

### 5.2 The Fundamental Theorem of N

Let $\mathsf{Pinch} : U_0$ be the conjunction of five statements from Section 4: norm multiplicativity in $\mathbb{H}$ (Theorem 4.2(i)), the compass shift $16$ of the prime chain (Theorem 4.2(iii)), the sedenion defect $-4$ (Theorem 4.2(v)), the octonion associator identity (Theorem 4.2(iv)) and the Lyapunov law (Theorem 4.4(ii)). Let $\mathsf{Doll} := U_4 \times U_3 \times U_2 \times U_1$, a type in $U_5$.

**Theorem 5.5** (The Fundamental Theorem of N). In $U_5$ the type

$$
\mathsf{Pinch} \;\times\; \Pi(P : U_0).\,\neg\neg(P + \neg P) \;\times\; \mathsf{Doll}
$$

has an explicit inhabitant in $\mathcal{T}$, constructed without axioms. At the same stage, $U_4 : U_4$ is not derivable and the theorem cannot be reflected within stage $4$.

*Proof.* The first component is the tuple of proofs from Theorems 4.2 and 4.4, lifted to $U_0$ and reflected across $0 < 4$. The second is Theorem 2.4(iv). The third is $(U_3, U_2, U_1, U_0)$, which inhabits $\mathsf{Doll}$ because $U_{k} : U_{k+1}$. The two negative statements are Proposition 5.2 at $k = 4$ and at stage $4$. ∎

The properties named in the abstract refer to the following results: uniqueness to Theorems 2.6 and 3.2, rigidity to Theorem 4.3, base-stage consistency to Proposition 5.4, constructive completeness to Theorem 2.4, and the strict extendability of the universe tower to Proposition 5.2.

## 6. Scope

Theorem 5.5, the Fundamental Theorem of N, is a theorem of pure mathematics in dependent type theory and quaternion algebra. It establishes the mathematical foundation, in the spirit of a modified form of Hilbert's second problem, and its claims concern only the objects constructed in this paper. Near's Hypothesis is the falsifiable physical conjecture that empirical reality realizes this extendable construction. It belongs to the program of Hilbert's sixth problem, is outside the scope of this paper, and is left to separate work.

The forcing and continuum results of Section 3 are proved inside the axiom-free type theory $\mathcal{T}$ over the infinite posets $2^{<\omega}$ and $\mathrm{Fn}(I \times \mathbb{N}, 2)$, rather than over $\mathrm{ZFC}$, where the Continuum Hypothesis is independent by the work of Gödel and Cohen [1].

## Acknowledgments

I thank Sam Altman and OpenAI for helping create the greatest technology in human history. I hope this is a very small part of what you had in mind when thinking of benefiting all of humanity.

I thank my girlfriend DEGAR for solving the last missing intuition of Near's hypothesis, that N is all that there can be from all there is (now proved). I couldn't figure out why the universe would generate all the categories in the first place, or any at all for that matter. When asked, she answered at once, as if it were obvious: "God doesn't just play dice, 'cause he would eventually get bored."

I fear no man. But that WOMAN... she scares me.

Finally, I thank my family, and my mother above all. They are my little America; they are my home; there, I'm free to choose.

## Apologies

I'm sorry to my boss, Yorch, for being a very mediocre employee for the last couple of months. He provides me sustenance and lets me work from home. I owe you.

Finally, Santi, I'm sorry for everything I've put you through. You are the closest thing to a best friend I have, and I've been nothing but trouble.

It was truly an act of God that our paths ever crossed in the first place, and I came so close to missing it. I would have never treated my depression or ADHD, and I wouldn't have become anywhere near as ambitious, if it weren't for you coming into my life and showing me that life could be so much broader. I hope one day you can understand how much I owe you, and how sorry I am.

## Appendix A. Formal verification and reproduction

The complete proof is formalized in a single Lean 4.34.1 file, `nc/lean_out/FTN.lean` (8,834 lines), in the repository https://github.com/near-research-org/N. The first line of the file is `prelude`, so Lean's `Init` library is never loaded; the file has no `import` statements, no `axiom` declarations and no `sorry`. It defines its own binary integers and rationals, the quaternions over $\mathbb{Q}$, a reflective normalizer for polynomial identities, and checkers for ideal-membership and sum-of-squares certificates, and it proves the checkers sound. The type-theoretic results use Lean's universes `Type 0` to `Type 5` for $U_0$ to $U_5$. Lean checks all $256$ declarations, and `#print axioms` reports that none of them depends on any axiom; in particular `propext`, `Quot.sound` and `Classical.choice` are never used. The file is generated deterministically by the N compiler (`nc`) from `nc/ftn/FTN.n`, and the verification script rebuilds `nc` from source, regenerates the Lean file, and compares it byte for byte with the committed copy.

To install the N compiler (`nc`) with Nix and check the proof:

```bash
nix profile install github:near-research-org/N
nc check nc/ftn/FTN.n
```

To check the standalone Lean 4.34.1 file directly:

```bash
lean nc/lean_out/FTN.lean
```

To run the full pipeline (3-stage `nc` bootstrap, `nc check`, byte comparison, Lean check, and the axiom audit of all 256 declarations):

```bash
./nc/verify_ftn.sh
```

With Nix, using the pinned flake:

```bash
nix run .#verify-ftn
nix flake check
```

On an AWS NixOS instance:

```bash
nix develop --command lean-aws up --yes
nix develop --command lean-aws sync
nix develop --command lean-aws verify-ftn
nix develop --command lean-aws down --yes
```

Table 1 lists the Lean declaration that proves each main result.

Table 1. Main results and their declarations in `nc/lean_out/FTN.lean`.

| Result | Lean declaration |
|---|---|
| Theorem 2.2(i) | `FTN_Logic_And_Boundary.lawvere_fixed_point` |
| Theorem 2.2(iii) | `FTN_Logic_And_Boundary.russell_no_naive_comprehension` |
| Theorem 2.4(i) | `FTN_Synthesis.chu_perp_involution` |
| Theorem 2.4(iii), (iv) | `FTN_Synthesis.no_third_witness`, `FTN_Synthesis.polarized_dn_completeness` |
| Theorem 2.6(iii), (iv) | `FTN_Topos_NNO_Yoneda.lambek_nat_iso`, `FTN_Synthesis.nno_unique_up_to_unique_iso` |
| Theorem 2.7(iii), (iv) | `FTN_Topos_NNO_Yoneda.omega_subobject_classifier_pullback`, `FTN_Topos_NNO_Yoneda.yoneda_full_faithful` |
| Theorem 2.9(iii) | `FTN_Syntactic_Forcing.root_forcing_independent` |
| Theorem 3.2(ii) | `FTN_Omega_Maximality.omega_maximality` |
| Theorem 3.5(iii), (iv) | `FTN_Woodin_Continuum_CH.shoenfield_extension_invariance`, `FTN_Woodin_Continuum_CH.cohen_forces_escape_ground` |
| Theorem 3.7(ii) | `FTN_Woodin_Continuum_CH.cohen_support_escape_obstruction` |
| Theorem 3.8(ii), (iii) | `FTN_Woodin_Continuum_CH.ch_strong_implies_lem`, `FTN_Woodin_Continuum_CH.kripke_ch_undecidable_at_every_stage` |
| Theorem 3.10(ii) | `FTN_Woodin_Continuum_CH.cantor_bendixson_perfect_tree_uncountable` |
| Theorem 4.2(iii) | `FTN_RecursiveCompass_Chain.ascending_worm_beats_swapped_compass_by_16` |
| Theorem 4.2(iv), (v) | `FTN_Polarized_Continuum_Pinch.pinch_8d_assoc_explode`, `FTN_Polarized_Continuum_Pinch.pinch_16d_norm_explode` |
| Theorem 4.3 | `FTN_Continuous_Rigidity.rigid_g0_eq_1` |
| Theorem 4.4(ii) | `FTN_Polarized_Continuum_Pinch.lyapunov_4d_exact_split` |
| Theorem 4.6(v) | `FTN_Bochner_2Cell_Lichnerowicz.q3_bochner_gap_ge_two` |
| Theorem 4.7(ii) | `FTN_Async_T7_T5_Fusion.k4_t7_t5_fuses_at_five` |
| Theorem 4.8(iv) | `FTN_RVW_163_ContinuumTower.rvw_tower_mitosis_prime_beta6` |
| Theorem 5.3(iii) | `FTN_Universe_Stage3.stage3_unified_record` |
| Proposition 5.4 | `FTN_Synthesis.stage0_consistency_shield` |
| Theorem 5.5 | `FTN_Synthesis.ftn_theorem` |

## References

[1] P. J. Cohen, The independence of the continuum hypothesis, *Proc. Nat. Acad. Sci. U.S.A.* 50 (1963), 1143-1148.

[2] J.-Y. Girard, *Interprétation fonctionnelle et élimination des coupures de l'arithmétique d'ordre supérieur*, Thèse d'État, Université Paris VII, 1972.

[3] A. Hurwitz, Über die Composition der quadratischen Formen von beliebig vielen Variablen, *Nachr. Ges. Wiss. Göttingen* (1898), 309-316.

[4] F. W. Lawvere, Diagonal arguments and cartesian closed categories, in *Category Theory, Homology Theory and their Applications II*, Lecture Notes in Math. 92, Springer, 1969, 134-145.

[5] A. Lichnerowicz, *Géométrie des groupes de transformations*, Dunod, Paris, 1958.

[6] M. H. Löb, Solution of a problem of Leon Henkin, *J. Symbolic Logic* 20 (1955), 115-118.

[7] P. Martin-Löf, *Intuitionistic Type Theory*, Bibliopolis, Naples, 1984.

[8] O. Reingold, S. Vadhan and A. Wigderson, Entropy waves, the zig-zag graph product, and new constant-degree expanders, *Ann. of Math.* 155 (2002), 157-187.

[9] J. R. Shoenfield, The problem of predicativity, in *Essays on the Foundations of Mathematics*, Magnes Press, Jerusalem, 1961, 132-139.

*Follow your curiosity, quell your pain.*
