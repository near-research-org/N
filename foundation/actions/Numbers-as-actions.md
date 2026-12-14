# Numbers as actions

Pick any entry $a$ in the norm-3 section of the table. Start with any input $p$. Apply the conjugate of your entry, then the entry itself, both on the left.

$$
a(\bar a p)=p+p+p.
$$

The 96 entries give 96 distinct operations. To tell any two apart, simply apply them to 1. Pair each with its conjugate and all 96 do exactly the same thing. This explains the particular sense in which they all realize **three**. The scalar quaternion 3 itself has norm 9.

## What a number of steps means

Give a system a starting state and a rule for advancing one step. Ask for an instruction that can act on every such system. Require that whenever a map takes each step in one system to a step in another, following the instruction and then mapping the answer gives the same result as mapping the input and then following the instruction. The map can discard information.

For example, the map from a counter to a four-phase cycle discards whole turns. An instruction that advances by three must still work on both.

**Every such uniform instruction is a unique whole number of steps.** Run it on the counter starting at zero. Suppose the answer is $n$. For any other start $s$ and transition $T$, the map sending counter position $k$ to $T^k(s)$ carries steps to steps. So the answer there must be $T^n(s)$. Conversely, any fixed number of steps respects every such map. The counter distinguishes all counts, even when a particular cycle hides them.

The FTN draft already constructs this counter inside the Hurwitz integers. Its values are exactly the elements $q\bar q$, including zero. It verifies the identification with natural numbers using Lean's ambient arithmetic. The new result characterizes what these values **do**. It ranges over all systems, including the unbounded counter. Restricting the test to a single cycle would lose uniqueness.

- Run $m$ steps and then $n$ more. This is addition.
- Make one new step out of a whole run of $m$ steps. Run that step $n$ times. This is multiplication.
- Require every system in the test to have a reversible transition. Repeat the proof on a line with a predecessor at every point. The answer is a unique signed offset, an integer. A map preserving a bijective step automatically preserves its inverse.

On FTN's actual histories the first construction advances by exactly that many ticks from any starting state. It commutes with applying a fixed FTN action. Reversibility is a separate case. A history with a first state can only be rewound as far as its origin.

## How a table entry specifies a complete operation

Write $D$ for the Hurwitz integers. Use the additive lattice and its distinguished point $1=(1,0,0,0)$. Here are two reversible turns in the viewer's coordinate order.

$$
R_x(w,x,y,z)=(-x,w,z,-y),\qquad
R_y(w,x,y,z)=(-y,-z,w,x).
$$

For a chosen entry $a$, look for a function $F:D\to D$ that sends 1 to $a$. Impose just these local rules.

$$
F(p+1)=F(p)+a,\quad
F(R_xp)=R_x F(p),\quad
F(R_yp)=R_y F(p).
$$

**Exactly one such function exists for each entry.** It is left multiplication by $a$. The test itself involves no quaternion product, norm, or general additivity of $F$.

Here is why the half-integers matter. Each turn squared negates all four coordinates, so $F(-p)=-F(p)$. Turning the unit shift produces shifts along all four axes. Chaining these shifts gives $F(p+d)=F(p)+ad$ for every integral displacement $d$. For any Hurwitz integer $p$, even one with half-integer coordinates, the move from $-p$ to $p$ has integral displacement $2p$. It follows that $2F(p)=a(2p)$. Doubling is injective, so $F(p)=ap$. Left multiplication satisfies all three rules.

Consequently we could **define** the product $ab$ by running the unique action attached to $a$ on input $b$. Composition gives multiplication, and adding the outputs gives the action of the sum. Order matters. Acting by $y$ and then $x$ on 1 gives $z$. Reversing those actions gives $-z$.

For each $a$, the operation obtained by pairing it with its conjugate is exactly the instruction for $N(a)$ repetitions of the step “add $p$,” starting at zero. This connects the two results. It says nothing about the elapsed time of a particular physical implementation.

## Starting with only the 24 unit labels

The following is a **written construction**. It explores how much of the additive lattice above can itself be recovered. It uses the unit multiplication table and a rule for identifying paths.

Make a reversible move $S_u$ for each of the 24 units. Form finite paths, retain their history, and identify endpoints by the following rule and its consequences. For every unit $t$ of order six and every unit $u$, impose

$$
S_u S_{ut^2}=S_{ut}.
$$

This replaces two sides of a triangle by one. A path's length can change under this identification. A two-step path and a one-step path can now share an endpoint. Their elapsed times still differ. The triangle rule is an explicit choice of what must agree. For example, the table entries $(1+x+y+z)/2$ and $(1-x-y-z)/2$ give a two-move path to the same point as the single step $1$. This is the rule at $u=t^{-1}$ for $t=(1+x+y+z)/2$.

The group presented this way is exactly the additive group of the Hurwitz integers. Here is a proof.

1. The actual displacements satisfy the relation since every order-six unit has real part $1/2$ and $1+t^2=t$. Equivalently, in the quaternion ring, factor $t^3+1=0$ and cancel the nonzero factor $t+1$.
2. Use $t^{-1}$ starting at $ut^2$. The two moves on the left commute. Starting at $ut$ gives $S_{ut}S_{-u}=S_{ut^2}$. Cancellation gives $S_{-u}=S_u^{-1}$.
3. The rule covers every pair of units with inner product $-1/2$. Indeed, for such a pair $u,v$, $s=u^{-1}v$ has real part $-1/2$ and order three. Take $t=-s^2$, so $t^2=s$ and $t$ has order six. Pairs with inner product $+1/2$ commute by taking one inverse. Thus $S_1$ commutes with every half-unit. Each imaginary axis unit is the sum of two half-units with just that coordinate's sign in common. By the triangle rule its move is their product. So $S_1$ commutes with every generator. Left multiplication relabels the entire presentation, so all the moves commute.
4. Write the resulting group additively. Start at $h=(1+x+y+z)/2$, where $x,y,z$ now denote the basis units. Flipping a positive sign subtracts its axis by the triangle rule. This generates every half-unit. Flipping all four gives $-h$, so $2h=1+x+y+z$. Hence $1,x,y,h$ generate the group. Their actual displacements are linearly independent over the integers, so there can be no additional relation. This proves both directions.

Thus even commutativity of **endpoint addition** follows from these reversible path identifications. Concatenation gives addition. To multiply two paths, replace each successive label $u$ of the first path by a copy of the second path with every label $v$ changed to $uv$ using the 24-unit table. Its displacement is the product of the two displacements by distributivity. The proved endpoint identification makes that answer independent of both paths. Quaternion multiplication retains its order dependence. Deriving the particular endpoint identification from FTN's observation laws would be a further result.

## Ratios, limits and the larger number systems

These are written extensions. Each line states what additional operation is allowed.

**Rationals.** Give a reversible system compatible subdivisions. For every positive integer $b$, let $T_b$ be an invertible step, with $T_{bc}^c=T_b$. A displacement $a/b$ means $T_b^a$, with signed $a$. Common subdivision makes equal fractions agree because both can be run in steps of size $1/(bd)$. On the rational line use translation by $1/b$. The map $a/b\mapsto T_b^a(s)$ preserves every subdivision. The same argument as for the counter forces every instruction uniform for these systems to be one rational displacement. A single reversible step alone does not supply such subdivisions.

**Real numbers.** Complete the rational line in the ordinary distance. A real displacement is a Cauchy sequence of rational displacements, identifying sequences whose difference tends to zero. For a complete metric state space on which each rational orbit takes Cauchy sequences to Cauchy sequences, the orbit extends uniquely by these limits. Continuous maps that preserve the rational steps preserve the extended orbits. Evaluating a uniform instruction at zero on the real line and using the extended orbit map again yields a unique real displacement. This requires the limit construction. Finite runs alone do not supply every real.

**Quaternions.** Divide the Hurwitz lattice by all positive scalar integers. This gives precisely the four-tuples of rational coordinates, since a common denominator clears all four. Completing with the Euclidean distance yields real quaternions. Multiplication extends because each coordinate of the product is a finite sum of products of coordinates. Equivalently, on the rational lattice require the shift test at every subdivision, with output shift $a/b$ for input shift $1/b$. Turning and chaining then fixes every rational input. Continuity fixes the real extension.

**Complex numbers.** Select a quarter-turn unit $x$. In the completed algebra the quaternions commuting with $x$ are exactly $r+s x$. Equating the two products forces the other two imaginary coefficients to vanish. Because $x^2=-1$, the induced multiplication is complex multiplication. On the original lattice the very same test gives Gaussian integers. Requiring commutation with both $x$ and $y$ leaves just the scalar line.

## Verification

Run these commands in `foundation` with Lean 4.34.1.

```sh
export LEAN_PATH=.
lean -DwarningAsError=true -o FTN.olean FTN.lean
lean -DwarningAsError=true -o Actions.olean actions/Actions.lean
lean -DwarningAsError=true actions/Turns.lean
```

- `Actions.lean` proves both uniformity classifications, the count laws, and their agreement with FTN evolution and fixed actions.
- `Turns.lean` proves the two-turn characterization on the full lattice, additivity, composition, and the norm action. The last section states the test directly as signed coordinate permutations.
- The path presentation and the extensions by subdivision and completion above are written proofs outside these Lean files.

These results classify operations under explicit tests. They do not require identifying physical energy with the norm or treating the scalar coordinate as time.
