# N: worked statements from arithmetic to partial differential equations

These examples use the [canonical rules](NOTATION.md). Run their compiled
acceptance checks with `python3 n.py examples`; see the
[compiler guide](../src/canonical/README.md) for setup. Each numbered example
has its own scope unless it says otherwise. The N statement comes first;
its ordinary mathematics follows directly below it. Capital and lowercase
letters are chosen for readability, not as a new native type system.

## Reading the examples

For examples 1–31, express amounts in units of the nonzero reference whole
`τ`. The ordinary coordinate of that whole is **1**. This is a choice of
units: in angular examples the same whole still measures **2π radians**.
The ordinary symbols below denote these normalized coordinates.

The positive-real exponential interpretation used here is explicit:
`ε` has ordinary base `e`; `A↑x` reads `A^x` for a positive base `A`;
`A↓x` reads `A^(-x)`; and adjacent terms multiply. Taking the real logarithm
reads the normalized accumulated amount. Thus `ε↑a ε↑b` has value `e^(a+b)`
and accumulated amount `a+b`. Equality of these positive real values is
equivalent to equality of their logarithms. This interpretation is used to
work the examples; it is not a claim that circular endpoints equal real
exponentials or that an implementation has proved this bridge.

When a symbol appears as a conventional base its value must be positive.
The same scoped value can also occupy an amount position when appropriate.
For instance, a positive output `f` can subsequently be used as an amount.
Inputs and domain restrictions are written in ordinary mathematics, not
inserted as new N operators. In a calculus example, a statement represents
a family of consistent assignments as its stated inputs vary.

## 1. Addition, with actual constructed inputs

```text
ε↑τ ε↑τ ≅ ε↑a
ε↑τ ε↑τ ε↑τ ≅ ε↑b
ε↑a ε↑b ≅ ε↑c
```

\[
a=2,\qquad b=3,\qquad c=a+b=5.
\]

Equivalently, the last line says `e^a e^b = e^c`. The amount being added
and its exponential value are different quantities.

## 2. Subtraction

```text
ε↑c ε↓b ≅ ε↑a
```

\[
e^c e^{-b}=e^a,\qquad a=c-b.
\]

Given `c = 5` and `b = 3`, subtraction recovers `a = 2`. The Bend
transpiler's amount reading gives the Lean equation `(c - b : ℝ) = a`.

## 3. Cancellation without a written zero term

```text
ε↑a ε↓a ε↑b ≅ ε↑b
```

\[
e^a e^{-a}e^b=e^b,\qquad a-a+b=b.
\]

## 4. Reordering a sum

```text
ε↑a ε↑b ≅ ε↑b ε↑a
```

\[
e^a e^b=e^b e^a,\qquad a+b=b+a.
\]

No sequence of physical rotations or time steps is being asserted.

## 5. Halves, quarters, and thirds defined by repetition

```text
ε↑τ ≅ ε↑h ε↑h
ε↑h ≅ ε↑q ε↑q
ε↑τ ≅ ε↑r ε↑r ε↑r
```

\[
1=h+h,\quad h=q+q,\quad 1=r+r+r;
\qquad h=\frac12,\quad q=\frac14,\quad r=\frac13.
\]

## 6. Adding two fractions

```text
ε↑τ ≅ ε↑h ε↑h
ε↑τ ≅ ε↑r ε↑r ε↑r
ε↑h ε↑r ≅ ε↑s
```

\[
s=\frac12+\frac13=\frac56.
\]

## 7. Multiplication by explicit repetition

```text
ε↑x ε↑x ε↑x ≅ ε↑y
```

\[
y=x+x+x=3x.
\]

The multiplier occurs only in the ordinary mathematics.

## 8. Multiplication of two variable amounts

```text
ε↑a ≅ A↑τ
A↑b ≅ ε↑c
```

\[
A=e^a,\qquad A^b=e^c
\quad\Longrightarrow\quad c=ab.
\]

The first line sets the base through `a`; the second uses it at amount `b`.
For `a = 2`, `b = 3`, the resulting amount is `c = 6`.

## 9. Division

```text
ε↑b ≅ B↑τ
ε↑c ≅ B↑q
```

\[
B=e^b,\qquad c=q\ln B,\qquad q=\frac{c}{b}\quad(b\ne0).
\]

Given `c = 6` and `b = 3`, division recovers `q = 2`. Use `--nonzero b` to
state the divisor condition in Lean. For `b = 0`, the first line gives
`B = 1`, and the second line gives no unique quotient.

## 10. Reciprocal

```text
ε↑a ≅ A↑τ
ε↑τ ≅ A↑r
```

\[
A=e^a,\qquad ar=1,\qquad r=\frac1a,\qquad a\ne0.
\]

## 11. Squaring an amount

```text
ε↑x ≅ A↑τ
A↑x ≅ ε↑q
```

\[
A=e^x,\qquad e^{x^2}=e^q,\qquad q=x^2.
\]

## 12. Taking a square root

```text
ε↑a ≅ R↑r
R↑τ ≅ ε↑r
```

\[
e^a=R^r,\qquad R=e^r,\qquad a=r\ln R=r^2.
\]

Given a nonnegative amount `a`, the first comparison introduces the base
`R` and the amount `r` together. The second ties the base to that amount.
Use `--input a --nonnegative r` with the real Lean transpiler to select
the principal root. The generated amount equations give
`r = Real.sqrt a` under this condition, including when `a = 0`.
Without the branch condition the same equations also allow the negative
root when `a > 0`.

## 13. A power and its logarithmic inverse

```text
A↑x ≅ B↑τ
```

\[
B=A^x,\qquad x=\frac{\ln B}{\ln A}=\log_A B,
\qquad A>0,\ A\ne1,\ B>0.
\]

With ordinary inputs `A = 2`, `x = 3`, this gives `B = 8`.
With `A = 2`, `B = 8`, it instead determines `x = 3`.

## 14. A power of a power

```text
A↑x ≅ B↑τ
B↑y ≅ C↑τ
```

\[
B=A^x,\qquad C=B^y=(A^x)^y=A^{xy},\qquad A>0.
\]

## 15. Converting a conventional base to epsilon

```text
B↑x ≅ ε↑u
```

\[
B^x=e^u,\qquad u=x\ln B,\qquad B>0.
\]

For ordinary base `B = 2`, this is `2^x = e^(x ln 2)`, not `e^(2x)`.
The positive number assigned to the base and its logarithm are distinct.

## 16. The natural exponential and its derivatives

```text
ε↑x ≅ f↑τ
```

\[
f(x)=e^x,\qquad f'(x)=e^x=f(x),\qquad f''(x)=f(x).
\]

The known normalized amount `x` introduces the base `f` on the right.
The real Lean transpiler emits `Real.exp x = f ^ (1 : ℝ)`. For a raw amount `s = τx`,
the same real quantity is `e^(s/τ)` and its derivative with respect to `s`
is `e^(s/τ)/τ`. Derivative units matter. The circular quantity has a
different derivative, shown in example 32.

## 17. Differentiating ordinary base two

```text
B↑x ≅ ε↑u
ε↑u ≅ f↑τ
```

\[
B=2,\qquad u=x\ln2,\qquad f(x)=2^x,
\qquad f'(x)=(\ln2)2^x.
\]

`B` is held constant while `x` varies.

## 18. A chain rule with a varying base

```text
A↑τ ≅ ε↑x
A↑x ≅ f↑τ
```

\[
A(x)=e^x,\qquad f(x)=e^{x^2},
\qquad f'(x)=2xe^{x^2},\qquad f''(x)=(2+4x^2)e^{x^2}.
\]

The first statement makes `A` depend on `x`; treating it as a fixed base
when differentiating the second statement would be incorrect.

## 19. Differentiating a reciprocal

```text
A↑τ ≅ ε↑x
A↑r ≅ ε↑τ
```

\[
r(x)=\frac1x,\qquad r'(x)=-\frac1{x^2},\qquad x\ne0.
\]

## 20. An antiderivative and its additive constant

```text
ε↑x ≅ f↑τ
ε↑f ε↑c ≅ ε↑p
```

\[
f(x)=e^x,\qquad p(x)=f(x)+c=e^x+c,
\qquad p'(x)=e^x,\qquad \int e^x\,dx=e^x+C.
\]

`c` is constant with respect to `x`, and ordinary `C` names that same
constant. The positive value `f` is used first in a base position and then
as an amount. This is how the constant is **added to the output**. Appending
`ε↑c` to `ε↑x` instead would produce `e^(x+c)`, a different family.

## 21. Choosing the constant from a starting value

```text
ε↑x ≅ f↑τ
ε↑f ε↓τ ≅ ε↑p
```

\[
p(x)=e^x-1,\qquad p(0)=0,
\qquad \int_0^x e^s\,ds=e^x-e^0=e^x-1.
\]

Here `C = -1`. The zero and the subtraction appear in ordinary mathematics;
the native statement uses a reverse term and no explicit zero-turn token.

## 22. Integrating a repeated exponential

```text
ε↑x ε↑x ≅ f↑τ
ε↑f ≅ ε↑h ε↑h
ε↑h ε↑c ≅ ε↑p
```

\[
f(x)=e^{2x},\qquad h(x)=\frac{f(x)}2,\qquad
p(x)=\frac12e^{2x}+c,\qquad \int e^{2x}\,dx=\frac12e^{2x}+C.
\]

## 23. The natural logarithm and its antiderivative

```text
x↑τ ≅ ε↑r
ε↑r ε↑c ≅ ε↑p
```

\[
x>0,\qquad r(x)=\ln x,\qquad p(x)=\ln x+c,
\qquad \int\frac1x\,dx=\ln x+C.
\]

The first line gives the natural logarithm of a known positive base `x`.
It introduces the amount `r` on the right. In Lean the first field is
`x ^ (1 : ℝ) = Real.exp r`, and its amount equation is `Real.log x = r`.

## 24. Two independent inputs and mixed derivatives

```text
ε↑x ε↑x ε↑y ε↑y ε↑y ≅ f↑τ
```

\[
f(x,y)=e^{2x+3y},\qquad f_x=2f,\quad f_y=3f,
\]
\[
f_{xx}=4f,\qquad f_{xy}=f_{yx}=6f,\qquad f_{yy}=9f.
\]

The partial derivative in `x` holds `y` fixed, and vice versa. For a unit
direction `(v,w)`, the directional derivative is `(2v+3w)f`.

## 25. Coupled inputs

```text
A↑τ ≅ ε↑x
A↑y ≅ f↑τ
```

\[
A(x)=e^x,\qquad f(x,y)=e^{xy},
\]
\[
f_x=yf,\qquad f_y=xf,\qquad f_{xy}=(1+xy)f.
\]

The `x` derivative includes the varying base; the `y` derivative holds
`x`, and therefore `A`, fixed.

## 26. A quadratic function of two inputs

```text
A↑τ ≅ ε↑x
B↑τ ≅ ε↑y
A↑x B↑y ≅ ε↑q
```

\[
q(x,y)=x^2+y^2,\qquad
\nabla q=(2x,2y),\qquad
\nabla^2q=\begin{pmatrix}2&0\\0&2\end{pmatrix}.
\]

Here the output studied is the accumulated amount `q`, not its exponential.

## 27. An ordinary differential equation

```text
ε↓t ≅ f↑τ
```

\[
f(t)=e^{-t},\qquad f'(t)+f(t)=0,\qquad f(0)=1.
\]

Only one independent variable is needed. Calling it `t` does not impose
a time law on the language.

## 28. Transport and wave equations

```text
ε↑x ε↓t ≅ u↑τ
```

\[
u(x,t)=e^{x-t},\qquad u_t=-u,\qquad u_x=u,
\]
\[
\boxed{u_t+u_x=0},\qquad
u_{tt}=u_{xx}=u,\qquad \boxed{u_{tt}=u_{xx}}.
\]

This particular function satisfies both equations. At `t = 0`, its value
is `e^x` and its time derivative is `-e^x`.

## 29. A heat-equation solution that spreads and decays

```text
ε↑τ ε↑t ε↑t ε↑t ε↑t ≅ ε↑s
A↑τ ≅ ε↑x
A↑x ≅ ε↑q
B↑τ ≅ ε↑s
B↑r ≅ ε↑q
h↑τ h↑τ ≅ s↑τ
u↑τ h↑τ ≅ ε↓r
```

\[
s=1+4t,\qquad q=x^2,\qquad r=\frac{x^2}{s},\qquad
h=\sqrt{s},\qquad
u(x,t)=\frac1{\sqrt{1+4t}}\exp\!\left(-\frac{x^2}{1+4t}\right).
\]
\[
u_t=\left(-\frac2s+\frac{4x^2}{s^2}\right)u
=u_{xx},\qquad \boxed{u_t=u_{xx}},\qquad u(x,0)=e^{-x^2}.
\]

Take `x` real and `t ≥ 0`; then `s`, `h`, and `u` are positive, so all base
positions are valid. Increasing time broadens the Gaussian and lowers its
peak. This is an explicit solution, not a claim to solve every heat problem.

## 30. Laplace's equation

```text
A↑τ ≅ ε↑x
B↑τ ≅ ε↑y
A↑x B↓y ≅ ε↑u
```

\[
u(x,y)=x^2-y^2,\qquad u_{xx}=2,\qquad u_{yy}=-2,
\qquad \boxed{u_{xx}+u_{yy}=0}.
\]

Again, `u` is an accumulated amount; it may be negative without occupying
a base position.

## 31. A nonlinear PDE

```text
ε↑τ ε↑t ≅ ε↑s
A↑τ ≅ ε↑s
A↑u ≅ ε↑x
```

\[
s=1+t,\qquad u(x,t)=\frac{x}{1+t},\qquad t\ge0,
\]
\[
u_t=-\frac{x}{(1+t)^2},\qquad u_x=\frac1{1+t},
\qquad \boxed{u_t+u\,u_x=0}.
\]

This is a smooth solution of the inviscid Burgers equation with initial
value `u(x,0) = x`. The nonlinear product is in the ordinary PDE, not a new
operator inserted into the native statement.

## 32. Circular motion, in its own interpretation

First constrain the accumulated amount in reference-turn units:

```text
ε↑x ε↓t ≅ ε↑q
```

\[
q=x-t.
\]

Now read its **circular position**, with `k = 2π` radians per turn:

```text
ε↑q
```

\[
z(x,t)=e^{ikq}=e^{ik(x-t)},\qquad
z_x=ikz,\quad z_t=-ikz,\quad z_{tt}=z_{xx}=-k^2z.
\]

The real part `cos(k(x-t))` is an oscillating real wave and also solves
the transport and wave equations. Taking a real part is stated here in
ordinary math; no native projection operator is being invented.
The real exponential's self-derivative from example 16 does not apply
unchanged to this circular quantity.

## 33. Both integration orders on a rectangle

```text
ε↑x ε↑y ≅ ε↑f
ε↑x ≅ X↑τ
ε↑y ≅ Y↑τ
X↑y ≅ ε↑p
X↑x ε↑p ε↑p ≅ ε↑u ε↑u
Y↑y ε↑p ε↑p ≅ ε↑v ε↑v
ε↑p ≅ P↑τ
P↑f ≅ ε↑m ε↑m
```

\[
f=x+y,\qquad
u=\tfrac12x^2+xy,\qquad
v=xy+\tfrac12y^2,\qquad
m=\tfrac12xy(x+y).
\]

The checks derive \(u_x=f,\ v_y=f,\ m_y=u,\ m_x=v\) from the solved scope.
On \([a,b]\times[c,d]\), both iterated integrals equal the alternating
corner sum \(m(b,d)-m(a,d)-m(b,c)+m(a,c)\), or
\((b-a)(d-c)(a+b+c+d)/2\). The polynomial identity also holds for the
signed integrals when either interval is reversed.

## 34. Change of variables with moving bounds

```text
ε↓x ε↓x ε↑y ≅ ε↑u
ε↑y ε↑y ε↑y ≅ ε↑v
ε↑u ε↑v ≅ ε↑f
ε↑f ε↑f ε↑f ε↑f ε↑f ε↑f ≅ ε↑g
ε↓τ ε↓τ ε↓τ ε↓τ ε↓τ ε↓τ ≅ ε↑j
```

The coordinate map has \(u=-2x+y\), \(v=3y\), and determinant \(j=-6\).
The density \(u+v\) becomes \(f=-2x+4y\), and its weighted pullback is
\(g=6f\). The checks derive the Jacobian from the solved coordinates and
use its absolute value for the area multiplier.

For \(a\le b\) and \(c\le d\), the rectangle \([a,b]\times[c,d]\) has image
with \(3c\le v\le 3d\) and \(-2b+v/3\le u\le -2a+v/3\).
The endpoints for \(u\) depend on \(v\), and their order is reversed by
the negative coefficient of \(x\). Integrating \(u+v\) over this image
and integrating \(g\) over the original rectangle give the same result.

## 35. Green's circulation identity on a rectangle

```text
ε↓y ≅ ε↑p ε↑p
ε↑x ≅ ε↑q ε↑q
```

The field is \((p,q)=(-y/2,x/2)\). Its curl \(\partial_xq-\partial_yp\)
equals \(1\). The checks integrate the four oriented sides of
\([a,b]\times[c,d]\) counterclockwise and compare the circulation with the
double integral of the curl. Both equal \((b-a)(d-c)\).

Examples 33–35 use exact symbolic calculations on the polynomials solved
from the N source. Their calculus operations and region bounds are stated
here in ordinary mathematics. The checks cover these explicit examples.


## What these examples establish

The displayed statements describe specific quantities through shared
symbols, composition, and reverse terms. Under the explicit mathematical
interpretations, ordinary calculus verifies their derivatives and the
equations they satisfy. They do not add native calculus operators, prove
that arbitrary PDEs are expressible or solvable, or validate the retained
N3D implementation against the updated notation.
