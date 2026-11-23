# Mathematics read from moving quaternion particles

Two independently prepared particles suffice for addition, subtraction, multiplication and division in the turning model. All four use the same differential equation and the same measurement of their relative path. A second construction reads the answer at a finite encounter. This scaffold also gives a rotating pair, an integral yielding a logarithm, and two PDEs with different meanings.

## What pressing Play does

Use the heading update from the earlier two-particle trajectory, extended by summing the same contribution from every other particle. In dimensionless units, let the position be $x_i$ and the unit heading $s_i$ a pure quaternion. For distinct positions and a finite population within mutual reach,

$$
F_i=s_i\sum_{j\ne i}\frac{s_j}{\lVert x_j-x_i\rVert^2}, \qquad
\dot x_i=s_i, \qquad \dot s_i=\operatorname{Im} F_i .
$$

The first expression is the point-source form of the reach integral. For pure headings the real part of each unweighted product is minus the dot product and the imaginary part is the cross product. Every torque is perpendicular to its own heading. Consequently each heading keeps its length, so each unweighted pair product keeps unit squared magnitude. The denominators can change as the particles move. The time update is the existing *turning* interpretation of the product. The angular norm identity alone permits many different updates. The later animation with softened central attraction used another update.

The arithmetic pair needs just two input quaternions. In the preparation frame use $q_A=0+u, q_B=1+v$. Their real coordinates place them one unit apart along the preparation line, and their imaginary coordinates supply the headings. Translations and common proper rotations of the whole preparation preserve the readout. The same baseline launcher supplies the rotating pair, the passing pair, and the five-particle wave. The wave particles leave the baseline in opposite oblique directions. The supplementary finite-encounter instrument uses another preparation, with three position coordinates and one sign for the heading along the shared material axis. The integrator expands the inputs into positions and headings. A general point in 3D plus an independently chosen unit heading has five real degrees of freedom per particle before accounting for global symmetries.

This is an ordinary-mathematics realization for the proposed dynamics. The canonical N kernel and the physical interpretation of the full force have their own specifications. [Force and quaternion-product source](../../../src/physics/ToE/src/MODEL.md#3-force-locked-pedros-intent-2026-11-05) · [Quaternion length identities](../../../src/physics/ToE/src/space/Space.lean) · [Canonical N examples](../../EXAMPLES.md)

## Two particles, four operations

Let $r=x_B-x_A$, initially the unit $z$ direction. From $r'=v-u$ and $r''=-2(u\times v)/|r|^2$, read two numbers at the start of the path,

$$
 C=-\tfrac12 r''(0)\cdot r(0),\qquad D=1-\tfrac12|r'(0)|^2 .
$$

These are the signed turn component $(u\times v)\cdot r(0)$ and the alignment $u\cdot v$. The one readout is the ratio $C/D$, or the pair $[C:D]$ when keeping numerator and denominator together. For each row, normalize the two listed triples separately to obtain unit headings. In the last column the common normalization cancels.

| Layout | A receives only $a$ | B receives only $b$ | Observed pair up to common scale |
|---|---|---|---|
| Addition | $(a,1,a)$ | $(-b,1,b)$ | $[a+b:1]$ |
| Subtraction | $(a,1,a)$ | $(b,1,-b)$ | $[a-b:1]$ |
| Multiplication | $(a,0,1)$ | $(0,b,1)$ | $[ab:1]$ |
| Division | $(a,0,1)$ | $(0,1,b)$ | $[a:b]$ |

For $2\times4$, the two raw headings are $(2,0,1)$ and $(0,4,1)$. Their product has signed turn component $8/\sqrt{85}$ and alignment $1/\sqrt{85}$. For $2+4$ the initial headings change and the same instrument reads 6. The ratio has no finite value for division by zero. For bounded inputs, [turning.py](../../../src/research/direct/quaternion-particle-math/turning.py) also exhibits a multiplication layout where the initial acceleration component alone equals $ab$.

[Arithmetic.lean](../../../src/research/direct/quaternion-particle-math/Arithmetic.lean) proves the four product identities symbolically for real homogeneous inputs and verifies the common scaling. The link to motion above follows by differentiating the relative position. The Python check integrates the particles and estimates both channels from four successive **positions**, without passing the operation to the measurement. These are derivative readings. Finite sampling loses precision near a zero denominator.

**A finite encounter gives an independent answer.** Prepare a probe and material markers with parallel or antiparallel headings. The torque sum vanishes exactly. In the markers' frame the probe moves up the line $x=a$. For multiplication, two markers define the slope through $(0,0)$ and $(1,b)$. At the crossing the probe's displacement reads $ab$. In 3D the instrument detects coplanarity with three markers in different depth lanes. Mirrored planes recover signed answers in forward time. A right-angle encounter gives a square root. With longitudinal displacement $y$, the dot product of the two sightlines becomes $y^2-a$. Its first zero gives $\sqrt{a}$ for $a\ge 0$. [Exact rational event checks and adjustable inputs](../../../src/research/direct/quaternion-particle-math/incidence.py)

**Roots in one run.** Put two moving landmarks at $(1,0,1)$ and $(c-2,-b,2)$ in the comoving chart. As the probe reaches $(0,y,0)$, its two sightlines have dot product $y^2+by+c$. Every nonnegative real root is a right-angle event, including a repeated root where the angle just reaches 90 degrees. With inputs $b=-5,c=6$, the probe sees right angles at 2 and then 3 in the same run. The two offsets in depth keep all three particles distinct at both events.

**Algebra and composition.** A measured homogeneous pair can directly encode an operand of the next layout. Repeating multiplication and addition evaluates a polynomial by Horner's rule. Six particle runs evaluate a signed cubic this way. The host currently takes each reading and prepares the following pair. Autonomous composition would require the motion of one group to prepare the headings of the next while both groups remain in the force sum.

## Periods, calculus and differential equations

| Object | Particle preparation and reading | Consequence |
|---|---|---|
| Period, sine and cosine | Start two turning particles with initial separation $R$ and transverse relative velocity as given below. Project their relative separation onto its own initial radial and tangent directions. | The projections are $R\cos(\omega t)$ and $R\sin(\omega t)$. A full return occurs in relative space while the midpoint drifts. |
| Derivative, integral and ODE | Read the first projection $X$, its rate, and the area under its time trace to the first quarter turn. | $X''=-\omega^2X$, the quarter-turn rate is $-R\omega$, and the integral is $R/\omega$. |
| Logarithm and exponential | Start an antiparallel pair on a line with separation 1. Its scalar interaction is $1/r^2$. Accumulate measured separation times that interaction against signed separation change. | The accumulation is $\int_1^d r(1/r^2)\,dr=\log d$. The gap at accumulated mark $k$ is $e^k$. For negative marks start the pair inward. This instrument uses the path history. |
| Wave equation | Place particles moving in both directions in separate depth lanes. Measure their projected density relative to the midpoint of one opposing pair. | Each profile travels as $G(x-t)$ or $G(x+t)$, so the total satisfies $u_{tt}=u_{xx}$. Point particles give the same identity in the weak sense. This produces the initial profiles carried by the prepared streams. |
| Partial derivatives and Laplace's equation | Let an antiparallel pair pass at clearance $h>0$ and axial gap $x$. Measure how fast their line of sight turns. | Half its angular rate is $H(x,h)=h/(x^2+h^2)$. Varying gap and clearance across preparations gives $H_{xx}+H_{hh}=0$. The wave equation describes one cloud over time. This harmonic equation relates different placements of a pair. |

For the circular solution put $S=u+v$ and $w=v-u$. The equation gives $S'=0$ and $w'=-S\times w/|r|^2$. Choose $r(0)\perp S$, $|r(0)|=R>0$, $|S|=2R/\sqrt{1+R^2}$ and $w(0)=-S\times r(0)/R^2$. Taking the initial headings as $(S-w)/2,(S+w)/2$ gives unit lengths. Rotation of $r$ about $S$ at signed rate $-|S|/R^2$ satisfies the initial data and the differential equation, so uniqueness away from coincidence gives the claimed trace with $\omega=|S|/R^2$. Here two particles turn together while their heading alignment stays constant. A third particle can change that alignment. [Turning and period checks](../../../src/research/direct/quaternion-particle-math/turning.py)

[Kernel.lean](../../../src/research/direct/quaternion-particle-math/Kernel.lean) verifies the passing pair's angular rate, both second partials in the harmonic equation, and the logarithmic derivative. [field.py](../../../src/research/direct/quaternion-particle-math/field.py) checks the integral, its inverse and the harmonic field numerically. [wave.py](../../../src/research/direct/quaternion-particle-math/wave.py) compares the exact five-particle wave against the full torque integrator and checks the PDE on both a smoothed density and the point-particle reading.

## Reproduce

From the repository root, run `make -C docs/direct/quaternion-particle-math check`. Python uses the standard library. Lean uses the repository's Lake environment. To read the turning pair directly, run `python3 src/research/direct/quaternion-particle-math/turning.py multiply 2 4`. The finite encounter can be run as `python3 src/research/direct/quaternion-particle-math/incidence.py mul 2 4`.
