# The symmetric seven-clean nonhalf family is excluded

**Result.** Continue the [five-clean ten-carrier chart](../erk11-nonhalf-five-clean-carrier-quotient/README.md)
and [its seven-site square gate](../erk11-nonhalf-five-clean-square/README.md).
For seven distinct active physical clean clocks, no solution in the
symmetric family
\[
 r=y,\qquad \theta=1-y,\qquad t=2-\frac32 y,\qquad
 \{s,u,v\}=\{p,\tfrac12,1-p\}
\]
survives. The order of the three intermediate clean rows is arbitrary.
This includes the previous real neighborhood of \(y=-1\) but goes
beyond it: the exclusion uses exact field identities once all nine
physical-clean/virtual scalar labels are distinct and their weights
are nonzero. In particular it applies over the reals. The general
five-clean chart and the 17–18 stage interval remain open.

## 1. Paid mixed gate using only the original method

Rescale \(Q,U\) by \(1/y\), as allowed by \(y\ne0\).
The model becomes the reflection-symmetric polynomial
\[
 Q(X)=-3X^2+3X+\frac32y^2-2y .
\]
Continue \(I_j(x)=\int_0^x Z^j Q(Z)\,dZ\), \(J_j=I_j(1)-I_j\).
The forward grade-five pure residual is
\(f=A(C^2U)-I_2(C)\), with paid square \(\langle f,f\rangle_b=0\).

Define the actual adjoint residual \(g=A^*(C^2U)-J_2(C)\);
we do not claim it is pure in \(E_5\), nor assume reverse order.
For any \(w\in E_5\),
\(\langle w,A^*(C^2U)\rangle_b=\langle Aw,C^2U\rangle_b\)
is paid at grades six plus four, and exchanging scalar integration
order gives \(\langle w,J_2(C)\rangle_b\), paid at five plus five.
Thus \(g\perp E_5\) and the **mixed gate**
\(\langle f,g\rangle_b=0\) is paid. There is no \(g^2=0\) assumption.

As in the square packet, \(g\perp U K[X]_{\le3}\) expresses its
weighted physical clean values with a degree-two barycentric
numerator. They are determined by the last three actual clean
rows at \(v,\theta,1\): the values are
\[
 g(1)=0,\quad g(\theta)=J_0(\theta)-J_2(\theta),\quad
 g(v)=(1+\theta)J_1(v)-\theta J_0(v)-J_2(v).
\]
These are obtained by literal future support and the degree-four
backward clean primitives, exactly as in the four-clean flags.
Under reflection \(X\mapsto1-X\) these become, respectively,
\(0,\ -I_2(y),\ y I_1(1-v)-I_2(1-v)\):
use \(I_1(y)=0\) and
\((1+\theta)X-\theta-X^2=(X-\theta)(1-X)\).
They are exactly the three values of the forward barycentric
profile with third chronological clock \(1-v\), after reflection.

There is an equivalent barycentric read on all nine effective
coordinates. For \(T=QH_7\), and \(w_x\) the physical/virtual
weight at one such node, a profile \(h=f\) or \(g\) satisfies
\[
                    w_x h_x=\frac{R_h(x)}{T'(x)}
\]
with the same degree-two numerator \(R_h\) that appears in the
seven-node clean calculation. At physical clean nodes this is
the clean identity, since \(T'=QH_7'\). At the two virtual nodes,
the indicated values have the two required moment cancellations
against \(1,X\) by the nine-node barycentric formula. Those two
values are uniquely fixed by those moment reads: \(f\perp E_5\)
and \(g\perp E_5\), hence both vanish against \(1,X\).
The actual carrier traces of both have degree at most five,
by their four \(\delta C^k\) pairings. Thus this read indeed
uses the **actual** virtual evaluations. The full effective
\(g\) profile is the reflection of the indicated forward profile,
not an assertion that a reverse RK method has any order.

## 2. Exact centered moment compression

The symmetric hull condition from the square packet is
\[
 W(y)z-N(y)=0,\qquad z=p(1-p),
\]
where \(W=66(y-1)(21y^3-28y^2+9y-1)\) and
\(N=198y^4-462y^3+363y^2-110y+12\).
The replay checks \(\gcd(W,N)=1\), so \(W=0\) is impossible
even though this formula is initially a multiplication, not
a width division. Hence \(p^2-p+N/W=0\) exactly.

In the centered variable \(u=X-1/2\), the nine scalar nodes
have five squared coordinates
\[
 a\in\left\{\frac14,(y-\tfrac12)^2,\frac14-z,0,
        \frac{(3y^2/2-2y)+3/4}{3}\right\}.
\]
The last is the squared virtual coordinate. Let \(n_a=2\)
for a nonzero squared coordinate and \(n_0=1\);
the five \(a\)'s are distinct. Set
\(\mathcal H(t)=\prod_{a}(t-a)\) and
\[
 B_a=\int_0^1\prod_{b\ne a}((X-\tfrac12)^2-b)\,dX .
\]
Ordinary scalar moments through degree eight uniquely fix
the nine weights and make each paired weight symmetric.
The weight at either node of a pair is
\(w_a=B_a/(n_a\mathcal H'(a))\), by its squared-coordinate
Lagrange formula. Also \(T'(X)=-3n_a\mathcal H'(a)\) on
that node, including the central \(a=0\).
Thus \(w_aT'=-3B_a\), and the total quadratic pairing
coefficient at squared coordinate \(a\) is
\[
              \frac{n_a}{w_a(T')^2}=\frac1{9B_a\mathcal H'(a)} .
\]
The even moments \(\int_0^1(X-\tfrac12)^{2j}dX
=1/(4^j(2j+1))\) generate all the displayed rational
quantities. No approximation or sign determination is used.

For each possible third chronological clock \(s\), form
\(R_s(X)=X(A+B(X-y))\) by
\[
 y A=-3B_{(y-1/2)^2}(-I_2(y)),\qquad
 R_s(s)=-3B_{(s-1/2)^2}\big(y I_1(s)-I_2(s)\big).
\]
The two assignments are the actual \(r,s\) values.
The forward square is the centered weighted pairing of
\(R_s\) with itself; the mixed gate pairs \(R_s\) with
\(R_{1-v}(1-X)\). Their odd cross terms vanish by symmetry,
yielding rational expressions in \(y,p\) with \(p^2=p-z\).

## 3. Exact elimination and all denominator guards

The replay works in the quadratic algebra over \(\mathbb Q(y)\)
with generator \(p\) and rule \(p^2=p-z\). For either gate,
a numerator expression \(a(y)+b(y)p\) vanishing forces
\(a(a+b)+zb^2=0\), by multiplying by the conjugate expression.
The reduced rational numerators of these two projected
gates have degrees \((64,28),(64,40)\), or \((56,28)\)
according to the ordered pair \((s,v)\); their exact gcd is
1 for every one of the six choices. The independent modular
Bézout identities retain primitive leading coefficients.
The separate degree-four hull pair also has gcd 1.

All denominators come from \(y\), the hull width denominator,
the nonzero squared-coordinate differences, the nonzero
\(B_a\) (individual weights), or division by \(s\) and
\(s-y\) in the actual chronological interpolation (including
both \(p\) and \(1-p\) when taking conjugates).
Their norms are guarded by \(z\ne0\), \(y^2-y+z\ne0\)
and \(y\ne1/2\) on the distinct chart. The replay factors
each final denominator against exactly this allowed set.
Real physical clean/virtual contact and inactive clean
rows were treated separately in the quotient packet;
no collision or repeated-active chart is claimed here.

## Replay

Run `python replay.py` with `python-flint==0.9.0` with assertions active.
The `--emit` switch regenerates the modular Bézout Lean module.
Stock Lean checks the cleared reflection and norm identities and
the seven exact independent modular checks; the rational function
generation and the actual stage-grade arguments are separate.
