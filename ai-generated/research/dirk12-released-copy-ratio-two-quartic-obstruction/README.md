# An all-height quartic obstruction for the fixed released-mini DIRK12 seed

The exact paid
[released-mini old bank](../dirk12-two-copy-released-mini-tap/README.md)
with raw \(a=4/5,t=-3/5,s=1/5,Z=-1,U=-2\) cannot
be continued through the specified regular eleven-scalar,
two-copy reverse construction over \(\mathbb Z[1/12!]\),
at **any rational height or paid scale**. This is not an
exclusion of other old parameters, different copy ratios
or arbitrary width-18 DIRK. Its finite-field positive
control at 13 remains correct.

## The new degree-five mixed gate

Write \(R=\mathbb Z[1/12!]\), \(Y=1-X\), and \(I\) for
scalar integration. The actual two copy sites are \(z,u\),
with \(u=2z\). Uniform scaling by the first old mini
clock \(g\) gives \(z=-g\). Because both raw copy clocks
are paid, any outside prime dividing \(g\) would make
both copies zero. The two-zero
[scalar/offset obstruction](../dirk12-two-copy-old-prefix-classification/README.md)
therefore implies \(z\) is a unit of \(R\). No such
unit assumption is imposed on other unknown nodes.

The old size-seven rank-three residual space consists
exactly of the polynomials of degree at most six satisfying
\(f(0)=f(z)=f(u)=0\) and
\[
 \lambda(f)=621 f(-z)-2125 f(3z/5)+108000 f(-z/5)=0.
\]
This is the primitive normal from the cross-product of
the **actual** old column-3 and column-4 tap triples,
including the released tap in old row 7. Both true
donor defects and the old star give the previously
verified dimension three, so these are actual top
test polynomials, not imagined stronger flag requirements.

Take the two late unmerged reverse body sites \(c,d\)
and put \(P=(X-z)(X-u)(X-c)(X-d)\). With
\(\nu_i=I(X^{i+1}Y^3 P)\), write
\[
 H=\nu_0\nu_2-\nu_1^2,\quad
 N=\nu_0\nu_3-\nu_1\nu_2,\quad
 T=\nu_1\nu_3-\nu_2^2 .
\]
With \(\mu_i^j=I(X^{i+1}Y^jP)\), set
\(J_j=H\mu_2^j-N\mu_1^j+T\mu_0^j\).
For \(j=1,2\) these are \(H I(XY^j B)\) where \(B\)
is the complete six-body nodal polynomial. The
[nonsymmetric mixed derivation](../dirk12-two-copy-nonsymmetric-heads/README.md)
gives the following necessary top equation:
\[
 H(10J_1Q_3-30J_2Q_2)+(J_1B_2-J_2B_1)Q_5=0,
\quad Q_j=I(fY^j),
\]
\[
 B_j=6(\nu_1\mu_0^j-\nu_0\mu_1^j),\qquad
 f=XP\{\lambda(X^2 P)-X\lambda(XP)\}.
\]
The required rational guards \(H\ne0\) and
\(I(XY^2B)\ne0\) hold for a paid continuation because
the two possible combined scalar/body supports modulo
13 have nonzero offsets at every body node and the
stated nonzero mixed moment. If the chosen \(f\)
vanishes identically, this necessary equation just
vanishes; the census does not delete that branch.

The extra factor of \(H\) is **symbolic**, not a numerical
quotient. Indeed \(N\nu_1-T\nu_0=\nu_2 H\), so
\[
\begin{split}
 J_1B_2-J_2B_1&=6H\Theta,\\
 \Theta&=\mu_2^1(\nu_1\mu_0^2-\nu_0\mu_1^2)
    -\mu_2^2(\nu_1\mu_0^1-\nu_0\mu_1^1)\\
    &\qquad +\nu_2(\mu_0^1\mu_1^2-\mu_1^1\mu_0^2).
\end{split}
\]
Cancel \(H\) over \(\mathbb Q\) before reducing the paid
coefficients. The result is the integral equality
\[
 10J_1Q_3-30J_2Q_2+6\Theta Q_5=0.                 \tag{*}
\]
For fixed \(z,u,c\), the degree in the fourth site \(d\)
is at most five: \(J_1,J_2,\Theta\) have degree at most
three and \(Q_j\) degree at most two. The same degree
bound holds in the late pair's elementary symmetric
coordinates at fixed \(z,u\). Equation (*) remains
necessary after reduction at a prime dividing \(H\).
The generic Lean ring identity checks the factorization
without assuming any pivots or using division.

## Six body sites and their differences have only one possible extra prime

For any prime \(p>12\), if a body clock becomes zero or
two become equal, there are at most five nonzero reduced
body labels. There cannot be four or fewer: the
two-zero scalar/offset proof uses only that cardinality
bound, not the identity of which labels are lost.
Let \(B_5\) be the monic polynomial of the five distinct
nonzero body labels. It need not be assumed that all
their aggregated offset weights are nonzero. Because
the offset uses the transferred weights \(x\Delta_x\),
it follows that \(I(XB_5Y^j)=0\) for \(j=3,4,5\).

Choose the cubic \(C\) of the three new head labels,
padding with fresh dummy labels if some collide. Its
constant term at \(Y=0\) is nonzero. The scalar tests
on \(XY B_5 C\) and \(XY^2 B_5 C\), which vanish on all
reduced scalar sites, have degrees 10 and 11. Expanding
\(C=Y^2 L+\alpha Y+\beta\), \(\beta\ne0\), shows that
\(I(XB_5Y^j)=0\) also for \(j=1,2\). Thus \(B_5\) is the
unique monic degree-five orthogonal polynomial for
\(XY\) in this characteristic. Uniqueness follows from
the Hankel determinant \(1/31052236723200000\), a
small-prime unit. Explicitly \(132B_5\) is
\[
 L_5=(2X-1)(66X^4-132X^3+84X^2-18X+1).
\]
It is nonzero at either anchor, so this proof also
covers candidate body/anchor label collisions.

Since both \(z\) and \(2z\) are distinct nonzero units
at \(p\), they must both be roots of \(L_5\) in this case.
The exact integer Bézout identity
\[
 A(X)L_5(X)+B(X)L_5(2X)=917=7\cdot131
\]
has low-to-high coefficient lists
\[
 A=(37376,-1512000,15469440,-50899200,51870720),
\quad B=(-38293,727800,-2701920,3616800,-1620960).
\]
Hence \(p=131\). It follows that every body clock and
every nonzero mutual difference is a unit of
\(\mathbb Z[1/(131\cdot12!)]\).
This statement does not require unit scalar weights or
unit gaps at the head clocks. The possible \(p=131\)
collision is retained; nothing is inferred by dropping it.

## A modular certificate covering all scales and all body shapes

The prime \(57649\) is different from 131.
Its quartic-residue subgroup \(G\) of order 14412
contains every one of \(-1,2,3,5,7,11,131\).
Therefore all normalized body ratios (dividing by \(z\))
and all their mutual differences reduce into \(G\).
The two known body ratios are \(1,2\). Include the
origin as an extra pin solely for these gap tests.

Every remaining normalized body ratio must be among
the 896 common neighbours of \(0,1,2\) under this
finite gap relation. Enumerate the four-cliques in
that set using forward bitset intersections. There
are exactly 7,815,318. With the six normalized roots
\(\rho\), form the monic polynomial
\(\prod(X-\rho)=\sum b_i X^i\). The two exact degree
six conditions in the scale \(z\) are
\[
 \sum_i b_i z^{6-i} I(X^{i+1}Y^3)=0,\qquad
 \sum_i b_i z^{6-i} I(X^{i+2}Y^3)=0.
\]
They are the two weighted nodal tests, not mere
fitting of guessed quadrature weights.
An exact polynomial gcd on every clique has degree
zero for 7,815,190 cliques and degree one for 128.
Testing every actual common root leaves 28 scales in
\(G\). For each retained body, try every choice of the
two among its four noncopy ratios occupying \(c,d\).
None of the 168 choices satisfies (*). Ordering
within either pair does not change this necessary
condition. No search over heads or over rational
height is required, and no physical residue degenerate
case has been skipped at this prime.

The Python replay independently counts all 7,815,318
cliques, validates both offset moments on every retained
body, and checks the original **uncanceled** slope
formula on all 168 choices. Its required denominators
are nonzero on all of these actual finite branches.
The exact modular C++ gcd census handles every body
shape before that second replay.

## Reproduce and scope of the native pieces

Run \(\mathtt{g++\ -O3\ -std=c++17\ quartic\mbox{-}gap\mbox{-}census.cpp\
-o\ quartic\mbox{-}gap\mbox{-}census}\), then the binary.
The full retained body log is included. Independently run
\(\mathtt{python3\ -B\ quartic\mbox{-}independent.py}\).

The core-only \(\mathtt{DIRK12CopyRatioTwoCore}\) checks
the exact Lobatto orthogonality, Hankel determinant,
integer Bézout identity, subgroup memberships, and
prime trial divisors on 4.34.1, 4.35.0, 4.36.0, and
4.37.0-rc1. The general factorization
\(\mathtt{DIRK12MixedHankelCancellation}\) is separately
verified on Lean/Mathlib 4.36.0 with a typed import and
standard axiom audit. The complete finite clique census
and the reduction from actual chronology to its hypotheses
are exact arithmetic and mathematical proof, not asserted
as an end-to-end Lean theorem.
