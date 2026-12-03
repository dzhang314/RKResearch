# Both physical chronologies of the three-seen zero-marker chart are impossible

**Result.** The protected real strict nineteen-stage ordinary ERK12
two/five, zero-marker, two-layer, rank-two \(L_3\),
[three-dirty chart](../erk12-nineteen-protected-two-five-zero-marker-three-dirty-charge/README.md)
cannot have exactly three seen fixed clean head labels before the first
positive score. The
[actual chronology](../erk12-nineteen-protected-two-five-zero-marker-three-dirty-three-seen-timing/README.md)
places the first score at physical 10 and the sole unseen clean mate
and the first later dirty peer at physical 11/12, in either order.
The two independent tests below exclude both orders. They impose no
numerical order on the fixed abscissae and never reduce a free dirty
clock modulo a prime. They do not cover the four-seen case, the
one-dirty chart, or arbitrary real width nineteen.

In this proof, use actual rooted grade (size minus one), reflected
scalar variable \(Y=1-X\), original ordinary row \(b\), actual signed
row \(s\), and the primitive \(J\) from reflected zero.
Write \(x\) for the reflected clock of the first positive score,
\(a\) for the reflected clock of its sole unseen clean mate, and
\(y_1,y_2,y_3\) for the other three distinct later positive reflected
scored clocks. All five are positive interior roots of the same
\[
                 D_5(Y)=132Y^5-330Y^4+300Y^3-120Y^2+20Y-1 .
\]
Write \(\mathcal{Y}=\{a,y_1,y_2,y_3\}\). The unique positive scorer at
each \(y\in\mathcal Y\) is strictly after both positions 11/12 and
has actual \(b_y,s_y\ne0\). Every later dirty peer has \(b=0,\ s\ne0\);
its clock is distinct from all the other later dirty clocks and
from \(\mathcal Y\). The sole unseen clean raw mate at \(a\) has
\(b=0,s\ne0\); the actual terminal has \(Y=0,s=0\).

The genuine weighted row rule is the one in the
[physical cut proof](../erk12-nineteen-protected-two-five-zero-marker-three-dirty-weighted-cuts/README.md):
for \(\rho\in YP_3\) and \(P\in P_3\), the full original row
\(b\rho(Y)+sP(Y)\) is exactly weighted through grade seven.
Its actual advance differs from \(b(J\rho)(Y)\) by \(sQ(Y)\),
\(Q\in P_4\), since both have the same true grade-six weights by
Fubini and \(\operatorname{Ann}E_6=sP_4(Y)\).
A row supported through a stated physical cutoff has its advance
supported strictly before that cutoff. At an omitted zero-score
row with \(s\ne0\), the respective correction polynomial must
vanish there. These are full original-width payments.

## 1. The unseen mate is physical 11, and the first dirty peer is physical 12

Let \(D(Y)\) be the monic hull of the three reflected dirty labels,
and \(\delta\) the reflected clock of the peer at actual 12.
Through physical 11 choose the supported row \(b\rho_0+sD\) by
uniquely interpolating
\[
                         \rho_0(y)=-\frac{s_yD(y)}{b_y}
                             \qquad(y\in\mathcal Y),\qquad
                         \rho_0\in YP_3.
\]
All these four values are nonzero. Dirty peers and terminal are
automatically omitted. Its actual advance has correction
\(\gamma (Y-a)D(Y)\), since all three later dirty peers and
the included mate at 11 have zero advanced reads.
The primitive \(J\rho_0\) therefore has the root \(a\), and with
the double zero at the reflected origin put
\[
               J\rho_0(Y)=Y^2(Y-a)R(Y),\qquad R\in P_2.
\]
Here \(R\ne0\). At the three \(y_j\) the initial and advanced
values give the genuine cubic pencil
\[
      y_j R(y_j)=\gamma\bigl[(3y_j-2a)R(y_j)
                                    +y_j(y_j-a)R'(y_j)\bigr].       \tag{1}
\]
In particular its determinant \(G(\gamma)\) is zero, with
entries \(y_j^k[y_j-\gamma((3+k)y_j-(2+k)a)]\), \(k=0,1,2\).
The replay verifies the cubic leading coefficient is a unit in
each reduced fixed orientation. It also selects a cross product
of two rows of (1) with a component of unit multiplication norm
in the monic cubic quotient. Thus the selected cross product
is nonzero at any actual \(\gamma\) above the tested place, and
the true \(R\) is proportional to it. The original fixed labels
are integral and the leading coefficient is a local unit, so
the actual \(\gamma\) is integral at that place.
All subsequent tests are homogeneous in this choice of \(R\).

Through physical 12, take instead the supported density in \(YP_3\)
with correction \(D/(Y-\delta)\), determined by the values
\[
             \rho_1(y)=\rho_0(y)/(y-\delta),\qquad y\in\mathcal Y.
\]
The terminal, both later dirty peers and the still-omitted scores
are truly canceled. Its advance also misses the included dirty
peer at 12, hence its correction is \(DM\) with \(M\in P_1\).
This requires all three-column triple determinants of
\[
                 \rho_0(y),\qquad y\rho_0(y),\qquad J\rho_1(y),
                              \qquad y\in\mathcal Y,                \tag{2}
\]
to be zero.

To impose (2) without any denominator in \(\delta\), replace
\(\rho_1\) by the \(YP_3\) interpolant whose value at \(y\) is
\(\rho_0(y)\prod_{z\in\mathcal Y\setminus\{y\}}(z-\delta)\).
This has the common nonzero factor
\(\prod_{z\in\mathcal Y}(z-\delta)\) relative to the actual
\(\rho_1\). Then each triple determinant has degree at most two
in \(\delta\), in the exact monic cubic algebra: the coefficient
of \(\delta^3\) of the interpolant is \(-\rho_0\);
by (1) the corresponding primitive column is already in the
affine span of the other two. This degree calculation also holds
over the original characteristic-zero fixed field. Indeed the
cross product satisfies all three rows of (1) modulo its
determinant, so no squarefree or irreducibility assumption is
needed for this calculation.

If all triple determinants vanish at one actual \(\delta\),
every padded degree-two Sylvester determinant of a pair is zero.
The [mate-at-11 replay](mate11.js) uses exact interpolation and
multiplication in the monic cubic quotient. For every fixed
orientation it finds a pair with unit multiplication norm of
that padded determinant. At both split primes it checks that
all twenty orientations have such a pair. The products of
the selected norms are 7 modulo 1373 and 120 modulo 653.
The cubic leading coefficient products are 1363 and 293,
and the chosen cross-component norm products are 1360 and 187.
The numbers concern actual, full Sylvester determinants, not
merely point searches modulo the primes. In particular there
is no assumption that an actual \(\delta\) is integral or even
algebraic at this step.

## 2. The first dirty peer is physical 11, and the unseen mate is physical 12

Let \(D_2(Y)\) be the monic hull of the two dirty peers strictly
after 12. For each \(k=0,1\), there is a genuine supported full
row through this cutoff with correction \(Y^k D_2(Y)\):
interpolate its density in \(YP_3\) by
\[
        \rho_0(y)=-\frac{s_yD_2(y)}{b_y},\qquad
        \rho_1(y)=y\rho_0(y)\qquad(y\in\mathcal Y).
\]
The already included dirty peer at 11 imposes no omission
constraint; the two later dirty peers and all four remaining
scorers are canceled. The two advances are zero at the two
omitted dirty peers and at the included last raw mate at 12.
Each advance correction therefore has form
\((Y-a)D_2(Y)M_k(Y)\), \(M_k\in P_1\). In particular both primitives
vanish at \(a\) by the nonzero ordinary score at \(a\).
Comparing at the other three actual scores gives
\[
  J\rho_k(y)= (y-a)\rho_0(y)M_k(y)
                 \qquad(y=y_1,y_2,y_3),\quad k=0,1.               \tag{3}
\]
The same \(\rho_0\) occurs for both because both original
correction factors are measured against the same actual
\(-s_y/b_y\) and \(D_2\). Neither a particular dirty clock
nor its outflow appears in (3).

Write \(T(Y)=\prod_{y\in\mathcal Y}(Y-y)\) and
\[
           J\rho_0(Y)=Y^2(Y-a)(r_0+r_1Y+r_2Y^2).
\]
This is nonzero; all four original \(\rho_0\)-values are nonzero.
The anchored interpolation for the other genuine density is
\[
                          \rho_1(Y)=Y\rho_0(Y)-5r_2Y T(Y).        \tag{4}
\]
Indeed this removes the degree-five term and preserves the
five prescribed evaluations (zero and \(\mathcal Y\)).
The missing scalar condition \(J\rho_1(a)=0\) now solves
uniquely for \(r_0\) in terms of \(r_1,r_2\):
its \(r_0\) coefficient is
\[
                      \int_0^a (3Y^3-2aY^2)\,dY=a^4/12\ne0 .
\]
Thus \(r_1,r_2\) are a nonzero projective pair. The two three-column
determinants of (3), after this linear substitution, are
homogeneous binary cubics, with columns
\((y-a)\rho_0(y),\ y(y-a)\rho_0(y),\ J\rho_k(y)\).
Use the projective coordinate \((r_1,r_2)=(1,Z)\)
and the padded degree-three Sylvester determinant.
If a genuine solution has \(r_1\ne0\), its \(Z=r_2/r_1\)
would give a common root. If it has \(r_1=0\), both cubic
leading coefficients would vanish (the shared point at
infinity makes the padded first column zero).
The [mate-at-12 replay](mate12.js) shows the padded determinants
are all nonzero, with products 1269 modulo 1373 and
330 modulo 653. The \(a^4/12\) pivot products
are 834 and 643. This covers every projective solution,
without selecting or reducing a free projective coordinate.

## 3. Exact fields and coverage

At both primes the degree-five \(D_5\) has unit leading
coefficient and five distinct nonzero, nonunit split roots.
In a splitting field choose a place above the prime;
the actual fixed clocks are integral there and their
reductions exhaust those five distinct roots. Every ordered
choice of first score and unseen mate is checked.
In Section 1 the evaluation in an extension of the residue
field at the actual integral \(\gamma\) must take every
unit in the reduced cubic quotient to a nonzero value.
In both sections nonzero normalization factors and exact
fixed-clock interpolation denominators are units. The
scripts may list reduced roots in increasing order merely
to enumerate the other three nodes; the zero assertions
do not depend on permutation of those nodes.
A zero original padded determinant or multiplication norm
would reduce to zero. No sign test on coefficients in a
finite field and no modular search for original tableau
solutions is used.

The two actual physical possibilities from the three-seen
chronology exhaust this chart. Run `node mate11.js` and
`node mate12.js` for the independent exact arithmetic leaves.
No Lean check or global bound change is claimed.
