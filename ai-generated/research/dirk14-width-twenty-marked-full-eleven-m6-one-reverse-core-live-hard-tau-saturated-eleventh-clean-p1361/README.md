# Held p1361 projective test for the saturated hard M6 eleventh-clean fit

**Scope.** This tests only the original real width-twenty \(M_6\)-double
\((13,15,17,18,19,20)\), one reverse-core live-pool, visible cubic,
full-fourth, grade-eight-anchored hard three-weight scope of the
[eleventh-clean finite fit](../dirk14-width-twenty-marked-full-eleven-m6-one-reverse-core-live-hard-tau-saturated-eleventh-clean-finite-fit/README.md),
with saturated \(z=3\), \(i_r=11\), and five preceding off-core dirty raws.
The parent fit is valid with eight distinct nonpure donor clocks or the
one endpoint repeat it retains. The numerical clean \(r\) is a proper
root of \(D=L_7'/56\). The exact fit uses *all five other proper roots*,
and its five samples and two projective determinant predicates depend
only on \(r\), not on which of the other roots is \(\tau\).
No assertion about \(i_r=12,13\) or an unrestricted bound is part of
this check.

## 1. Fixed prime, transport, and no lost infinity

Use \(p=1361\) and the six residues \(228,425,610,752,937,1134\) in
line 1 of the pinned [fixed-root replay](../dirk14-m4-zero-pool-clean-chronology/replay.log). The checker verifies primality, the six distinct roots as an
exact factorization of \(64D\) modulo \(p\), nonzero leading coefficient,
and the absence of residues \(0,1\). The affine expression is
\[
 64D(X)=429(2X-1)^6-495(2X-1)^4+135(2X-1)^2-5 .
\]
All denominators in the proof below are units at this prime. Simple
splitting gives six unique \(p\)-adic root lifts; the fixed splitting
field has a place embedding into \(\mathbb Q_p\).
Moreover \(D\) is irreducible by the centered reciprocal
\(-5u^6+135u^4-495u^2+429\), Eisenstein at \(3\).
Its splitting-field automorphisms are therefore transitive on the six
roots. For any fixed real tableau and its actual algebraic numerical
\(r\), and any designated split residue \(\rho\), pull back a place under
a splitting-field automorphism sending this \(r\) to the root with
residue \(\rho\). This changes only the choice of place on the fixed
number field. It never changes the actual tableau, clocks, or physical
order. The other five proper roots are still the whole complementary
set. Since the exact fit holds at all five, either choice of four-node
subsets in a fixed residue ordering may be tested. The polynomials
\(J,K_r,J_2,J_3\) used here have the same rational formulas under
this place, with their actual rational integration denominators
units at the chosen prime.

The exact projective direction \([a:b]\) of the parent need not be
rational or integral. It is algebraic as a projective point over the
fixed splitting field: if \(b\ne0\), the ratio \(a/b\) is a root of a
nonzero dehomogenized parent cubic; otherwise the direction is
\([1:0]\). Extend the chosen place to that finite algebraic field and
scale the two coordinates so their minimum valuation is zero.
Both residues are then defined, not both zero, in an algebraic residue
extension. The determinant entries below are integral, so an exact
fit reduces to a **common projective zero**, including the point
\([1:0]\). The check does not saturate any sample denominator or remove
any factor on the grounds that a nonzero characteristic-zero quantity
ought to reduce to a unit. In particular all common residue points are
retained, even when some reduced \(s_i\) vanishes.

## 2. The two exact cubic calculations

Put \(D_s=64D\), and \(q_r(X)=D_s(X)/(X-r)\). Divide monically,
multiply back exactly, and form \(I_r(Y)=\int_0^Y Xq_r(X)\,dX\).
The sample \(m_y=-JK_r(y)/[y(y-r)]\) of the parent, multiplied by the
common nonzero scale \(rD_s'(r)\), becomes
\[
         M_y=-I_r(y)/[y(y-r)] .
\]
This common column rescaling does not change any determinant zero.
Only the denominators \(y,y-r,r\), the integers \(2,\ldots,7\)
(integrating the six coefficients and forming the Jacobi polynomials),
and the fixed common scale are used. They are units by the simple split
factorization and the explicit prime. Independently check each \(I_r(y)\)
by the monomial differences
\[
 \sum_{k=1}^6 [X^k]D_s\sum_{j=0}^{k-1}
                   r^j\,y^{\,k+1-j}/(k+1-j).
\]
Put \(t_y=2y/r-1\), \(u_y=t_y^2-1/5\),
\(v_y=t_y^3-3t_y/7\), and \(s_y=a u_y+b v_y\).
For the five complementary residues in increasing residue order,
use subsets \(\{1,2,3,4\}\) and \(\{1,2,3,5\}\), taking the
four-row determinant with rows \((s_y,ys_y,y^2s_y,M_y)\).
These are homogeneous of degree three, and their affine versions for
\(b=1\) are built by the four last-column cofactors (the other
minor is a three-node Vandermonde times three affine forms).
An independent numeric Gaussian determinant check at
\([0:1],[1:1],[2:1],[3:1]\) verifies all affine coefficients exactly,
by the degree bound and four distinct evaluation points.
The same independent determinant at \([1:0]\) checks the
top homogeneous coefficient.

For the affine chart, compute the monic gcd over \(\mathbb F_{1361}[a]\)
and verify the two quotient multiply-backs and a Bézout identity
(the both-zero case is explicitly retained).
A unit gcd excludes common **geometric** affine roots, not just roots
in the ground residue field. For infinity separately require at least
one of the two evaluations at \([1:0]\) nonzero.
No full leading-degree condition is assumed: a degree drop can only
be used together with the independent infinity test, and if both
cubics lose their top coefficient, infinity remains open.
Any nonunit affine gcd or surviving infinity is retained for that
residue role.

## 3. One bounded replay, readout only after execution

The fixed selector is a single standard-library run at \(1361\),
with at most six residue roles, two degree-at-most-three gcd inputs
per role, and no adaptive prime, role discovery, or guard-factor
removal. The six root values are input and are verified, not searched
over. All polynomials in the sole JSON receipt use ascending powers;
the cubics are padded through degree three.
If **any one** residue role has unit affine gcd and no common infinity,
the compatible-place proof above excludes all numerical \(r\) in
this precise original \(i_r=11\) scope, in **both** the distinct-clock
and one-endpoint-repeat branches: both imply the identical five-sample
fit at fixed numerical \(r\). If none does, this check
does not exclude an actual role. The two separate flags are
included even on retained roles.

~~~sh
sha256sum -c SHA256SUMS
python3 -B check.py
~~~

This is a held exact checker. No output or exclusion by this new test
is asserted without its verified one-time receipt.
