# Two clocks suffice to parameterize the entire coprime nineteen-stage clock vector up to finite choice

**Theorem.** In the real nineteen-stage late-surplus full-spread
one-adjoint-escape \((2,3)\) ERK12 chart, suppose the affine
marker \(Q\) is coprime to the fixed polynomial \(F=XD_5\).
For each prescribed pair \((c_2,c_{12})\) there are only finitely
many possible **full physical stage-clock vectors**
\((c_1,\ldots,c_{19})\) of an actual tableau. Every other clock
is algebraic over \(\mathbb Q(c_2,c_{12})\). Equivalently the
real semialgebraic set of possible clock vectors in this chart
has dimension at most two. This does **not** assert that either
parameter is genuinely free or that the other entries of the
tableau have been determined.

The substantive point is that the four remaining measured labels
cannot move continuously once the earlier clean clocks are fixed,
even when the initial linear minor or the coprimality of a fitted
quartic pencil fails. In the usual pencil there are at most six
choices of reverse half; in the remaining pencil there are at most
eight possible quartic *root sets*. All counts include possible
nonterminal clean stages on ordinary fixed quadrature nodes.

## 1. Interpolate the unknown four roots at the fixed proper nodes

By the [finite eleventh clock](../erk12-late-surplus-two-three-finite-eleventh/README.md),
the whole string \(c_3,\ldots,c_{11}\) has finitely many real-algebraic
possibilities. By the [physical stage theorem](../erk12-late-surplus-two-three-rigid-final-seven/README.md),
before stage 13 the seven distinct clean clocks are exactly
\(0,c_5,c_7,c_9,c_{10},c_{11},c_{12}\).
Let \(E\) be their monic hull, and \(D\) the unknown monic quartic
with roots \(u,v=2u-1,a,b\); all eleven are distinct. Normalize
\(Q\) to \(Q_*\) as in the [clean-hull Cauchy expression](../erk12-late-surplus-two-three-pooled-reciprocal/README.md#2-compute-the-pools-even-at-a-fixed-root).
Its nonzero slope and unique root are already given by \(c_3,z,r,x\).
With \(H=ED\), the nonterminal ordinary row is
\[
             \frac L F+\frac{T_*Q_*^2}{F E D},
             \qquad F\mid L E D+T_*Q_*^2 .
\]
Here \(T_*\ne0\) has degree at most two: an identically zero
coupling would be pooled neutrality, already excluded. The
root at zero belongs to \(E\), and \(Q_*(0)\ne0\), so \(T_*(0)=0\).
There are five proper fixed nodes, the roots of the monic
\(J=D_5/132\). They are distinct and nonzero, and \(L(f)\ne0\)
at every one because \(L/F\) has the nonzero fixed ordinary
mass there. Any proper fixed node already in \(E\) is a second
root of \(T_*\). Hence at most one proper fixed node is early.

If such a fixed node \(f\) **is** early, then \(T_*=kX(X-f)\).
At each of the other four proper nodes \(j\) one has
\[
          D(j)=k\,[-j(j-f)Q_*(j)^2/(L(j)E(j))].
\]
The four bracketed values are nonzero. Thus \(D=D_0+kD_1\),
where \(D_0\) is the monic hull of those four nodes and \(D_1\)
is the unique interpolant of degree at most three of the four
displayed values. In particular \(D_1\ne0\) and
\(\gcd(D_0,D_1)=1\). This does not use a chosen Cauchy minor.

If **no** proper fixed node is early, write
\(T_*(X)=X(\ell+mX)\). Let \(P\) be the unique polynomial of
degree at most four interpolating the five nonzero values
\[
                     P(j)=-j Q_*(j)^2/(L(j)E(j)).
\]
Let \(P_2\) be the interpolant of \(jP(j)\) there. Writing
\(p_4=[X^4]P\), one has exactly \(P_2=XP-p_4J\), by monicity
and the five evaluations. The full polynomial \(D=\ell P+mP_2\)
is now determined by linear interpolation.

If \(p_4\ne0\), then
\(\gcd(P,P_2)=\gcd(P,J)=1\), by \(P(j)\ne0\) at each root of
\(J\). Both basis directions are independent. Normalizing the
leading coefficient of \(D\) to one yields an affine pencil
\(D_0+kD_1\) with \(D_0\) monic quartic and \(D_1\ne0\) of
degree at most three; these remain coprime. These interpolations
may be taken over the algebraic extension adjoining the fixed
nodes; in fact their Galois-invariant data already give the
same coefficients over the field of the early quantitative data.

## 2. The physical half and double fix any coprime affine pencil

For either coprime pencil, evaluating at \(u\) and \(2u-1\)
eliminates its one free parameter. The necessary polynomial is
\[
           \frac{D_0(X)D_1(2X-1)-D_1(X)D_0(2X-1)}{X-1}.
\]
If \(d=\deg D_1\le3\), its numerator has leading coefficient
\((2^d-16)\operatorname{lc}(D_1)\ne0\), so the true degree after
division is \(3+d\le6\). Here \(u\ne1\), as half and double
are different. At any actual \(u\), \(D_1(u)\ne0\) by coprimality,
so \(k=-D_0(u)/D_1(u)\) and all four roots are algebraic over the
early field. There are at most six possible \(u\)'s; for each,
the two other roots give at most two orderings of \(a,b\).

## 3. The common-factor pencil is also finite, for a different reason

It remains to consider no early proper fixed node and \(p_4=0\).
Then \(P_2=XP\). The required monic quartic forces
\(\deg P=3,\ m\ne0\), and
\[
      D(X)=P(X)(\ell+mX)=mP(X)(X-\beta),\qquad
      T_*(X)=mX(X-\beta).
\]
Here \(\beta=-\ell/m\) is not a root of \(P\), by the distinct
physical clean labels. A half and double both in the fixed
cubic could leave \(\beta\) undetermined if one tested only
the doubling equation. The ordinary *score* prevents this.

If \(\beta\) is a proper fixed node, there are at most five
choices. Otherwise \(F(\beta)\ne0\): the forward origin is
already in \(E\). Since \(T_*(\beta)=0\), the ordinary
nonterminal Cauchy row has **zero** residue at \(\beta\).
All three \(u,a,b\) have a nonzero pooled ordinary \(B\)-value
equal to their measured physical value, by the
[actual pooled-score theorem](../erk12-late-surplus-two-three-pooled-reciprocal/README.md#2-compute-the-pools-even-at-a-fixed-root).
Thus the loose root \(\beta\) must be \(v\), in which case
\(u\) is a root of the known cubic \(P\) and
\(\beta=2u-1\) has at most three choices. There are at most
eight possible quartic root sets in all. On any real four-point
root set the directed relation \(u\mapsto2u-1\) with \(u\ne1\)
has at most three edges: it is injective and has no nontrivial
finite cycle. Including the two orders of the other two roots
gives at most 48 ordered measured quadruples in this exceptional
case. The exact bound rather than its sharpness is what matters.

Finally the first reverse defect is nonzero on physical 18.
It is clock-local, kills each status indicator separately
and has zero sum on the clean status there. It vanishes at
the pinned terminal. Hence \(c_{18}\) must be the same as
the clock of some other physical row **among stages 1–17**;
it cannot introduce another free abscissa. Stage 19 is fixed
at one. This proves the asserted all-physical-clock conclusion.
The dimension statement uses finite fibres of the indicated
coordinate projection on this finite semialgebraic chart.
No bound on the dimension of the coefficient matrix is inferred.

The replay checks the two interpolation forms, the exceptional
common factor and vanishing ordinary residue, and every possible
true pencil degree by polynomial identities. Its test pencils
are demonstration polynomials, not Runge--Kutta methods. This
is a scoped written proof with replay, not a new unrestricted
minimum or Lean declaration.
