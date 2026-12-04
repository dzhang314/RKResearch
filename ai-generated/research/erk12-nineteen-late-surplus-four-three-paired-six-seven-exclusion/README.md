# A repeated abscissa at stages six and seven is impossible

**Theorem.** In the real 19-stage ordinary ERK12 aligned, late-surplus,
full-spread, one-escape four/three chart, the original abscissae satisfy
\(c_6\ne c_7\). Both possible locations of the doubled fixed failure and
both stationary and nonstationary backward defects are covered. This
excludes the whole previously finite equal-clock chart, **not** the
remaining distinct-clock chart or all 19-stage methods.

The two sides of the argument come from opposite ends of the tableau.
Explicitness requires the four primitive values at the ninth row to be
multiples of the input values at the eighth. Independently, the
Lobatto quadrature residues determine the fifth forward model clock and
the last new reverse clock from the other four forward clocks. The same
eighth and ninth abscissae must meet both requirements. We prove there
are no such abscissae.

## Three necessary equations for the eighth clock

Use the [four actual prefix inputs](../erk12-nineteen-late-surplus-four-three-paired-first-donor/README.md)
and the common polynomial clearing in the
[finite-ratio proof](../erk12-nineteen-late-surplus-four-three-paired-finite-ratios/README.md).
Write \(s=c_3,\ S=c_6/s,\ y=c_8/s,\ X=c_9/s\).
For a repeated 6,7 pair, either \(a=2,\ b=S,\ s=\beta/S\), or
\(a=S,\ b=2,\ s=\beta/2\), where \(b=\beta/s\) is the doubled
clock. The other fixed failure is \(\epsilon\). The stage roles give
four distinct forward model clocks \(s,sa,sy,sX\). In particular
the ninth site is a new model, not the honest failure.

Let \(F=Y_3\) be the fourth primitive polynomial and
\(K_{ij}=Z_iY_j-Z_jY_i\) the published line-membership minors,
using the same common scalings on all four \(Y_i\).
At every admissible \((S,y,X)\),
\[
                  F=K_{01}=K_{02}=0 .                             \tag{1}
\]
For a fourth equation, apply the
[last-two-clock reconstruction](../erk12-nineteen-late-surplus-four-three-last-two-clock-reconstruction/README.md)
with the hull \(J_4(U)=(U-s)(U-sa)(U-sy)(U-sX)\). Take the
quadratic resultant of its cleared interpolant and the reverse
fifth-clock quadratic. Denote it by \(C(S,y,X)\), after the
common nonzero clearing of \(s\)-denominators. Every candidate
also has \(C=0\). Its degrees in \(X,y\) are at most four each.

Form the following three homogeneous resultants in \(X\), treating
the first two input degrees as \(3,3\) and the last as \(3,4\):
\[
 \operatorname{Res}(F,K_{01}),\qquad
 \operatorname{Res}(F,K_{02}),\qquad
 \operatorname{Res}(F,C).                                         \tag{2}
\]
Remove the explicit factors detailed below and call the resulting
polynomials in \((S,y)\) \(U,V,M\), respectively. They have
\(y\)-degrees \(10,10,8\). An admissible eighth clock is a common
zero of all three. It suffices to show that the two univariate
polynomials
\[
        D_{\rm old}\coloneqq\operatorname{Res}_y(U,V),\qquad
        D_{\rm mixed}\coloneqq\operatorname{Res}_y(U,M)             \tag{3}
\]
have no common root at an admissible \(S\).

**Exactly what was divided out.** Use \(P_*(X)=S^3\rho(\beta X/S)\)
or \(P_*(X)=\rho(\beta X/2)\) in the two placements, respectively;
\(W=P_*(1),\ p_a=P_*(a),\ T=3S^2-15S+20\). The affine and cubic
interpolants in (1) use \(P=P_*/W\). For the regular collision
polynomial \(Q\) use \([B_*(y)p_b-P_*(y)B_*(b)]/(y-b)\) divided
by \(d_Q\). The entries below are ordered as double-6/7, double-4/5:

| quantity divided | double-6/7 | double-4/5 |
|---|---|---|
| common divisor of the four cleared \(Y_i\) | \(S^4(S-1)(S-2)p_a\) | \((S-1)^2(S-2)p_a\) |
| \(d_Q\) | \(S^3\) | \(S-1\) |
| common factor of the first two expressions of (2) | \(P_*(y)^2Q\, S^6W^2p_a^2T^3\) | \(P_*(y)^2Q\,p_a^2\) |
| factor of the third expression of (2) | \(P_*(y)^4 S^{12}W^4p_a^4\) | \(P_*(y)^4p_a^4\) |

All divisions in this table are checked *in characteristic zero*.
No generic-content or modular factor is discarded. The physical
roles give \(S\notin\{0,1,2\}\) and \(W,p_a,P_*(y)\ne0\).
The quadratic \(T\) has negative discriminant, and the
[two different early doubled amplitudes](../erk12-nineteen-late-surplus-four-three-paired-finite-clock-patterns/README.md)
give \(Q(y)\ne0\). Thus these factors are harmless even before any
resultant at a special parameter is considered.

## Which roots of the two projections are forced?

The exact characteristic-zero calculation proves that the following
polynomial divides **both** expressions in (3), up to nonzero constants:
\[
  G(S)\coloneqq
   \begin{cases}
       S^{80}W^{40}p_a^8T^8,&\text{double at 6,7},\\
       p_a^8,&\text{double at 4,5}.
   \end{cases}                                                     \tag{4}
\]
These have degrees 240 and 24. Every zero of \(G\) is forbidden.
We account for these roots first, so that reduction modulo a prime
cannot silently replace a nearby admissible algebraic root by a
forbidden one.

Here is the multiplicity argument. If two polynomials in \((S,y)\)
have total multiplicities at least \(m,n\) at \((S_0,y_0)\), their
resultant in \(y\) acquires at least \(mn\) factors \(S-S_0\)
from this point; contributions from distinct \(y_0\)'s add. In
our applications the first polynomial has full \(y\)-degree at
\(S_0\). To see the estimate, put \(z=S-S_0\) and factor that
polynomial over an algebraic closure of the local series field.
For the roots approaching \(y_0\), the sum of
\(\min(1,\operatorname{ord}_z(y_i-y_0))\) is the total multiplicity
of the first polynomial: substitute a generic line \(y=y_0+\lambda z\).
On each of those roots the valuation of the second polynomial is
at least \(n\min(1,\operatorname{ord}_z(y_i-y_0))\). Multiplication
in the resultant gives the assertion. Other roots cannot contribute
a pole since the first leading coefficient is a unit.

The following are lower bounds on total multiplicity for \(U,V,M\):

| parameter | distinct points above each parameter | multiplicities |
|---|---:|---|
| each of the three roots of \(p_a\), either placement | 2 | \(2,2,2\) |
| each of the three roots of \(W\), double-6/7 | 2 | \(5,5,4\) |
| \(S=0\), double-6/7 | 1 (\(y=0\)) | \(10,10,8\) |
| either root of \(T\), double-6/7 | 2 | \(2,2,2\) |

For \(p_a\) or \(W\), the two points are the two other complementary
Lobatto roots in normalized \(y\)-coordinates. At \(T=0\) the
two points are the roots of a separable quadratic, obtained from
the fourth power in \(M(S_0,y)\). The checker tests the requisite
partial derivatives, the distinctness of the parameter loci and
the full leading coefficient over the actual Lobatto splitting
field, not at numerical approximations. This proves (4).

## No remaining common root, including one escaping to infinity

For a valid reduction argument we also need the actual degree of
at least one projection not to drop modulo the chosen prime.
In the double-6/7 placement \(U(S,Sz)\) and \(M(S,Sz)\) have
\(S\)-degrees at most 37 and 40. Changing variables in the
resultant introduces \(S^{10\cdot8}\), giving
\[
                 \deg D_{\rm mixed}\le 8(37)+10(40)-80=616.
\]
In the double-4/5 placement the direct \(S\)-degree budget is
\(8(12)+10(16)=256\). Reverse the coefficient polynomials in \(S\)
with caps 12,16. At \(1/S=0\), the reversed pair has two distinct
common \(y\)'s with multiplicities at least \(2,4\), again verified
by characteristic-zero derivatives at a separable quadratic.
These contribute at least \(2\cdot2\cdot4=16\) at infinity;
hence \(\deg D_{\rm mixed}\le240\).

Now reduce the exact \(U,V,M\) at a splitting prime over 653:

| placement | \(\deg\overline D_{\rm old}\) | \(\deg\overline D_{\rm mixed}\) | \(\gcd\) up to a unit |
|---|---:|---:|---|
| double-6/7 | 662 | 616 | \(\overline G\), degree 240 |
| double-4/5 | 228 | 240 | \(\overline G\), degree 24 |

The mixed degree meets its proven upper bound. Normalize \(G\)
to monic; its leading coefficient survives the reduction, so
polynomial division by it takes place over the local coefficient
ring. The two quotient polynomials are relatively prime after
reduction, with the mixed quotient still having its full degree.
Thus their homogeneous resultant is nonzero already in
characteristic zero (no common point at infinity can invalidate
the test). Every common zero of (3) is consequently accounted for
by (4), and none is admissible. This proves the theorem.

The self-contained checker uses Python with python-flint and exact
rational polynomial operations in the degree-eight Lobatto splitting
field. The four Galois orbits of ordered pairs are the central root
followed by a noncentral root, the reverse ordering, a reflected
noncentral pair, and a noncentral pair of different magnitudes.
These cover all twenty ordered pairs; the two placements are
checked separately in every orbit. This is an exact mathematical
exclusion with a replay, not a new Lean-native endpoint or an
unrestricted real stage bound.
