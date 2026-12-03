# A finitely exceptional positive-characteristic extension of the literal midpoint jump

Fix \(q\in\{6,7,8,9,10\}\), \(n=q-1\). Define the rational
nonzero number \(\Delta_q\) as in Section 1 below. Let \(K\) be a
field of positive characteristic \(p>2q\) not dividing the
numerator of \(\Delta_q\) in lowest terms. If an original
strict ERK tableau over \(K\) has actual ordinary order \(2q\)
and its last original living stage \(t\) has \(e_t\in E_q\),
then
\[
                    \dim F_q\ge\dim F_{q-1}+2 .
\]
In particular the result holds in characteristics \(43,1237,1033,
3529,523\) for \(q=6,7,8,9,10\), respectively. The excluded primes
are a finite explicitly specified arithmetic set; membership in
that set does not assert the existence of a tableau. There is no
claim here about a global stage count, rings with zero divisors,
or the separate characteristic-zero width-\(3q\) census.

## 1. Exact finite characteristic gates

Put \(R=\mathbb Z[1/(2q)!]\) and let \(D\in R[X]\) be the monic
form of \(L_q'\), with \(L_q\) the ordinary shifted Legendre
polynomial normalized at 1. Its unscaled leading coefficient
\(q\binom{2q}{q}\) divides \((2q)!\) because the quotient is
\(q!^2/q\), an integer. Define the polynomial \(O_Y\) by
\[
                  D(X)-D(Y)=(X-Y)O_Y(X).
\]
At a root \(Y=\gamma\), \(O_\gamma(X)=D(X)/(X-\gamma)\).
Let \(J\) be the polynomial primitive anchored at zero, and put
\[
 V(X,Y)=J_X[X O_Y(X)](X),\qquad
 W(Y)=J_X[X(1-X)O_Y(X)^2](1).
\]
All their coefficients lie in \(R\): the largest degree
before an integral is at most \(2q-1\).
Let \(B=R[Y]/(D(Y))\) and \(A=R[X,Y]/(D(X),D(Y))\);
they are free of ranks \(n,n^2\), respectively.
Write \(N_B,N_A\) for determinants of multiplication on these
free modules, with their monomial bases. Define
\[
                   \Delta_q=N_A(V) N_B(V(1,Y)) N_B(W(Y)).
\]
This definition uses only finite rational matrix arithmetic.

For \(p>2q\) the model polynomial retains its degree. Its values
at 0 and 1 are nonzero, as the unscaled values are
\((-1)^{q-1}q(q+1)\) and \(q(q+1)\). Its roots are simple
over the algebraic closure: a root of multiplicity \(m\ge2\)
away from 0 and 1 would make the lowest coefficient in the
Jacobi equation come only from \(X(1-X)D''\), with nonzero factor
\(\gamma(1-\gamma)m(m-1)\) since \(m\le n<p\).
After splitting \(D\), the two free algebras become products
over roots and over pairs of roots. Their determinants are
the products of all corresponding scalar samples. Thus
\(\Delta_q\ne0\) in \(K\) pays every matrix entry of the
anchored integral, every omitted-cardinal primitive at 1,
and every interior Lobatto mass test. Rescaling \(D\) or
normalizing cardinal values uses only nonzero constants.

The pinned earlier split-prime replay verifies the first two
products at the displayed five witness primes. The new
standalone replay verifies the third, using unscaled \(L_q'\);
all scaling factors are nonzero. Thus \(\Delta_q\ne0\) over
\(R\) and the exception set really is finite.

## 2. Why the written forward proof transfers

The ordinary scalar moments are through degree \(2q-1\);
all divisions in those moments remain legitimate. The
anchored degree-\(q\) moment matrix on \(XP_{q-1}\) has
entries \(1/(i+j+2)\), \(0\le i,j<q\). Its Cauchy determinant
is nonzero in this characteristic: the factors in its
numerator are the differences of indices and the denominators
are the displayed integers at most \(2q\). This gives the
same scalar separation and true rank count, without a
positive integral.

In the physical-last, one-head setting, the original order
again pays the literal unit clock and makes the entire genuine
\(F_{q-1}\) and its clock spread zero there. A polynomial
part of the literal axis is anchored of degree at most \(q\),
with constant terminal moments \(b_t\), and equals 1 at the
unit. The candidate \(XL_q'\) has all these anchored scalar
moments equal to 1, by formal integration by parts and the
ordinary Legendre orthogonality. This polynomial identity over
\(R\) reduces at \(p>2q\). Cauchy uniqueness therefore gives
the scalar part \(b_t XL_q'\) and \(b_t=1/[q(q+1)]\), earning
the same normalized marker. This argument does not reduce an
inequality from the reals.

In the zero-numerator branch the genuine invariant core
contributes only vanishing ordinary pooled readings away
from the fixed grid, just as before. On the fixed grid the
nonzero tests \(W(\gamma)\) pay all interior models (the
tested polynomial vanishes on the other nodes). The
strict actual read/advance rules, degree bounds, free and
completed coordinates, and reveal count are unchanged.
In the nonzero-numerator branch, the actual coprime numerator
and its free common-node axes are unchanged, including the
terminal primitive test furnished by \(N_B(V(1,Y))\).

For clarity no use of real signs or unrestricted
characteristic-zero differentiation remains in the scalar
model comparisons:

* The inverse integral and the rank-one commutator compare
  polynomials of degree at most \(n+1\), with only the paid
  small integer denominators. The full-support \(P_1,P_2\)
  virtual spaces, one-free rooms, and missing-support \(P_1\)
  use only their stated root counts. When the zero-read
  computation forces a monomial Euler eigenvector, all
  occupied exponents and the shifted least derivative
  exponent plus two are below \(p\).
* The \(u_*/z\) full-support branch uses its polynomial
  equation on \((1-X)^2R\) with degree at most five, so the
  positive multiplicity of the root at 1 is not zero in
  the coefficient field. The one-free degree-zero/one
  proof can instead use the two Cauchy poles in the
  separately sealed companion, with only scalar factors
  \(2,3\), nonzero in this characteristic.
* The consecutive full profiles use the purely algebraic
  residue proof in that companion. Its extra coefficient
  ratios use \(n,n-1,n+2,n+3,2n+1,2\), products of integers
  at most \(2q\). In the last-opening fixed switch for the
  exceptional monomial \(X\), the two incompatible candidate
  labels differ by \((n+2)/(2(n+1)(2n+1))\), nonzero here.
  All other last-switch poles have nonzero residues of
  degree at most two. The consecutive-opening Cauchy
  comparison uses the same nonzero factors and nonzero
  root differences.
* The normalized output is a genuine primitive plus a pure
  correction even without a characteristic-zero premise:
  the reviewed \(\texttt{primitive\_defect\_paid}\) and
  \(\texttt{mat\_zeroSpace}\) use only units already paid by
  the given order. Large formal head degree never requires
  differentiating the head. The high-head cases are resolved
  only at the residual degrees 2,1.

Consequently the arbitrary-head forward contradiction
holds over the indicated fields, with the same genuine
one-increment flags and physical last living coordinate.

## 3. The rank- and chronology-free ingress

Assume a relative midpoint pure-rank increment at most one.
Crop the original zero-weight suffix through the actual last
living stage, as in the [written rank-jump proof](../erk-written-even-literal-midpoint-rank-jump/README.md).
The exact rooted spaces restrict on generators, the literal
axis remains literal at the new physical last, and the rank
increment cannot increase by a quotient surjection.
The cropped native polynomial separation uses only paid
order, or the Cauchy argument in Section 2.

We do not invoke the characteristic-zero flat-head theorem.
The reviewed \(\texttt{clock\_invariant\_outgoing\_paid}\)
works at any field with adequate ordinary order. At grade
\(j=q-1\), if its actual pure space were \(C\)-invariant,
it would force a gain \(\lfloor q/2\rfloor\ge3\).
This contradicts the retained one-increment ceiling.
Hence the genuine grade-\(q\) pure space, which contains
the previous space and its clock image, equals their
single-increment sum. The any-field linear algebra
\(\texttt{single\_head}\) produces the invariant core
and both independent marked flags. All hypotheses of
Section 2 now hold on the exact cropped original tableau,
a contradiction.
