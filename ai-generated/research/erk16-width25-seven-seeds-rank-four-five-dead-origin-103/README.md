# Seven seed labels: eight output pools and five distinct contrasts at 103

Let an original strictly explicit 25-stage tableau of ordinary order
sixteen have \(f_7=7,\ f_8=10\) in rooted grade (size minus one), exactly
seven numerical reflected seed labels, original blind rank four, five
distinct numerical true contrasts, and an extra dead physical origin
(\(d_o=b_o=0\)). **In characteristic \(103\) this chart is impossible**,
including when all five forward contrast clocks are nonzero. There is no
assumption about the numerical clock one off the origin. This is not a
width floor or a claim over the other paid characteristics. The
characteristic-zero good-place argument, requiring a separate infinity
check, is not part of this packet.

## 1. The original support and the two marked roots

Write \(c=A\mathbf 1,\ y=1-c,\ d=2A^{\mathsf T}(yb)-y^2b\).
The [full-eighth census](../erk16-width25-full-eighth-lower-middle-census/README.md)
gives \(f_5=5,f_6=6\), the full original \(E_8\) band, the
actual quartic/tertiary pair \((Q,P)\), \(Q\ne0\), and the
genuine contrast \(V=ybQ(y)-dP(y)\). The physical budget is
\(14+4+5+1_{\rm origin}+1_{\rm terminal}=25\).
There are therefore exactly fourteen physical seed rows, exactly five
distinct physical contrasts, and no other row contributing to \(yb\)
outside seed and contrast. In particular a live zero-seed row on
which \(Q\) happened to vanish cannot be inserted into the budget.

Let \(s\) count the seven seed labels where \(Q\ne0\). The
[original clock-span rank](../erk16-width25-seven-seeds-seventh-seven-blind-outside/README.md)
is eight with seed restriction rank \(\min(5,s)\) and seed kernel
contained in the blind carrier of dimension four; thus \(s\ge4\).
On a seed fibre the signed \(d\)-pool vanishes, so its
pointwise fit gives \(Q(z)\sum_{\rm seed,\ y_i=z}y_ib_i=0\).
Each contrast clock is a nonzero \(yb\)-pool: there is a unique
off-seed contributor there with \(Q(z)\ne0\), for which the
possible seed contribution sums to zero. The at least eight
paid nonzero \(yb\)-pools must then be exactly the five
contrasts and three seed-only pools. The latter are distinct
roots of \(Q\). No labelled stage is merged, including any
stages in the seed fibres.

Let \(\Psi\) be the monic degree-eight hull of the eight pools.
The ordinary \(yb\)-moments through degree fourteen make it
orthogonal through degree six for weight \(Y\) on \([0,1]\).
Let \(J_n\) be the monic degree-\(n\) Jacobi polynomial for that
weight. The paid Cauchy Gram, or the Rodrigues triangular basis
above grade six, gives
\[
                             \Psi=J_8+uJ_7.
\]
The replay constructs these polynomials by differentiating
\(Y^{n+1}(1-Y)^n\) exactly \(n\) times, dividing by \(Y\), and
normalizing to monic. It checks the rational orthogonality and
coefficientwise reduction at \(103\).

Write \(a,b\) for the last and the earlier of the last two true
contrasts in **physical** chronology; no order on their numerical
values is used. They are distinct nonzero roots of \(\Psi\).
The [actual grade-eight reverse identity](../erk16-paid-physical-weak-ingress/README.md)
gives the two paid primitives at \(a\) and the prior read at \(b\)
with the actual mask \(Y-a\):
\[
       I_{0,a}(YQ)=I_{0,a}(Y^2Q)=I_{0,b}(Y(Y-a)Q)=0.
\]
The three seed-only roots are roots of
\(\Psi/((Y-a)(Y-b))\), so its gcd with \(Q\) has degree at least three.

## 2. A specialization-safe finite scalar statement

Put \(J=J_8,\ B=J_7\). Here is the slightly stronger scalar
statement checked directly at \(103\). Let \(a,b\) be any two
roots of \(\Psi=J+uB\), including marked collisions when their
multiplicity permits the division by \((Y-a)(Y-b)\).
Assume \(Q=q_2S_2+q_3S_3+q_4S_4\ne0\) and
\(\sum_{j=2}^4 q_jU_j(a,b)=0\), where
\[
\begin{array}{ll}
S_2=Y^2-\frac65aY+\frac3{10}a^2, &
U_2=\frac b5-\frac{3a}{20},\\
S_3=Y^3-\frac65a^2Y+\frac25a^3, &
U_3=\frac{b^2}6+\frac{2ab}{15}-\frac{a^2}5,\\
S_4=Y^4-\frac87a^3Y+\frac37a^4, &
U_4=\frac{b^3}7+\frac{5ab^2}{42}+\frac{2a^2b}{21}-\frac{3a^3}{14}.
\end{array}
\]
Then \(Q\) does not share a degree-three divisor with the divided
hull. The original first two primitives give these integral basis
equations by division by the nonzero powers of actual \(a\) and
elimination of its constant and linear coefficients. The earlier
primitive on \(S_j\) is \(b^2(b-a)^2U_j\); the replay checks the
identities. This exact removal precedes specialization.

The replay verifies \(J,B\) coprime, so \(B(a)\ne0\) at any root
of \(\Psi\). Also \(B(0)\ne0\) and
\(B(0)J'(0)-J(0)B'(0)\ne0\), so \(\Psi\) cannot have a double
zero at \(0\). Since \(U_2,U_3\) can both vanish only at \(a=b=0\)
(substitute \(b=3a/4\)), at least one pivot is nonzero, even in
the allowed specialized cases.

Write
\[
 W(Y)=\frac{B(a)J(Y)-J(a)B(Y)}{Y-a},\qquad
 W(Y)=(Y-b)R(Y)+\nu,\quad \nu=W(b).
\]
These are polynomial identities before specializing, using
monic division in \(Y\). At \(\nu=0\), \(R\) is the required
degree-six divided hull up to the nonzero scalar \(B(a)\).
In each pivot we take the two polynomial homogeneous generators
\(Q_0,Q_1\) of its kernel and put
\(F(T)=\operatorname{Res}_Y(R,Q_0+TQ_1)\).
At a projective fit that shares a cubic with \(R\), the
product over the geometric roots of \(R\), with multiplicities,
makes \(F\) vanish to order at least three at the fit, including
the homogeneous point at infinity. This implication uses neither
squarefreeness nor a root-order comparison.

The replay forms the two fixed \(T\)-resultants of \(F\) against
\(F'\) and \(F''\), with generic degrees \(6,5,4\).
At an infinite triple each of the three polynomials loses its
leading coefficient in the specified degree, so both fixed
Sylvester determinants have a zero extreme column and vanish.
We remove only powers of \(B(a)\) and the chosen nonzero \(U_j\).
Each specialized common \(b\) with \(\nu=0\) forces the fixed
\(b\)-resultants to vanish; a finite common root still suffices at
degree drop. The two projected degrees are \(5264,4900\) and
\(5348,5068\) for the two pivots. Their respective gcd degrees
are \(1750,1880\). For every irreducible factor we work over the
corresponding residue extension, retaining exactly the joint
\(b\)-gcd of \(\nu\) and both actual forms away from the pivot.
Only four and seven fibres remain, respectively, all linear in \(b\).

Finally, in each such fibre remove the universal divisor
\(D=\gcd(R,Q_0,Q_1)\) from all three polynomials. The required
remaining gcd degree is at least \(k=3-\deg D>0\).
After making the remaining \(R\) monic, interpolate its univariate
resultant against \(Q_0+TQ_1\) at \(\deg R+1\) distinct scalars.
Monicity makes these evaluations uniform even when the fit degree
drops at an interpolation point. The gcd with its derivatives
through order \(k-1\) is one in every fibre, and the remaining
\(R,Q_1\) gcd for the infinite point has degree below \(k\).
This excludes every geometric solution, not just prime-field
clocks. No zero, unit or collision guard was imposed on the marked
nodes in this arithmetic.

Run with Python and python-flint:

    python3 replay.py
