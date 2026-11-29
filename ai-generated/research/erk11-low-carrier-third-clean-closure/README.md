# The inner carrier pair cannot finish before the third active clean clock

**Result.** In the genuinely quadratic, all-active real \(N=5\)
nonhalf Jacobi chart, the carrier pair wholly within the early prefix
cannot finish before the third nonzero clean row. The other earlier
profile/virtual-contact branches were already excluded separately.
No closure of the schedules finishing after that clean row is claimed.

## 1. Physical grade-six consequence, including its alias column

Use the [five-carrier clean schedule](../ERK11-LOW-CARRIER-CLEAN-JACOBI-SCHEDULE.md)
and [two-ended weighted carrier differences](../erk11-nonhalf-low-carrier-two-ended/README.md).
There are five distinct early clean labels \(0,r,s,u,v\) in physical
order, and two later distinct clean labels \(\theta,1\).
All seven have \(Q(c)\ne0\) on this chart. Each of five distinct
carrier labels is a physical pair of opposite weights; four stretch
from prefix to tail, and one lies wholly within the prefix.
The actual grade-five \(f=A(C^2U)-I_2(C)\) is not in
\(\delta K[X]_{\le3}\): if it were, all its clean values would vanish,
forcing the impossible forward \(r,3r/4,\theta\) Jacobi configuration
in the two-ended proof. Its actual pair differences are therefore
nonzero at all five carrier labels, by the four paid \(\delta\) moments
and the five-label Vandermonde.

The correct full grade-six space has dimension eight, not seven,
because of polynomial model ambiguity on the actual numerical space.
The [endpoint Jacobi calculation](../ERK11-ARBITRARY-PREFIX-JACOBI-GATES.md)
supplies its full zero pair with model
\(H(X)=X(R_5-(5/7)R_4)\), hence \(H(C)\) is an actual pure grade-six
vector. Consequently
\[
 F_6=\delta K[X]_{\le4}\ \oplus\ \langle f,Cf,H(C)\rangle.
\]
The five diagonal vectors \(\delta K[X]_{\le4}\) are independent on
the five carrier labels. The two difference directions \(f,Cf\)
are independent there because \(f\) has nonzero differences and the
labels are distinct. The last diagonal vector is independent of
the first five because \(H(1)=2/7\ne0\).
Thus the displayed direct sum has the correct full dimension.
Every grade-six residual has clean values \(a f_i+b c_i f_i+\gamma H(c_i)\);
its carrier differences are the differences of \(f\) multiplied by
the same affine factor \(a+bX\).

## 2. The two physical interpolation tests

Define the nonzero common scalar carrier functional on \(K[X]_{\le5}\)
by
\[
 \mathcal L(P)=\sum_{c\ {\rm carrier\ label}}
              \frac{P(c)}{Q(c) H_C'(c)} .
\]
The entire grade-five clean-supported model space is its kernel.
For the forward inclusion, interpolate \(P(c)/\delta(c)\) on the five
carrier labels. Its degree-four coefficient is a live scalar times
\(\mathcal L(P)\); if this is zero, subtract its degree-at-most-three
interpolant times \(\delta\) from \(P(C)\). The numerical result has
zero carrier values and the **literal value \(P(c_i)\) at each of all
seven physical clean rows**, including \(\theta,1\). Conversely any
carrier-zero \(E_5\) vector has zero \(f\)-coefficient, because no scalar
polynomial or \(\delta K[X]_{\le3}\) direction distinguishes a pair.
The same interpolation then gives \(\mathcal L(P)=0\).
This uses actual numerical prefix rank, not a fitted model.

For \(i=u,v\), let \(B_i\) be the monic hull of the other four
early clean labels, and choose
\[
 P_i(X)=B_i(X)(\mathcal L(X B_i)-X\mathcal L(B_i)).
\]
The possible simultaneous zero \(\mathcal L(B_i)=\mathcal L(XB_i)=0\)
is excluded separately: then \((X-i)B_i\in\ker\mathcal L\) has an
actual clean-supported lift zero on the whole literal prefix, but
nonzero at the distinct late \(\theta\), contradicting injectivity
of \(E_5\) restriction there. Thus both tests genuinely exist.
Their physical lifts \(\widehat P_i\) are supported early only at
their own clean donor, with possibly nonzero entries on the two
later clean rows, and zero on *every* carrier.

Suppose the internal carrier pair finishes before \(u\).
Both \(A\widehat P_i\) vanish at both copies by actual strictness.
So for the genuine pure grade-six residuals
\(h_i=A\widehat P_i-(\int_0^C P_i)\), the two affine difference
factors both vanish at the internal carrier label.
They are dependent modulo \(H\) on clean values, including if either
affine factor is zero. At the three actual clean rows \(r,s,u\) the
two primitive inputs have likewise not yet passed a nonzero clean
donor, hence both actual \(A\)-values are zero. Necessarily
\[
 \det_{x=r,s,u}
       \left[\int_0^x P_u,\ \int_0^x P_v,\ H(x)\right]=0 . \tag{*}
\]
This uses no division by a clean trace, by a nonzero slope, or by an
internal carrier clock. It is a different condition from the
four-early-row clean-only span test without the physical pair.

## 3. Real certificate for every marked order

For computation, the two by two shared-residue systems are those of
the [two-ended packet](../erk11-nonhalf-low-carrier-two-ended/README.md).
On the all-active genuinely quadratic chart their forward matrix is
invertible: the two simple real virtual roots are distinct from all
clean labels, and the two numerator evaluations of the clean Lagrange
rows at them have nonzero Cauchy determinant at distinct \(r,s\).
Thus its adjugate times the forward right side recovers the live
functional direction in `2, up to a common nonzero scalar.
Pseudoremainders modulo \(Q\) are padded to one common \(q_2^4\)
scale across all degree-at-most-five tests, so the actual functional
direction is not changed. The separate linear/contact proofs cover
the two excluded rank/rational-field cases.
For the determinant implementation the common nonendpoint factor
in \(H(x)/x=-(\lambda+5/7)R_4(x)\) is live:
\(\lambda=-5/7\) would make the actual endpoint weight
\((1/42+\lambda/30)/(1+\lambda)\) zero, forbidden.

The exact shared-residue projection to \(r\) on the ordered Jacobi
root cover has degree 1200 and irreducible factor degrees
\(8,8,24,72,768\) (multiplicities \(6,24,2,2,1\)).
The sequential norms mark \(\theta\) in the quartic after
deflating \(r\), \(s\) in the next cubic, and \(u\) in the next
quadratic. \(v\) is then the remaining root from the trace.
The common Jacobi leading scalar \(D=132R_4(r)\) is always
nonzero: \(R_4,R_5\) are coprime and \(r\) solves the pencil.
All reductions live in the finite free triangular algebra
over the base ring with only this polynomial inverted.
The earliest \(t\)-pivot exception \(r=y=3/4\) was already
excluded by its exact nonzero Jacobi cross.

For the largest factor, use the norm of (*) over this same cover.
The **primitive exact rational factor of degree 768** reduces
modulo 23 with degree still 768, and is coprime to the reduced
\(R_4\) guard. The chronology norm has nonzero remainder of
degree 767 modulo this factor over \(\mathbb F_{23}\).
This is a characteristic-zero **nondivisibility** certificate
for that particular irreducible factor, not a bare modular
solvability inference: if the exact norm were divisible by the
primitive factor up to a power of \(D\), Gauss's lemma and
reduction at a denominator-paying prime would preserve that
divisibility. Removing or adding any powers of \(D\) has no
effect in the guarded modulo-factor quotient. The computations
are equivalent to monic finite-algebra norms, so incidental
drops in other polynomial degrees do not create a missing case.

The other four factors have exactly \(0,8,0,20\) real roots,
respectively. At **512-bit directed precision** the replay isolates
all roots of these four exact factors, verifies disjoint enclosures
and strict nonreal imaginary signs, then obtains four disjoint
rational sign-changing brackets for the remaining clean quartic
at each real \(r\) (each endpoint sign holds on its entire \(r\) box).
The quartic degree ensures exhaustion. All 24 marked orders per
\(r\) are checked, for a total of 672:
- In 48 orders, the exact degree-eight linear calibration holds and
  the known root \(\theta=r-1/2\) matches the unique quartic bracket.
  These are the separately excluded [linear chart](../erk11-low-carrier-linear-closure/README.md).
- In 120 orders, the exact contact norm vanishes at that \(r\).
  Among the 12 ordered choices of \((\theta,\alpha)\) from the four
  remaining roots, directed evaluation leaves a **unique** pair
  with \(Q(\alpha)\) possibly zero. The exact finite-algebra norm
  ensures existence of such a pair, so this uniquely matched pair
  is exact contact. These are the previously excluded
  [one-axis contact chart](../erk11-low-carrier-quadratic-contact/README.md).
  Merely containing zero in a box is not used to claim equality.
- All other 504 orders have strict directed **nonzero shared
  residue**, with every sign logged.

No chart is rejected solely because a projected factor resembles
a linear or a contact factor. This excludes the internal pair
closing before \(u\), and gives a small-factor cleanup of the
shared-residue projection generally. The remaining all-active
quadratic schedules must project to the degree-768 factor and
have the pair closing after \(u\). The overall real bound stays
17–18.

Run `python replay.py` with `python-flint==0.9.0` and assertions
active. The separate Lean core checks the cleared dependence
implications and finite census arithmetic, not exact factorization,
directed intervals or the full tableau reduction.
