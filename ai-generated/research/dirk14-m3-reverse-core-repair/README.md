# Real DIRK14 full \(M_3\): causal quotient repair excludes two reverse axes

**Result.** In the original real width-19 order-14 ordinary
DIRK full-\(E_{11}\) \(M_3\) branch, the true reverse
invariant core cannot have dimension two or three.
Together with the independent
[core-free result](../dirk14-m3-corefree-exclusion/README.md),
only \(k=1\) remains. That one-dimensional case must
have a genuinely affine projected \(N U_r\), and is
further restricted by the exact chronology in §3.
No assertion is made on the other double-gain placements
or on an unrestricted new stage bound.

Use the
[original marked full-\(E_{11}\) theorem](../dirk14-width-nineteen-full-eleven-forces-marked-c2/README.md)
and the sole rank tuple \((14,15,16,17,19)\) for \(M_3\).
The true reversed chronology is \(N=A^{\mathsf T}\)
reversed, \(Y=1-C\) reversed, \(v=b\) reversed.
The actual first reverse row and clock are zero and
\(v_1=b_s\ne0\). The genuine \(D_1,D_2\) vanish, the
real scalar moments of \(v\) hold through thirteen,
and the terminal-zero \(M_3,M_4,M_5,M_6,M_7^0\)
have ranks \(2,3,4,5,6\).

The
[one-escape proof](../dirk14-m4-cubic-hiding/README.md)
before its chart-specific lower rank saturation gives
\(M_6=U_r\oplus qP_{4-k}\), \(M_7^0=U_r\oplus qP_{5-k}\),
\(k\le3\), at least \(7-k\) \(q\)-labels, and lower
caps \(M_j\subset U_r+qP_{j-2-k}\) by backwards
comparison. If \(k=3\), rank three of \(M_4\) makes
\(M_4=U_r\) invariant. Its next true rank gain to
\(M_5\) is one, impossible by the signed outgoing
two-detector Hermite argument at grade four.
For this argument two earliest nonzero weighted
labels are detected on the original physical
prefix by local annihilators of \(U_r\); use
\(y(y-a)(y-b)P_1\), of degree at most four, through
the second detection, and the actual grade-five
primitive residual. The simultaneous primitive
zeros at 0, \(a,b\) would be double, impossible
at degree at most five. Thus \(k\le2\).
For \(k=1,2\) all caps in this \(M_3\) chart
are equalities by the stated actual ranks.

## 1. An actual signed causal quotient, not a reverse RK method

Localize \(U_r\) by \(Y\) and use earliest chronological
pivots on each clock block. Cancel their values and
erase those coordinates by \(\pi\); let \(E\) insert
zeros, and \(T=I-E\pi\). Thus \(T\) is a same-clock
causal projection to \(U_r\), and \(N'=\pi N E\)
is lower triangular. Write \(Y'\) for the retained
clock, \(\beta=\pi v\), \(W=\pi q\ne0\). The original
terminal (the actual reverse origin) is not erased,
since every \(U_r\) member vanishes there. It has
\(\beta_1=v_1\ne0\), true \(Y'_1=0,N'_1=0,W_1=0\).
Total sums are unchanged by \(\pi\), with polynomial
clock multiples too: \(U_r\) is clock-invariant
and every such row kills the all-ones forward input.
In particular sums of \(\beta (Y')^j\) are the exact
unscaled scalar moments and \(W,Y'W\) have zero sums.

The actual comparison identity is
\[
                    N'\pi z=\pi Nz-\pi N T z.
\]
All first two scalar errors before projection are
zero. The true third reflected cubic residual
\(d=D_3\in M_3\) need not itself survive the projection.

## 2. Two local axes: exact repair and nine-read contradiction

If \(k=2\), the exact flags are
\[
  M_3=U_r,\quad M_4=U_r+\mathbb R q,\quad
  M_5=U_r+qP_1,\quad M_6=U_r+qP_2,\quad
  M_7^0=U_r+qP_3 .
\]
In particular \(\pi NU_r\subset\mathbb R W\),
and \(\pi d=0\). The first two projected scalar
errors have the forms
\[
 N'\beta-\beta Y'=-c_0 W,\qquad
 N'(\beta Y')-\beta(Y')^2/2=-c_1 W .
\]
If \(c_1\ne0\), let \(i\) be the first retained
coordinate with \(\beta_iY'_i\ne0\); one exists by
the preserved scalar first moment. Along the strictly
earlier prefix the second displayed equation forces
\(W=0\) by causality. Thus a functional \(\ell\)
supported at the literal reverse origin and \(i\)
can attain \(\ell(\beta)=c_0,\ell(\beta Y')=c_1\)
and the change \(N''=N'+W\ell\) is lower triangular.
If \(c_1=0\) choose \(\ell\) just at the origin,
where \(\beta_1\ne0\); this is causal as well.
In both cases it preserves the actual zero first row.

The repaired first two scalar reads are exact.
Its third cubic residual is a multiple \(\kappa W\)
since \(\pi d=0\) and all corrections are multiples
of \(W\). It is nonzero: otherwise the earliest
nonzero entry of \(\beta Y'\) would force its
diagonal to be both \(Y'_i/2\) and \(Y'_i/3\).
For \(j=3,4,5\) the true projected scalar errors
from \(M_{j+1}\) lie in \(W P_{j-3}\), and the
correction adds only a constant multiple of \(W\).
These caps are even smaller than the required
\(W P_{j-2}\). For \(m=0,1,2\), the actual
\(qY^m\in M_{4+m}\) advances to \(M_{5+m}\);
its projection and correction are in \(W P_{m+1}\).
After scaling the head to \(\kappa W\), these are
the exact nine reads of the
[general-functional cubic obstruction](../dirk13-real-forward-grade-six-four-impossible/README.md).
The actual leading zero row/clock, nonzero scalar
at origin, moment functional, and the two zero
head moments were checked in §1. Contradiction.
In particular nothing here divides by an individual
physical weight except the genuine origin \(v_1\)
or the first nonzero proper scalar entry when used.

## 3. One axis: the precise affine early residual

If \(k=1\), the exact caps now start
\(M_3=U_r+\mathbb R q,\ M_4=U_r+qP_1\), and
\(M_j=U_r+qP_{j-3}\) through grade seven.
Let \(u_0\) span \(U_r\), supported at the single
numerical reflected clock \(\tau\). Define
\(H=\pi N u_0=W L(Y')\), \(\deg L\le1\).
If this is in the constant line \(\mathbb R W\),
the same repair as §2 applies. This time \(\pi d\)
is already in \(\mathbb R W\), and the native
scalar and head caps are the exact required ones:
\(qY^m\in M_{3+m}\) gives \(N'q'Y'^m\in
W P_{m+1}\) with the correction. Hence the
constant-line case is impossible, including \(H=0\).

Let \(p\) be the pivot for \(u_0\) in actual reverse
chronology. In the defined canonical zero-insertion
quotient \(Tz=(z_p/u_{0,p})u_0\); set
\(\gamma=v_p/u_{0,p}\). The projected scalar
corrections are \(-\gamma\tau^j H\) for the first
three scalar monomials \(y^j,\ j=0,1,2\). Write
\(\pi d=\delta W\) for the true surviving cubic.
Any causal rank-one repair \(H\ell\) with
\[
 \ell(\beta)=\gamma,\quad
 \ell(\beta Y')=\gamma\tau,\quad
 \ell(\beta(Y')^2)=\gamma\tau^2
\]
would give the same exact nine-read contradiction.
Indeed \(D''_3=\delta W\) (it cannot be zero by
the earliest proper scalar diagonal), while
for \(j\ge3\) the quadratic and higher scalar
errors allow a degree-one \(H\) correction and
the head reads allow this degree for \(m\ge0\).
Thus there is no assumption that a general
nonconstant-\(H\) repair is causal.

If \(\gamma=0\), leave \(N'\) unchanged; all
desired scalar corrections are zero and the
head advance still allows \(H\) of degree one.
If \(\tau=0\), the origin-only functional gives
all three displayed values and is causal.
Hence a remaining chart has \(\gamma\tau\ne0\).
Let \(a\) be the first retained proper \(\beta\)-live
clock. The true projected second read gives
\(H=0\) through every strictly preceding row.
If \(\tau=a\), a functional on its first actual
weighted row alone matches all three evaluations,
and its correction is causal. If two distinct
proper retained \(\beta\)-live clocks have appeared
on or before the first \(H\)-live row, use those two
rows and the true origin: the three weighted
Vandermonde columns interpolate all three required
values and the repair is causal. Hence in every
remaining \(k=1\) candidate **the first \(H\)-live
row is on or after the first retained proper
\(\beta\)-live row and strictly before the first
appearance of its second distinct proper live
clock**, and \(\tau\ne a\).
This is a statement about retained physical rows,
not sorted numerical clock values.

We can always repair only the first two moments
using the origin and first proper \(a\). The actual
new cubic residual is then
\[
                    W\big(\delta+
                       \gamma\tau(a-\tau)L(Y')\big).
\]
The affine coefficient here is nonzero in the
stated remaining branch. If the actual cubic
was invisible (\(\delta=0\)), then \(H\) must be
nonzero at the *first* proper retained weighted
row itself: the corrected nonzero cubic value
there is \(\beta_i a^3/6\). For the visible case
this need not hold, and no stronger chronology
is claimed. In either case here no reduced
method is asserted to have the original full
rooted order.

## Replay and Lean scope

~~~sh
python3 -B verify_inputs.py --repo /path/to/RKResearch
python3 -B replay.py
lean -j1 M3Repair.lean
sha256sum -c SHA256SUMS
~~~

The independent replay checks the one- and two-knot
scalar repairs, the remaining affine residue, and
signed grade bounds. The four stock Lean versions
check the cleared scalar identities and ranks. The
actual vector-space quotient, paid grades and causal
composition remain mathematical proof.
