# Real DIRK14 M6 (1,2): four earlier exterior assignments are impossible in the unsaturated fourth-head case

**Exact scope.** Original real width 19, order 14, lower triangular
ordinary RK, full \(E_{11}\), actual M6 double gain \(E_7\to E_8\),
core ranks \((1,2)\), live numerical \(q,bw\) pools, actual nonlocal
\(d\), \(f_5=3\), and \(F_4\not\subset U_f\). Use the genuine
[low-prefix matching](../dirk14-m6-one-two-live-bw-nonlocal-unsaturated-escaping-actual-low-prefix/README.md)
and the actual exterior assignment there. Its four-earlier
case \(j=\deg\Omega=4\) is impossible. No claim is made
about the other counts or broader rank cells.

## 1. Match one nonzero real test with the true fifth grade

With \(P\) the fixed quintic, \(T=I[xP]\), and \(\sigma\)
the actual clean row's proper clock, take \(Z=\Omega r\)
with \(r\in P_1\). The two-dimensional real space of
\(r\)'s loses at most one linear condition in the
actual grade-five correction of that theorem.
Choose a nonzero \(r\) whose input \(\Phi\) is literally
zero before the clean row. It uses only genuine
\(F_5=\mathbb R v+XP_1\).
The paid clean commutator gives \(p_0(\sigma)=0\).
Also the genuine grade-six advance vanishes on
that physical prefix, so its head polynomial
\(Ip_0+W U_2\) is divisible by \(\Omega\).
Its quotient of degree at most two takes the
values \(A_*(t) I p_0(t)/T(t)\) at all five fixed
\(P\)-roots. In particular the fifth sample at
\(\theta\) is allowed here: there is no earlier
nonzero target in the matched input, and the
actual one-step output is zero before the cut.
The degree-three and degree-four coefficients
of that five-point interpolant therefore vanish.

## 2. A fixed three-row certificate with the true affine cofactor

The actual cofactor satisfies
\(A_* B_*=\mathrm{const}\,\mathcal F_\sigma\),
\(\deg A_*=3,\ \deg B_*=1\). Write
\(F=\mathcal F_\sigma\) in the fixed normalization
with values \(-\beta_t P'(t) T(t) \int_t^1 (1-x)P(x)\,dx\).
If \(\eta\) is the actual root of \(B_*\), then \(F(\eta)=0\).
No \(P\)-root is \(\eta\), since their \(F\)-values are
nonzero. Up to a single common nonzero scalar, \(A_*\)
is the synthetic quotient
\[
       A_\eta(x)=\frac{F(x)-F(\eta)}{x-\eta}.
\]
This notation means **polynomial exact division**;
\(A_\eta(x)\) is of degree at most three in \(\eta\),
without ever dividing by an unknown parameter in a
coefficient check.

The actual p-value on each \(P\)-root \(t\) is,
after rescaling \(p_0\) by the same nonzero factor,
\(r(t)(t-\eta)T(t)/F(t)\); its anchor at zero is
unchanged. Thus its unique scalar polynomial \(p\)
of degree at most five is fixed linearly by the
two coefficients of \(r\) for each \(\eta\).
Form the three-by-two matrix in the basis \(r=1,x\):
its first row is \(p(\sigma)\), the other two rows
are the coefficients of degrees three and four
in the five-point interpolant of
\(A_\eta(t)Ip(t)/T(t)\). The actual nonzero real \(r\)
would lie in its kernel, so all three two-by-two
minors vanish at \(\eta\). The first row is at most
linear in \(\eta\), the other rows are degree at
most four, and no input evaluation at \(\sigma\)
or prospective root has been used as an unknown
denominator.

Both exact replays show that \(F\) and all these minors
have no common root at each of the four complete split
primes and all six choices of \(\sigma\); the two
interpolating grids make the result independent of
which of the five sites is \(\theta\). Every denominator
is a fixed unit, and the leading coefficient of \(F\)
is a unit. To see the characteristic-zero transfer,
work at a place above one of these good primes of
the fixed root field. A common root with \(F\) is
integral at an extended place, since \(F\) can be
made monic by a unit. Its finite reduction would
be a common root of the exactly specialized minors
and \(F\), a contradiction to the unit modular gcd.
The argument allows any degree drop of a minor, and
does not replace an actual clock by its modular roots.
The checked coefficient matrices concern fixed data,
not the unknown numerical tableau.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~

The standard backend uses polynomial coefficient
convolution for \(A_\eta\), Lagrange construction and
Euclidean gcd. Direct evaluates the actual synthetic
quotient at five parameter values, reconstructs the
bounded rows by independent Vandermonde solves,
and checks rank four of the span of remainders of
the minors in the monic quartic quotient. This is
independent of a Euclidean gcd. Both modes use only
the standard library. No Lean is used.
