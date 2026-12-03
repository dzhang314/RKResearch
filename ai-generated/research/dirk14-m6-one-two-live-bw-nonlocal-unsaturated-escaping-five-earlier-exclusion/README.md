# Real DIRK14 M6 (1,2): the actual last exterior contact excludes five earlier assignments

**Exact scope.** Original real width 19, order 14, ordinary lower
triangular RK, full \(E_{11}\), original M6 double gain \(E_7\to E_8\),
actual \((k,z)=(1,2)\), nonzero numerical \(q,bw\) pools, actual
nonlocal \(d\), and \(f_5=3\) with \(F_4\not\subset U_f\).
Use the
[actual grade-five matching and paid advances](../dirk14-m6-one-two-live-bw-nonlocal-unsaturated-escaping-actual-low-prefix/README.md).
Its five-earlier case \(j=\deg\Omega=5\) is impossible,
including an earlier zero-\(R\) head with several raw carriers.
This is not an exclusion with the invariant fourth,
of the three-earlier count, or of unrestricted width 19.

## 1. The physical target and the two distinct primitive fits

Let \(s_*\) be the last actual \(d\)-live physical row
among the five earlier assigned exterior labels \(\Omega\),
and let \(\xi=c_{s_*}\). Take
\[
                       Z=\frac{\Omega}{x-\xi}\,r,\qquad r\in P_1 .
\]
There are two real input coefficients. The matching theorem
pays all actual raw prefix constraints except at most
one linear grade-five core debit, so there is a nonzero
real \(r\) with a genuine grade-five input \(\Phi\).
It vanishes on all physical rows strictly before the
clean cut except the prescribed (possibly zero) entry
at \(s_*\). In particular early raws of a later assigned
zero-\(R\) straddler were matched by actual local core
vectors, not removed.

By the genuine commutator argument of the matching
theorem, either that entry is already zero or the true
\(\delta_{s_*}=0\). Thus \(A\Phi\) and \(A^2\Phi\)
both vanish through the actual last \(\Omega\) carrier.
The true head polynomials with scalar models
\(I p_0,\ I^2p_0\) are divisible by \(\Omega\),
with respective degrees at most six and seven.
At the four \(f\)-roots, the two quotient values
\(A_* I p_0/T\) and \(A_* I^2p_0/T\) must fit affine
and quadratic degree, respectively. This pays
three actual linear rows: the degree-two and degree-three
coefficients of the first interpolation, and the degree-three
coefficient of the second. The second is a genuine
grade-seven advance, not a dependent Fubini identity.

For the **input**, the scalar model \(p_0\) is anchored
at 0, of degree at most five, with all five proper
\(P\)-root values \(r(t)T(t)/[(t-\xi)A_*(t)]\) from the
true \(\theta\) calibration. The five proper sites
are distinct from \(\xi\), because four are unheaded
and the fifth is the non-exterior \(\theta\).
The separate anchor at zero is kept even if
\(\xi=0\); numeric \(\xi=\sigma,1\) are also permitted.
We use **no** \(\theta\) output sample: an earlier
\(\theta\) row can occur later than the target,
so its primitive would not in general have a zero
physical advance.

## 2. Exact fixed cubic minors, not a specialization of a tableau clock

Normalize the fixed quartic \(\mathcal F_\sigma\)
to a monic \(F\). The genuine factors \(A_*,B_*\) both
have degree two. Write their monic versions \(A_0,B_0\)
so \(A_0B_0=F\), possibly with repeated or nonreal
roots. After multiplying by a common nonzero factor
(and by \(\prod_{t:\,P(t)=0}(t-\xi)\)), the actual
input polynomial has value zero at 0 and values
\[
  p(t)=\frac{B_0(t)T(t)}{F(t)}\,r(t)
                   \prod_{\substack{e:\,P(e)=0\\e\ne t}}(e-\xi)
      \qquad(P(t)=0).
\]
All fixed denominators \(F(t),T(t)\), cardinal
denominators, and the cleared five real clock
differences are nonzero. Thus the three true
quotient rows in Section 1 give an actual
three-by-two matrix \(C(\xi)\), in basis \(r=1,x\),
that must have nontrivial kernel at the actual
finite \(\xi\).

For each proper \(P\)-root \(t\), let \(v_t\) be the
three-vector obtained by applying the three quotient
rows to the scalar cardinal at \(t\) in the
six-site set \(0\cup P^{-1}(0)\), scaled by
\(B_0(t)T(t)/F(t)\). The two columns of \(C\) are
\(\sum_t v_t k_t,\ \sum_t t v_t k_t\), with
\(k_t=\prod_{e\ne t}(e-\xi)\).
Their wedge has three components. Each is
identically divisible, in the polynomial ring,
by the fixed product \(\prod_e(e-\xi)\):
after division its component with row indices
\(i,j\) is precisely
\[
 \sum_{t<s}(s-t)
  (v_{t,i}v_{s,j}-v_{t,j}v_{s,i})
                  \prod_{e\notin\{t,s\}}(e-\xi).
\]
These **residual cubics** must all vanish at a
real candidate, since the canceled product is
nonzero there. This identity removes exactly
the five fixed forbidden factors before any
root test; it neither deletes nor specializes
a permissible physical \(\xi\).

## 3. All factor pairs, with padded degree and finite-point guards

For the companion matrix of the monic quartic \(F\),
use its additive and multiplicative operators on
the exterior square, denoted \(\mathsf S,\mathsf P\).
They commute, as do \(C\otimes I+I\otimes C\) and
\(C\otimes C\), and act on a space of dimension six.
Over a splitting field triangularize the companion.
In its induced wedge basis the two upper triangular
operators have simultaneous diagonals
\((s,p)=(r_i+r_j,r_i r_j)\) for the six unordered
choices of distinct **indices** among the four
roots counted with multiplicity. This remains
true without any simple-root hypothesis on \(F\).
For one choice the assigned monic factors are
\[
  B_0(x)=x^2-sx+p,\qquad
  A_0(x)=x^2+(F_3+s)x+F_2+s(F_3+s)-p .
\]
Substitute \(\mathsf S,\mathsf P\) for \(s,p\)
in the vectors \(v_t\) and in the residual cubics.
Every coefficient commutes, and its diagonal
entries are the corresponding scalar coefficients
for the six factor choices. Every actual monic
\(A_0,B_0\) is included, even if a pair uses a
repeated root.

For each pair of residual cubics use the
degree-three padded Sylvester map with columns
\(x^iv,x^iw,\ 0\le i\le2\), in coefficient
basis up to degree five. After the above substitution
this is a \(36\times36\) matrix. Regrouping by
wedge index over the splitting field makes it
block upper triangular with six ordinary padded
Sylvesters on its diagonal. A shared finite root
at actual \(\xi\) for its actual factor pair would
give a nonzero left evaluation on the corresponding
six columns (the row starts with 1), so that
diagonal determinant, and the entire determinant,
would vanish. This implication does not divide
a leading coefficient of a residual cubic or
drop a lower-degree case. No unknown \(\xi\)
or unknown real factor has to be reduced.

Both independent exact modes produce nonzero
fixed block determinants for all three pairs
of residual cubics and all 30 ordered
\((\sigma,\theta)\) at each of four complete
split primes. Verification includes the leading
unit of \(F\), its fixed sample denominators
and all proper site unit differences. All
coefficients in the \(36\times36\) test are
then integral at a place over the checked
prime. A vanishing characteristic-zero
determinant would reduce to zero; simple
integral fixed Lobatto roots ensure every
proper assignment is represented. This
excludes the entire scoped \(j=5\) shape.

## Replay

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~

The [four-earlier packet](../dirk14-m6-one-two-live-bw-nonlocal-unsaturated-escaping-four-earlier-exclusion/README.md)
is pinned only for its shared fixed-scalar
source \(\texttt{fixed.py}\), not for its exclusion.
The standard backend builds the residual wedge
using the explicit removed-factor formula.
Direct evaluates original uncleared minors at
four allowable parameter values, divides by the
literal unit product there, reconstructs cubics
by Vandermonde, and uses independent ordinary
Gaussian determinant after literal wedge
construction. Both modes use python-flint for
matrix products; no native Lean is used.
