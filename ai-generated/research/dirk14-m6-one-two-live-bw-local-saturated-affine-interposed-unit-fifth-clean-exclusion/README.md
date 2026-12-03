# Real DIRK14 M6 (1,2): affine h=2 cannot combine an interposed unit and a fifth clean

**Exact scope.** Original real ordinary DIRK order 14, width 19,
full \(E_{11}\), actual M6 double gain \(E_7\to E_8\),
\((k,z)=(1,2)\), live numerical \(q,bw\), local actual
two-carrier \(d\), genuine \(f_5=4\), escaping fourth,
zero signed terminal square quotient, \(h=2\), and genuinely
affine \(u=S/J\). A true \(q\)-silent proper clean class
cannot appear through the fifth weighted nonzero inverse
debut **if a charged numeric-zero raw lies before the fourth
weighted nonzero inverse debut**. This is a guarded subcase.
The other placement of a unit head, or its absence, is
separate; no change to the general stage interval.

## 1. The two true phase conditions, including repeats

Use the actual matching
[affine h=2 third theorem](../dirk14-m6-one-two-live-bw-local-saturated-h2-affine-charged-third/README.md):
the first three distinct nonzero weighted debuts are
charged, \(J=x(x-t)\) with single proper fixed \(t\),
and \(u\propto R\). The proper clean class in the question
is at \(t\); it is required to be an actual clean and
\(q\)-silent class, not merely zero numerical \(bw\).
The [fourth-cardinal theorem](../dirk-compensated-reverse-weighted-fourth-cardinal-exclusion/README.md)
excludes its appearance through the fourth debut.
For a genuine clean fifth, or a clean repeat after the
fourth but prior to the next new weighted label, use
the [true degree-five/six proof](../dirk14-m6-one-two-live-bw-local-saturated-constant-fifth-cardinal-exclusion/README.md)
§2. Only that section is needed: those two actual
higher signed primitive strips are independent of
whether \(u\) is constant or affine. They give
\(\Delta=J_1J_3-J_2^2=0\), with no division by \(J_1\)
or any assumption of a genuinely new fifth label.

On the other hand the actual charged zero and the
[compensated affine intercept](../dirk-compensated-reverse-charged-zero-fourth-opening/README.md)
give \(3r^2-7r+3=0\) and real ratios
\((v_0,v_1,v_2)=(1,r,3(r+1)/5)\) for the first three
weighted nonzero chronologically measured clocks.
Normalize their absolute scales as \(Z A v_j\) with
\(Z=1-t\ne0\) and \(A\ne0\). Write
\(\phi_j=I[x(x-1)(x-r)](v_j)\ne0\).

At each of these three charged actual classes, the
ordinary \(\mathcal R/\beta\) ratio is proportional to
\(-f(c)/u(c)\). At a nonformal head this is the actual
local unit relation. At a formal head with \(R\ne0\),
the true signed square gives a single ordinary-live
charged amplitude equal to \(-f/u\). This rank-one
argument also applies at numeric origin if headed;
forward numeric 1 is not a nonzero inverse debut. A formal or nonformal \(R=0\) class cannot
be one of these charged rows, since the actual
\(b_Cw_C=R(c)q_C\) holds on the original class,
and the two-carrier compensation gives its true
class mass \(\beta\). Thus neither a genuine affine
pole nor a prior marked amplitude invalidates the
ratio. The canceled-\(t\) clean itself may repeat
an earlier charged \(t\)-head; both signs and weights
are kept separate.

## 2. Undivided regular ratio and finite scale exclusion

Let \(f\) be the monic fixed quintic \(D/(x-t)\)
up to a fixed scalar and \(F_j=f(1-Z A v_j)\).
The true first-three ratios imply
\(F_j/\phi_j\) is a single nonzero multiple of
\(u(1-Z A v_j)\), hence affine in \(v_j\).
This gives directly
\[
  (v_2-v_1)\phi_1\phi_2F_0+
  (v_0-v_2)\phi_0\phi_2F_1+
  (v_1-v_0)\phi_0\phi_1F_2=0 .
\]
It is a polynomial \(G_5(A)\) of degree at most five
and removes no candidate at a pole, at \(A=0\), or
at a vanished first comparator. The actual fixed
intercept and the already paid clean determinant
\(\Delta(A)\) of degree at most six give two genuine
scale equations. The complete primes 2591, 202751
each split both the six fixed \(t\) and two \(r\)
ratios simply with unit leading coefficients.
For all \(6\cdot2\) fixed fibres the exact degree-five
and degree-six leading coefficients are units and
their residue gcd is 1. Thus the padded Sylvester
determinant is a nonzero element of the corresponding
characteristic-zero coefficient field; there is no
shared root in any extension. No unknown affine
pole or scale is reduced.

The standard backend computes the composition and
Euclidean resultant directly; the direct backend
uses binomial composition, independent padded
Sylvester rows and a direct determinant. Both also
check the exact nonzero normalized clock/primitive
denominators. No compiler is used.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
