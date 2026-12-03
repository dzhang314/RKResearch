# Real DIRK14 M6 (1,2): without a late exterior the lone later copy cannot repeat before the sixth proper

**Scope.** Original real ordinary order-14 lower triangular
Runge–Kutta on 19 physical rows, full \(E_{11}\), actual
M6 double gain, \((k,z_{\rm rank})=(1,2)\), nonzero numerical
\(q\)-pools, genuine nonlocal cubic \(d\), zero numerical
\(bw\)-pools, true \(F_4=U_f\), and \(h=e=2\) with
both genuinely mismatched proper shared heads. The two
opposite ordinary-live copies at the distinct nongrid
reverse-core clock satisfy \(p<i_3<j\) forward, where \(i_3\)
is the third true proper weighted row. Let \(\eta\) count
the ordinary-zero signed-live off-pair exteriors strictly
forward later than \(i_3\). Here \(\eta=0\). We exclude
every placement of the second copy \(p\) strictly before
the sixth proper weighted row in reverse. The case where
the second copy comes after all six proper rows is not
excluded. No whole width claim is made.

## 1. No signed-only raw through the actual sixth proper in this placement

The
[one-copy-late ingress](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-one-copy-late-ingress/README.md)
gives the real tail through the fourth proper in reverse:
terminal, first copy only and four fixed proper weighted
raws, with no exterior.
Assume \(p\) comes before the sixth proper. Suppose a
first signed-only raw nevertheless appears before that
sixth proper. If it is after \(p\), the actual prefix
through it has both copies, one exterior and either four
or five proper weighted rows. That is excluded by the
[original four-proper rank](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-three-proper-one-exterior-four-proper-rank/README.md)
or [five-proper rank](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-three-proper-five-proper-one-exterior-rank/README.md).
If it is before \(p\), then either a second signed-only
raw appears before \(p\), or \(p\) appears next among
those events. The former is the exact one-copy/two-exterior
version of the same rank proof from ingress §2, and the
latter again has both copies and one exterior before
the sixth proper. On all these prefixes an apparent
same-clock repeat at a true proper is independently
excluded by the signed-only and ordinary comparisons of
the same nonzero fixed compensated primitive, as in
ingress §3. Two signed-only raws at one nongrid exterior
label are absent by its actual singleton support.
Accordingly there is no signed-only raw through the
sixth proper. Any remaining nonordinary, noncopy raw
has actual \(b=d=\ell=0\), rather than being deleted.

Let \(T\) be the first five proper weighted reflected
clocks and let \(r\) denote the sixth. The physical
reverse prefix through the later of the fifth proper
and \(p\) contains exactly these five weighted proper
labels, both copies, the terminal with reflected clock
zero, and only any other raw zeros. It ends before
the sixth proper. Thus the
[original five-proper zero-exterior base](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-three-proper-zero-exterior-projective-complete/README.md)
§1 applies to it; that base uses no assumption about
the order of the copies relative to the five propers.
Here and below use original \(N=A^{\mathsf T}\),
\(v=b\), \(y=1-c\), and \(z=1-\theta\ne0\).

## 2. Two independent true continuations at the sixth proper

Use the base notation \(D_t=d_t/v_t\),
\(V_t=D_t(t-z)\), \(\Delta_t=\prod_{s\in T,s\ne t}(t-s)\),
\(\lambda_t=1/(V_t\Delta_t)\), and the anchored
proper degree-five cardinal polynomials \(C_t\)
on \(T\). All these \(V_t\) and \(\lambda_t\)
are nonzero, by testing the true grade-seven
primitive of \(y\prod_{t\in T}(y-t)\).
The base solves one fixed linear equation in the
five \(\lambda\)'s and gives seven true homogeneous
bilinear equations in four independent \(\lambda\)
coordinates and five \(V\) coordinates. They consist
of four reciprocal agreements and the three moments
\(\sum_{t\in T}\mu_t V_t t^j=0\), \(j=0,1,2\),
with \(\mu_t=\sum_{s\in T}\lambda_s IC_t(s)\).

The goal is one new determinant on those same
coordinates, not a new unknown rate fit. For
\(i=0,1\) put
\[
 P_i(y)\coloneqq(y-r)\sum_{t\in T}t^i V_t C_t(y).
\tag{1}
\]
It is anchored and of degree at most six.
Its actual proper values on \(T\) are
\((t-r)t^i V_t\); it is zero at \(r\). Hence the
genuine source
\[
       vP_i(y)-d(y-z)(y-r)y^i-P_i(z)\ell/\kappa,
       \qquad \kappa=\ell_p/v_p=\ell_j/v_j\ne0,
\tag{2}
\]
is physically zero through the sixth proper. It
vanishes individually on both actual copies, on
the terminal, on all six actual propers and on
every intervening raw zero. Its signed input has
degree at most three on \(d\), and the local advance
is the original \(N\ell\) paid only in \(M_7^0\).
Thus the true comparator is \(vIP_i+dR_4+\alpha\ell\).
The normalized copy difference forces \(R_4(z)=0\)
and retains its individual local output term.
At the six actual proper reads this gives
\(IP_i(t)=-D_t(t-z)Q_3(t)\), \(\deg Q_3\le3\).

Define two scalar expressions for each \(i=0,1\):
\[
 A_i\coloneqq\sum_{t\in T}\frac{\lambda_t}{t-r}IP_i(t),
 \qquad B_i\coloneqq IP_i(r).
\tag{3}
\]
If the actual \(d_r=0\), then both \(B_i=0\), and
there is no division by that rate. Otherwise
\(V_r=D_r(r-z)\ne0\), and the fifth divided
difference on the six proper labels gives
\(A_i+\lambda_r^{(6)} B_i=0\), where the same real
\(\lambda_r^{(6)}=1/[V_r\prod_{t\in T}(r-t)]\)
occurs in each equation. The first five
coefficients are precisely \(\lambda_t/(t-r)\)
because a single distinct root \(r\) was added
to their own fixed hull. In either case
\[
                       A_0 B_1-A_1 B_0=0 .
\tag{4}
\]
This is a new fixed bidegree-\((1,2)\) polynomial
in \(\lambda,V\) and contains neither the nongrid
clock nor any literal diagonal. No shifted
copy primitive alone was counted as (4).

## 3. Exact rank with a twenty-dimensional boundary

Multiply the seven base generators and (4) by
all monomials to bidegree \((3,3)\).
The ambient space has dimension \(20\cdot35=700\).
At both complete split primes 202751 and 202987,
for all six choices of the last proper \(r\), the
base rank is 665 and the added rows in its
35-dimensional quotient have rank 15.
Thus the original fixed-field rank is at least
680; these are coefficients computed from the
proper clocks only, not reductions of unknown
tableau values.

There are 20 independent exact boundary tests
annihilating the whole row span. Set \(V=e_j\)
for each of the five first proper sites. Choose
a two-dimensional linear subspace of the
four-dimensional genuine linear \(\lambda\)
space with \(\lambda_j=\mu_j=0\). The seven
base polynomials vanish there. On this sector
\(P_1=t_jP_0\) by (1), so (4) vanishes identically,
including if a primitive happens to be zero.
Projectivizing that two-space, all cubics in
\(\lambda\) restrict surjectively to binary cubics
of dimension four. The five sectors are separated
by \(V_j^3\), so their restriction tests have
dimension \(5\cdot4=20\). No dimension,
regularity or exact-lift claim is made about
other algebraic boundary points.

The rank is therefore exactly 680 and these
20 tests span the entire annihilator. Any
bidegree-\((3,3)\) form vanishing in these five
boundary sectors is in the original row span.
In particular \((\lambda_{t_1}V_{t_1})^3\) is
such a form and must vanish on the real
solution. It equals \(1/\Delta_{t_1}^3\ne0\)
there, a contradiction. No unknown coefficient
or nongrid clock was reduced, and no division
at a possibly signed-silent sixth raw was used.

The two exact backends respectively use FLINT
primitive/rank arithmetic and independent
Gaussian cardinal reconstruction and signed
64-bit integer modular rank. In direct, a dot
contains at most 700 terms each bounded by
\((202987-1)^2\), below the exact integer
limit. All six fixed placements, primitive pivot
guards, and both complete primes are checked.

Thus the case of a second copy strictly before
the sixth proper is excluded. The same rank
argument is reusable whenever the first
five-proper zero-exterior base and the actual
six-proper no-signed-only prefix (with the
copies already present at the former) are earned.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
