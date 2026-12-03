# Real DIRK14 M6 (1,2): the sole exterior after the second copy cannot have reflected clock zero in an earlier opening

**Scope.** Real ordinary order-14 DIRK on the original 19 physical
rows, with full \(E_{11}\), original M6 double gain,
\((k,z_{\rm rank})=(1,2)\), nonzero numerical \(q\)-pools,
genuine nonlocal cubic, zero \(bw\)-pools, true \(F_4=U_f\),
and \(h=e=2\) with both genuinely mismatched proper shared heads.
Use the
[both-late signed nongrid geometry](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-short/README.md).
Exactly three actual proper weighted rows precede the second copy
\(p\) in physical reverse order, and the first copy \(j\) is among the
first three nonzero weighted rows in that order. There is exactly one
ordinary-zero \(d\)-live exterior in the tail, strictly after \(p\)
and before the next proper weighted row \(i_3\) in reverse
(\(\eta=1,i_3=12\)). We exclude the **reflected numeric zero** clock
for this exterior. Its actual physical row is different from the
original terminal. A nonzero such exterior, an exterior before either
copy, and the general width-19 question are outside the result.

## 1. Actual prefix and allowed scalar and signed tests

Use \(N=A^{\mathsf T}\), \(y=1-c_{\mathrm{forward}}\),
\(v=b\), and the original \(d=N(vy^2)-vy^3/3\).
Let \(a,b,c\) be the three true proper clocks before \(p\),
in their physical reverse order, \(z\) the signed copy clock,
and \(X\) the exterior. We suppose \(y_X=0\).
The exact tail count leaves only the actual terminal, the three
fixed proper rows, the two raw signed copies, and the single
exterior through \(X\), up to rows with zero traces as appropriate.
The terminal has \(y=d=0\); at the exterior
\(v_X=\ell_X=0,\ d_X\ne0\).
The local vector \(\ell\) is supported only at the two copies, with
opposite values, and \(v_j=-v_p\ne0,\ d_j+d_p\ne0\).
In particular
\(\ell_j/v_j=\ell_p/v_p\) and \(D_j\ne D_p\),
where \(D_t=d_t/v_t\) on live ordinary rows.
The proper ratios \(D_a,D_b,D_c\) are nonzero by the actual
proper signed support. The first three nonzero weighted rows also
have nonzero ratios by the literal first-three calibration: the
first ratio is the cube of its clock divided by 6; at the second,
then the third, a zero ratio would force its strict signed taps
to the one or two preceding distinct nonzero clocks to vanish by
\(Nd,N(yd)\), leaving the same nonzero self cubic. The
[early opening calibration](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-three-proper-early-copy-no-exterior-silent-next-proper/README.md)
uses this argument without any condition at the next proper row.

For every \(f\) of degree at most five,
\[
 N(vf(y))=vIf(y)+dJ_3(y)+\lambda\ell,
 \qquad If(t)=\int_0^t f(s)\,ds,\quad \deg J_3\le3.
\]
Also \(N(y(y-z)d)\in dP_3+\mathbb R\ell\). These are the
original scalar and signed grade-six allowances, respectively
from \(M_6\) and \(N M_5\subset M_6\), with
\(y(y-z)d\in M_5=dP_2\). Lower signed tests, in particular
\(N((y-z)d)\), have no local term. No degree-six read below
drops the local term in an individual copy equation.

Let \(h_t=t(t-u)(t-w)\) and
\(\pi_t=-3z^2+5(u+w)z-10uw\), with \(u,w\)
the other proper clocks for each \(t\in\{a,b,c\}\).
By the
[true no-exterior-through-repeat lower relation and bracket guards](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-three-proper-early-copy-no-through-p-nonzero-brackets/README.md),
the three \(\pi_t\) are nonzero and
\[
                    \sum_{t=a,b,c} D_t\pi_t/h_t=0 .
\tag{1}
\]
Indeed the two actual lower \(N((y-z)d)\) equations cancel
their differing normalized defect contributions to leave a pure
increment with coefficient \(z^3\pi_t/(60h_t)\). The new
exterior lies after \(p\), so it cannot affect that comparison.

## 2. Two grade-paid reciprocal equations

Set \(Q_5(y)=y(y-z)\prod_{t=a,b,c}(y-t)\).
Its scalar input is zero on the entire prefix through \(X\):
each ordinary-live clock there is an actual root.
Sum the two physical copy equations in their **unnormalized**
form. Ordinary and local values cancel, while \(d_j+d_p\ne0\),
so the error polynomial \(J_3\) has \(J_3(z)=0\).
The actual exterior gives \(J_3(0)=0\) because
\(v_X=\ell_X=0,d_X\ne0\).
Both roots are distinct; \(J_3/[y(y-z)]\) is affine.
At each of the preceding proper rows the true value is
\(D_tJ_3(t)=-IQ_5(t)\).
Taking the second divided difference of that affine polynomial
over the three distinct proper clocks gives
\[
             \sum_t \frac{IQ_5(t)}{D_t h_t(t-z)}=0 .
\tag{2}
\]

Let \(D(y)\) be the degree-at-most-three interpolant of the
three \(D_t\) and of \(D(0)=0\). The two inputs
\(y(y-z)d\) and \(v,y(y-z)D(y)\) are identical through
\(X\): they match at all three propers, vanish at the
literal terminal and at \(X\) by their zero factor, and each
raw copy is killed by \(y-z\). So their *true* advances
agree on that prefix, not necessarily later.
Subtract the two original comparators. The difference there is
\[
          dQ_3(y)-vI[y(y-z)D(y)]+\alpha\ell=0
\quad (\deg Q_3\le3).
\]
At the two actual copies, divide by their true ordinary weights
and subtract. The primitive and the common \(\ell_i/v_i\)
cancel; \(D_p-D_j\ne0\) forces \(Q_3(z)=0\).
At \(X\) the same identity gives \(Q_3(0)=0\).
At each proper, \(D_t Q_3(t)=I[y(y-z)D(y)](t)\).
The same affine divided difference as before therefore gives
the reciprocal equation with this primitive.
Subtract its multiple of (2) corresponding to the cubic
coefficient of \(D\). With \(P_2\) the quadratic interpolant
of the three proper ratios this is precisely
\[
       \sum_t\frac{I[y(y-z)P_2](t)}{D_t h_t(t-z)}=0 .
\tag{3}
\]
Neither (2) nor (3) needs a pure high comparison at an
individual signed copy, or a nonzero signed value on each copy.

## 3. Finite clock, true proper-rate ratios, and early contact

Normalize \(a=1\) by dilating all clocks and \(N\) by
\(a^{-1}\), and \(d\) by \(a^{-3}\). All equations
above are homogeneous under this change of units. No numerical
ordering is assumed. Let \(H_*=\prod h_t\) and
\(A_t=(H_*/h_t)\pi_t\).
Take \(\rho=D_b/D_a\). By (1) the vector
\[
             D'=(A_c,\rho A_c,-A_a-\rho A_b)
\]
is a nonzero fixed scaling of the original proper ratio vector.
All its entries are nonzero. Form the quadratic interpolant of
\(D'\), multiplied by \(H_*\), by the literal proper cardinal
polynomials. Call it \(U_2\). Clearing the nonzero denominator
in each of (2) and (3) gives two polynomial tests by applying
\[
 \mathcal T(f)=\sum_t If(t)
        \prod_{s\ne t}D'_s\,(z-u)(z-w)H_*/h_t
\]
to \(Q_5\) and \(y(y-z)U_2\), respectively. The common
multipliers used here are \(\prod D'_t\),
\(\prod_t(z-t)\), and \(H_*\), up to nonzero sign and
the separate scalar in the interpolant. All are earned before
elimination, since \(z\) is nongrid.

Write the two raw results as \(f_0F,g_0G\), where
\[
\begin{split}
 f_0&=b^2c^2(b-1)^4(c-1)^4(b-c)^4\pi_c,\\
 g_0&=b^3c^3(b-1)^7(c-1)^7(b-c)^7\pi_c.
\end{split}
\]
The exact coefficient replay verifies these rational polynomial
identities and
\[
 \operatorname{Res}^{2,3}_{\rho}(F,G)
 =c\pi_a\pi_b\pi_c^2(z-1)^2(z-b)^2(z-c)^2(b-1)^6b^7\,
     \mathcal P(b,c,z),
\]
where \(\mathcal P\) has degree 15 in \(z\).
The fixed padded determinant works if either \(\rho\)-degree
drops; a finite real common root still forces its zero.
Every displayed factor outside \(\mathcal P\) is already
nonzero over the original real field. Therefore
\(\mathcal P(b,c,z)=0\).

Both complete primes (202751 and 202987) give six distinct
nonendpoint residues for the six proper reflected clocks and
retain the degree-15 leader of \(\mathcal P\) for every one of
the 120 **ordered** distinct triples. More precisely, embed
the fixed proper-clock field at such a place using the six
simple roots of its fixed hull
\(429t^6-1287t^5+1485t^4-825t^3+225t^2-27t+1\).
The realized normalized tuple reduces to one of the ordered
triples. The leader is a unit, so the unknown realized
\(z\), which satisfies the monic normalization of
\(\mathcal P\), is integral at every extension of that place.
This permits unit testing of all its possible reductions
without lifting arbitrary finite-field roots. In particular
the replay checks the geometry and \(\pi_t\) factors as
units on the entire clock algebra at both primes.

At a hypothetical original solution, the replay's unit
coefficient checks show that \(F\) is quadratic in \(\rho\)
and the remainder of \(G\) on division by \(F\) has the
form \(r_1\rho+r_0\) with \(r_1\) a unit. It follows over
the actual coefficient field, with no integrality premise
on \(\rho\), that \(\rho=-r_0/r_1\). The units also
earn \(\rho\) and \(\sigma=D_c/D_a=-(\pi_a/h_a+
\rho\pi_b/h_b)/(\pi_c/h_c)\); their denominators are
legitimate in both the actual and residual clock algebras.

For the three possible chronological earlier slots
\((P,Q,T,S)=(z,1,b,c),(1,z,b,c),(1,b,z,c)\), the genuine
first-four moment calibration in
[early opening §3](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-three-proper-early-copy-no-exterior-silent-next-proper/README.md)
now applies to these true proper ratios, without its next
proper assumption. For \(j=P\) the three proper ratios
are known multiples of the single still unknown second
ratio; for \(j=Q,T\) the proper ratios are fixed and the
copy ratio is the single unknown. The scaled original
third and fourth signed tests have degree at most two in
that remaining ratio after only the earned first-slot
nonzero powers are removed. They give three padded
\((2,2)\) determinants, each of which would be zero at
the actual solution. The replay checks all three are units
for every proper placement, all 1,800 clock degrees per
prime, and all three original first-copy slots. This
contradicts the actual equations even if the still-unknown
ratio is not integral or one actual diagonal vanishes.

The standard mode uses rational FLINT divisions, finite
factor fields, and a polynomial remainder. The direct
mode independently verifies the exact characteristic-zero
identities by sparse integer expansion and a padded
determinant; it uses the full monic clock quotient with
Bézout inversion, a fixed two-step pseudo-remainder,
Gaussian positive-degree moments, and direct padded
determinant expansion. No proof-network compiler or new
unrestricted stage bound is involved.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
