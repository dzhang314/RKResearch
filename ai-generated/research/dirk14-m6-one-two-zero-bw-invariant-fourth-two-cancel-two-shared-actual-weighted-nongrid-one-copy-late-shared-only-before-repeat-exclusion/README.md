# Real DIRK14 M6 (1,2): no nonempty shared-only signed tail can precede the late repeat

**Scope.** Original real ordinary order-14 lower triangular
Runge–Kutta on 19 physical stages, full \(E_{11}\), actual
M6 double gain, \((k,z_{\rm rank})=(1,2)\), nonzero
numerical \(q\)-pools, genuine nonlocal cubic \(d\),
zero numerical \(bw\)-pools, true \(F_4=U_f\), and
\(h=e=2\) with both genuinely mismatched fixed proper
shared heads. The two physical opposite nonzero ordinary
copies at the genuine nongrid reverse-core clock satisfy
\(p<i_3<j\) in forward order. In reverse, the second copy
\(p\) is after the sixth proper weighted row. Assume the
original prefix through \(p\) contains a nonempty set of
ordinary-zero \(d\)-live raws, and they are exactly one
or both of the actual shared proper heads. In particular
there is **no** off-pair exterior head through \(p\).
We exclude both such shared-only possibilities. The
empty signed-only prefix and mixtures with off-pair
exteriors are not excluded. No global stage bound changes.

## 1. A genuine repeated label supplies both a root and a scalar equation

Use the actual support and physical order of the
[one-copy-late ingress](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-one-copy-late-ingress/README.md)
and the
[repeat-before-sixth exclusion](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-one-copy-late-repeat-before-sixth-exclusion/README.md)
for the placement. The present proof only needs the
asserted physical prefix and its original flags.
Write \(N=A^{\mathsf T}\), \(v=b\), \(y=1-c\),
and \(z=1-\theta\). The terminal has \(y=d=\ell=0\).
The original \(\ell\) is supported on the two copies,
with common nonzero ratio \(\ell_i/v_i=\kappa\) and
distinct \(d_i/v_i\) there. The unique ordinary-live
row at numeric forward zero remains the literal
first forward row, hence last in reverse and outside
the assumed prefix.

Let \(S\) be the one- or two-element set of proper
labels whose actual separate signed-only head is in
the prefix, and let \(T\) be the rest of the six
literal proper ordinary sites. Set \(h=|S|\), and
\(g(y)\coloneqq\prod_{s\in S}(y-s)\).
Every proper ordinary row has \(D_t=d_t/v_t\ne0\).
This is the actual proper support from the
[shared-mismatch physical reverse trace](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-proper-both-mismatch-class-reverse-tail/README.md)
§1: a shared proper clean singleton has nonzero
\(d\) by mismatch, and an uncanceled proper has
nonzero signed pool by the coprime \(f,u\) profile.
There its clean singleton is the actual row carrying
the pool, because any other raw outside \(\theta\)
has the true local core mask and zero signed entry.
The reverse core here is off the grid, so no
averaging or additional nonclass proper assumption
is used. At a shared proper head and its separate
clean row, do not pool their \(d\) entries.

For each \(t\in T\) put \(V_t\coloneqq D_t(t-z)\).
Let \(C_t\) be the positive-degree cardinal on \(T\)
of degree \(|T|\), so \(C_t(0)=0\).
For every \(\pi\) of degree at most \(2-h\), define
\[
          P_\pi(y)\coloneqq
                  g(y)\sum_{t\in T} V_t\pi(t)C_t(y).
\tag{1}
\]
It is anchored and has degree at most
\(h+|T|=6\). The original mixed source
\[
           vP_\pi(y)-d(y-z)g(y)\pi(y)-P_\pi(z)\ell/\kappa
\tag{2}
\]
is zero throughout the literal prefix through \(p\).
It cancels by (1) at the proper ordinary rows of
\(T\), vanishes at both actual rows of each shared
label in \(S\) by the factor \(g\), and cancels
at both copies by the actual ratio \(\kappa\).
The terminal and any other original \(v=d=\ell=0\)
raws also vanish. This uses ordinary triangularity
of \(N\) and no physical stage pooling.

The paid original comparison for the advance
of (2) is \(vIP_\pi+dR_4+\gamma\ell\), with
\(\deg R_4\le4\). The signed multiplier in (2)
has degree at most three; its advance and the
true \(N\ell\) belong to \(M_7^0\).
At the actual copies, dividing by their respective
ordinary weights and subtracting forces \(R_4(z)=0\).
At each shared signed-only head this true comparison
gives \(R_4(s)=0\). At its separate ordinary-live row
the same comparison therefore gives
\[
                         IP_\pi(s)=0 \qquad (s\in S).
\tag{3}
\]
These latter equations are pure because the actual
signed-only row provided the root; not because its
ordinary counterpart is assumed signed-silent.

Write \(R_4=(y-z)g Q\), \(\deg Q\le3-h\).
At the genuine propers of \(T\) we have
\(IP_\pi(t)=-V_t g(t) Q(t)\).
Put \(\Delta_t=\prod_{u\in T,u\ne t}(t-u)\) and
\(\lambda_t=1/[V_t g(t)\Delta_t]\).
For \(a=0,1\), \(y^a Q\) has degree at most
\(4-h=|T|-2\). Its highest divided read
vanishes. Thus for each allowed \(\pi\),
\[
                  \sum_{t\in T}t^a\lambda_t IP_\pi(t)=0
                       \qquad (a=0,1).
\tag{4}
\]
The two variables \(z\) and the signed pair
amplitudes have now disappeared from the coefficients.

## 2. Two complete small projective ranks

Use the monomials \(1,y,\ldots,y^{2-h}\) for \(\pi\).
Then (3) gives exactly two fixed linear restrictions
on the \(|T|\) components of \(V\): one shared row
times two monomials if \(h=1\), two shared rows
times one if \(h=2\). Both restrictions are
independent at every proper placement by the
checked two-by-two pivot, leaving \(|T|-2\)
homogeneous coordinates for \(V\). The \(\lambda\)'s
are \(|T|\) homogeneous coordinates.
There are \(2(3-h)\) bilinear equations in (4)
and \(|T|-1\) reciprocal agreements
\[
             g(t)\Delta_t\lambda_t V_t =
             g(t_1)\Delta_{t_1}\lambda_{t_1}V_{t_1}
                       \quad(t\ne t_1).
\]
All proper differences used here are true nonzero
fixed labels. Every original \(V_t,\lambda_t\)
is nonzero and no normalization of an unknown
closed projective chart is needed.

Multiply the bilinear generators by all
bidegree-\((1,1)\) monomials. For \(h=1\) the
ambient bidegree-\((2,2)\) space has dimension
\(6\cdot15=90\); for \(h=2\) it has dimension
\(3\cdot10=30\). In both cases the resulting
rows span the full space, as checked over
both complete split primes 202751 and 202987
at all six singleton or fifteen double proper
placements. The fixed proper clock field
splits at these primes via the six simple nonendpoint
roots of \(429y^6-1287y^5+1485y^4-825y^3+225y^2-27y+1\).
The clock differences and linear pivot are
units. Thus the full minor rank holds at
the actual characteristic-zero fixed clock values.
No unknown tableau point is reduced.
The full span forces every bidegree-\((2,2)\)
monomial to vanish at a common zero, contradicting
that there is some nonzero coordinate in each
of the two actual groups.

The standard backend uses FLINT polynomial primitives
and modular rank; the direct backend uses independently
inverted ordinary moments and modular Gaussian rank.
Both verify all fixed pivots and placements.
This excludes exactly the nonempty shared-only prefixes
described above, with original physical chronology.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
