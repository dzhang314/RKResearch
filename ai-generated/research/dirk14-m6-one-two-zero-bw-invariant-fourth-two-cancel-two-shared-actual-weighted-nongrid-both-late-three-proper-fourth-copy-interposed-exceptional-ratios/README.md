> **Withdrawn as an exclusion of original tableaux.** The proof uses an unproved elimination of the exterior clock. See the [correction](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-three-proper-fourth-copy-complete/CORRECTION.md). The historical argument below is preserved for audit.

# Real DIRK14 M6 (1,2): all three exceptional second ratios fail with a between-copy exterior

**Scope.** Original real width-19 ordinary order-14 DIRK,
full \(E_{11}\), original M6 \((1,2)\), nonzero numerical
\(q\) pools, nonlocal cubic \(d\), zero \(bw\) pools,
true \(F_4=U_f\), and \(h=e=2\) with two genuine
mismatched proper shared heads. Use the
[between-copy exterior mean](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-three-proper-fourth-copy-interposed-exterior-mean/README.md)
in the original both-late chart. Both opposite nonzero
ordinary copies \(j,p\) in true reverse order are forward
later than \(i_3\). There are exactly three preceding
proper weighted rows, all before \(j\), and the sole
exterior \(X\) is between \(j,p\). Normalize by the
first proper reflected clock; the three proper clocks
in actual order are \(1,b,c\), the pair clock is \(z\),
and the actual cubic ratios there are \(1/6,U,V\).
This packet excludes the three fixed-ratio alternatives
\(U=b/6,\ U=b^2/6,\ L(U)=0\) of that mean proof.
Thus any surviving between-copy branch must satisfy
its genuine \(R(U,z)=0\) on the complementary
ratio domain. No conclusion about all such \(R\) roots
or about an earlier first copy is made.

## 1. The two matching low-power cases fail structurally

Use the actual \(N=A^{\mathsf T}\), reflected \(y\),
\(v=b_{\rm forward}\), \(d=N(vy^2)-vy^3/3\) in the
normalization above, and \(D_t=d_t/v_t\) on the weighted
raws. The exterior mean proof pays \(W=D_j=-M_0/B_1\)
and \(X=M_1/M_0\), with the real \(M_0,B_1\ne0\) and
\[
\begin{split}
 M_0&=\sum_{t=1,b,c}D_t(t-z)m_t(z),\\
 M_1&=\sum_{t=1,b,c}tD_t(t-z)m_t(z),\\
 B_1&=\sum_{t=1,b,c}D_t(t-z)g_t(z)-(K_1-zH)(z).
\end{split}
\]
Here \(m\) is the pure positive moment row at \(z\) on
\(1,b,c,z\), and \(g(x)\) solves the positive moments
\(0,1,L_4(x),L_5(x)\) on those actual four nodes.
The \((t-z)\) factor permits appending the \(z\)-summand
to any of the sums without assuming a value for it.

If \(U=b/6,V=c/6\), the three actual proper ratios
are \(D_t=t/6\). The proper signed \(Nd,N(yd)\)
and the first two scalar moments give
\[
                 H(s)=s/2,\qquad K_1(s)=s^2/3+1/6
\]
at \(s=1,b,c\), hence globally by their affine and
quadratic caps. For example \(N(yd)\) there is
\(N(vy^2)/6\), because all available nonzero signed
and ordinary donors are these weighted proper raws
and \(d_t=v_t t/6\). The terminal is harmless.
The pure and \(g\) moments at \(z\) now give
\[
     M_0=-z^3/36,\quad M_1=-z^4/72,\quad B_1=z^2/6 .
\]
Thus \(W=z/6,\ X=z/2\) in the actual tableau.
At the genuine exterior before \(p\), the signed
\(N((y-X)d)\) has left normalized value
\(\sum_{t=1,b,c,z}(t-X)D_tg_t(X)=1/6\),
since all four available weighted ratios now have
the same degree-one law. The right value is
\(K_1(X)-XH(X)=1/6-X^2/6\).
This forces \(X=0\), contrary to \(X=z/2\ne0\).

If \(U=b^2/6,V=c^2/6\), the identical **physical**
reads use the degree-two law \(D_t=t^2/6\):
\[
 H(s)=s/3+1/6,\qquad K_1(s)=s^2/4+L_4(s)/6 .
\]
They follow respectively from \(N(vy^2)/6,N(vy^3)/6\)
on the actual proper raws. The moment values give
\(M_0=-z^4/72,\ M_1=-z^5/120,\ B_1=z^2/12\).
Thus \(W=z^2/6,\ X=3z/5\).
The actual signed exterior comparison now requires
\((L_4(X)-X)/6=(L_4(X)-X)/6-X^2/12\), again impossible
for this nonzero \(X\). In both cases the signed
filter kills the exterior's own diagonal; no original
weight has been pooled in that exterior read.

## 2. All other fixed ratios force three explicit linear clock equations

The original third-row \(Nd\) comparison \(F=0\)
has precisely the first-three calibration from the
mean proof, with no earlier exterior. For
\(U=b/6\) its normalized numerator is a nonzero
rational multiple of
\[
 (c-6V)(6A_1 V-B_1'),\quad
 A_1=b^2c-b^2-bc-b+c,\quad B_1'=3c^4-2bc^3-2c^3 .
\]
For \(U=b^2/6\) the corresponding polynomial is
\[
 (c^2-6V)(6A_2 V-B_2'),\quad
 A_2=bc-3b+c,\quad B_2'=c^4-2bc^2 .
\]
The first factors have just been excluded, so
\(V=B_i'/(6A_i)\) in the two respective branches.
All fixed \(A_i\) poles are units in the complete
replay. With \(L(U)=0\) the actual \(F\) is linear
in \(V\), because its \(V^2\) coefficient is the
known multiple of \(L\). The finite replay pays
all its pivots: the forced \(U\) is
\(b^3(b-2)(c-1)/(6(2b-1)(b-c))\), and the linear
\(F\) fixes \(V=-v_0/v_1\), with its exact fixed
coefficients in \(\mathtt{coeffs.json}\).

Use the true fourth \(Nd\) at \(j\) from the mean
proof, with \(W=-M_0/B_1\) paid and the actual
\(W\)-weighted diagonal retained. For the three
fixed \(U,V\) pairs above, its normalized
numerator has, after the common nonzero
\((z-1)(c-z)(b-z)z^3\) factors, exactly a
squared affine clock factor times fixed factors.
For the two nonmatching \(V\) cases these
affine factors give respectively
\[
        z=\frac{c(b+1)}{3c-b-1},
        \qquad z=\frac{bc}{2c^2-3b}.
\]
Their other fixed factors are \((b+3c+1)(b+1)^3\)
and \(bc\), both nonzero over the actual positive
proper clock ratios. In the \(L=0\) case the
affine factor defines \(z=-z_0/z_1\) with both
exact coefficients in the same table. Its other
fixed factors before squaring the affine polynomial are
\[
              b^2(b-2) A_1 A_2^2(2b-3c+2)^3 .
\]
These are all units at both complete primes for every
ordered proper triple. The exact factorizations are
checked by both symbolic moment modes, so neither a
hidden infinity fibre nor a modularly removed zero
is used to select a clock.

## 3. The original exterior rejects all remaining fixed values

For each of these three branches and each actual
ordered triple, all parameters \(U,V,z,W,X\) are now the
specific rational functions of the fixed proper labels
from §§1–2 and the paid mean. The literal \(N((y-X)d)\)
at the exterior with fourth weighted donor \(j\) (and
still no repeat) requires
\[
 B(X)=K_1(X)-XH(X)
                   -\sum_{t=1,b,c,z}(t-X)D_t g_t(X)=0 .
\]
The code also builds the independent genuine scalar
quadratic \(J_3/(x-z)\) from its actual three proper
samples as in the mean proof. No division by an
exterior-dependent clock difference is used in either
arithmetic test. The finite replay in fact finds
**\(B(X)\ne0\)** everywhere, so the scalar quadratic
is not needed to exclude a residue case.

At each of the two complete split primes, the
monic six-clock hull has six distinct nonendpoint
residues. The two exact arithmetic modes retain
all 120 ordered proper choices in each of the
three branches, and all denominators in the
rational forced values and the measured \(B(X)\)
are units (including \(M_0,B_1\)). The exact
nonzero residue norms contradict the necessary
characteristic-zero equality. No independent
unknown exterior, signed ratio or clock is
assumed to have a chosen residue.

No compiler, floating-point fit or broader stage
claim has been used. Both standalone modes match
their canonical receipt.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~

