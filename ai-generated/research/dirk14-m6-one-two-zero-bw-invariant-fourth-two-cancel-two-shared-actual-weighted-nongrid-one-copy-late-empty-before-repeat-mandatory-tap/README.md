# Real DIRK14 M6 (1,2): an empty signed-only prefix through the late repeat forces the literal sixth-proper tap

**Scope.** Use the original real width-19 ordinary DIRK of order
14, full \(E_{11}\), actual M6 double gain, \((k,z_{\rm rank})=(1,2)\),
nonzero numerical \(q\)-pools, genuine nonlocal cubic,
zero numerical \(bw\)-pools, true \(F_4=U_f\), and
\(h=e=2\) with both fixed proper shared heads mismatched.
Use the
[original one-copy-late chronology](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-one-copy-late-no-exterior-through-sixth/README.md):
\(p<i_3<j\) forward, and the second copy \(p\) is
after the sixth proper in physical reverse order. Here
assume the actual prefix through \(p\) contains **no**
ordinary-zero \(d\)-live raw. Let \(r\) denote the sixth
proper row (or its reflected clock when an input of a
polynomial). Then the literal reverse tap \(N_{p,r}\ne0\).
This is not an exclusion of the whole empty-prefix chart
or a claim for a prefix containing a signed-only head.

Use \(N=A^{\mathsf T}\), \(v=b\), \(y=1-c\),
pair clock \(z\), and common nonzero local ratio
\(\ell_i/v_i=\kappa\) on the two actual copies.
Let \(T\) be the preceding five proper weighted labels,
\(\Pi_T=\prod_{t\in T}(y-t)\), \(P_0=y\Pi_T\),
and \(\Delta_t=\Pi_T'(t)\).
As in the original support proofs the actual proper
ratio \(D_t=d_t/v_t\ne0\): a shared proper clean
singleton is mismatched and an uncanceled proper
has nonzero coprime signed pool on its sole clean
singleton. All the other rows at its clock are
genuine zero signed masks. Set \(V_t=D_t(t-z)\)
and \(\lambda_t=1/(\Delta_t V_t)\) on \(T\).

## 1. A literal zero tap would supply the missing pure equation

The original compensated degree-six scalar source
\(vP_0-P_0(z)\ell/\kappa\) has only one possible
nonzero input on the entire reverse prefix through
\(p\): the true \(v_r P_0(r)\ne0\) at \(r\). In
particular it is identically zero through the first
five proper rows. Its true advance has the
paid comparison \(vIP_0+dR_4+\alpha\ell\).
At \(j\) the actual advance is zero by chronology.
At \(p\) it is \(N_{p,r}v_rP_0(r)\), even if
the two rows are not adjacent.
Taking the normalized actual difference between
these two outputs kills the common primitive
and local term, and gives
\[
       (D_p-D_j)R_4(z)=
                    N_{p,r}v_rP_0(r)/v_p .
\tag{1}
\]
Thus a literal zero tap would imply \(R_4(z)=0\);
this uses \(D_p\ne D_j\), not any sign of an
individual signed weight. At each first-five
proper weighted row, the advance is zero and hence
\(IP_0(t)=-D_t R_4(t)\). Taking the genuine
degree-four interpolation identity for \(R_4\) on
\(T\), we obtain
\[
       \Lambda(P_0)\coloneqq\sum_{t\in T}\lambda_t IP_0(t)
                     =R_4(z)/\Pi_T(z) .
\tag{2}
\]
Here the denominator is nonzero by the true nongrid
clock. Consequently a zero tap would pay precisely
the pure base equation \(\Lambda(P_0)=0\) that is not
automatic when the second copy follows the sixth
proper.

## 2. Recovering the entire paid base, not reordering the sixth

Suppose \(\Lambda(P_0)=0\).
Given an anchored \(P\) of degree at most six on
the first five propers with \(P(t)=V_t\pi(t)\),
\(\deg\pi\le2\), add a unique scalar multiple
of \(P_0\) so that \(P'=P+\alpha_0 P_0\)
also has value \(D_r(r-z)\pi(r)\) at the sixth
proper. This is possible since \(P_0(r)\ne0\).
The genuine source
\(vP'-d(y-z)\pi-P'(z)\ell/\kappa\)
is now zero through the actual second copy.
Its original grade-seven comparison forces the
root \(z\) in the signed polynomial by the two
normalized copy outputs. Thus the quoted cubic
quotient gives \(IP'(t)=-V_tQ_3(t)\) on \(T\);
its fourth divided difference gives
\(\Lambda(P')=0\). By the hypothesized pure
equation this also gives \(\Lambda(P)=0\).
Therefore the full first-five homogeneous
base (with its three actual moment and four
reciprocal equations) is paid, exactly as in
the
[sixth-continuation theorem](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-one-copy-late-repeat-before-sixth-exclusion/README.md).
This recovery neither moves any physical row
nor assumes the second copy had already
occurred in the first-five chronological prefix.

The same sixth-continuation test applies:
take \(\pi=(y-r)y^i\), \(i=0,1\), and
\(P_i=(y-r)\sum_{t\in T}t^i V_t C_t\).
Both inputs are genuinely matched through \(p\),
at the specified physical sixth proper as well.
Their compensated advance gives the same
paired sixth-proper determinant \(A_0B_1-A_1B_0=0\);
if the sixth ratio happens to vanish, both
\(B_i=0\) directly. The exact rank contradiction
in that parent now applies on the algebraically
recovered base, using its twenty independent
boundary tests. Hence \(\Lambda(P_0)\ne0\).
Equations (1)–(2) give the claimed literal
\(N_{p,r}\ne0\). This proof is an implication
using a paid matrix-rank parent, not a new
arithmetic certificate or width claim.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
