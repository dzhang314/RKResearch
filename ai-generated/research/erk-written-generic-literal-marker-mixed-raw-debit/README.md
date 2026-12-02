# Actual marked mixed moments yield an original raw rank debit

## Aim and hypotheses

The useful conclusion is an extra **physical raw coordinate**, not
just another abstract zero of a pooled measure. This separates a
general argument from the particular ERK12 clock, rank, and
chronology calculations used to supply its hypotheses.

Work over a field \(K\), with an actual rooted-order-\(p\) RK
tableau. Write \(c=A\mathbf1\), \(C=\operatorname{diag}(c)\),
\(B=\operatorname{diag}(b)\). The true numerical and pure graded
spaces \(E_j,F_j\) are indexed by rooted size minus one.
Let \(U\subseteq F_r\cap\ker B\) be \(C\)-invariant and
\(w\in F_r\) an actual pure head. Suppose \(e_t\in E_k\)
is an actual original coordinate with \(b_t\ne0\) and
\(r+k+1\le p\). Let \(P\in K[X]\) be nonzero and suppose
the actual literal marker satisfies
\[
 P(c)=e_t+u,\qquad u\in U.
\]
There is no numerical ordering, positivity, distinct-stage,
or independent reversed-order assumption.

## 1. The genuine product selects the possible mixed scores

For a linear read \(z\in\operatorname{Ann}(E_{2r})\), set
\(\sigma_z(x)=\sum_{i:\,c_i=x}z_iw_i\). This is the
signed mixed pool of the original physical reads at \(x\).
Then
\[
 P(x)\sigma_z(x)=0\qquad\text{for each }x\in K.
\]
Indeed the actual product \(w\odot e_t\in F_{r+k}\)
has zero output score, by \(r+k+1\le p\).
Since \(b_t\ne0\) this gives \(w_t=0\), including
when a coordinate at the same clock as \(t\) is present.
By clock invariance, the coordinate mask \(M_xu\) lies
in \(U\). The actual rooted product
\(w\odot M_xu\) is in \(F_{2r}\subseteq E_{2r}\).
The marker evaluates \(z\) on that product as
\(P(x)\sigma_z(x)\); its \(e_t\) term vanishes by \(w_t=0\).
All of these identities are on original rows.

More generally, if \(z\in\operatorname{Ann}(E_J)\),
then \(w,Cw,\ldots,C^{J-r}w\) pay the mixed moments
\(\sum_x x^j\sigma_z(x)=0\) for \(0\le j\le J-r\).
Consequently an actual read \(h\in\operatorname{Ann}(E_{2r+1})\)
has all its separate mixed pools zero whenever
\(\deg P\le r+2\): it pays \(r+2\) moments on at
most \(r+2\) scored roots of \(P\). Signed pools may
vanish without vanishing of any individual raw read.

## 2. A companion needs a non-head raw coordinate

Suppose actual sitewise reads have the expansion
\[
 (Bw)_i=\alpha h_i+Q(c_i)g_i ,
\]
where \(Q:K\to K\) is any scalar function, the separate
\(hw\) pools vanish, and \(g\in\operatorname{Ann}(E_J)\)
with \(J\ge2r\).
Let \(H=\{c_i:b_iw_i\ne0\}\) be the set of actual
individually weighted head labels. Assume
\(n=|H|>0\), \(n\le J-r+1\), and that each \(x\in H\)
has nonzero signed second pool
\(\sum_{i:c_i=x}b_iw_i^2\).

Pool the actual expansion after multiplying sitewise by
\(w\). The second pool is \(Q(x)\sigma_g(x)\), so
\(H\) consists of \(n\) distinct scored roots of \(P\).
If there were no further \(\sigma_g\) score, the
first \(n\) paid mixed moments would kill all of them.
Choose \(x_*\notin H\) with \(\sigma_g(x_*)\ne0\).
Then \(P(x_*)=0\), and some original index \(i\)
at \(x_*\) has \(g_iw_i\ne0\). Since \(b_iw_i=0\),
it is physically raw (\(b_i=0\)). Also \(Q(x_*)=0\),
because all second head terms there are zero. Finally
\(e_i\notin U\): otherwise \(g\) would kill it as
\(U\subseteq F_r\subseteq E_J\).

Thus there are at least \(n+1\) scored roots of \(P\);
if \(\deg P\le n\) this is already impossible.
When \(\deg P=n+1\), there is exactly one such scored
non-head root. If in addition \(Q\) is an affine
polynomial, its coefficient there is zero and
it is nonzero on \(H\), so this is its only root.

## 3. Charge the original raw quotient, with no chronology

If the tableau is strict and the original origin \(o\)
is raw, \(w_o=0\) and all of \(U\) is anchored at \(o\).
The new index \(i\) is not \(o\), whether or not its
clock equals the origin clock. Given \(m\) distinct
actual localized raw vectors outside \(U\) on distinct
nonzero original labels \(x\) with \(P(x)\ne0\),
those \(m\) vectors and the new \(e_i\) are in
\(G_0=\ker B\cap\{v_o=0\}\). They occupy pairwise
distinct clock fibres, so the masks which preserve
\(U\) show the \(m+1\) classes are independent in
\(G_0/U\). The original raw origin axis shows that
\(G_0\) has codimension one in \(G=\ker B\).
Therefore the exact consequence is
\[
 \dim(G/U)\ \ge\ m+2.
\]
In particular a measured upper bound \(m+1\) is a
contradiction. The argument requires original localized
vectors outside \(U\); not every numerical foreign or
dormant clock is automatically a paid raw block.

## 4. Scope of transfer to higher even orders

For the checked ERK12 instance \(r=4\), \(k=6\),
\(J=8\), \(n=5\), \(\deg P=6\), and \(m=2\).
The rank-three reflected room earns the expansion,
and true five-head pairs earn the nonzero second
pools. The original raw quotient cap is three.
Both the separate mixed-product gate and the
tree-free signed/raw witness have native checked
specializations; the present general joined statement
is written and order-independent.

For \(p=2q\) and the putative head grade \(r=q-2\),
the standalone mixed grades would still line up:
the quadratic and its one advance lie in
\(E_{2q-3}^{\perp}\) and \(E_{2q-4}^{\perp}\).
A marker of degree \(q\) and \(q-1\) genuine head
pairs would supply the same moment counts.
However \(Bw\in E_{2q-5}^{\perp}\), which is the ERK12
third-room input, is paid by the simple quartic
product only if \(r+(2q-5)+1\le 2q\), i.e. \(q\le6\)
for that head grade. The expansion, the actual
literal marker, the paired scores, and the raw
budget must therefore be independently earned at
ERK14/16; no higher-order exclusion is claimed.
A genuinely grade-four head would pay that particular
third-room product for any such even order, but its
existence is not supplied by this lemma.

## 5. A marker with a nonzero head part is not a pure hull

There is a useful separate variant, not an exclusion.
If \(P(c)=e_t+u+\lambda w\) instead, the same actual
masked product gives, for \(z\in\operatorname{Ann}(E_{2r})\),
\[
 P(x)\sigma_z(x)=\lambda
       \sum_{i:\,c_i=x} z_iw_i^2.
\]
In particular nonzero \(\lambda\) does not justify a
root support restriction for \(\sigma_z\). If
\(z\in\operatorname{Ann}(E_J)\) as well, multiplication
by \(x^j\) and summation give
\(\sum_x x^jP(x)\sigma_z(x)=0\) for \(0\le j\le J-2r\),
because \(w^2\) and its marks are true paid columns.
For \(J=2r+1,\ \deg P=r+2\), these two triangular
identities extend the ordinary mixed zero moments
through degree \(r+3\). For \(J=2r\) a missing
degree \(r+1\) remains before the first shifted equation;
one must not promote that single relation to a
separate degree-\(r+2\) vanishing.
