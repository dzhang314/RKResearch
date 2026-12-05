# Incoming column entries forced by a single adjoint head

**Result.** In the real aligned nineteen-stage order-twelve late-surplus full-spread case, suppose the single adjoint escape has head length one and the original second adjoint is supported on one numerical clock. The first nonzero read of the third adjoint clock and the first compensated ordinary read at that same clock require two successive kinds of nonzero incoming sums, each on a prescribed predecessor clock. If the tableau is neutral, the next distinct compensated clock requires **both** earlier compensated clocks in its original incoming column. In fact a third polynomial primitive usually forces **three distinct donor clocks**; a silent row cannot have exactly one, two, or three nonzero grouped incoming sums. These are restrictions on actual tableau entries, not an exclusion of the one-head case.

Use the [original three-clock support and ordinary correction](../erk12-nineteen-aligned-resonant-adjoint-support/README.md). Normalize the half clock to one: starting with the [paired-clock primitive identities](../erk12-nineteen-aligned-paired-clock-commutator/README.md), divide both \(Y,N\) by their earlier half clock \(\tau\), and replace \(g\) by \(g/\tau^2\). These are matrices on original stages in **reverse physical order**; \(N\) is the scaled transpose of \(A\). The three active \(g\)-clocks become \(1,2,a\), with \(a\ne0,1,2\). Write \(\mathbf g^\lambda\) for the restriction of \(\mathbf g\) to the original physical indices of clock \(\lambda\), extended by zero. The compensated ordinary vector from the linked theorem is
\[
 \widehat{\mathbf b}\coloneqq \mathbf B-
       \sum_{\lambda\in\{1,2,a\}}s_\lambda\mathbf g^\lambda,\qquad
 (s_1,s_2,s_a)\coloneqq
       \left(-4,1,\frac4{a^2(a-2)}\right).                         \tag{1}
\]
Its first two distinct nonzero scored clocks are \(2,a\); its first nonzero entry at \(a\) occurs strictly after the first nonzero \(\mathbf g^a\).

## Discover a cubic whose defect is supported at the third clock

We want to remove all unknown advances \(N\mathbf g^\lambda\), using just the known \(N\mathbf g=(I-Y)\mathbf g\), and also avoid contributions from clock zero. This fixes a cubic uniquely by four interpolation conditions:
\[
 p(0)\coloneqq0,\qquad p(\lambda)\coloneqq s_\lambda^{-1}
       \quad(\lambda=1,2,a),\qquad
 p(y)=\frac{y^2(y-2)}4+\frac{y(y-1)(y-a)}{2(2-a)} .                \tag{2}
\]
With the primitive
\[
(Jp)(y)\coloneqq\int_0^y p(v)\,dv,                                  \tag{2a}
\]
if \(p(y)=p_1y+p_2y^2+p_3y^3\), the three actual paired-clock identities give
\[
 Np(Y)\mathbf B=(Jp)(Y)\mathbf B+
       [\,2p_1+\tfrac43p_2+(2I-Y)p_3\,]\mathbf g .
\]
At each \(\lambda\) the subtracted term from \(Np(Y)\widehat{\mathbf b}\) is \(s_\lambda p(\lambda)N\mathbf g^\lambda=N\mathbf g^\lambda\). Thus the only correction left has coefficient \(s_\lambda (Jp)(\lambda)+2p_1+4p_2/3+(2-\lambda)p_3-(1-\lambda)\). At \(1,2,a\) these coefficients are \(0,0,a-1\); in particular
\[
 Np(Y)\widehat{\mathbf b}=(Jp)(Y)\widehat{\mathbf b}+(a-1)\mathbf g^a,\qquad
 (Jp)(y)=\frac{y^2(y-2)(ay-4y+2a)}{16(a-2)}.                     \tag{3}
\]

At the first nonzero \(\mathbf g^a_i\), the only earlier nonzero compensated reads are at clocks zero or two. Since \(p(0)=0,\ p(2)=1,\ \widehat b_i=0\), equation (3) gives the **original** incoming sum
\[
 \sum_{j<i:\,Y_j=2}N_{ij}\widehat b_j=(a-1)g_i\ne0.               \tag{4}
\]
Here and below \(Y_j\) denotes the clock at stage \(j\).

To recover the next incoming sum, use
\[
P(y)\coloneqq y(y-1)(y-2),\qquad U(y)\coloneqq y^2(y-2)^2/4.           \tag{4a}
\]
The paired-clock identity \(NP(Y)\mathbf B=U(Y)\mathbf B-(Y-2I)\mathbf g\) becomes
\[
 NP(Y)\widehat{\mathbf b}+s_aP(a)N\mathbf g^a
       =U(Y)\widehat{\mathbf b}.                                   \tag{5}
\]
Indeed \(s_\lambda U(\lambda)=\lambda-2\) at all three labels and \(P(1)=P(2)=0\). At the first nonzero \(\widehat b_i\) with \(Y_i=a\), every earlier compensated clock is zero or two, hence (5) yields
\[
 \sum_{j<i:\,Y_j=a}N_{ij}g_j
       =\frac{a^3(a-2)^2}{16(a-1)}\,\widehat b_i\ne0.              \tag{6}
\]
Equations (4) and (6) concern different stages and different predecessor weights. They do not claim that the same physical edge or even the same \(a\)-stage appears in both sums.

## The first third compensated clock needs both donors in the neutral case

Let \(y\) be the third distinct nonzero compensated clock, and \(i\) its first nonzero compensated read. In addition to (3), use the [ordinary primitive already proved on all original rows](../erk12-nineteen-aligned-resonant-adjoint-support/README.md#the-exact-third-clock-primitive-at-q1):
\[
 F(v)\coloneqq(v-a)U(v),\qquad NF'(Y)\widehat{\mathbf b}=F(Y)\widehat{\mathbf b}. \tag{7}
\]
The earlier compensated inputs are on \(0,2,a\). Since \(F'(0)=F'(2)=0\), \(F'(a)=U(a)\), and \(g^a_i=0\), (7) and then (3) give
\[
 \frac{\sum_{j<i:Y_j=a}N_{ij}\widehat b_j}{\widehat b_i}
   =\frac{(y-a)U(y)}{U(a)},\qquad
 \frac{\sum_{j<i:Y_j=2}N_{ij}\widehat b_j}{\widehat b_i}
   =-\frac{y^2(y-2)[4y^2-(5a+4)y+6a]}{16(a-2)}.                   \tag{8}
\]
The first is nonzero without neutrality. The second could a priori vanish on a conic.

Under neutrality the physical fixed nodes \(u,v,w\) at these first three distinct nonzero scores are distinct roots of \(D(X)=132X^5-330X^4+300X^3-120X^2+20X-1\). Indeed the compensated scores are confined to the fixed grid with its nonzero ordinary Lobatto pools, and the physical reflected endpoint 1 is scored only on the final reverse row, after all five interior nodes. Thus \(a=2v/u,\ y=2w/u\). The conic factor in (8), multiplied by \(u^2\), is \(16w^2-20vw-8uw+12uv\). At 113 the degree-five polynomial \(D\) splits into five distinct roots \(7,21,57,93,107\); its leading coefficient is a unit. All ordered triples of distinct characteristic-zero roots reduce to ordered triples of distinct listed roots. The product of the 60 reduced factors is \(82\bmod113\). Hence both sums in (8) are nonzero: the actual receiving column of \(A\) must use at least one earlier-in-reverse nonzero compensated donor of **each** label.

## Three donors for any later fixed score; four donors for a nonzero silent transfer

There is another interpolation choice: instead of asking for \(s_\lambda p(\lambda)=1\), take a cubic vanishing at all three support clocks,
\[
 k(y)\coloneqq(y-1)(y-2)(y-a),\qquad
 (Jk)(y)\coloneqq\int_0^y k(v)\,dv .                               \tag{9}
\]
Because \(k(Y)\widehat{\mathbf b}=k(Y)\mathbf B\), the paired-clock relations for degrees one through three show
\[
 \big[Nk(Y)\widehat{\mathbf b}\big]_i=(Jk)(Y_i)\widehat b_i
 \quad\text{whenever }g_i=d_i=0.                                  \tag{10}
\]
For the constant term use the actual alignment \(N\mathbf v=Y\mathbf v\): the difference \(N\mathbf B-Y\mathbf B\) is supported on \(\mathbf g\) and on the original single-clock second adjoint \(\mathbf d\), since \(\mathbf B=\mathbf v+2\mathbf d\) and \(N\mathbf d\) is proportional to \(\mathbf g\). At a row satisfying (10), also \(B_i=\widehat b_i\). This proves (10) without assuming anything about its incoming taps.

Under neutrality the compensated vector is supported on the fixed Lobatto grid; its value at the reflected endpoint 1 is confined to the literal **last** reverse row, so it can never be a donor. The six possible donor labels are the reflected zero and the five interior nodes, normalized by the physical half clock. For any receiving stage \(i\), group its actual incoming entries by donor label \(s\):
\[
 S_s(i)\coloneqq\sum_{j<i:\,Y_j=s}N_{ij}\widehat b_j .             \tag{11}
\]
Each nonzero \(S_s(i)\) requires a distinct physical donor; its vanishing need not mean that the individual entries are zero. Equations (3), (7) and (10) imply, when \(g_i=d_i=0\),
\[
 \sum_s S_s(i)
  \begin{pmatrix}p(s)\\F'(s)\\k(s)\end{pmatrix}
 =\widehat b_i\begin{pmatrix}(Jp)(Y_i)\\F(Y_i)\\(Jk)(Y_i)\end{pmatrix}. \tag{12}
\]

There are two simultaneous finite assertions. For each of the 20 ordered choices of the first two distinct fixed interior nodes \(u,v\), every three of the six donor columns in (12) are independent. For each of the other three interior receiving labels and the reflected endpoint 1, its right-hand column lies in the span of **no two** donor columns. This includes a repeated earlier donor at the same numerical label as the receiver. At the good split prime 1321 the five distinct interior-node residues are \(378,587,661,735,944\). With the normalization \(s=2s_{\rm phys}/u,\ a=2v/u\), the replay verifies all \(20\binom63=400\) donor determinants and \(20\cdot4\binom62=1200\) receiving determinants are nonzero; all evaluation denominators are units. Distinctness is preserved at every place because the five roots of \(D\) remain distinct.

Three conclusions follow:

* Every nonzero compensated row at an interior clock other than the initial two, or at the physical reflected endpoint 1, uses **at least three distinct donor labels** if \(d_i=0\). Here \(g_i=0\) automatically, since the half clock is not fixed. This applies to the fourth as well as the third new compensated score.
* Even if \(d_i\ne0\), the same row still needs **two distinct nonzero donor clocks**, not counting the zero-clock donor. Indeed its donor column at zero is \((0,0,k(0))^\top\) with \(k(0)\ne0\). The receiving determinants involving this column assert exactly that the first two entries of the right-hand column are not proportional to those of any single nonzero donor. Equations (3) and (7) on these two entries do not use \(d_i=0\).
* On any row where \(\widehat b_i=g_i=d_i=0\), either every grouped sum (11) is zero or at least **four distinct** grouped sums are nonzero. Otherwise (12) would be a nontrivial relation on at most three independent donor columns. This includes rows at nonfixed abscissae.

In particular, at the first score on the third distinct nonzero clock, if \(d_i=0\) its three donors must be exactly zero and the first two nonzero compensated clocks. On any silent row before four distinct compensated donor labels are available, all its grouped sums vanish individually.

The formulas hold for all forward head lengths compatible with the stated hypotheses. No claim is made here about second adjoints active at four labels, the unlocalized one-head case, or the unrestricted real interval \(19\)–\(20\). Run `python3 check.py` for the exact scalar and finite-field arithmetic. No new native Lean claim is made.
