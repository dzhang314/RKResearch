# A rank-36 inverse-free clock gate for three intervening ghosts

**Scope.** Work in the normalized characteristic-zero no-local/no-early
pointwise-zero one-physical-dirty DIRK11/13 **weighted-first** chart.
The fourth proper reverse weight, at number \(b=1\) after scaling,
is the first live \(V\) support and is live in \(G\). Then there
are at most three \(h\)-only ghosts before the fifth proper reverse
weight \(a\). In the **exactly-three** branch below, the unscaled
fourth clock \(z\) satisfies a new explicit rank-36 determinant
condition, with no parameter inverse exception beyond the live
ordinary Jacobi leader. This is a finite clock gate, not a
complete three-ghost exclusion, and does not transfer to the zero,
one, or two intervening-ghost branches. The unrestricted real
DIRK11 interval remains 13–14.

## 1. Literal clean-row C(5) cap and the three-ghost Radau cut

Use the
[actual normalized four-weight prefix](../dirk11-thirteen-invisible-pointwise-zero-z1-live-G-fourth/README.md)
and the [raw/monic scale ledger](../dirk11-thirteen-invisible-weighted-first-lost-leader/README.md#1-keep-the-raw-and-monic-gauges-separate).
In particular \(X=(1-c)/z,\ N=A^{\mathsf T}/z\) with
literal indices reversed, and \(G,V,P\) use one common monic
scale; the raw cubic leader is not assigned a value. All five
unweighted \(h\)-only ghost rows occur after the first live
\(b\) in reverse. The sole cubic-dirty row is original forward
second and the forward origin is reverse last. The genuine
fourth head is \(h=(A-\xi/2)g\), with \(g\) supported on that
sole dirty row.

The fifth reverse weight \(a\) is the *first proper pure
weighted row in forward chronology*. Its forward clock
\(c_a=1-za\) is live. The actual \(h_a=0\) and sole live
dirty \(g\) force \(A_{a,\mathrm{dirty}}=0\).
Because \(g_a=h_a=0\), the genuine
\(C(2), F_4=\langle g,h\rangle\), and
\(F_5=\langle g,h,ch\rangle\) identities imply the exact
stage row
\[
 (Ac^j)_a = c_a^{j+1}/(j+1)\qquad(0\le j\le4).
\]
In particular this is a paid pure-row \(C(5)\), not
a stage-order assumption on the ghosts. Also \((Ah)_a=0\)
by \(Ah\in F_5\).

If at most one \(h\)-only ghost occurs before \(a\) in
forward chronology, normalizing by \(c_a\) leaves only
donor numbers \(0,1,v\) for the previous row, using any
\(v\) if there is no extra number. The two tests of
\(Y(Y-1)(Y-v)\) and \(Y^2(Y-1)(Y-v)\) force respectively
\(2v=1\) and \(5v=3\), impossible in characteristic zero.
Both are degree at most four. The Lean lemma
**one_extra_clock_impossible** keeps the actual weights
arbitrary and does not assume the two nonzero-number
taps are live. Therefore at least two ghosts precede
\(a\) in forward chronology, or equivalently at most
three intervene between \(b\) and \(a\) in reverse.

For the **exactly-three** branch, the two preceding
forward ghosts are literally the first two stages after
the forward dirty row. The same anchored test forces both
their normalized numbers \(x,y\) to be distinct and
outside \(0,1\); \(x\) is the second and \(y\) the first.
The proof of the topology-only
[two-first-ghost cut](../dirk11-thirteen-invisible-two-pre-fourth-mixed/README.md#4-the-actual-forward-cubic-head-pins-both-clocks-and-diagonals)
transfers without any earlier reverse ghost: it uses
only these actual first forward rows and the genuine
\(F_4,F_5\) conditions. In more detail the nodal quartic
gives \(10xy-5(x+y)+3=0\), hence \(2x-1,2y-1\ne0\).
The true \(Ah\) read at pure \(a\), compared with its
two anchored weighted primitive rows, gives their
head ratio \(k=F(x)/F(y)\) for \(F(v)=(2v-1)v(v-1)\).
Both ordinary taps are live by the same two independent
nodal readings. The actual cubic-clean rows and the
ratio of the genuine cubic-head \(F_4\) outputs give
\(x^3(x-2y)+k y^3(2x-y)=0\). With
\((10x-5)y=5x-3\), its cleared numerator is
\[
 x(5x-3)(10x^2-10x+3)(10x^2-12x+3)^2 .
\]
The three removable factors are live since
\(x\ne0\), \(y\ne0\), and
\(10x^2-10x+3=(10x-5)(x-y)\ne0\).
Consequently \(x+y=6/5,\ xy=3/10\), and the true
ordinary cardinal and literal second-ghost primitive
give \(A_{aa}=0,\ A_{tt}/c_a=1-x\).
The same pair, applied to the genuine affine
\(Ah/h\) read, gives slope \(-1\) in \(c\): the
cleared slope residual is
\(-xy(x-y)(6xy-4x-4y+3)=0\).
The \(g\) coefficient of \(Ah\in F_5\) is zero
by its actual zero at the forward dirty second row.
Thus \(N^{\mathsf T}h=(\mathrm{constant}+X)h\).

## 2. Paid grade-seven polynomial and the exact three-root hull

Write \(W(Q)=wQ(X)\), \(I\) for anchored integration,
\(S=X^3+s_2X^2+s_1X+s_0,\ R=XS,\ J=I(XR)\),
\(M=I(X^2P), M_3=I(X^3P)\), and \(H_c=XJ_4(zX)\).
Use the
[paid weighted-first fourth calibration](../dirk11-thirteen-invisible-pointwise-zero-z1-live-G-finite-clock/README.md):
\[
\begin{aligned}
 NW(R)-W(IR)&=K_0G,\\
 NW(XR)-W(J)&=\Omega G+\varepsilon L,\quad
                 \Omega=O-\varepsilon A_3,\\
 N(X^2V)+W(M)&=\Lambda G+\nu L,\quad
                 \Lambda=T-\nu A_3,
\end{aligned}
\]
where \(L\) is the ordinary pure six-site barycentric vector
and \(L_i/w_i=H_c(X_i)\) on proper pure rows.
Let \(\Gamma=\Omega-K_0\).
At every ghost \(j\),
\[
 (a-1)w_aR(a)N_{j,a}=\Gamma(X_j)G_j.
\]
Indeed \(W((X-1)R)\) is supported at most at the actual
\(a\) and the literal forward origin (which is inaccessible
in every such reverse row); all old numbers and \(b\)
are covered by its factors and \(X=0\) kills actual
terminal. If \(\Gamma\) were identically zero, every
forward \(a\) tap to an \(h\)-only ghost would vanish.
Its dirty tap already vanishes, so C(2) and \(g_a=0\)
would force \(A_{aa}=c_a/2=c_a/3\), impossible.
On the three intervening reverse ghosts the tap to
the later actual \(a\) is zero, so \(\Gamma\) has their
three distinct numerical roots. Thus \(\Gamma\) is exactly
cubic and \(\Gamma_3\ne0\), even if a ghost number happens
to alias a later ordinary number.

There is a genuine grade-seven decomposition
\[
       N(X^3V)+W(M_3)=T_3(X)G+(\eta_0+\eta_1X)L,\quad
                         \deg T_3\le4.
\]
Here \(X^3G\in Z_6,\ N Z_6\subset Z_7\) and the
weighted primitive of degree six pays \(7+3+1=11\).
In \(Z_7=\mathrm{Ann}(E_3)\cap\{T\text{ coordinate }0\}\),
the sole nonzero \(g\) distinguishes the dirty coordinate;
the remaining condition is four ordinary moments.
Five live distinct ghosts split off \(G\mathcal P_4\);
the residual two pure weighted dimensions are \(L\mathcal
P_1\). The first four \(hG\) moments vanish by true order
and the fifth cannot also vanish, because the five distinct
\(hG\) coordinates are live. Since \(hW(P)=hL=0\) and the
forward affine slope just proved is \(-1\), pairing the
actual grade-seven row with \(h\) forces
\[
                         [X^4]T_3=1 .
\]

Let \(r,s\) be the first two intervening ghosts in reverse
and \(\sigma=r+s,\ \pi=rs\). For any of the three actual
pre-\(a\) ghost numbers \(x\), apply \(N\) to
\((Y-x)(Y-r)(Y-s)V\) as a polynomial in the donor number
\(Y\). The only possible live input not killed is the
fourth weighted row at 1 (old \(V=0\) and \(a\) is later).
Its normalized fourth tap is \(K_0(x)\kappa\), where
\(\kappa=u_b/R_b=\lambda/B(1)\). Thus on the three ghosts
\(T_3\) agrees with the genuine polynomial
\[
 Q_4(X)=(X+\sigma)\Lambda-
       (X\sigma+\pi)(XB-C)+X\pi B+
          (1-X)(1-\sigma+\pi)\kappa K_0 .
\]
This uses \(NXV=XNV-N^2V\) from the paid commuting
cubic and no additional diagonal.
Therefore \(T_3=Q_4+\Gamma(u+vX)\), with
\(\Gamma_3 v=1-[X^3]\Lambda\). This is why the
particular K3 determinant does not extend to
fewer intervening ghosts.

## 3. Eliminate the expensive marked interpolation

Put \(T_4=(X-1)S\) and
\(P_\gamma=P+\kappa S\), the degree-three fit of the
four actual pure ratios to the chosen \(G\). Let
\(\delta=IR-J\); let \(\mathcal L\) be the ordinary
cofactor functional of the three columns
\(\delta,H_c,XH_c\) in the four-dimensional quotient
by \(T_4\). This means that the fourth-column determinant
is a linear functional, annihilating all three specified
columns. **No rank-three assumption** is imposed.

At the four pure samples the exact identities are
\[
 BP_\gamma=IP,\quad CP_\gamma=I^2P,\quad
 K_0P_\gamma=-IR,\quad
 \Gamma P_\gamma=\delta-\varepsilon H_c,\quad
 \Lambda P_\gamma=M-\nu H_c \pmod {T_4}.
\]
In addition the actual grade-seven right side there is
\(W(M_3)\), since \(V=0\) on the old and the literal
fourth diagonal is zero. Substitute
\(T_3=Q_4+\Gamma(u+vX)\) and apply \(\mathcal L\).
Writing \(\mathcal I_i=\mathcal L(I^2(X^iP))\),
\(\mathcal R=\mathcal L((1-X)IR)\),
\(\mathcal D=\mathcal L(X\delta)\), integration by
parts gives the exact affine gate
\[
 \Gamma_3[-\mathcal I_2+\sigma\mathcal I_1-\pi\mathcal I_0+
            \kappa(1-\sigma+\pi)\mathcal R]
       -(1-[X^3]\Lambda)\mathcal D=0.
\]
All appearances of \(\nu H_c\) and \(X\nu H_c\)
inside \(Q_4P_\gamma\) vanish under \(\mathcal L\).
In particular the bracket is affine in \(s\) for
fixed \(r\), without any degree-seven interpolation
of an unearned ghost read.

## 4. Explicit inverse-free arithmetic circuit and norm

Use \(D=p+6,\ L_*=p^2(s_2-p)-(p+6)s_0,\ H=12L_*\).
In the true weighted-first model \(D,H\) are live,
\(H\lambda=p^3\), and the affine polynomial
\(\widehat B=H B\) has coefficients
\(3L_*-p^3,\ -p(p+6)s_0\) in descending order.
Let \(b_*=\widehat B(1)\ne0,\ \Pi=DP\).
Then \(P_\gamma=W_\gamma/(D b_*)\) with the genuine
\(W_\gamma=b_*\Pi+D p^3 S\).
Use the multiplication matrix \(M_\gamma\) in the
quartic \(T_4\) quotient; let \(\Delta=\det M_\gamma\)
and \(\mathcal A=\operatorname{adj}(M_\gamma)\).
All four actual sample ratios are live, so \(\Delta\)
is live at every actual candidate, but no inversion
of this determinant is needed in the circuit.

The vector notation used here always means
coefficients in the four-dimensional quotient.
Set \(A^0=\mathcal A H_c\), \(K^0=-\mathcal A IR\),
\(T^0=\mathcal A I(X^2\Pi)\).
The fitted quantities \(A_3,\ O-K_0,\ K_0,\ T\)
are respectively \(D b_*\) times
\(A^0,\mathcal A\delta,K^0\) divided by \(\Delta\),
and \(b_*T^0/\Delta\).
In particular \(K^0_3=0\) at actual parameters
by the paid low degree of \(K_0\).
For a pair \(v,w\) of quotient coefficient vectors
use the **complementary-minor wedge**
\[
 \mathcal W_j(v,w;r)=
 \frac{(\mathcal A v)(r)(\mathcal A w)_j
       -(\mathcal A w)(r)(\mathcal A v)_j}{\Delta}.
\]
The displayed ratio is evaluated *without division*
by replacing each two-by-two minor of the adjugate
with its signed complementary minor of \(M_\gamma\);
the Jacobi minor identity gives the equality.
This also defines the output at any spurious formal
\(\Delta=0\). Let \(W_j=\mathcal W_j(H_c,\delta;r)\)
so that \(W(X)=\sum_j W_jX^j\) is a live multiple of
the actual \(\Gamma\). Let
\[
 U=H\left[A^0(r)+b_*\mathcal W_3(I(X^2\Pi),H_c;r)
     +D p^3(r^2-1)\mathcal W_3(-IR,H_c;r)\right]
          -r^2\widehat B(r) A^0_3.
\]
At a true parameter this is \(H A^0(r)(1-[X^3]\Lambda)\):
use the literal \(r\) marked row
\(\Lambda(r)=B(r)+(r^2-1)d_r\) and the genuine
\(d_r=B(r)-\kappa K_0(r)\). The \(K\)-wedge in
this identity uses \(K^0_3=0\) only at the actual
parameter, not in a potentially spurious modular algebra.

Rescale the \(\mathcal I_i\) using \(\Pi\) rather than
\(P\) (write \(I_i^*=D\mathcal I_i\)) and define
\[
 k_0=-b_* I_2^*+D p^3 \mathcal R,\quad
 k_1=b_* I_1^*-D p^3 \mathcal R,\quad
 k_2=-b_* I_0^*+D p^3 \mathcal R.
\]
The above affine condition is \(E_0+E_1s=0\) after
clearing actual live scalars, where
\[
 E_0=H W_3(k_0+r k_1)-U\mathcal D,\qquad
 E_1=H W_3(k_1+r k_2).
\]
The actual \(s\ne r\) also kills the quadratic
\(W(X)/(X-r)\). Its coefficients \(q_0,q_1,q_2\)
are obtained by synthetic division, i.e.
\(q_2=W_3,\ q_1=W_2+rW_3,\ q_0=W_1+rW_2+r^2W_3\).
Together these identities force
\(q_0E_1^2-q_1E_0E_1+q_2E_0^2=0\).
This is valid even if \(E_1=0\); no common root
is silently lost at infinity or by a coefficient trim.

To form the final exact norm, adjoin \(a,p\) in the
prior full monic quartic and cubic; only the ordinary
quartic's live leading coefficient is inverted. Write
\(f_i=[X^i]\widehat F\) for
\(\widehat F=10(2p+3)H^2F\). The actual \(f_3\) is
live by the separate lost-leader proof. Use the full
monic cubic \(y^3+f_2 y^2+(f_1 f_3)y+f_0f_3^2=0\)
for \(y=f_3r\), and evaluate every polynomial in
\(r\) by homogeneous substitution at \(y\).
The implementation uses scale \(f_3^4\) for
each \(E_i\), and \(f_3^5\) for each \(q_i\).
Thus it computes a genuine absolute multiplication
norm in rank \(4\cdot3\cdot3=36\) over \(\mathbb Q(z)\).
An actual tableau produces a zero evaluation of its
inner element, hence a zero norm. A pinned full
good-residue check proves this exact rational
function is nonzero. Its numerator therefore
defines a finite algebraic ordinary clock set,
without generic losses at \(E_1\), \(f_3\),
\(\Delta\), or any later matrix pivot.

The raw adjugate variant and the complementary-minor
variant are independent circuits for the same gate up
to known live scaling. The bounded sample checks these
scalings and the minor identities. No clock or tableau
is excluded solely by absence of a finite-field root.
The Lean module checks the literal anchored support
bridge and the scalar determinant transfers over
commutative rings; the actual rooted ingress and the
finite clock-norm proof are separate.

### Exact pinned finite-set receipt

Run **python3 project.py --prime 1009 --sample 2** and
**python3 project_reduced.py --prime 1009 --sample 2**
with SymPy and python-flint. Both retain all 36 power
basis dimensions. The raw norm residue is \(52\); the
reduced norm residue is \(435\) and the known removed
factor's absolute norm has residue \(805\), with product
\(52\) modulo 1009. The removed common exact numerator
factor inside the top algebra is \((D b_*)^6\Delta^3\);
the absolute norm agrees with the separately computed
raw receipt. The code also directly verifies the sampled
complementary-minor identities. At the sampled ordinary
quartic leader the whole monic calculation is defined,
and every fixed rational denominator is regular.
Consequently the two exact norms over \(\mathbb Q(z)\)
are nonzero even before any expanded factor list.
In this packet the finite set is specified by the
explicit determinant circuit, not represented as an
unverified expanded polynomial.
