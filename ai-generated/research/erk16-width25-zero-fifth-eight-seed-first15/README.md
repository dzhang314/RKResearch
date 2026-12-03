# Exactly four internal providers cannot precede the first live-blind output

Consider an original strict explicit width-25 tableau of ordinary order
sixteen, with actual pure ranks \((f_5,f_6,f_7,f_8)=(5,6,8,10)\),
zero fifth fit, and exactly eight numerical labels of its reflected
quadratic seed. Work in characteristic zero or \(103\). Use the
[order-preserving eight-seed normalization](../erk16-width25-zero-fifth-eight-seed-normalization/README.md)
and suppose the normalized
[common blind output tap is nonzero](../erk16-width25-zero-fifth-eight-seed-suffix/README.md).
The first nonorigin output cannot have exactly four earlier internal
zero-output seed rows, regardless of the physical placement of the
zero-clock origin mate. Thus, by the
[at-least-four theorem](../erk16-width25-zero-fifth-eight-seed-first14/README.md),
there must be at least five, and the first nonorigin output is at
physical stage **15 or later**. This is only the normalized live-blind
branch, not a general width-25 exclusion.

## 1. The actual silent blind rows share one quadratic in two variables

Use \(C=\operatorname{diag}(c)\), \(y=1-c\), and the actual normalized
eight-dimensional literal blind carrier \(\mathcal H\). The common
functional \(\ell\) has three independent moments \(\ell,\ell C,\ell C^2\).
Within \(\mathcal H\) the kernels for \(U=F_7\cap\mathcal H\), \(F_6\),
and \(F_5\) are respectively cut out by the first one, first two,
and all three moments. Let \(u\ne0\) be the first nonorigin output's
forward clock, and let \(\tau\ne0\) be its coefficient of \(\ell\).
Let \(s_j\), \(1\le j\le4\), be the four earlier internal zero-output
seed rows, in their strict physical order, and \(a_j=c_{s_j}\),
\(r_j=a_j/u\). Distinctness of these four internal clocks follows
from the one silent copy per seed label.

As in the first-output proof, the row at \(s_j\) on a blind axis
\(e_g\) is \(\tau\ell(e_g)P_j(c_g/u)\) with \(\deg P_j\le2\):
\(A F_5\subset F_6\) and the latter vanishes at seed coordinates.
Write \(\sigma_j=\tau_{o(j)}/\tau\), where \(o(j)\) is the
output-bearing mate at the same clock \(a_j\). Let \(w\) be the
normalized \(F_7\) seed vector, zero on output rows; the normalized
weighted fibre trace is
\[
 d_{s(j)}w_{s(j)}=\frac{\rho}{S'(y_{s(j)})},\qquad \rho\ne0,
 \quad S(Y)=\prod_{\alpha\ {\rm seed}}(Y-\alpha).
\]
In particular \(w_{s_j}\ne0\). We claim one polynomial
\[
 Q(r,X)=q_{00}+q_{01}r+q_{02}r^2+(q_{10}+q_{11}r)X+q_{20}X^2
\]
satisfies
\[
                     P_j(X)-\sigma_j=w_{s_j}Q(r_j,X).          \tag{1}
\]

To see this, fix actual \(v_0,v_1,v_2\in\mathcal H\) with
\(\ell C^k v_m=\delta_{km}\) for \(0\le k,m\le2\). Such vectors exist
by the independent moment rows. At \(s_j\),
\((Av_m)_{s_j}=\tau u^{-m}[X^m]P_j\). The output mate has
\((Av_m)_{o(j)}=\tau\sigma_j\ell(v_m)\). Since \(v_2\in F_6\),
\(Av_2\in F_7\); on silent seed rows this means
\([X^2]P_j/w_{s_j}\) is constant. Since \(v_1\in U\), \(Av_1\in F_8\);
its seed read lies in the true span of \(w,Cw\), so
\([X]P_j/w_{s_j}\) is affine in \(r_j\).
For \(v_0\in\mathcal H\subset F_8\), use \(Av_0\in F_9\subset E_9\).
The
[actual grade-nine band](../erk16-width25-full-eighth-lower-middle-census/README.md)
annihilates it by \(dY^k\), \(0\le k\le4\). On the original eight
physical pairs the weighted difference
\(d_{s(j)}((Av_0)_{s(j)}-(Av_0)_{o(j)})\) is consequently
\(S'(y_{s(j)})^{-1}\) times a polynomial of degree at most two
in \(y_{s(j)}\). Indeed these mass-weighted evaluations give a
three-dimensional orthogonal space by Lagrange interpolation at
eight distinct nodes; no physical pair is collapsed. Division
by the displayed nonzero trace of \(w\) makes
\((P_j(0)-\sigma_j)/w_{s_j}\) quadratic in \(r_j\). This proves
(1), including when its quadratic coefficient happens to vanish.

The constants \(\sigma_j\) in (1) are themselves fixed-grid values.
The seven reverse identities from the common-blind suffix proof
say that \(b_i\tau_i\) on the eight nonorigin outputs is their
one-dimensional Lagrange-kernel vector, of degree-seven moment
cutoff \(0,\dots,6\). Let \(J_7\) be the monic beta polynomial of
weight \(Y(1-Y)\) and \(L(Y)=YJ_7(Y)\), the hull of their reflected
labels. Thus the actual value is
\[
                  \sigma_j=\frac{b_{*}L'(1-u)}
                                      {b_{o(j)}L'(1-a_j)},      \tag{2}
\]
where \(b_*\) is the first nonorigin output weight.
For the finite replay each \(b_i\) is the integral of its cardinal
polynomial on the full nine-node Lobatto grid (degree eight),
by ordinary paid quadrature. The weights are nonzero in the
reduced calculation as well.

## 2. Exactly the genuine degree-six and degree-seven defects are used

For a polynomial \(f\) in the scaled forward variable \(X\), write
\(I_a(f)=\int_0^a f(X)\,dX\) for its coefficientwise integral, and
\[
                   M(f)=\frac{\tau}{u}
                           \sum_{g\in\mathrm{blind}}\ell(e_g) f(c_g/u).
\]
The first output has actual monomial stage order eight. For
\(f(0)=0\) and \(\deg f\le7\),
\(M(f)+\sum_i\lambda_i f(r_i)=I_1(f)\), where
\(\lambda_i=A_{*,s_i}/u\). There are no other earlier nonzero
seed clocks. An earlier zero-clock mate contributes zero.
Through degree nine the difference of these polynomial
functionals therefore has only two possible terms,
\[
             M(f)+\sum_i\lambda_i f(r_i)-I_1(f)
                          =\Delta_8[X^8]f+\Delta_9[X^9]f.
\]
No assumed stage order nine or ten is used: \(\Delta_8,\Delta_9\)
are undetermined true scalar moments.

Now restrict to a test \(f\) of degree at most seven which is
zero at \(0,r_1,\dots,r_4\). The actual forward row \(s_j\)
has no earlier seed contribution to this test. Its scaled row
value \(u^{-1}(A f(c/u))_{s_j}\) is \(M(P_j f)\).
Since \(P_j f\) has the same zeros, its \(\lambda_i\) corrections in
the preceding output comparison vanish. The actual silent-row
monomial defect for exponent \(k\) is
\[
                  D_{k+1}=A(c^{\odot k})-c^{\odot(k+1)}/(k+1)
                                       \in F_{k+1}.
\]
For \(k\le5\) this has zero silent read since \(F_{k+1}\subset F_6\).
The exponent-six defect is in \(F_7\), so after scaling by
\(u^{-7}\) it is \(w_{s_j}\) times a constant. The exponent-seven
defect is in \(F_8\), so after scaling by \(u^{-8}\) it is
\(w_{s_j}\) times an affine polynomial in \(r_j\). These
are the only two used high-grade defects. On the other side,
(1) makes the coefficients of \(X^8,X^9\) in \(P_j f\),
after dividing by \(w_{s_j}\),
\[
 q_{20}[X^6]f+(q_{10}+q_{11}r_j)[X^7]f,\qquad
 q_{20}[X^7]f,
\]
respectively. Combining the two sets of high terms gives three
common scalars \(\ell_6,\ell_{70},\ell_{71}\) with
\[
 I_{r_j}(f)-\sigma_j I_1(f)
   =w_{s_j}\!\left(
        I_1\bigl(Q(r_j,X)f(X)\bigr)
        +\ell_6 [X^6]f+(\ell_{70}+\ell_{71}r_j)[X^7]f
           \right).                                         \tag{3}
\]
Nothing divides by \(q_{20}\), by a tap, or by \(r_j-1\).
A physical zero-clock origin mate, wherever placed, makes
no contribution to these anchored tests.

## 3. The four-provider moment matrix cannot carry a nonzero port

Let \(W=X\prod_{i=1}^4(X-r_i)\) and take in (3) exactly
\(f=W,XW,X^2W\). Let \(B_j\) be the column of the three
known left sides, and \(H_j\) the column of right-side
forms inside the parentheses. Put \(q=(q_{00},q_{01},q_{02},
q_{10},q_{11},q_{20},\ell_6,\ell_{70},\ell_{71})\).
For each \(j\) these are homogeneous forms in \(q\):
\[
 \begin{split}
 H_{j,0}&=I_1(WQ(r_j,X)),\\
 H_{j,1}&=I_1(XWQ(r_j,X))+\ell_6,\\
 H_{j,2}&=I_1(X^2WQ(r_j,X))+[X^4]W\,\ell_6+\ell_{70}+r_j\ell_{71}.
 \end{split}
\]
Equation (3) is \(B_j=w_{s_j}H_j(q)\).
If \(r_j=1\), then \(\sigma_j=1\) and \(B_j=0\) identically,
so \(H_j(q)=0\) because \(w_{s_j}\ne0\). Otherwise \(B_j\ne0\)
by the exact grid calculation. Selecting a nonzero coordinate \(k\)
of \(B_j\) gives the two linear constraints
\(B_{j,k}H_{j,l}-B_{j,l}H_{j,k}=0\) for \(l\ne k\).

For each case the companion replay checks that the resulting
linear matrix on these nine coordinates has rank seven. It also
checks that \(Q_0\mapsto I_1(W Q_0)\) is a nonzero functional on
quadratics, and that every \(B_j\) with \(r_j\ne1\) is nonzero.
The kernel has an explicit two-dimensional subspace: take any
quadratic \(Q_0(X)\) with \(I_1(WQ_0)=0\), set \(Q(r,X)=Q_0(X)\),
and take
\[
 \ell_6=-I_1(XWQ_0),\qquad
 \ell_{70}=-I_1(X^2WQ_0)-[X^4]W\,\ell_6,\qquad
 \ell_{71}=0.
\]
These kill **all** \(H_j\) literally. By the rank this is the
whole kernel. But the actual \(q\) is in the kernel by (3), and
some \(r_j\ne1\) since the four provider labels are distinct.
At that row (3) contradicts the nonzero \(B_j\).

## 4. Replay and transfer

There are \(7(7\cdot6\cdot5\cdot4)=5880\) ordered geometric cases.
The replay uses the exact field \(\mathbb F_{103^4}\);
every rank computation uses explicit zero tests. Among these
there are 3360 cases with one provider sharing the first
output clock and 2520 without. Exactly those 3360 shared
\(B_j\) are zero; the other 20160 \(B_j\) are nonzero.
Both this shared-clock case and the unrelated physical
zero-clock origin mate have therefore been accounted for.

For characteristic zero take the finite free algebra over
\(\mathbb Z_{(103)}\) generated by the seven monic Jacobi roots
inside their splitting field. Its reductions at every maximal
ideal give seven distinct roots avoiding \(0,1\). The weight
denominators in (2), the output clock \(u\), and all the
denominators in the displayed polynomial integrals are units
there. At any chosen place select the cross-multiplication pivot
that is nonzero after reduction; it is nonzero before reduction
too. If the output clock is shared after reducing, it is
literally shared beforehand, by distinct reduction of all
seven roots. Thus the zero-port block \(H_j=0\) is justified
in both characteristics, not merely in the residue field.
The checked rank seven lifts as a lower bound by a unit minor;
the explicit horizontal two-dimensional kernel gives the
upper bound in characteristic zero. The check for the nonzero
quadratic functional and the nonzero unshared \(B_j\) lifts by
the same place. No reduction of a tableau, \(w_{s_j}\), or
a blind clock is invoked.

At least five earlier internal silent rows, the eight actual
earlier blind rows, and the original origin give fourteen
physical predecessors. At exact stage 15 these fourteen
rows exhaust the prefix; in particular a silent origin mate
cannot already occur there.

Run the standalone replay with Python and python-flint:

    python3 replay.py
