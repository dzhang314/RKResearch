# Exact 20-stage ordinary order eleven with a transmitting scalar midpoint

This is a new **exact real order-eleven** tableau, not an order-twelve
upper bound. It uses the unmodified \(F_9\) forward bank, a four-row
two-dirty reverse bank, and a one-endpoint eight-point scalar rule.
The midpoint is the **first** chronological reverse scalar donor.
Its scalar mass is strictly positive. Its forward low-source values
vanish, but its genuine causal observations do not. The previous
[off-mesh F10 witness](../erk12-twenty-f10-r4-eight-offmesh-eleven/README.md)
uses a different forward bank, two endpoints, and no scalar midpoint.

The tableau also pays the actual lower linear budgets for twelve and
one additional paired read from a true size-seven source. Independent
literal recursion evaluates all 3,047 conditions through eleven and
all 4,766 at size twelve, separating 884 nonzero size-twelve residuals
at the chosen outward precision. The first is index 189 at size
twelve, with shape and normalized defect as follows:

    [[][][][[][[][][][][]]]]
    0.00026433263877 < tree_factorial * bΦ − 1 < 0.00026433263878

The known real order-twelve upper bound is still
[21](../erk12-twenty-one-real/README.md). The separate
[fixed-fibre veto](FIBRE_VETO.md) proves that no different causal
scalar taps fix this particular fibre, including zero adjacent
coefficients. It does not rule out varying the mesh, another reverse
geometry, or arbitrary width 20.

## Forward and reverse geometry

In primal coordinate \(X\), use the nine forward rows and degree-four
decoder \(D_F\) of the exact 21-stage construction. Write
\(g_\tau(X)=|\tau|X^{|\tau|-1}/\tau!\) and
\(\rho_\tau=g_\tau-D_F\Phi_{\tau,F}\). The rational original-tree
checker verifies \(D_F\) is exact through size five. Write \(Y=1-X\),
\(J(Y)=Y(1-Y)\), \(K(Y)=J(Y)(2Y-1)\), and use \(\mathcal P_j\)
for polynomials of degree at most \(j\). In reverse coordinate, the
genuine spans are
\[
 U_6=K\langle 1,(2Y-1)^2\rangle,\qquad
 U_4=K\mathcal P_3,\qquad U_8=K\mathcal P_4 .
\]
Here \(U_4\) is the four-dimensional union of size-six and nonunary
size-seven sources, not a grade-four discrepancy. \(U_8\) adds the
size-eight sources with all children of size at most five. These ranks
\(2,4,5\) follow from actual rooted derivatives. Write \(\rho^+\) for
the discrepancy of a source's actual unary parent. With the coordinate
reflection understood, the checker verifies
\(\rho^+-I_X\rho\in U_4\) for size-six sources and
\(\rho^+-I_X\rho\in U_8\) for nonunary size-seven sources.

The strict reverse old bank has clocks \(0,\alpha,\beta,r\).
Its fourth row has nonorigin taps
\[
 L_{42}=\frac{r^2(3\beta-2r)}{6\alpha(\beta-\alpha)},\qquad
 L_{43}=\frac{r^2(2r-3\alpha)}{6\beta(\beta-\alpha)} .
\]
Set \(e_2=-\alpha^2/2,\ e_3=-L_{42}e_2/L_{43}\) and
\(L_{32}=(e_3+\beta^2/2)/\alpha\). Origin taps are fixed by row
sums, so the actual \(e=Lc-c^2/2\) equals \((0,e_2,e_3,0)\).
The last row satisfies \(Lc(r)=r^2/2,\ Lc^2(r)=r^3/3,\ Le(r)=0\).
The matrix with columns \(1,c,c^2,e\) is invertible, with determinant
\(\alpha^2\beta r^2(\alpha-\beta)/(2(2r-3\alpha))\).
The degree-two decoder \(D_R\) sends these columns to \(1,Y,Y^2,0\).
Its evaluations at \(0,r\) are actual reads.

All words through length two in primitive \(L\) and reverse clock
multiplication are true under \(D_R\). Their next primitives at the
scalar sites are honest. The actual length-three excesses
\(W^{\mathrm{nom}}-D_RW^{\mathrm{old}}\) span
\(V_3=B\mathcal P_1,\ B=Y(Y-r)\). They vanish at \(0,r\).
The pure clock cube gives a monic cubic. The actual nominal-zero word
\(Ce\), where \(C=\operatorname{diag}c\), decodes to a nonzero
quadratic since \(\alpha\ne\beta\) and \(e_2e_3\ne0\). Clock prefixes
give \(B_4=B\mathcal P_2\), \(B_5=B\mathcal P_3\).
For **any** old word excess \(\sigma\), the next primitive excess at
\(r\) is exactly \(I_r\sigma\): the actual old input differs from
evaluation of its decoder by a multiple of \(e\), and the true last
row kills \(e\) while integrating every quadratic.

## Eight scalar clocks and two exact equations

The scalar nodes are 0 and the seven distinct roots of
\[
 M_7(Y)=(Y-a)G_6(Y)-bG_5(Y)+c_0G_4(Y),\qquad
 a=\frac12+\frac{-bG_5(1/2)+c_0G_4(1/2)}{G_6(1/2)} .
\]
The monic \(G_j\) are orthogonal for \(Y\,dY\) on \([0,1]\);
their small rational coefficients are in [exact.py](exact.py).
Because \(M_7\) is orthogonal to \(\mathcal P_3\), cardinal
weights \(\lambda_i\) integrate degree eleven by division by
\(Y M_7\). All eight weights are strictly greater than \(0.016\).
The origin is silent and last. The other seven nodes have reverse
chronological sorted indices \((3,2,0,5,6,4,1)\), with chronological
labels \(p,s,t,u,v,w,r\), where \(p=1/2\). The two old dirty clocks
are \(\alpha=s,\beta=t\). The old nonorigin taps, all distinct-node
denominators, decoder guards, and literal masses are nonzero.
There is no scalar site at 1.

For chronological receiver \(i\), set
\[
 \delta_i(f)=\sum_{j<i}\Gamma_{ij}f(y_j)-I_{y_i}f,\qquad
 E_g(f)=\sum_i\lambda_i g(1-y_i)\delta_i(f),\qquad
 C_{g,j}=\sum_i\lambda_i g(1-y_i)\Gamma_{ij}.
\]
The notation \(g\in U\) in a contribution means \(g(1-Y)\in U\).
The silent origin contributes zero to all expressions below.

We enforce \(\delta(q)=0\) with the exact polynomial
\[
 q(Y)=\frac{d}{dY}\frac{Y^2(Y-p)(Y-r)^2}{5}
     =B(Y)\left(Y^2-\frac{4p+3r}{5}Y+\frac{2pr}{5}\right).
\]
Since \(q(p)=p^2(p-r)^2/5>0\), this eliminates the first column
and leaves 15 strict taps. The lower system is
\(E_{U_8}(V_3)=E_{U_4}(B_4)=E_{U_6}(B_5)=0\).
The monic \(q\) of degree four makes this equivalent to ten tests
\(U_8\) on \(B,YB\) and two tests \(U_6\) on \(Y^3B\).
The elimination replaces any input \(f\) in the coefficients by
\(f-f(p)q/q(p)\). The first two modes span \((Y-p)B\mathcal P_1\).
The third adds the degree-five coefficient. A left-dual combination
therefore has the form
\[
 A_4(Y)+Z B_4^*(Y)+Z^2D_2(Y),
 \quad A_4,B_4^*\in\mathcal P_4,\quad
 D_2\in\langle1,(2Y-1)^2\rangle ,
\]
where \(Y\) is a receiver and \(Z\) is a donor. At donor \(s\), five
later active receivers force the polynomial at \(Z=s\) to vanish
identically. Divide by \(Z-s\). At donor \(t\), its four later
receivers make that evaluation a multiple of
\(\prod_{\ell>t}(Y-y_\ell)\). At donor \(u\), the three remaining
receivers force \(D_2=0\); later columns add no condition. Thus the
rank is exactly 11 and there is one dual compatibility:
\[
 \sum_{i\in\{p,s,t\}}\lambda_i K(y_i)
 \prod_{\ell>t}(y_i-y_\ell)\, I_{y_i}[(Y-p)(Y-s)B]=0.        \tag{1}
\]
This pays the actual third chronological primitive; it is not a
substitute order condition. Its \(p\) term is zero since \(K(p)=0\).

On the lower system the genuine \(\delta(f)\) for \(f\in V_3\)
is already fixed, independently of the four free taps. The \(p,s\)
coordinates come from the known first two rows. On the six
non-midpoint sites the remaining \(U_8\) moments force the
one-dimensional barycentric direction
\[
 \left(\lambda_i K(y_i)\prod_{j\ne i,p}(y_i-y_j)\right)^{-1}.
\]
The first two actual coordinate rows on \(V_3\) have determinant
of absolute value greater than \(10^{-6}\). The midpoint is
therefore a genuine effective sensor in a rank-two defect.

For \(h\in U_6\), the four lower moments prescribe \(C_h\) on
\(B,YB,Y^2B,Y^3B\). The true paired unary conditions are
\[
 C_h\cdot\bigl(\delta(f)+(I_r f/r)y\bigr)
  =(I_r f/r)\sum_i\lambda_i h(1-y_i)y_i^2/2,\qquad f=B,YB.    \tag{2}
\]
The six-by-six moment solve for each \(C_h\) uses the literal zero
last coordinate, with all pivots checked. The sole receiver of
penultimate column \(w\) is \(r\). For \(h_0,h_1\) with reverse
polynomials \(K,K(2Y-1)^2\), the remaining scalar equation is
\[
                    C_{h_1,w}=(2r-1)^2 C_{h_0,w}.            \tag{3}
\]
The inverse six-by-six moment matrix expresses this coordinate
from the six prescribed reads. At least one coefficient of its
last two reads is nonzero: the four polynomial moments
\(B\mathcal P_3\) cannot isolate \(w\) from five other distinct
nonzero donors. Consequently (3) supplies a second independent
left relation in the combined 16 rows. The replay checks a
nonsingular 15-by-15 system selecting 14 base rows and one new
\(U_4\) paired read. The other two base rows then follow by exact
linear dependence, not interval overlap. The remaining three
\(U_4\) paired residuals are strictly nonzero, about
\(1.480\cdot10^{-4},3.555\cdot10^{-5},2.054\cdot10^{-5}\).
These are distinct from the four already-paid \(U_6\) reads.

The exact oriented real values are defined by the six non-midpoint
nodal equations, (1), and (3). The rational ticket gives an
eight-dimensional enclosure of radius \(10^{-57}\).
[exact.py](exact.py) differentiates all eight equations outward,
including the moment solves in (3). It proves scaled center
displacement less than \(2\cdot10^{-108}\) and a whole-box
contraction bound less than \(2\cdot10^{-46}\). Thus
\(x\mapsto x-B_{\mathrm{pre}}F(x)\) self-maps the closed box and
contracts. The norm bound also gives invertibility of
\(B_{\mathrm{pre}}\), proving existence and uniqueness of the
actual root, not just a small residual. Approximately
\((a,b,c_0)=(0.3795388574,0.01433427016,0.004113085436)\).

## Why the physical tableau is exact through eleven

Copy the four old reverse rows with opposite masses \(+1,-1\).
At scalar \(y_i\), start with \(I_{y_i}D_R\) and add
\(\Gamma_{ij}\) times the actual difference between earlier
scalar value and decoder evaluation. At a matched old clock,
also add opposite taps \(\pm\Gamma_{ij}/\lambda_j\) in the
positive and negative columns. The old word values agree,
so those taps cancel exactly in reverse word evaluation.
The normalized negative column literally equals the matched
scalar column. This proves four equal incoming rows after
transposition, including the silent origin pair. The silent
scalar origin becomes the physical forward clock-one row
\(I_1D_F=b_F\) and folds literally with it. There is no other
endpoint fold. The 20 surviving physical rows are strict and
distinct: \(9+4+4+8-5=20\). The attachment uses the actual
signed transposition \(T\) via \((I-TE)D_F\).

For a source \(\rho_\tau\), let \(W\) be the actual reverse
word on its affected path. Two erroneous children would need
at least \(1+6+6=13\) vertices. Expanding just one source and
transposing its path gives the true scalar contribution
\[
 {\cal R}_{\rho}(W)
 =\sum_i\lambda_i[\rho(x_i)(LW)_i-(I_{x_i}\rho)W_i].
\]
The canceled old copies do not appear. The nominal part is
zero by Fubini and degree-eleven scalar quadrature. Words
through length two and their immediate primitives are honest.
Length-three words have honest scalar values, so only
\(E_\rho(\sigma)\) with \(\sigma\in V_3\) remains. A length-four
path starting with a clock and a size-six source leaves only
\(E_\rho(\sigma_4)\) for \(\sigma_4\in B_4\). These single
sources are paid through eleven.

For length four starting with a primitive, size-six \(h\) and
its actual unary size-seven parent \(h^+\) occur with the same
remaining factors. Their difference \(h^+-I_Xh\) is in \(U_4\),
whose \(V_3\) tests are paid. The next primitive old excess
equals \((I_r\sigma/r)Y\) modulo \(B_4\). The two contributions
leave exactly
\[
                C_h\cdot\delta(\sigma)+(I_r\sigma/r)E_h(Y),
\]
which is (2). This proves all ordinary order-eleven identities
algebraically. [profiles.py](profiles.py) checks the source
census using rooted multisets. [literal.py](literal.py) uses
independent canonical leaf graft on the physical rows; it
does not infer exact equality from intervals containing zero.

## Replay

Run ./replay.sh with Python 3 and python-flint (verified with
0.9.0). No network, prior checker, or build is needed. The ticket
contains exact rational data, not rounded stage entries.
No Lean certificate is claimed here.
