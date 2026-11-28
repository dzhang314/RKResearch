# Inverting the non-origin order-ten head chart

This concerns only the regular ordinary-single-pair, fixed-horizon
split-host chart with normalized reverse chronology
\((0,a,b,c,c,d,e,f,g,h,R)\) and external origin \(Y=1\),
in the branch \(A(1)\ne0\).
The [compact cubic and reciprocal analysis](../erk10-fifteen-nonorigin-cubic/README.md)
and the [head ratios](../erk10-fifteen-split-fixed-q-spectrum/HEAD-SYMMETRY.md)
supply the actual stage conditions used below. In particular the
clocks are distinct except for the indicated repeated pair, the late
pivots are nonzero, the host has \(V_c(R)\ne0\), and
\(\Theta=\xi\widehat A\) with \(\xi\ne0\). When it comes to existence,
the exact physical chronology and score guards must still be checked.
No new rational 15-stage tableau or global lower bound is asserted.

## A canonical late pencil; the apparent third linear solve is singular

Use \(I(P)=\int_0^1 P(Y)\,dY\) as a polynomial functional. Write
\[
\begin{gathered}
 B=Y(Y-1)(Y-c),\quad X=Y(Y-c),\quad M=X^2,\quad J_M'=M,\ J_M(0)=0,\\
 T=(Y-f)(Y-g)(Y-h),\quad U=(Y-g)(Y-h)(Y-R),\quad
 F=(Y-R)T=(Y-f)U,\\
 \omega=(D-1)/c,\qquad
 D=210c^4-336c^3+168c^2-28c+1,\qquad V=V_c=\sum_{i=0}^3 v_iY^i .
\end{gathered}
\]
The two true late constraints are
\(I((Y-1)J_M U)=0\) and \(I((Y-1)(Y-f)M U)=0\).
The normalized first three moments satisfy
\[
 \det\!\big[I(Y^j G_i)\big]_{i,j=0}^2
  =\frac{c^2v_3}{80015040000},\qquad
 (G_0,G_1,G_2)=((Y-1)J_M,(Y-1)M,Y(Y-1)M).
\]
The determinant is nonzero over \(\mathbb Q\) for \(c\ne0\):
the cubic \(-v_3/15=42c^3-56c^2+21c-2\) is projectively
rootless modulo 17. The polynomial \(V\) annihilates all three
functionals (the last two also follow directly from the terminal
moments below). Normalizing the unique degree-at-most-two
direction \(W_f\) by
\[
 I(G_0W_f)=0,\qquad I(G_1W_f)=1,\qquad I(G_2W_f)=f
\]
therefore gives the exact affine pencil
\[
 U=U_*+\lambda W_f,\quad U_*=\frac{V}{v_3},\qquad
 \lambda=I(G_1 U)\ne0.
\]
The direction coefficients are affine in \(f\). If \(R\) is given,
\(\lambda=-U_*(R)/W_f(R)\); the denominator is necessarily nonzero
by the actual guard \(V(R)\ne0\). This avoids solving the outer
cubic for a marked host chosen only at the end.

## Inverse head/tail compatibility on that pencil

Let \(Q=(Y^2-sY+p)P_\tau\), \(P_\tau=X+\tau(1+\omega Y)\),
\(\tau=de,\ s=a+b,\ p=ab\).
Use \(L_j=I(Y^jBF)\). The late \(f\) condition is \(L_2=cL_1\).
From the actual head cofactor write
\[
 A_0(Y)=k+\ell Y,\quad \widehat A=\tau A_0,\quad
 k=L_1-cL_0,\qquad
 \ell=L_0-(\omega+2/c)L_1,\quad k+c\ell=-DL_1 .
\]
These are the same scaled coefficient formulae as
\(k=I(B(Y-c)F)\), \(\tau\ell=R E_0-E_1-2\tau k/c\)
in the forward chart, because
\(E_1-R E_0=I(BFP_\tau)=\tau(L_0+\omega L_1)\).
Put \(n=(Q(c)+D Q(0))/(cD)\); then the true head factor
\(\tau N_0\) is \(Q(0)-nY\).
The fixed centre and the computations below have \(D\ne0\),
which is retained as a guard in this rewrite.

For fixed \(Q\), set \(m_i=I(Y^i BQ)\), and define
\[
 \nu_F(Y)=I_Z\!\left[B(Z)Q(Z)\frac{F(Z)-F(Y)}{Z-Y}\right],\qquad
 H(Y)=m_0v_3Y^2+(m_0v_2+m_1v_3)Y+(m_0v_1+m_1v_2+m_2v_3).
\]
The upper three coefficients of \(\nu_F V\) give exactly \(H\)
as its quotient on division by \(F\). In particular
\(\nu_F V-HF\) is **linear in all coefficients of \(F\)** and has
degree at most three, including for nonmonic directions.
Define the linear map
\[
 j_*=I(YBXF)-\ell n,\qquad
 \mathcal K(F)=(\nu_F-j_*)V-HF .
\]
Here \(Q\) is monic; for a homogeneous quartic-coordinate column,
multiply the first term of \(j_*\) by \([Y^4]Q\).

We check the head equation in this formulation. For a test
polynomial \(P\) put
\[
 \eta_P(Y)=I_Z\!\left[B(Z)P(Z)\frac{Q(Z)-Q(Y)}{Z-Y}\right].
\]
The common exact head ratios demand
\[
 \operatorname{rem}_{Q}\big(X(Y-R)\eta_T+A_0(Q(0)-nY)\big)=0 .
\]
By \(Y\eta_T\equiv\eta_{ZT}-I(BTQ)\pmod Q\), this remainder is
\(\operatorname{rem}_{Q}(X\eta_F)-I(BTQ)X+A_0(Q(0)-nY)\).
The quotient of \(X\eta_F\) upon division by \(Q\) is exactly
\(L_0Y+k\), determined by the two largest degrees. The displayed
remainder vanishes at zero and at \(c\): at zero use
\(A_0(0)=k\); at \(c\) use \(A_0(c)=-DL_1\) and
\(Q(0)-nc=-Q(c)/D\). Its degree is at most two, by \(L_2=cL_1\).
Its quadratic coefficient is
\(I(YBXF)-I(BTQ)-\ell n\).
Thus the head condition is exactly \(I(BTQ)=j_*=\nu_F(R)\).

At the other three late roots \(z=f,g,h\), the actual cardinal
satisfies \(\nu_F(z)-\nu_F(R)=(z-R)\mu_z\).
Consequently the two nonlinear tail forms together with the
head condition are equivalent to
\[
                    \mathcal K(F)=\rho\,Y(Y-R)A_0(Y),
                    \qquad \rho\ne0 .                      \tag{1}
\]
Indeed the right side at \(R\) forces the head condition since
\(V(R)\ne0\). At the other sites, divide by \(z(z-R)\) and recover
\(\Theta(z)=\mu_z V(z)/z\) proportional to \(A_0(z)\).
Conversely these four first-degree cardinal equalities give (1)
by interpolation in degree at most three. See the
[reciprocal proof](../erk10-fifteen-nonorigin-cubic/README.md#why-the-true-reciprocal-moments-are-automatic)
for the actual three nonlinear pairings after these scalar tests.

There is a mandatory singularity, not a free generic third
linear solve for \(U\). In fact **\(\mathcal K((Y-f)U_*)=0\) for every
quartic \(Q\)**. On this \(F\) the formal \(\mathcal K\) is a multiple
of \(V\), so its checked degree bound reduces it to
\((\nu_F(f)-j_*)V\). The terminal identities
\[
 I(BV)=\frac{D+1}{840},\qquad I(Y^j BV)=\frac{c^j}{840}
      \quad (1\le j\le3)
\]
give \(A_*=-cD(Y-f)/(840v_3)\), and
\[
 \nu_F(f)=\frac{I(BQ V)}{v_3}
 =\frac{I(Y^4BV)+(Q(c)-c^4+DQ(0))/840}{v_3}=j_*
\]
for monic \(Q\). This holds homogeneously in the quartic
coordinates as well. Thus \(\mathcal K(F)=\lambda K_1\) where
\(K_1=\mathcal K((Y-f)W_f)\). Meanwhile \(A_0=A_*+\lambda A_1\)
is affine in \(\lambda\); (1) is precisely
\[
          K_1(Y)=\rho_1Y(Y-R)(A_*+\lambda A_1)(Y),
                  \qquad \rho_1\ne0.                       \tag{2}
\]
The direction polynomial \(K_1\) is linear in \(Q\) and its
coefficients have degree at most two in \(f\).
The known degree-12 algebraic centre replays this inverse
identity and pays the head pivot below.

**Pinned-clock options.** Pin rational \(c,d,a,f\) and set
\(e=(c-d)/(1+\omega d)\). The relation \(K_1(0)=0\) has the
form \(J_0 ab-J_1(a+b)+J_2=0\) independent of the outer scale.
If \(J_0 a-J_1\ne0\), this gives the other head clock
\(b=(J_1 a-J_2)/(J_0 a-J_1)\) rationally, before either late
square test. Try each rational root \(R\) of \(K_1/Y\), pay
\(V(R)W_f(R)\ne0\), compute \(\lambda\), and check the affine
proportionality in (2). The remaining late square splits
\(U/(Y-R)\). The two root orderings then go to the actual
chronological decoder. Alternatively pin \(c,d,f,R\):
\(K_1(0)=K_1(R)=0\) are two linear equations for \(s,p\).
With their Cramer pivot the two head clocks split by
\(s^2-4p\) and only the affine proportionality remains before
the late square. Degenerate Cramer branches are retained
for necessary conditions: if the pivot vanishes, both
numerators vanish on an actual solution.

## Exact cuts improving the inverse guards

The normalized \(P_3\) in the first-tail transition and the
terminal cubic \(V_c\) have no common rational root.
For this, use the numerator
\(30(J_M(Y)\operatorname{CL}(c)-J_M(c)\operatorname{CL}(Y))
     /(cY(Y-c))\) for \(P_3\), where
\(\operatorname{CL}(Y)=Y(1-14Y+56Y^2-84Y^3+42Y^4)\).
It is a polynomial of bidegree \((5,3)\) in \((c,Y)\).
Its simultaneous zero test with \(V_c(Y)\) excludes all 196
pairs of projective residue points modulo 13; neither \(c\)
nor \(Y\) need be 13-integral. Thus in this regular rational
non-origin chart \(V(f)\), \(A(f)\), and the actual
\(\eta_f\) are nonzero: the tail cardinal equates their
zeros and the \(f\)-transition equates \(A(f)=0\) to
\(P_3(f)=0\). Also \(V(0)\ne0\) by a projective test modulo 2.
The exact polynomial identities and finite arithmetic are replayed.

A proposed way to make the head direction independent of \(b\)
would use a rank-one triple of moments. It cannot occur on
**any** rational split input:
\[
 \big(I(BG),I(YBG),I(Y^2BG)\big),\quad
 \big(I(YBG),I(Y^2BG),I(Y^3BG)\big),
 \qquad G=(Y-d)(Y-e)(Y-a)
\]
are always linearly independent. A nontrivial dependence
would give a nonzero rational-split polynomial
\((Y-c)G(\alpha+\beta Y)\), of degree at most five,
orthogonal to \(1,Y,Y^2\) for weight \(Y(1-Y)\).
This includes \(\beta=0\), a projective infinity factor.
Such Jacobi orthogonality is impossible by the separate
[projective coefficient obstruction](JACOBI.md), which
also implies that the first three moments of a rational-split
monic \(Q\) are not all zero. This is not an ERK stage
exclusion outside the indicated moment shortcut.

## An infinite rational outer fibre that has no completion

At the linear-direction specialization \(c=1/2,\ f=2\),
\[
 U_* = Y^3-\tfrac75Y^2+\tfrac12Y-\tfrac1{30},
 \qquad W_f=3360-5040Y .
\]
Up to the squared denominator \((W_f(R)/336)^2\), the true
late quadratic discriminant equals
\[
 \mathscr T(R)=(3R-2)(75R^3-60R^2+7R-8).
\]
The double cover \(w^2=\mathscr T(R)\) is explicitly elliptic:
\(x=-70/[3(R-2/3)]\), \(y=(-70/3)w/(R-2/3)^2\) give
\[
 y^2=x^3+81x^2-6300x+122500 .
\]
The rational boundary point \(Q=(-100,750)\) has \(R=9/10\)
and forbidden \(g,h=0,1/2\), but its double is
\((144,-1970)\), with fully paid
\[
 (R,g,h,\lambda)=(109/216,\ 122/135,\ -1/120,\ 64969/5878656000).
\]
The three host choices and both remaining clock orderings pay the
actual late and non-origin guards. The third multiple has
\(x=-2725/3721\); its image under the integral short model
\(x'=9x+243,\ y'=27y\) is nonintegral. By Lutz–Nagell,
\(Q\) is nontorsion. (One may equivalently use the elementary
DVR denominator growth of the formal group.) Thus infinitely
many distinct projected \(R\) are rational and avoid the
finitely many guard zeros. This is an exact constructive
outer family, not just a finite anchor screen.

Despite these outer points, the **entire regular fixed fibre is
impossible over \(\mathbb Q_3\)**. On this fibre let \(\Delta,S,P\)
be the Cramer denominator/head sum numerator/product numerator
from \(K_1(0)=K_1(R)=0\), and let \(\widetilde K\) be the vector
of coefficients of \(\Delta K_1\). Write
\[
 k_{\rm num}=k_* W_f(R)-k_1 U_*(R),\quad
 \ell_{\rm num}=\ell_* W_f(R)-\ell_1 U_*(R).
\]
Here \(A_1=k_1+\ell_1Y\). The necessary \(C\) is the primitive
integer numerator of
\[
 [k_{\rm num}\widetilde K_3-
   \ell_{\rm num}(\widetilde K_2+R\widetilde K_3)]/R .
\]
The head square polynomial is
\(\mathscr H=((256S)^2-4(256P)(256\Delta))/R^2\);
the factors \(256\) and \(R^2\) preserve a square condition.
The inner square is \(\mathscr I=49\tau^2-36\tau+4\).
The replay derives all four literal coefficient arrays.
Their bidegrees in \((R,\tau)\) are \((4,3),(4,4),(4,0),(0,2)\)
for \(C,\mathscr H,\mathscr T,\mathscr I\). When \(\Delta=0\)
on a true solution, both Cramer numerators are zero, so the
head square and \(C\) tests still pass; this case is not divided
away. Only the literal guard \(R\ne0\) was used in forming
the normalized \(C\) and \(\mathscr H\).

Homogenize in both coordinates and reduce primitive
projective representatives modulo \(3^j\). The homogeneous
degrees of the three square tests are even in each
variable separately. A 3-adic square integral at this stage
has an integral square root, and independent primitive
rescalings introduce only unit squares.
The canonical projective representatives are
\((x,1)\) and \((1,3x)\); each residue class lifts by
every increment \(0,3^j,2\cdot3^j\) in its free coordinate.
Tests are \(C=0\) and three square residues, **including zero**.
The complete successive counts are
\[
                          2,\ 3,\ 9,\ 9,\ 18,\ 0 .
\]
In particular poles, head-pivot zeros, collisions in residue,
and square-valuation possibilities have all been retained.
The two independent square checks are explicit set-of-squares
arithmetic and the equivalent valuation/unit test at the
prime 3. This closes just the \(c=1/2,\ f=2\) non-origin fibre. The same obstruction has a [short valuation proof](VALUATION.md),
which also explicitly excludes the full open \(3^{20}\) residue box
around these two anchors.

## Replay and Lean scope

    S=../erk10-fifteen-split-fixed-q-spectrum
    python3 -B replay.py "$S" ../erk10-fifteen-nonorigin-cubic ../erk10-fifteen-nonorigin-center | diff -u inverse-exact.txt -
    python3 -B projective729.py "$S" | diff -u projective-exact.txt -
    bin=$(mktemp)
    g++ -std=c++17 -O2 orthogonal-split.cpp -o "$bin"
    { "$bin" 2 16; "$bin" 3 27; } | diff -u orthogonal-exact.txt -
    rm -f "$bin"

From the overlay or repository root, check with
Lean 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1:

    lean --threads=1 ai-generated/lean/RKCert/ReviewedNative/ERK10NonOriginInverseScalars.lean
    lean --threads=1 ai-generated/lean/RKCert/ReviewedNative/ERK10HalfTwoFibreScalars.lean

These are core scalar proofs. They do not assert a native
full-tableau necessity theorem, a formal elliptic group bridge,
or that the open rational 15-stage problem is closed.
