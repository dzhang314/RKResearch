# The honest later Q-score cannot be original stage 16 in the nonstationary paired canonical case

**Statement.** Assume the real strictly explicit width-19 tableau of ordinary order twelve, the neutral complementary four/four case with the genuinely nonliteral paired canonical later-\(Q\) fibre, and \(hA\ne0\), exactly as in the [exterior-tap theorem](../erk12-nineteen-protected-four-four-neutral-complementary-paired-honest-sixteen-exterior-tap/README.md). Then the honest later-\(Q\) stage \(H\) cannot be stage 16.

If \(H=16\), the exterior-tap theorem places the honest first score \(a\) at stage 12. The [stage-13 exclusion](../erk12-nineteen-protected-four-four-neutral-complementary-paired-honest-sixteen-p-thirteen/README.md) rules out the honest \(P\)-score \(c\) at 13. We rule out the four remaining orders of the honest \(P\)-stage \(C\), exterior raw stage \(I\), and canonical later-\(Q\) raw stage \(R\) at 13–15:
\[
                 I,C,R;\quad R,C,I;\quad I,R,C;\quad R,I,C .
\]
Throughout, \(H,d,e\) are the original 16,17,18 and the terminal is 19. Physical order need not be numerical clock order. This excludes the stated honest-16 case, not all width-19 tableaux.

The proof has one unknown abscissa and **three** unknown internal taps. The ordinary adjoint identities determine the rest of the tail needed below from those taps. Forward order conditions and one further adjoint identity give five linear equations in the three taps. Two inconsistent minors will exclude every admissible abscissa.

## 1. The unknown column entries and their exact continuation

Use \(v=1-c,\ t=1-q,\ y=1-d,\ x=1-e,\ z=Y_I\), where \(q\) is the shared abscissa of \(R,H\); \(z\notin\{v,t,y,x\}\) by the genuine exterior hypothesis. In this argument \(C\) as a *stage label* means the row at abscissa \(c\), not a matrix action. We retain the notation \(\beta_i\) for the ordinary nonzero weights on the fixed honest nodes. The paid quantities \(\tau,\chi,E,\mathcal C(z),\mathcal Q(z),K_q\) are the ones in [§1 of the stage-13 argument](../erk12-nineteen-protected-four-four-neutral-complementary-paired-honest-sixteen-p-thirteen/README.md#1-actual-selectors-from-the-first-a-column). The formulas for these quantities did not assume \(c=13\): they used only the stage-12 \(a\)-column, the \(H,d,e\) suffix, and the two nonzero first-score taps, all unchanged. In particular,
\[
 h_c=\frac{\mathcal C(z)}{v-z},\qquad
 h_d=-\beta_d y^2/\chi,\qquad h_e=-\beta_e x^2,\qquad
 Z_H=\frac{K_q(t-z)}{\mathcal Q(z)}.
\tag{1}
\]
Both \(\mathcal C,\mathcal Q\) are affine and nonzero at the actual \(z\).

As in that argument, write equations in local units: \(\mu_i\coloneqq h_i\) on \(C,I,R,d,e\) and \(\mu_H\coloneqq1\); write \(\widehat A_{ij}\coloneqq\mu_i A_{ij}/\mu_j\), divide row coefficients by \(\mu_i\), and multiply column values by \(\mu_i\). This rescales the equations only. Among the internal rows \(C,I,R\), we have \(\widehat h=1\) and \(\widehat b_C=\beta_c/h_c,\ \widehat b_I=\widehat b_R=0\). On \(H,d,e\) the rows \(\widehat h,\widehat b\) are \((0,1,1)\) and \((\beta_q,\beta_d/h_d,\beta_e/h_e)\). At every stage in this tail, \(\widehat\gamma_j=(\widehat b_js_j^2+\widehat h_j)/2\) for \(\gamma=bYA\), with \(s_j\) its reflected abscissa. The genuine generator of \(K\) is normalized by \(k_H=1\) and has \(\widehat k_R=-Z_H,\ \widehat k_I=\widehat k_C=\widehat k_d=\widehat k_e=0\).

For an internal order \(j_0,j_1,j_2\), keep \(\widehat A_{j_1j_0},\widehat A_{j_2j_0},\widehat A_{j_2j_1}\) completely free. At each internal column \(j\), subtract the internal successors' actual contributions from the three identities
\[
 \sum_i\widehat b_i s_i\,\widehat A_{ij}=\widehat\gamma_j,\qquad
 \sum_i\widehat b_i s_i^2\,\widehat A_{ij}=\widehat b_js_j^3/3+E(s_j),
 \qquad
 \sum_i\widehat h_i\,\widehat A_{ij}=\tau(s_j-x).
\tag{2}
\]
Only \(H,d,e\) can still contribute; the terminal has reflected zero and zero \(h\). In the row order in (2), the three-by-three coefficient matrix is
\[
 \begin{pmatrix}
 \beta_q t&\widehat b_d y&\widehat b_e x\\
 \beta_q t^2&\widehat b_d y^2&\widehat b_e x^2\\
 0&1&1
 \end{pmatrix}.
\tag{3}
\]
It has nonzero constant determinant for every fixed clock order, checked in the exact field below. Equations (2) therefore express the \(H,d,e\) entries of each column as affine functions of the three unknown internal taps. There is no assumption that any of those taps is nonzero.

## 2. Five requirements on the same three unknowns

Use the two genuine numerical inputs \(Z_6\in E_6,\ Z_7\in E_7\) from the [selector construction](../erk12-nineteen-protected-four-four-neutral-complementary-paired-honest-sixteen-p-thirteen/README.md#1-actual-selectors-from-the-first-a-column). In the local units their \(R,H\) coordinates are \(1,Z_H\). For \(Z_6\) compensate the \(h\)-read by minus the Lagrange cardinals at \(t\) on \(z,v,y,x\) (the actual \(I,C,d,e\)); for \(Z_7\) use \(z,y,x\) (the actual \(I,d,e\)). All other coordinates vanish. Let \(P_6,P_7\) be their degree-at-most-six scalar models, interpolated on the seven original honest nodes using the **unscaled** stage values. The cited membership and model proof uses the original annihilators and quadrature, not the internal order.

Write \(J\) for integration from zero and \(G=JF\) for the primitive of the monic polynomial \(F\) on the six fixed nonterminal nodes. At \(a\), both advances vanish by actual strictness. At ordinary honest nodes, the difference between \(AZ_6\) and \(JP_6\) is a constant multiple of \(G\); the difference between \(AZ_7\) and \(JP_7\) is \(G\) times an affine polynomial. Eliminating those coefficients gives the first three affine equations:
\[
 \begin{aligned}
 (\widehat A\widehat Z_6)_C
   &=h_c\,[JP_6(c)-G(c)JP_6(a)/G(a)],\\
 (\widehat A\widehat Z_6)_H
   &=JP_6(q)-G(q)JP_6(a)/G(a),\\
 (\widehat A\widehat Z_7)_H
   &=\mathcal B(P_7)+\frac{G(q)(q-a)}{G(c)(c-a)}
                     (\widehat A\widehat Z_7)_C/h_c ,
 \end{aligned}
\tag{4}
\]
where
\[
 \mathcal B(P)=JP(q)-G(q)
 \left[\frac{JP(a)}{G(a)}\frac{q-c}{a-c}
       +\frac{JP(c)}{G(c)}\frac{q-a}{c-a}\right].
\]
In particular the actual advance at \(C\) is **not** set to zero: one or both raw stages precede it in these four orders.

For the two remaining equations use \(r_2=\gamma YA-\gamma Y^2/4\in K+hP_2(Y)\) from the original fourth annihilator. Its literal values at \(H,d,e\) were calculated from their successors alone in [§2 of the stage-13 argument](../erk12-nineteen-protected-four-four-neutral-complementary-paired-honest-sixteen-p-thirteen/README.md#2-keep-and-eliminate-the-actual-raw-to-raw-edge). Thus at each internal \(j\),
\[
 \frac{\widehat r_{2,j}-r_H\widehat k_j-L_0(s_j-x)}
 {(s_j-y)(s_j-x)}=\sigma,\qquad
 \widehat r_{2,j}=\sum_i\widehat\gamma_i s_i\widehat A_{ij}
                       -\widehat\gamma_js_j^2/4 ,
\tag{5}
\]
where \(L_0=\tau y^2/(4x)\) and
\[
 r_H=\frac{\beta_q t^2}{2}
 \left[-\frac{ty}{3x-2t}\left(\frac{2t}{3}-x\right)-\frac{t^2}{4}\right].
\]
Indeed at \(e\) the normalized read is zero, at \(d\) it is \(L_0(y-x)\); the value at the \(h\)-silent \(H\) fixes the \(K\) component even when that value is zero. Subtract the first and second expressions in (5) and then the second and third in true physical order to eliminate \(\sigma\).

## 3. Exact univariate inconsistency

Arrange (4) and these two differences, in that order, in five rows with columns the three tap coefficients and the constant term. Every actual solution makes all four-by-four minors zero. It suffices to retain the minors on rows \((1,2,3,4)\) and \((1,2,4,5)\).

All fixed abscissae belong to one explicit number field; the real moving clock \(z\) is not assigned a numerical value. For clarity about the degree in \(z\), multiply each row by the nonzero factor
\[
             T(z)\coloneqq\mathcal C(z)\mathcal Q(z)(z-v)(z-y)(z-x).
\tag{6}
\]
Each resulting entry is a polynomial of degree at most ten (a loose bound). Here are the denominator and degree checks.

* Multiplication by \(\mathcal C\) makes every solved column entry in (2) degree at most two: only \(C\) has a nonzero internal \(\widehat b\), and its clock \(v\) is fixed. The moving internal stage \(I\) has \(\widehat b_I=0\). The two appearances of \(\mathcal C\) from \(\widehat b\) can never multiply each other in (2).
* The \(I\)-entry of \(\widehat Z_6\) has denominator \((z-v)(z-y)(z-x)\) and constant numerator; for \(\widehat Z_7\) omit \(z-v\). The scaled \(C\)-entry of \(\widehat Z_6\) is proportional to \((t-z)/(v-z)\), and for \(\widehat Z_7\) it is zero. On the honest scores \(C,H,d,e\) the unscaled model coefficients are constant multiples of \(t-z\) divided respectively by \(\mathcal C,\mathcal Q,y-z,x-z\) (or zero). In (4) the extra \(h_c\) can occur only multiplying the model there, not a solved entry; in the last row the \(C\)-advance divided by \(h_c\) involves only the unsolved internal taps. Thus (6) clears (4) without a repeated pole.
* For (5), multiplication by \(\mathcal C\) makes the uncorrected \(\widehat r_{2,j}\) degree at most three. The only \(K\) correction with a possible pole is at \(R\) through \(\mathcal Q\); the only nonconstant quadratic denominator in (5) is at \(I\), through \((z-y)(z-x)\). In all three checks the maximum numerator growth after (6) is less than or equal to ten.

Hence the two determinants have degree at most 40. The replay interpolates each from 41 guarded rational arguments in the **exact number field** and checks two additional arguments. It removes only factors of \(\mathcal C,\mathcal Q,z-v,z-y,z-x,z-t\). All are nonzero at the actual \(z\). The Euclidean algorithm in the same characteristic-zero polynomial ring gives constant gcd in every case. The residual degrees are five and four in the order \(I,C,R\), and five and five in the other three orders. This contradicts the two necessary simultaneous zeros.

### The fixed splitting field and orientation count

If \(u=2c-1\), the fixed clock equation is \(u(33u^4-30u^2+5)=0\). Label its roots \(0,\pm\alpha,\pm\beta\), where \(\alpha^2+\beta^2=10/11\), \(\alpha^2\beta^2=5/33\). The splitting field has degree eight: over \(\mathbb Q(\sqrt{15})\), the two squared roots are conjugate with nonsquare rational norm \(5/33\). Adjoining \(\alpha\) therefore doubles the degree, and this does not adjoin \(\sqrt{5/33}\). In fact an element of that quadratic extension whose square is \(5/33\) lies either in the base or in \(\alpha\) times the base. The first is impossible by the square classes of \(5/33\) and 15; the second would make \(\beta^2\) a square in the base. Adjoining \(\beta\) doubles the degree again. The eight embeddings exchange the two pairs and independently exchange their signs. Thus there are fifteen orbits on the 120 ordered tuples \((a,q,c,d,e)\).

The exact representation uses \(w=\alpha+2\beta\), which satisfies
\[
 131769w^8-1197900w^6+3314190w^4-2689500w^2+30625=0.
\]
The field is recovered from
\[
 \alpha=\frac{363w^4+330w^2+875}{4356w^3-9900w},
 \qquad \beta=(w-\alpha)/2 .
\]
These follow from the displayed square and product identities; the denominator does not vanish (it would force \(w^2=25/11\) or zero, neither a root of the degree-eight equation). This gives all 60 exact gcd checks: fifteen orbits and four internal orders. No sign test on a putative real \(z\), reduction of such a \(z\), or assumption of algebraicity of the original tableau is required.

### Replay

Run from this directory with Python 3 and python-flint (tested with 0.9.0):

    sha256sum -c SHA256SUMS
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
    python -B modular.py | diff -u modular.expected.txt -

The first check is the proof computation in the fixed characteristic-zero splitting field. The second is a separate modular audit of the tail matrix on all 120 physical clock assignments at 479. A modular coincidence at one assignment is not used to assert or deny a characteristic-zero solution.
