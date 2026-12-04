# Four canonical sites in the first seven are impossible in the stationary four/four chart

**Theorem.** Work in the [stationary nonneutral protected four/four pair normal form](../erk12-nineteen-protected-four-four-nonneutral-stationary-pair-normal-form/README.md) at real width nineteen and original ordinary order twelve. At most **three** of physical stages 1–7 are canonical. Equivalently, at least two of the three nondirty unscored sites (the spare \(k\) and the two later-root \(a\)-raws) have appeared by stage 7. In particular, if \(2c_3\ne a\), one of physical 3,6,7 must already be an actual \(a\)-raw. The [separate one-raw exclusion](../erk12-nineteen-protected-four-four-nonneutral-stationary-one-raw-exclusion/README.md) says both such raws precede the earlier honest \(e\)-failure \(j_0\); this note restricts their literal original inlet, not the unrestricted stage interval.

## 1. The four known canonical clocks give one cubic field test per root choice

The physical origin and dirty stage 2 are not canonical. The unequal-amplitude pair at \(2t,\ t=c_3\), in 4,5 must contain a nondirty raw by the [bank census](../erk12-nineteen-protected-four-four-nonneutral-stationary-four-raw-bank/README.md). To have four canonical sites in 1–7, 3,6,7 and exactly one of 4,5 must all be canonical. The raw at 4 or 5 must be the spare, since the numerical clock \(a\) has no canonical score. Thus \(\sigma=2t\ne a\) and neither \(a\)-raw has arrived. The canonical positions 6,7 are distinct. The [true fifth-grade calibration](../erk12-nineteen-protected-four-four-nonneutral-stationary-one-raw-cubic-spectrum/README.md#the-cubic-if-6-and-7-are-both-canonical) only uses these four canonical evaluations for its derivative identity, not its separate earlier one-raw moment equations. For the monic fixed cubic \(p\) it gives
\[
       2t p'(2t)+2p(2t)=0 .
\]
The polynomial for a canonical 4 is \(p(2t)+4p(t)\); the checker verifies its coprimality with this cubic, and \(p(t)p(2t)\ne0\) on every root. Hence the raw is physical 4 and the canonical sites are 3,5,6,7. There are at most three possible \(t\)'s for each fixed choice \(e,a\).

Write \(p_t(x)=p(x)/p(t)\), \(R=p_t(2t)\), \(P_a=p_t(a)\), \(V=\mathbf w/w_3\), and \(U_W=W-V\psi(c/t)\), where \(W=(A/t)((c/t-1)V)\) is the genuine fifth-grade accessory in that calibration. On canonical rows \(U_W=0\), while on the spare
\[
             (U_W)_4=-4(R-V_4)/(3R)\ne0 .
\]
Up to an irrelevant dirty multiple, \(U_W\) spans the genuine fifth accessory, so its reads on the two nondirty \(a\)-raws are nonzero. On that fibre \(V^2-P_aV\) is a scalar multiple of \(U_W\) by the actual sixth-grade square. Use \(D_4(X)\) for the polynomial of the four canonical abscissae in 3,5,6,7; its nonzero scalar normalization is arbitrary. It is known over the field of \(t\): the two normalized sixth/seventh clocks are the two other roots besides 1 of \(p(tS)/p(t)-S^2(2-S)\).

Hereafter use the **physical** integration variable \(X\); \(J\phi(X)=\int_0^X\phi(v)\,dv\). For a scalar polynomial \(F\) of degree at most six let \(H_F\) be the unique quadratic-or-lower polynomial with values \(F(\mu_i)/D_4(\mu_i)\) at the three roots \(\mu_i\) of \(p\). Its denominators are nonzero since the four clock sites are canonical. Whenever a true advance of model \(F\) vanishes at the four early canonical sites, its canonical trace is exactly \(D_4 H_F\): the difference from \(F\) is a multiple of \(p_t\), and the degree-six trace is divisible by \(D_4\). The coefficient of \(V\) in the pure correction at \(a\) is consequently
\[
                 L_F(a)=\frac{D_4(a)H_F(a)-F(a)}{P_a}.       \tag{1}
\]
A separate local \(U_W\)-coefficient is allowed at \(a\); it is never inferred by comparing unrelated fibres.

## 2. Stage 8 cannot be canonical, and its accessory is affine in its amplitude

Take the [actual harmonic column](../erk12-nineteen-protected-four-head-harmonic-honest-cut/README.md) \(Z\) of model \(D(X)=X^2(X-2t)^2\). Its first seven actual reads vanish. Thus \(AZ=0\) through 8 and \(A^2Z=0\) through 9. Put \(F_0=JD,\ F_2=J^2D\). Since \(AZ\) has grade five, \(H_{F_0}\) actually has degree at most one. The checks on the cubic prove its linear coefficient is a unit and its root is not a root of \(H_{F_2}\). Indeed the latter at the cleared linear root gives a polynomial coprime to the cubic in every orientation. A fifth canonical at 8 would be such a common root. Hence stage 8 is the first \(a\)-raw, as the first positive honest fixed failure cannot be earlier than 10.

At the raw 4, the true grade-five correction of \(AZ\) in \(U_W\) is determined by the zero read there, the zero canonical read at 5 on the same clock, and \((U_W)_4\) above: its coefficient is \(\tau=3F_0(2t)/4\ne0\). The fifth-grade accessory coefficient is global, not independently chosen at \(a\). Write \(v_1=V_8,\ u_1=(U_W)_8\). The zero read of \(AZ\) at 8 now yields
\[
 u_1=u_0+v_1 u_s,\qquad
 u_0=-F_0(a)/\tau,\quad u_s=-L_{F_0}(a)/\tau .             \tag{2}
\]

## 3. Four original fifth-grade inputs suffice to decide 9 and 10

Use the following explicit four-parameter family of true grade-five columns, all zero on 1–7:
\[
 \begin{gathered}
 N(X)=D_4(X)(n_0+n_1X),\quad
 q(X)=N(0)/p_t(0)+q_1X+q_2X^2,\quad
 \phi=N-p_t q,\qquad \beta=-3 Rq(2t)/4,\\
 z=\phi(c)+Vq(c)+\beta U_W+\alpha d .
 \end{gathered}
\]
They have model \(\phi\). Four canonical reads vanish by the roots of \(N\), the origin by the choice of \(q(0)\), the spare by the given \(\beta\), and the dirty read by a free \(\alpha\) since \(d_2\ne0\). Rows in what follows are functionals on the four parameters \((n_0,n_1,q_1,q_2)\); they can be checked by the four coordinate choices, not by guessing a physical residual.

For each input write \(F=J\phi,\ H=H_F,\ L=L_F(a)\). Its raw read at 8 is the row
\[
       M_8=M_0+v_1M_1,\qquad
 M_0=N(a)-P_aq(a)+\beta u_0,\quad M_1=q(a)+\beta u_s.        \tag{3}
\]
The advance \(Az\) is zero through 8 and its canonical trace is \(D_4H\) by (1). At a ninth canonical clock \(x\), the row \(H(x)\) would have to lie in \(\langle M_0,M_1\rangle\): the only preceding nonzero input could be 8, and \(D_4(x)\ne0\). In addition \(H_{F_2}(x)=0\). For each three parameter columns the determinant of \(M_0,M_1,H(X)\) is quadratic-or-lower in \(X\). The gcd on the fixed \(t\)-cubic of their pairwise resultants with \(H_{F_2}\) is one (all twenty cases). This excludes a canonical 9. Thus 9 is the second \(a\)-raw; let its values be \(v_2,u_2\). The two amplitudes are distinct and both accessory reads nonzero.

For the grade-six advance the \(U_W\)-coefficient on the \(a\)-fibre may depend on the input but is the *same* at 8 and 9. Eliminating it using \(Az=0\) at 8 and \((Az)_9=A_{98} z_8\) gives the row identity
\[
 (1-u_2/u_1) F(a)+(v_2-v_1u_2/u_1)L
                  -A_{98}M_0-A_{98}v_1M_1=0 .              \tag{4}
\]
The four-by-four determinant of \(F(a),L,M_0,M_1\) really **is zero**. It is not an obstruction. However, the exact rank is three. At each orientation a three-column cofactor vector \((r,b,c,d')\) spans its left kernel on every root of the cubic; \(r,c\) are units in the quotient by the cubic. Equation (4) is not the zero coefficient vector (otherwise \(u_2=u_1\) and \(v_2=v_1\)). Therefore
\[
 v_1=d'/c,\qquad \lambda=b/r,\qquad
 v_2=\lambda+(u_2/u_1)(v_1-\lambda).
\]
The true square gives \(v_2(v_2-P_a)=(u_2/u_1)v_1(v_1-P_a)\). The root \(u_2/u_1=1\) would give coincident amplitudes; the other root is forced:
\[
  w=\frac{\lambda(\lambda-P_a)}{(v_1-\lambda)^2},\qquad
  u_2=w u_1,\quad v_2=\lambda+w(v_1-\lambda).
\]
The checker verifies \(u_1,\lambda,\lambda-P_a,\lambda-v_1,v_2-v_1\) are all units, before relying on the corresponding distinctions. No candidate with coincident raw phases or a zero tap has been divided out.

The two actual input rows are now fixed, \(M_i=N(a)-(P_a-v_i)q(a)+\beta u_i\), \(i=1,2\). Stage 10 has only two possibilities:

* If it is the earlier honest receiver at \(e\), the row \(F(e)\) must lie in \(\langle M_1^{\rm raw},M_2^{\rm raw}\rangle\), since the four original inputs vanished through 7. Here these denote the two fixed *raw* evaluation rows, not the affine coefficient called \(M_1\) in (3). The gcd on the \(t\)-cubic of the four three-column minors is one.
* If it is canonical with clock \(x\), \(D_4(x)\ne0\) and \(H(x)\) must lie in that same span. All four quadratic minors must then vanish at \(x\). Taking the quadratic resultants for pairs of minors and then their gcd with the cubic again gives one.

All replays are in characteristic zero using exact arithmetic over the degree-eight Lobatto field and the cubic quotient. The code only inverts classes after verifying their gcd with the modulus is constant. Thus neither possible physical tenth row exists. This proves the stated prefix exclusion, without claiming all possible three-canonical (or two-canonical) starts are excluded.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B check.py | diff -u check.expected.txt -
