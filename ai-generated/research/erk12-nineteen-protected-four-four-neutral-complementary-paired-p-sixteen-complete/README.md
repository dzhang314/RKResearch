# No nonstationary original P-score at physical 16 in the paired canonical ERK12 case

**Result.** Retain the real strict width-19 ordinary order-twelve original protected neutral complementary four/four hypotheses of the [paired nonliteral ingress](../erk12-nineteen-protected-four-four-neutral-complementary-two-accessories-paired-nonliteral/README.md). In particular \(F=QP\), both positive \(Q\)-roots carry the original early pairs 4/5 and 6/7, the actual one-dimensional \(K\) fibre is genuinely nonliteral, and there is an actual canonical \(w=P(q)\) peer at the later positive \(Q\)-clock \(q\). If \(hA\ne0\), original stage 16 cannot be a positive \(P\)-score.

Here \(a\) is the first positive honest score (the earlier \(Q\)-score), \(H\) is the honest \(q\)-score, \(R\) is the third and canonical raw at \(q\), \(I\) the sixth exterior raw, and \(c,d,e\) the ordinary \(P\)-scores in their physical order. We write \(C\) for the stage at \(c\) in a stage subscript. As in the [canonical suffix restriction](../erk12-nineteen-protected-four-four-neutral-complementary-nonliteral-tail/README.md), \(e= c_{18}\), the terminal is 19, and the penultimate \(d\)-score is 16 or 17. Thus the assertion has three cases:

| Stage 16 | Stage 17 | Internal stages 13–15 | Replay |
|---|---|---|---|
| \(C\) | \(d\) | \(I,H,R\) | \(\texttt{early\_p.py}\) |
| \(d\) | \(R\) | \(I,C,H\) | \(\texttt{canonical\_raw.py}\) |
| \(d\) | \(I\) | \(C,H,R\) | \(\texttt{exterior\_raw.py}\) |

Each replay covers all six orders of its internal stages. The proof writes down genuine affine equations for the three internal taps, and excludes consistency by two small minors. First we earn the first-score chronology and the nonzero denominators used to form those equations.

## 1. Original moments and scalar models

Write \(x=1-e,\ y=1-d,\ v=1-c,\ t=1-q,\ z=Y_I\) and let \(K_\xi=A_{\xi,a}\) be the fixed original first-score taps at \(\xi=c,q,d,e\), as in the [first-score moment proof](../erk12-nineteen-protected-four-four-neutral-complementary-paired-nonstationary-adjacent/README.md#1-three-genuine-adjoint-reads-at-the-first-honest-score-fix-a-scalar-decoder). The exterior clock is distinct from \(v,t,y,x\); no exclusion of \(z=0\) is assumed. Let \(\beta_\xi\) be the ordinary Lobatto weight at the indicated honest score, \(J\) denote integration from zero, and \(G=JF\). With \(\gamma=bYA\), set
\[
 B_\xi\coloneqq\beta_\xi(1-\xi)^2K_\xi/2,\qquad
 S_d\coloneqq B_d-\gamma_d K_d=-h_d K_d/2 .
\tag{1}
\]
The comparison of the three actual moments in the \(a\)-column applies to either tail law: \(h_a=0\), there is no \(K\) at \(a\), and the actual \(\gamma\)-row has the same density \(Y^2/2\) through grade nine. Its last \(e\)- and terminal coefficients are zero. The three moments after subtracting the fixed contributions at \(c,q\) have targets \(S_d y^j+B_e x^j\) for \(j=0,1,2\). Projecting by \((Y-v)(Y-t)\) gives
\[
 \gamma_I A_{I,a}(z-v)(z-t)=S_d(y-v)(y-t)+B_e(x-v)(x-t).
\tag{2}
\]
The equality holds even if \(I\) is earlier (and then \(A_{I,a}=0\)). Solving the same moments at \(v,t,z\) yields
\[
 \begin{aligned}
 \mathcal C(z)&\coloneqq
 \frac{2\bigl[S_d(y-t)(y-z)+B_e(x-t)(x-z)\bigr]}{K_c(v-t)},\\
 \mathcal Q(z)&\coloneqq
 \frac{2\bigl[S_d(y-v)(y-z)+B_e(x-v)(x-z)\bigr]}{t-v},\\
 h_c&=\frac{\mathcal C(z)}{v-z},\qquad
 Z_H=\frac{K_q(t-z)}{\mathcal Q(z)}.
 \end{aligned}
\tag{3}
\]
Both affine numerators are nonzero at the actual tableau, by the full \(P\)-fibre and the nonzero original canonical tap from \(a\) to \(R\).

These formulas give the same two genuine numerical selectors \(Z_6\in E_6\), \(Z_7\in E_7\) as in the [honest-16 selector argument](../erk12-nineteen-protected-four-four-neutral-complementary-paired-honest-sixteen-p-thirteen/README.md#1-actual-selectors-from-the-first-a-column). Use the normalized \(R,H\) values \(1,Z_H\), compensated by minus the Lagrange cardinals at \(t\) on \(z,v,y,x\) for \(Z_6\) or \(z,y,x\) for \(Z_7\), at the true \(h\)-active coordinates \(I,C,d,e\) or \(I,d,e\), respectively. These normalizations use \(\mu_i=h_i\) on \(C,R,I,d,e\) and \(\mu_H=1\). Thus \(\widehat A_{ij}=\mu_i A_{ij}/\mu_j\), row coefficients are divided by \(\mu_i\), and selector values are multiplied by \(\mu_i\). The scalar models \(P_6,P_7\) are the degree-at-most-six interpolants of the **unscaled** values at the seven honest nodes. The original membership and model proof is unchanged: it uses \(K+hP_3\), \(K+hP_2\), and the paid ordinary moments. These spaces and the grade-seven and -eight pure traces do not depend on the order within 13–15.

## 2. Earlier P at 16: earn the first-score location and the movable clock

Suppose \(C=16\) and \(d=17\). The [adjacent-final-score law](../erk12-nineteen-protected-four-four-neutral-complementary-nonstationary-tail-law/README.md#1-the-two-final-scores-are-the-adjacent-original-rows-17-and-18) gives
\(\chi=1+2\tau(y-x)/x\ne0\), \(h_d=-\beta_d y^2/\chi\), \(h_e=-\beta_e x^2\), and \(E(s)=s/3+\tau(2y/(3x)-1)(s-x)\). Here \(hA=h\tau(Y-x)\) and \(bY^2A=bY^3/3+hE(Y)\). Define
\[
 \begin{aligned}
 A_v&\coloneqq(1-2\tau)v+3\tau y,\\
 G_v&\coloneqq [1-2\tau+2\tau(\tau+1)y/x]v-\tau y(2\tau-1),\\
 H_c&\coloneqq-\beta_c v^2 A_v .
 \end{aligned}
\tag{4}
\]
The literal law at 16 is \(\beta_c v^2 A_v+h_cG_v=0\). The two polynomials \(A_v,G_v\) have unit gcd in every fixed orientation (checked before use), so neither vanishes in an actual tableau with \(h_c\ne0\); hence \(h_c=H_c/G_v\).

Put
\[
 u\coloneqq\frac{2B_d(y-t)}{K_c(v-t)},\qquad
 w_0\coloneqq\frac{2B_e(x-t)}{K_c(v-t)} .
\]
Then \(\chi\mathcal C(z)=u(y-z)+\chi w_0(x-z)\). Define three polynomials in the true slope \(\tau\):
\[
 \begin{aligned}
 D&\coloneqq H_c\chi-G_v(u+\chi w_0),\\
 N&\coloneqq H_c\chi v-G_v(uy+\chi w_0x),\\
 M&\coloneqq u(y-v)+\chi w_0(x-v).
 \end{aligned}
\tag{5}
\]
If \(M=0\), the formula for \(h_c\) in (3) gives \(h_c=(u+\chi w_0)/\chi\), hence \(D=0\). Their fixed-coefficient gcd is one. Thus \(M\ne0\); it is a nonzero constant multiple of \(\chi\) times the right side of (2). This proves \(I\) follows \(a\). Since the three other positive scores, \(H\), and \(R\) also follow \(a\), the original \(a\)-score is 12. Next (3) gives \(Dz=N\), and \(N-vD=-G_v M\ne0\) makes \(D\ne0\). This earns \(z=N/D\) in the original tableau.

For each original internal column \(j\), the last-three system solves the taps from \(C,d,e\). Write its first unknown as \(\widehat A_{Cj}/H_c\); the exact coefficient matrix of the three reflected rows is
\[
 \begin{pmatrix}
 \beta_c vG_v&-\chi/y&-1/x\\
 \beta_c v^2G_v&-\chi&-1\\
 H_c&1&1
 \end{pmatrix}.
\tag{6}
\]
Its determinant equals
\[
 -2\beta_c\tau^2 v(2\tau-1)(x-v)(y-v)(x-y)/x^2.
\tag{7}
\]
The replay tests this exact polynomial identity. As \(\tau\ne0\), the only potential singularity is \(\tau=1/2\), which must be treated before using (6). At \(\tau=1/2\), one has \(\chi=y/x\) and \(h_c=-\beta_c xv,\ h_d=-\beta_d xy,\ h_e=-\beta_e x^2\). Hence \(h+xbY\) vanishes on \(C,d,e\) and at the terminal. At the last of the three internal columns the advanced row \((h+xbY)A\) therefore has zero read. In the normalized units its true value is \((\widehat h_j s_j+x\widehat b_j s_j^2)/2\), with \(s_j\) the reflected clock. At \(H\) or \(R\) this is nonzero since \(s_j=t\ne0\) and \(\beta_q>0\). At \(I\) it would force \(z=0\), whereas \(N(1/2)\ne0\) in every fixed orientation. Thus \(\tau=1/2\) is impossible.

## 3. Penultimate P at 16: distinguish the two actual raws at 17

Suppose \(d=16\). Let \(s_{17}\) be the actual reflected clock of its following raw. In the [intervening-raw tail law](../erk12-nineteen-protected-four-four-neutral-complementary-nonstationary-tail-law/README.md#2-the-penultimate-score-is-physical-16-and-the-intervening-raw-is-physical-17),
\[
 s_{17}=x-\frac{x}{2\tau},\qquad
 E(s)=x/3-\tau(s-x)/3 .
\tag{8}
\]
At \(d\), \(bY^2A\) is \(x\) times \(bYA\), since \(e\) is its only nonzero reflected-\(b\) successor. Its exact normalized ordinary relation gives
\[
 h_d=\frac{\beta_d y^2(2y-3x)}{x\chi},
 \qquad \chi\coloneqq 1+2\tau(y-x)/x .
\tag{9}
\]
Indeed \(E(y)-x/2=-x\chi/6\); the fixed ratio \(2y\ne3x\) proves \(\chi\ne0\) before division. The exact fixed orientation computations also check that nonzero ratio. The same last-interior law gives \(h_e=-\beta_e x^2\), and \(S_d=-h_d K_d/2\) in (1).

If \(R=17\), then \(s_{17}=t\) and \(\tau=-x/[2(t-x)]\) is fixed. In that case the right side of (2) is nonzero for every orientation in the characteristic-zero field replay. It makes \(I>a\), so \(a=12\). The exterior \(z\) is the single moving parameter in the six orders of \(I,C,H\).

If \(I=17\), then \(s_{17}=z\), the first score is automatically 12, and \(z=x-x/(2\tau)\). The single moving parameter for the six orders of \(C,H,R\) is \(\tau\); \(\tau=1/2\) is **not** otherwise excluded in this case. In either case, writing \(j_\mathrm{raw}\) for stage 17, the true normalized suffix taps are
\[
 \widehat A_{e,j_\mathrm{raw}}=-x/2,\qquad
 \widehat A_{ed}=-x\widehat\gamma_d,\qquad
 \widehat A_{j_\mathrm{raw},d}=\tau(y-x)+x\widehat\gamma_d .
\tag{10}
\]
The first two come from the only surviving \(bY\)-tap, and the last follows from the original \(hA\) equation. For any earlier internal column, solve the first two reflected equations for the \(d,e\) taps (the stage-17 coefficient here is zero because stage 17 is a raw). The determinant is nonzero since \(y\ne x\) and both normalized ordinary reflected weights are nonzero. Then use the original \(hA\) equation to solve the stage-17 tap. These are the actual \(d,j_\mathrm{raw},e\) entries of the column.

## 4. Forward and reflected constraints for the same three taps

Keep the three strict lower triangular internal entries initially arbitrary. At an internal original stage \(j\) with reflected clock \(s_j\), use the reflected right-hand entries
\[
 \begin{pmatrix}
 \widehat\gamma_j\\ \widehat b_j s_j^3/3+\widehat h_j E(s_j)\\
 \widehat h_j\tau(s_j-x)
 \end{pmatrix}.
\tag{11}
\]
Subtract every true later internal contribution with coefficient column \((\widehat b_i s_i,\widehat b_i s_i^2,\widehat h_i)^\top\). The terminal contributes nothing. Apply (6) for \(C=16\), or the two ordinary solves and one \(hA\) solve of §3 for \(d=16\). Thus all needed suffix taps are affine in the same three internal entries. Solving the actual \(C\)-column when \(C=16\) takes only \(d,e\); its third equation is precisely (4). The solves never divide by an internal tap or its coefficient.

All readings of \(AZ_m\) at \(a\) vanish since the selector starts after \(a\). For any honest \(\xi\), define
\[
 \begin{aligned}
 \mathcal F_\xi(P)&\coloneqq JP(\xi)-G(\xi)JP(a)/G(a),\\
 \mathcal B_\xi(P)&\coloneqq JP(\xi)-G(\xi)\left[
  \frac{JP(a)}{G(a)}\frac{\xi-c}{a-c}
 +\frac{JP(c)}{G(c)}\frac{\xi-a}{c-a}\right].
 \end{aligned}
\tag{12}
\]
The pure grade-seven trace is \(G\) times constants, so the actual \((AZ_6)_\xi=\mathcal F_\xi(P_6)\). In grade eight it is \(G\) times affine polynomials, giving
\[
 (AZ_7)_\xi
 =\mathcal B_\xi(P_7)+
 \frac{G(\xi)(\xi-a)}{G(c)(c-a)}(AZ_7)_c .
\tag{13}
\]
The code uses the **true** \(C\)-read when multiplying by the correction in (13). In particular it does not impose silence at \(C\) or \(H\) when a raw precedes them. The grade-six \(C,H\) comparisons and the grade-seven \(H\) comparison supply the three forward equations; the redundant forward comparison at \(d\) is available in the exterior-17 replay.

For the other two equations, use the paid \(r_2=\gamma YA-\gamma Y^2/4\in K+hP_2\). As \(h_H=0\), its actual value at \(H\) is the \(K\)-coefficient, with \(k_H=1,\ \widehat k_R=-Z_H\). On \(d,e\) the \(K\)-entries vanish, the normalized \(e\)-read is zero, and the normalized \(d\)-read gives \(L_0=\widehat r_{2,d}/(y-x)\). In the adjacent case \(L_0=\tau y^2/(4x)\). In the intervening-raw case use (10), which gives \(\widehat r_{2,d}=s_{17}\widehat A_{j_\mathrm{raw},d}/2-\widehat\gamma_d y^2/4\). Hence for \(j=C,I,R\) the three expressions
\[
 \frac{\widehat r_{2,j}-\widehat r_{2,H}\widehat k_j-L_0(s_j-x)}
 {(s_j-y)(s_j-x)}
\tag{14}
\]
are equal. The two differences are \(C-I\) and \(I-R\). Every \(\widehat r_{2,j}\) is computed from the actual advanced row using (11), (10), or the adjacent suffix as applicable. This requires no nonzero \(\widehat r_{2,H}\).

### Two orders with the first two internal stages at the shared clock

In the \(C=16\) cases with \(I=15\), or the \(I=17\) cases with \(C=15\), the first two internal stages are \(H,R\) in either order. The one true interpeer tap is zero. Indeed \(kA\in K+hP_3\), and it vanishes by strictness at and after the second of the two peers, which is the last nonzero \(k\)-coordinate. There are four genuine \(h\)-active later stages, at the distinct clocks \(z,v,y,x\) outside \(K\). Thus the quotient polynomial of \(kA\) in \(hP_3\) vanishes at four distinct nodes, and \(kA\in K\). Its read at the last \(k\)-coordinate is zero, so \(kA=0\). At the first peer this kills the sole contributing \(k\)-tap, proving the literal zero claimed.

The two remaining internal taps in those orders have coefficient rank at most one. The replays check every two-by-two coefficient minor identically after the guarded polynomial clearances. Therefore consistency requires all augmented two-by-two minors to vanish, regardless of any further degeneracy. In the other orders three internal variables are retained, and consistency requires the augmented four-by-four minors to vanish. No rank equality is assumed.

## 5. Exact certificates

The field, its representation and its fifteen Galois orientation representatives are the [explicit ones in the honest-16 proof](../erk12-nineteen-protected-four-four-neutral-complementary-paired-honest-sixteen-remaining/README.md#the-fixed-splitting-field-and-orientation-count). In each chart the replays cover all six orders for each of those fifteen orientations.

* **Earlier \(P\) at 16.** Use \(z=N/D\) from (5). Form exact rational polynomial entries in \(\tau\), construct the indicated augmented minors after multiplying by the named, nonvanishing denominators, and remove only factors dividing products of the guarded polynomials. Besides \(\chi,H_c,G_v,D\), the guards are the four differences of \(N\) with \(D\) times \(v,t,x,y\); the cleared \(\mathcal Q\); and (7). The guard \(\mathcal C\) was already absorbed in \(H_c/G_v\). The resulting two polynomials have nonzero resultant: their coefficient reductions at \(w=44\bmod479\) are defined, preserve both original degrees, and give coprime polynomials in every orientation. This proves nonvanishing of the original Sylvester determinant. No assertion about the reduction of a putative slope is needed.
* **Canonical raw at 17.** All coefficients except \(z\) are fixed. As in the [canonical-raw-16 proof](../erk12-nineteen-protected-four-four-neutral-complementary-paired-canonical-raw-sixteen/README.md#4-the-exact-two-variable-elimination), multiply the rows by \(\mathcal C(z)\mathcal Q(z)(z-v)(z-y)(z-x)\). For the solved columns, only \(\widehat b_C\) can have a nonconstant denominator and \(E(z)\) and \(\tau(z-x)\) are affine; the changed suffix taps are constants. The forward equations and the two differences in (14) have the same clearances and degree bound six per entry. In particular the \(\widehat r_{2,H}Z_H\) term has at most one extra \(\mathcal Q\) denominator. Each minor has degree at most 24 and the code interpolates at 25 guarded rational points, holding out two further evaluations. Two minors are coprime after removal of only guarded factors, checked directly over the fixed field.
* **Exterior raw at 17.** Substitute \(z=x-x/(2\tau)\) in the same genuine rows. The polynomial calculation uses the named guards \(\tau,\chi\), the cleared \(\mathcal C,\mathcal Q\), and the four differences of the numerator of \(z\) with its denominator times \(v,t,x,y\). Again saturate only by these factors. The residual polynomials have unit gcd directly over the fixed field in all orientations and orders.

For the characteristic-zero polynomial constructions, every guard factor removed is nonzero at the putative original slope or abscissa, so every remaining determinant condition is necessary. Python 3 with python-flint (tested 0.9.0):

    sha256sum -c SHA256SUMS
    set -o pipefail
    for stem in early_p canonical_raw exterior_raw; do
        python -B "$stem.py" | diff -u "$stem.expected.txt" -
    done

This excludes only the paired nonliteral canonical scope. It does not exclude the noncanonical four-peer branch, the literal comparisons, or width 19 in general.
