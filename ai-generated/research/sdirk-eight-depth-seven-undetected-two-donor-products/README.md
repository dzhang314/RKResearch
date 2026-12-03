# Two literal donor products exclude the undetected depth-seven case

**Claim.** Work over a characteristic-zero field. Assume ordinary order at least eight, at most ten stages, lower triangularity, a common nonzero diagonal \(g\), and no increasing eight-edge path of nonzero strict coefficients ending at a nonzero weight. There can be no such tableau with \(b_i(2Ac-c^2)_i=0\) for every original stage. The [native detected theorem](../sdirk-eight-depth-seven-detected-four-moment-closure-native/README.md) already makes this the only possible case when the path is absent. Thus the following source proof gives an alternative exact route to the eight-edge depth floor. It does not rule out the tableaux with longer paths or, by itself, raise the stage floor to eleven. The two algebraic replays here are not an end-to-end Lean proof.

The aim is to model the same identity \((br^2)(bU)=U(br)^2\) on each of two **individual** late stages. Two paid signed order conditions determine the one apparently free ordinary moment. Each donor stage then forces a sextic in its own clock. The two sextics are coprime on every original middle-clock phase. No individual late mass, no signed quadratic square, and no determinant depending on the donor phase is inverted.

## 1. The two genuine donor stages

Use the true frame given by [physical donor calibration](../sdirk-eight-depth-seven-calibrated-donor-roots-native/README.md) and [source-only geometry](../sdirk-eight-depth-seven-bilateral-blind-source-native/README.md). The ordinary quadratic defect is \(g^2e_{\rm src}\), the ordinary source has zero weight, and the signed quadratic defect also vanishes there: \(e_{\rm src}\) lies in the ordinary grade-two zero space and the signed grade-two row is an affordable test. With \(j=(1-g-c)/g\), the terminal site and its two genuine original strict neighbors have \(j\)-values \(0,t,t'\). The two neighbors are distinct rows whose only strict successor is the same sink. The native [neighbor clock and liveness lemmas](../../lean/RKCert/ReviewedNative/SDIRK8TerminalNeighbors.lean) show that both shifts are nonzero and their clocks are distinct; graph activity alone would not imply either fact. The [two signed donor laws](../../lean/RKCert/ReviewedNative/SDIRK8DelayedSignedOpening.lean) give the same value of \(1+2j-j^2\) at \(t\) and \(t'\). Subtraction gives
\[
     (t-t')(2-t-t')=0,\qquad t'=2-t .
\]
This is a relation between the actual original stages, not an artificial second root of a covering polynomial. Their two singleton neighbors have \(j\)-values \(X=(1-g-y)/g,\ Z=3X/2\), where \(x,y\) are the calibrated ordinary level-two and level-five clocks. The fixed sites \(a_0=0,a_1=X,a_2=Z\) are distinct; each required difference is a unit in both original algebras. We do **not** presume \(t\) or \(2-t\) differs from \(X,Z\).

Let \(h=(c-g)/g,\ h_x=(x-g)/g\), and use the quartic
\[
       U=(h^2-2h-1)(h-h_x)(h-3h_x/2).
\]
It vanishes at the four early nonsource sites, by their genuine zero ordinary opening and singleton law. The fifth early site is the silent source. Write \(U(a)\) for its value in signed coordinate \(j=a\), i.e. substitute \(h=g^{-1}-2-a\).

Let \(r\) be the actual ordinary three-letter delayed column used by the five-site proof, here multiplied by \((8!)^2\). It vanishes at all five early physical stages. Its two scalar coefficients are the actual seven-letter readings: writing \(N=A-gI\), it is \((8!)^2[L(C-xI)N^2{\bf1}-H N^3{\bf1}]\), with \(L=b^\top N^7{\bf1}\) and \(H=b^\top N^4(C-xI)N^2{\bf1}\). This proof does not divide by \(L\). The exact continuous profile is obtained by replacing \(C\) by the time coordinate and \(N\) by integration from zero minus \(gI\). Denote integration on \([0,1]\) by \(I\), with the continuous profile understood when \(r,U,j\) are arguments.

Use three ordinary mass vectors on the five late sites:
\[
       \mu_i=b_ir_i,\qquad m_i=b_iU_i,\qquad \theta_i=b_ir_i^2 .
\]
All three are zero on the early sites. The moments of \(\mu\) through power four are \(M_k=I(rj^k)\), those of \(m\) through power three are \(V_k=I(Uj^k)\), and those of \(\theta\) through power one are \(K_k=I(r^2j^k)\). These cost at most seven. Set \(V_4=I(Uj^4)\) as a **reference only** and let \(\lambda=\sum_i m_i j_i^4-V_4\). No eighth-grade stage identity has been asserted.

## 2. Two paid signed reads determine the fourth ordinary moment

Put \(Y=(N^\top)^2b/g^2\) and \(\kappa(j)=1+2j-j^2\). The actual signed quadratic defect divided by \(g^2\) is \(\kappa(j)b+2Y\) and annihilates all ordinary stage features through grade five; see [the signed quadratic program](../../lean/RKCert/ReviewedNative/SDIRK8SignedCubicProgram.lean) and [recentered formula](../../lean/RKCert/ReviewedNative/SDIRK8SignedSingleResidual.lean). In particular it annihilates *both* \(U\) and \(jU\), of grades four and five. At the original source both \(b\) and the signed defect vanish, hence \(Y=0\) there. On the other early rows \(U=0\); on the first three late sites \(Y=0\) because two strict reversed steps cannot yet arrive. Therefore \(UY\) is supported at the fixed singletons \(X,Z\). The same is true of \(rY\).

Write \(\epsilon_i=U_iY_i,\ \rho_i=r_iY_i\) at these two sites. Their first two moments are, respectively,
\[
  \epsilon_X+ \epsilon_Z=-I(U\kappa)/2,\quad
  X\epsilon_X+Z\epsilon_Z=-I(jU\kappa)/2;\qquad
  \rho_X+\rho_Z=\sum_i r_iY_i,\quad
  X\rho_X+Z\rho_Z=\sum_i j_i r_iY_i .
\]
The last two are the already paid signed jet, divided by \(g^2,g^3\) respectively. \(Z-X\) and the four recovered numbers are units throughout both original clock algebras. Literal multiplication gives \(\rho_i m_i=\epsilon_i\mu_i\), without any condition on \(b_i\).

Let \(F(s)=s(s-X)(s-Z)\), \(F_i(s)=F(s)/(s-a_i)\); these are literal products of the other two fixed linear factors. In a *formal* donor variable \(T\) put \(v=2-T\), \(L_i(s)=(s-T)(s-v)F_i(s)\). Define \(B_i(T)=I(rL_i(j))\) and \(D_i(T)=I(UL_i(j))\) using the reference \(V_4\). At an actual donor value \(T=t\) or \(2-t\), the cardinal equations give
\[
 B_i=\mu_i L_i(a_i), \qquad D_i+\lambda=m_iL_i(a_i).
\]
They also hold when a donor collides with \(X\) or \(Z\): the relevant cardinal value may simply vanish. Set \(k_1=\epsilon_X/\rho_X,\ k_2=\epsilon_Z/\rho_Z\). The \(X\)-equation determines \(\lambda\) **without division by any cardinal value**:
\[
                       \lambda(T)=k_1 B_1(T)-D_1(T).
\]
The original algebra computations verify the polynomial identities \(D_i+\lambda=k_iB_i\) for all three fixed sites, with a constant unit \(k_0\) at the sink. There \(L_0(0)=t(2-t)XZ\ne0\) is earned from the genuine two nonzero donor shifts and the two fixed units. It follows that \(m_0=k_0\mu_0\) as well. In particular, at every fixed site,
\[
        \theta_i=c_i\mu_i,\qquad c_i=U(a_i)/k_i .
\]
Indeed multiply \(m_i=k_i\mu_i\) by \(r_i\); this does not divide by \(b_i,\mu_i,r_i\), or \(U_i\). The extra \(jU\) signed read is why the earlier exceptional free-mass branch needs no separate treatment.

## 3. The raw sextic at each original donor

For the actual donor with \(j=T\), let
\[
\begin{aligned}
 M(T)&=I\bigl(r F(j)(j-v)\bigr),\\
 V(T)&=I\bigl(U F(j)(j-v)\bigr)+\lambda(T),\\
 H(T)&=F(T)(K_1-vK_0)+\sum_{i=0}^2
               \frac{c_i F_i(T) B_i(T)}{F_i(a_i)} .
\end{aligned}
\]
All denominators here are differences **among the three fixed sites only**. The first two expressions are \(F(T)(T-v)\) times \(\mu_T,m_T\), respectively. For the third, the two square moments give \(K_1-vK_0=(T-v)\theta_T+\sum_i(a_i-v)c_i\mu_i\). In the sum use
\[
 F(T)(a_i-v)\mu_i=-F_i(T)B_i(T)/F_i(a_i);
\]
this is a polynomial consequence of the cardinal equation, including when \(T=a_i\) or \(v=a_i\). Thus \(H(T)=F(T)(T-v)\theta_T\). The single true physical product \(\theta_T m_T=U(T)\mu_T^2\) now implies
\[
               P(T)=H(T)V(T)-U(T)M(T)^2=0 .
\]
No normalization or division by \(F(T)\) is made. Interchange the two physical neighbors to obtain \(P(2-T)=0\) at that same original \(T\). The formal degrees of \(M,V,H,U\) are at most \(1,2,4,4\), so both raw residuals have degree at most six.

For each of the original degree-seven and degree-28 phase algebras, both raw polynomials actually have degree six. `original-witness.json.gz` retains *all seven* coefficients of each, plus the two degree-five cofactors \(A,B\) satisfying
\[
                     A(T)P(T)+B(T)P(2-T)=1 .
\]
The identity is verified at all twelve coefficients over the full original algebra. In degree seven its middle quadratic is left unselected: no conjugate or factor is discarded. No donor collision factor is removed from the residuals, and no modular or real-root lifting is involved. Evaluation at the actual donor contradicts the two physical zero readings.

**Exact replay.** The generator derives all three mass relations in the original polynomial algebra, checks that the original jet coordinates have exactly their reviewed scales, and performs full Euclid. The independent checker imports no generation code: it decodes both coordinates directly, computes literal primitive counts by the binomial theorem, integrates products, and reconstructs the projections at seven distinct rational donor values (enough at the proved degree bound), plus the four special values \(X,2-X,Z,2-Z\). It also checks every coefficient of the two displayed Bézout identities directly. No quadrature mass or stage is asserted to exist at those control values.

~~~sh
p=ai-generated/research/sdirk-eight-depth-seven-undetected-two-donor-products
t=$(mktemp -d)
python3 -Bu "$p/generate.py" --repo "$PWD" --output "$t/original-witness.json.gz" >"$t/generate.txt"
cmp "$p/original-witness.json.gz" "$t/original-witness.json.gz"
diff -u "$p/generate-exact.txt" "$t/generate.txt"
python3 -Bu "$p/direct.py" --repo "$PWD" --witness "$t/original-witness.json.gz" >"$t/direct.txt"
diff -u "$p/direct-exact.txt" "$t/direct.txt"
(cd "$p" && sha256sum -c SOURCE-SHA256SUMS && sha256sum -c SHA256SUMS)
~~~

Use Python 3 with python-flint 0.9.0. The canonical decompressed archive is 1,223,524 bytes, SHA256 `8745c7d48ab83519d7322b6ded4b46fd78424220feb8eb25a7d611df3832ae94`. This is a source-level proof and complete original arithmetic certificate; its original-tableau physical transfer is not claimed as native by this packet.
