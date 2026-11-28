# Corrected regular arithmetic actual seventh, ordinary arithmetic eighth

This excludes the last rear phase of the [corrected genuine affine shared-quintic ordinary-hole chart](../sdirk-eight-silent-one-eight-reverse-live-affine-shared-quintic-hole-literal-closed/README.md), over any characteristic-zero field. There are ten strict SDIRK8 stages. Physical one alone has a quadratic defect and is ordinarily and reversely silent; the other nine physical clocks are distinct. Eight of those are ordinarily active, and the one ordinarily silent \(\zeta\) is actually reverse-live. The shared affine/quintic root is the actual ordinary seventh \(r=c_7\), with \(w_7=h_7=0\) but \(H(r)\ne0\). The arithmetic front is regular, \(\Delta_{ab}\ne0,\ J(s,y)\ne0\); physical eighth is ordinarily weighted and follows its true arithmetic rear law. This covers every actual \(\zeta=2,3,4,5,6\) without reassigning their weights. No ordering is used.

## Two genuine gap equations

Write \(x=c_{10}=1-\gamma,\ c=c_9=x-\gamma u,\ d=c_8=x-2\gamma u\) and \(k=1+2u-u^2\). The [reverse-column primitive](../sdirk-eight-silent-one-eight-reverse-live-affine-shared-quintic-hole7-arithmetic-regular-star8-closed/README.md#new-paid-reverse-column-primitive) applies to the supported column \(A\boldsymbol e_7\) with its scalar profile \(J_fH/H(r)\). Its paid probe \(\psi\) agrees with a true common scaling of \(w_i/b_i\) at \(8,9,10\), so the terminal primitive obeys \((J_b\psi)(r)=\gamma\psi(r)\). This uses only the scalar pairing of degree \(2+5=7\) and the four profile moments \(I(X^jH)=\beta r^j,\ 0\le j\le3\). It does not expand an unpaid degree-eight or degree-nine moment. For the ordinary arithmetic rear, in \(T=(1-X)/\gamma\) one can take the quadratic
\[
 \psi(T)=p_0+p_1T+p_2T^2,\qquad
 p_0=2u^2(u-1),\quad p_1=-2u(u-2)(2u-1),\quad p_2=(u-2)(u-1)^2 .
\]
Indeed, the cleared interpolant from the three actual tail ratios is \(-2u^2\) times this quadratic, cancelling only actual \(u\ne0\). The normalization does not invert the arithmetic rear cubic. With \(\rho=1-r,\ \xi=\rho/\gamma\), the actual \(\int_0^\xi\psi-\psi(\xi)=0\) gives the exact physical polynomial
\[
 G(r,\gamma,u)=6p_0\gamma^2(\rho-\gamma)
   +3p_1\gamma(\rho^2-2\gamma\rho)+2p_2(\rho^3-3\gamma\rho^2)=0 .
\]
It is cubic in \(u\). The [native companion](../../lean/RKCert/ReviewedNative/SDIRK8HoleSevenArithmeticRearPrimitive.lean) checks the actual interpolation identity and the primitive scaling, without a leading condition.

Independently the [genuine arithmetic eighth tail](../sdirk-eight-silent-one-eight-reverse-live-affine-shared-quintic-hole6-arithmetic-ordinary-arith8-closed/README.md#actual-arithmetic-gap-and-three-physical-seventh-determinants) pays the exact quintic
\[
 \Phi(u)=
 \frac{(-2+u+4u^2-u^3)H(d)+2(2+3u-12u^2+4u^3)H(c)
         -k(2+3u-12u^2+4u^3)H(x)}{u^2}=0.
\]
Again only the actual nonzero gap pad is removed. The leading coefficient is \(-8\gamma^4 h_4\) for \(h_4=[X^4]H\). Calculations use the true common profile scale \(\Delta_{ab}H=n_\alpha L_4+n_\beta K_3(X,r)\). The \(u\)-resultant \(\operatorname{Res}_u(G,\Phi)\) has exact \((r,\gamma)\) bidegree \((24,36)\); exact division by \(\gamma^2\) leaves \(B_8\) of bidegree \((24,34)\). Neither \(u=1,2\) nor a reduced \(u=0\) root is filtered out during the residue calculation. The fixed \(u=1,2\) source cases also have a [separate smaller proof](../sdirk-eight-silent-one-eight-reverse-live-affine-shared-quintic-hole7-arithmetic-regular-star8-closed/README.md#other-rear-consequences-and-exact-arithmetic-fixed-gaps).

## Exact diagonal and complete integral heads

The [true first-five input](../sdirk-eight-silent-one-eight-reverse-live-affine-shared-quintic-hole7-arithmetic-regular-star8-closed/README.md#full-ordinary-star-exclusion) gives \(Q_4(s)\), the four true fifth forms \(Q_5,F_5,A_5,T_5\), \(B_5=\operatorname{Res}_y(Q_5,F_5)/\gamma^2\), and
\[
 S_0(r,\gamma)=\operatorname{Res}_s(Q_4,B_5)/
                         (\gamma^{19}n_\alpha^3n_\beta^4).
\]
\(S_0\) has exact bidegree \((30,59)\). The first-five model is bundled and contains no equation at a zero-amplitude sixth. All displayed removed factors are genuine source units. The resultants are padded, so specialized leading-degree drops remain necessary zeros.

For \(\Gamma=\operatorname{Res}_r(S_0,B_8)\), the formal diagonal-degree cap is \(30\cdot34+24\cdot59=2436\). The portable CRT uses the same certified procedure as the [silent-eighth companion](../sdirk-eight-silent-one-eight-reverse-live-affine-shared-quintic-hole7-arithmetic-regular-silent8-closed/README.md#exact-first-five-diagonal-and-true-leading-locus): the product of Sylvester-row sums in the integral quadratic basis bounds the two exact coefficient coordinates. Twice-height bit length is \(10159\). At \(167\) split primes near \(2^{61}\), evaluate the padded scalar determinant on \(2437\) distinct interpolation nodes for both signs of \(2t\). The CRT modulus exceeds twice the exact bound. Reconstruct the entire exact vector, including the absent coefficients above degree \(2339\). At the proof place \(p=1009,t=285\), independent direct reduction gives **full degree 2339** with nonzero constant.

Now exact multiplication certifies
\[
        \Gamma=n_\beta^{54} Z,\qquad \deg Z=2123 .
\]
Since \(n_\beta=\Delta_{ab}\beta\ne0\) for an actual candidate, the degree-\(216\) factor is removed **exactly**, not because any reduced rotor or weight happens to vanish. The reduction of \(Z\) is full degree and coprime to \(\bar n_\beta\). The complete simple factor degrees are
\[
 1,1,6,6,6,8,10,17,22,40,44,52,54,56,78,131,156,1435 .
\]
All 18 \(r\) fibers have full parent degrees \(30,24\) and linear gcd, so there is no unexamined leading loss. The \(s\) parents retain degrees \(2,9\) with linear gcd. All four \(y\) parents retain degree two, of which the common gcd is one in 13 fields and linear in five fields of degrees \(6,17,22,40,1435\). These are full-degree coefficient checks licensing actual algebraicity and integrality step by step (\(\gamma,r,s,y\)) above the fixed simple place of \(\mathbb Q(t)\), not an assumption that the original tableau reduces.

## True sixth and tail sign contradiction

In the five surviving heads the [true sixth affine gate](../sdirk-eight-silent-one-eight-reverse-live-affine-shared-quintic-hole7-arithmetic-j0-closed/README.md#true-sixth-condition-affine-after-its-four-actual-pads) has unit leading. It reconstructs integral \(c_6/\gamma\) with actual \(h_6=H(c_6)\), including \(\zeta=6\), and never sets the sixth amplitude to that of actual hole seven. Put \(N_5(X)=\prod_{i=2}^6(X-c_i)\) and \(E=(X-x)N_5\). The eight physical nonhole product is \(D_8=E(X)(X-c)(X-d)\), including the true ordinarily silent row wherever it occurs. With \(D_7\) the actual ordinary nonhole product, the [corrected signed law](../sdirk-eight-silent-one-eight-reverse-live-affine-shared-quintic-signed-nodal/README.md) gives \(B(H,D_8)=(X-c_\zeta)\lambda\) of degree one, by \(D_8=(X-c_\zeta)D_7,\ I_r(D_7)=0\). Its two upper coefficients supply signed quadratics in \(u\), independent of which physical \(\zeta\) is silent. More explicitly, use \(J(P)=H(r)I(P)-I(H)P(r)\), \(j_i=J(X^iE)\), \(m_i=J(X^iH)\), \(h_i=[X^i]H\), and
\[
 D_0=j_2-(c+d)j_1+cdj_0,\quad D_1=j_3-(c+d)j_2+cdj_1.
\]
The two paid values are \(m_4-h_4 D_0\) and \(([X^5]E-c-d)m_4+m_5-h_3D_0-h_4D_1\). The formal higher integrals in these expressions are coefficients of the signed divided difference, not unearned higher ordinary quadrature.

There is also an independent genuine reverse terminal relation. Setting \(E_6=N_5(X)(X-d)\) and using actual \(w_9/w_{10}=k\) with affine \(T\) gives \(kE_6(c)+E_6(x)=0\). Cancel only actual \(\gamma u\ne0\) in \(c-d=\gamma u,\ x-d=2\gamma u\) to get \(kN_5(c)+2N_5(x)=0\). The tail \(\Phi\) remains full degree five with unit leading in all five fields, giving integral \(u\). The primitive and tail degrees \(3,5\) have linear common gcd, and adjoining the two signed quadratics and terminal degree-seven polynomial gives gcd one in **all five** fields. Thus there is no actual arithmetic-rear candidate. No ordinary weight or unknown tableau entry is inverted during reduction.

Run `python3 check_arithmetic_seventh_closed.py` with `python-flint==0.9.0`; it rebuilds all exact arithmetic (about \(43\) seconds in the checked run). Three new scalar Lean lemmas checked on Lean/Mathlib `4.36.0`; the physical extraction and exact arithmetic remain source-level. See [complete placement ledger](AFFINE-SHARED-QUINTIC-LEDGER.md) for the precise chart now excluded. This is not a global strict SDIRK8 nonexistence result; the unrestricted stage interval remains **10–11**.
