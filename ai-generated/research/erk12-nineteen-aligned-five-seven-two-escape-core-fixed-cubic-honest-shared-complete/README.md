# Complete exit for the multiclock honest shared-affine fixed cubic

**Theorem.** No real strict nineteen-stage aligned full-spread two-escape tableau in the multiclock core, with \(bA=b(I-C)\), \((f_5,f_6)=(5,7)\), \(F_6=F_5+CF_5\) and \(\dim(W+WC)=7\), has all of the following:
* \(\lambda=\mu=0\) and \(Bv=hP_1(c)\ne0\), in the true row products of the fixed-cubic chart;
* the actual \(P_1\) is genuinely affine, and its root \(a_0\) is one of the three fixed roots of \(G_3\);
* every \(h\)-active stage at \(a_0\), if present, is honest: \(d=v=w=0\) at that physical stage.

The last condition is automatic if either terminal multiplier \(N_1\) or square multiplier \(Q_1\) is nonzero at \(a_0\). This completes the honest shared-affine chart, **not** the nonhonest common-zero chart, affine-unshared or constant \(P_1\), or other width-nineteen ranks. Unrestricted real ERK12 remains **19–20**. Exact original-coordinate proof, not native Lean.

## 1. The two remaining literal positions

The [exceptional inlet theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-fixed-cubic-honest-shared-inlet/README.md) separately excludes \(a_0=0\). For an interior shared root it gives a unique exceptional active at clock \(e=1-a_0\), in the first or second retained reverse read. All three fixed roots of \(G_3\) are interior. There are eleven active sites at distinct clocks, four honest silent fixed sites, and four nonorigin quiet raw sites. The [literal tail theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-fixed-cubic-honest-shared-literal-tail/README.md) puts the first seven retained positions on the original positions 18–12, and the [raw-eleven exit](../erk12-nineteen-aligned-five-seven-two-escape-core-fixed-cubic-honest-shared-raw-eleven-complete/README.md) makes physical11 retained too.

Use reflected clocks \(Y=1-c\), and \(\beta=bY\). The first six retained clocks (literal18–13) in reverse order are \(t,u,p,\text{quiet }p,a,b\), with five distinct active labels. The remaining quiet scored clock that could appear at physical12 or 11 is necessarily the other fixed interior label \(q\). The reflected-zero literal terminal is not scored, and the reflected-one literal origin is physical1. The exceptional active was already used, so any active at 12 or 11 is regular. Write \(x=Y_{12},y=Y_{11}\).

By the [second original transport](../erk12-nineteen-aligned-five-seven-two-escape-core-fixed-cubic-honest-shared-second-transport-raw-eleven/README.md), \(VA\) starts at physical12 with nonzero read \(k\) and satisfies \((VA)\mathcal D=0\), where \(\mathcal D=AY-YA-A^2\). The read of \(VA^2\) is zero at every physical position 12 or later. Thus
\[
                         (y-x)\,k A_{12,11}=0.
\]
If \(x\ne y\), the actual tap from 11 to 12 in this reverse calculation is zero, so both receivers use **only the same previous six retained donors**. The terminal contributes zero to the genuine weighted rows used. The rows \(VA^2\) are then zero at both new receivers, and on the old tail too. If \(x=y\), their statuses must be different: the active labels are all distinct and the quiet score occurs once. Hence \(x=y=q\), leaving both possible physical orders of a single active/quiet pair.

## 2. Exact lower solve and the next pure row conditions

Use the normalized reverse advance \(N\) of the previous proofs: divide active arrays by their actual nonzero \(h_i\) and quiet scored arrays by their actual nonzero \(\beta_i\). This is a diagonal rescaling of the original triangular block, not another tableau. On every regular active, \(\beta/h=L X/P(X)\) with \(P\) the reflected monic quadratic. At the initial exceptional site use its exact paid ratio. Let \(\mathcal U\) denote the six independent input arrays \(\beta,h,Yh,\beta Y,\beta Y^2,\widehat r\), where \(r=\beta Y^2,\ \widehat r=rY+rA\). Their true advances are the five lower identities and \(\widehat r A=(rA)Y-r\mathcal D\). In the same order their scalar parts, after factoring out \(\beta\), are
\[
                            X/2,\quad0,\quad0,\quad X^2/3,\quad X^3/4,\quad X^4/4.
\]
The remaining parts are \(h\) times explicit polynomials of degree at most three. They are calibrated on original early active rows. The replay first computes the exact original first six taps and checks their lower equations, then uses the same calibrated right sides for the new rows. Independence on the first six guarantees a unique solution whenever no later donor is used.

As in the raw-eleven proof, take
\[
 \sigma=(hY^2)A,\qquad
 VA^2=\beta\phi(Y)+hT_3(Y)+\eta\sigma,\qquad
 \phi(X)=X^2(6X^2-15pX+10p^2)/120,\qquad
 \eta=-p^2/[10t(p-2u)] .
\]
The true pure grade-six output rows for the following three grade-five inputs are
\[
\begin{array}{c|c}
 f & \text{pure output }D_f\\ \hline
 hY^3 & N(f)\\
 \sigma & N(f)\\
 \beta Y^4 & N(f)-\beta Y^5/6 .
\end{array}
\]
Each is zero at the literal terminal, so each belongs to the actual space \(W+WY=hP_4+\sigma P_1^{\rm space}\). These are tests on genuine higher equations, not an order claim for the retained restriction.

## 3. Two different clocks: three calibrated quadratics

Suppose \(x\ne y\). Since each relevant row uses only the same first six donors, the six input arrays determine the output of any \(f\) there: express its six initial reads uniquely in the initial reads of \(\mathcal U\), then apply the same coefficients to their known advances. In particular, each pure output has computed form
\[
                            D_f(X)=\beta\, B_f(X)+h\,C_f(X)
\]
on these two prospective rows and the original first six, with \(\deg B_f\le5,\ \deg C_f\le3\). The subtraction \(X^5/6\) is used only for \(f=\beta Y^4\). The highest coefficient bound is independent of any particular fixture. Define \(\ell_f=D_f(p_{\rm quiet})/\sigma(p_{\rm quiet})\) from the actual quiet match. If \(D_f=hH_f+\sigma L_f\) is genuinely in \(W+WY\), this fixes \(L_f(p)=\ell_f\), so \(L_f(X)=\ell_f+\mu_f(X-p)\) for a real slope \(\mu_f\).

Since \(VA^2=0\) on all old and new positions of this case,
\(\sigma=-(\beta\phi+hT_3)/\eta\) there. Subtracting \(\ell_f\sigma\) from \(D_f\) consequently gives a \(\beta\)-coefficient
\[
                           F_f=B_f+\ell_f\phi/\eta
\]
and an \(h\)-coefficient still of degree at most three. Evaluate at the five old active clocks \(t,u,p,a,b\); let \(I_f\) denote interpolation of \((\beta/h)_zF_f(z)\) there. The unknown \(h\)-coefficient cancels in subsequent interpolation because its degree is at most three.

Let \(\alpha,\chi\) be the roots of \(P\), and let \(s\) be the regular member of \(\{t,u\}\). The actual inlet cubic is \(\mathcal R_3(X)=K(X-s)(X-a)(X-b)\), \(K\ne0\). With \(T_4=(X-p)\mathcal R_3/K\), the polynomial \(P I_f-L X F_f\) has degree at most six and vanishes on its four distinct roots \(p,s,a,b\): these are all regular and the interpolation agrees there. At each of the fixed labels \(\alpha,\chi,e\), its quotient by \(T_4\) has value
\[
                            -K\frac{F_f(z)}{z(z-p)^2}.
\]
At \(\alpha,\chi\), this follows by \(P(z)=0\) and \(\mathcal R_3(z)=L z^2(z-p)\). At \(e\), the true zero \(VA\)-read gives
\(\mathcal R_3(e)=e(e-p)[L e-P(e)(\beta/h)_e]\); the Cauchy fixed-rule residue ensures the bracket is nonzero at the honest exception. This is the same borne denominator as in the prior raw11 calculation. Let \(Q_f\) be the quadratic interpolating \(F_f(z)/[z(z-p)^2]\) at these three fixed labels. The quotient is therefore \(-KQ_f\).

Similarly, let \(\Lambda_2\) interpolate \(\phi(z)/[z(z-p)]\) at these labels. Section 4 of the second-transport proof applied in the present two-row setting gives the old interpolation residual of \((Y-p)\sigma/h\) at any new regular clock:
\[
        (X-p)\sigma/h-I_\sigma(X)=-K T_4(X)\Lambda_2(X)/[\eta P(X)].
\]
Indeed \(VA^2=0\) here, so the same \((X-p)T_3\) cancellation applies. On either new regular clock \(X\), by local distinctness \(T_4(X)P(X)\ne0\). Thus the true equation \(D_f=hH_f+\sigma L_f\), after subtracting the old interpolations and dividing only by these nonzero factors, gives
\[
                             Q_f(X)+(\mu_f/\eta)\Lambda_2(X)=0.                 \tag{1}
\]

**Two different regular active clocks.** Both \(x,y\) would be roots of all three adjusted quadratics (1). Every quadratic vanishing at two distinct values is a multiple of \((X-x)(X-y)\), including zero. Thus \(Q_f\) for all three inputs and \(\Lambda_2\) would span dimension at most two. The exact fixture gives rank three in every case, contradicting this independent of the slopes.

**One quiet \(q\) and one different active clock.** At quiet \(q\) with no tap to the other new position, \(\sigma_q=-\beta_q\phi(q)/\eta\ne0\) because \(q\ne0\) and the real quadratic \(6X^2-15pX+10p^2\) has negative discriminant. Thus the same formulas at this fixed quiet read give \(L_f(q)=-\eta B_f(q)/\phi(q)\), fixing \(\mu_f=(L_f(q)-\ell_f)/(q-p)\). The three adjusted quadratics in (1) are now fully fixed. In each exact residue fixture they have constant gcd and at least one retains degree two. Hence no different active clock can exist.

## 4. One common clock \(q\): two exact affine inconsistencies

In the only remaining case, the new positions share \(q\), one active and one quiet. In either orientation reconstruct physical12 from its six actual inputs; its normalized ratio is \(Lq/P(q)\) if active and \((\beta,h)=(1,0)\) if quiet. Let \(\tau\) be the additional normalized tap to this receiver from the next reverse row. For each \(\tau\), all six lower equations determine the other six taps at physical11: subtract \(\tau\) times the input read at physical12, and use the same six-by-six inverse. Thus every prospective original advance at 11, including \(\sigma_{11}\), is affine in \(\tau\).

On the first seven receivers \(hP_4+\sigma P_1^{\rm space}\) has rank seven, by \(\Omega_{12}\ne0\). Each of the three genuine pure grade-six rows is thus calibrated there. Its actual 11-read minus the calibrated value is an affine polynomial in \(\tau\) with coefficients in the same exact field. In the replay the affine coefficients are obtained by evaluating at zero and one; this uses no assumption about the actual sign or nonzero value of the tap. All three pairwise consistency determinants are nonzero at the indicated place in both orientations of this active/quiet pair. Therefore the actual \(\tau\), real or otherwise, cannot satisfy them. This also covers a zero tap at the common clock.

## 5. Exact complete fixtures and scope

At the simple split prime 653, the five fixed roots are \(66,178,327,476,588\). All three cubic-fit roots and both quiet interior roots partition these five labels. For each of 60 choices of the denominator pair, exceptional root and first quiet match, evaluate both exceptional orientations and both possible assignments of the middle quadratic roots to \(a,b\). The irreducible factors of that unit-leading squarefree quadratic split in the prime field or its quadratic extension, so this is a complete 240-row fixture calculation. Every inverted denominator and reconstructed matrix has unit determinant at the displayed place. The replay checks in every row: rank three in Section 3's first case, constant gcd with a retained quadratic leader in its second case, and all three nonzero affine determinants in each of Section 4's two physical orders.

The actual fixed-root values and \(a,b\) can be placed in a finite characteristic-zero splitting field and a place extending the given simple split place. Their residues must be among these checked possibilities. The nonzero rank minors and affine determinants therefore give exact characteristic-zero obstructions. For the gcd case, the retained degree-two leader makes any actual common root integral at an extension, and its residue would be a common root of the three reduced polynomials, which they do not have. No arbitrary tableau clock or tap was assumed integral before such a guard. These contradictions close retained11; the separate raw11 proof closed the only other possibility. Together with the independent shared-origin exit, this completes precisely the honest shared-affine fixed-cubic chart stated above.

## Replay

Exact original comparison and complete finite-field fixtures. Cold replay 2.557 s. No numeric root approximation.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
