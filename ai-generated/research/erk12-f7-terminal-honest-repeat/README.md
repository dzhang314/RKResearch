# Honest terminal repeat in the single-zero-pool-mirror \(7+12\) family

Normalization of the signed pair: formulas below use rough scores \(+1,-1\). More generally, for scores \(+s_0,-s_0\) with \(s_0\ne0\), use the weighted mirror difference \(d=s_0(\mathbf v_m-\mathbf v_r)\), replace the literal mirror covector by \(\nu=s_0\nu_{\rm literal}\), and divide each literal transmitting tap by \(s_0\). All subsequent uses of mirror differences and taps refer to these normalized quantities. The identities and row counts are unchanged.

Use the same fixed seven-stage dense-four head, one initial nonendpoint rough row \(r\) and one later oppositely scored copy \(m\) at its zero pooled reflected clock \(a\), and a genuine one-donor \(H_5\)-honest contact at \(b=a+Q(a)/Q'(a)\). The ten honest raw rows use nine distinct nonendpoint reflected labels, all off \(0,1\), and a pair \(u^-,u^+\) at the honest label \(u\). The late copy \(u^+\) is the terminal physical stage. Its pooled score and all ten individual honest scores are nonzero. The mirror may be anywhere after \(r\), with arbitrary compensated difference taps into later honest stages. These are strictly nineteen physical rows. \(K(T)=T(T-1)\), \(Q=K^2\), and \(T=1-X\).

The first theorem rules out ordinary order twelve in this physical layout without assuming that the honest repeat consists of duplicate tableau rows. The second is an exact rational **strict order-ten** witness in the layout, with actual coupled rather than duplicate profiles at size nine. Neither conclusion changes a general bound or is a Lean formalization.

## 1. The exact grade-ten coupling forced by ordinary order twelve

Let \(B\) be the base strict block (first rough row \(r\) and the ten honest rows, excluding the mirror), \(\lambda\) its ordinary score vector with \(\lambda_r=0\), and \(z(\mathbf v)=\mathbf v_{\rm base}-ED\mathbf v_F\). The physical mirror row is \(A_r\mathbf v-\nu z(\mathbf v)\); a later honest row can add \(s_i d(\mathbf v)\), where \(d(\mathbf v)=\mathbf v_m-\mathbf v_r\). Define \(\Delta(\mathbf v)=\mathbf v_{u^+}-\mathbf v_{u^-}\), the physical base contrast \(\delta=e_{u^+}^{\mathsf T}-e_{u^-}^{\mathsf T}\), \(D_j=\lambda^\mathsf T T^jB-\lambda^\mathsf T T^{j+1}/(j+1)\), and \(\Omega_j=\sum_i\lambda_iT_i^j s_i\). The exact original adjoint is
\[
 d_j^{\mathrm{RK}}\mathbf v=(D_j+a^j\nu)z(\mathbf v)
              +\bigl(\Omega_j+a^{j+1}/(j+1)\bigr)d(\mathbf v).
\]
Only original order grades are used below: \(d_j^{\mathrm{RK}}\mathbf F_t=0\) for \(|t|+j+1\le12\), where \(\mathbf F_t=(t!/|t|)\boldsymbol\Phi_t(A)\).

For short trees every child's size is at most four. The dense-four head makes each such child's base discrepancy zero, so the short tree profiles agree between the rough copies and between honest copies. The true short discrepancy spans \(EH_n=EKP_{n-3}\) for \(6\le n\le11\), with \(P_j\) the polynomials of degree at most \(j\). The top three dimensions follow from the successive short corollas beyond size eight. Similarly the original unary size-six conditions force \(\nu EH_5=0\), \(H_5=(QP_1)'\): all honest rows are genuinely honest on those size-five sources, the terminal/mirror taps see zero input differences through size five, and both old scored endpoints have exact primitive values.

The two rough copies therefore share their nonzero primitive error \(Q(a)\), while all honest rows have zero primitive error there. The old/nominal rank gives the genuine size-six vector \(\mathbf R=e_r+e_m\) with zero old and nominal pieces. The true rooted product \(\mathbf b^\mathsf T(\mathbf R\odot A\mathbf R)=0\) consists of conditions through twelve. It gives \(\nu_r=0\), since \(A_r\mathbf R=0\), \(A_m\mathbf R=-\nu_r\). Put \(l=B e_r\). The full \(A\mathbf R\) has zero old part and zero mirror difference, and gives exactly \(l\) on base rows. Its first honest component \(l_b\) is the nonzero one-donor contact. All marks \(T^j A\mathbf R\) retain zero mirror difference. The exact pure moments on \(\mathbf R\) are
\[
                     \lambda^\mathsf T T^j l=0,\qquad 0\le j\le5 .
\]

Now the short \(EH_{11}\) evaluates onto all nine honest clock groups. The original \(d_0^{\mathrm{RK}}\) makes \(D_0+\nu\) group-zero; its \(r\)-coefficient is zero by \(\mathbf R\), and its terminal coefficient is \(-\lambda_+u\), with \(\lambda_+=\lambda_{u^+}\), by causality. Hence
\[
       D_0+\nu=-\lambda_+u\,\delta,\qquad
       \Delta=\kappa d\ \text{on all actual profiles through size eleven},
       \qquad \kappa=\frac{\Omega_0+a}{\lambda_+u}.
\]
This does not assert duplicate profiles: the right-hand side may be nonzero.

The equality after one extension gives exactly the following **coupled input condition through grade ten**:
\[
     (B_{u^+}-B_{u^-}+\kappa\nu)z(\mathbf v)
                     +(s_+-s_-)d(\mathbf v)=0 .
\]
Indeed the one-step mirror difference is \(d(A\mathbf v)=-\nu z(\mathbf v)\), and the two honest rows have identical integrated old primitives. On short inputs through ten the second term is zero, so the row in parentheses, which has no terminal coefficient, belongs to the one-dimensional cofactor span of \(L_i=1/(K(T_i)R'_9(T_i))\) on the nine early honest coordinates, with \(R_9\) the nine-node nodal polynomial. Its rough coefficient is zero by applying the coupling to \(\mathbf R\).

If that row is nonzero, applying it to \(A\mathbf R\) and its first three \(T\)-marks (grades seven through ten; zero mirror difference) makes all four cubic cofactors kill the early honest part of \(l\). Its early values would then be \(K(T_i)p(T_i)\) with \(p\in P_4\). The late repeat value is the same as the early repeat value, by the coupled identity on \(\mathbf R\): \(d(A\mathbf R)=0\) gives \(\Delta(A\mathbf R)=0\). Thus all ten honest entries of \(l\) would be the same polynomial evaluations. Testing their pure moments with \(p\) and using scalar degree at most ten gives \(\int_0^1Kp^2=0\), impossible at \(b\). It follows that the actual base transfer must satisfy
\[
                         B_{u^+}-B_{u^-}=-\kappa\nu .
\]
This is a possibly nonzero row, not literal duplication.

## 2. Folded receiving moments give the order-twelve contradiction

Prune the terminal from the base block only for the following ordinary weighted **row calculation**, not as a claim of a smaller equivalent tableau. Keep each early physical row, put the honest pool \(\lambda'_{u^-}=\lambda_{u^-}+\lambda_+\) at its early copy, use \(\lambda'_r=0\), and call its weighted moment rows \(Q'_j=\lambda'^\mathsf T T^j\widehat B\). The actual transfer \(B_+=B_--\kappa\nu\) gives, at every earlier base donor,
\[
                          Q_j=Q'_j-\lambda_+\kappa u^j\nu .
\]
With \(\alpha=1-\lambda_+\kappa\), the \(d_0\) equality gives \(Q'_0=\lambda'^\mathsf T T-\alpha\nu\). At the last earlier honest donor \(v\), \(Q'_0(v)=0\), and hence \(\alpha\nu_v=\lambda'_v v\ne0\). The actual mirror must occur after \(v\) by causality. Only \(u^+\) can transmit, and \(\Omega_0=\omega=\lambda_+s\), \(s_-=0\).

The group of \(D_1+a\nu\) is a constant cofactor by the short \(EH_{10}\) conditions; its \(r\)-coordinate is zero by \(\mathbf R\). The original \(d_1^{\mathrm{RK}}\) on \(A\mathbf R\) and its first three \(T\)-marks kills that group row, since on those vectors both the mirror difference and honest pair contrast are zero. A nonzero constant cofactor would again generate all cubic cofactors on the nine labels and the same \(\int Kp^2\) contradiction. Thus \(D_1+a\nu=-\lambda_+u^2\delta/2\), and folding gives
\[
                         Q'_1=\lambda'^\mathsf T T^2/2+\omega\nu .
\]
At \(v\) this gives \(\omega/\alpha=-v/2\), so \(s\ne0\). The coupled input identity and its now-zero base row then imply \(d=0\) through size ten. By extending, \(\nu\) annihilates actual base discrepancies through nine.

The true \(d_2^{\mathrm{RK}}\) now makes \(D_2\) annihilate base discrepancies through nine as well. Thus its group and the group of \(\nu\) are affine cofactors on the nine labels, with both rows zero on \(r\). If independent, their first two \(T\)-marks, applied to \(A\mathbf R\) (grades seven through nine), would again span the four cubic cofactors and contradict \(\int Kp^2=0\). Therefore \(D_2-\beta\nu\) is a physical neutral contrast, whose terminal coefficient is \(-\lambda_+u^3/3\). Folding turns this into \(Q'_2=\lambda'^\mathsf T T^3/3+(\beta+\lambda_+\kappa u^2)\nu\). The value at \(v\) forces its proportional correction.

In terms of \(\nu'=\alpha\nu\), the actual folded equations are therefore
\[
 Q'_0=\lambda'^\mathsf T T-\nu',\quad
 Q'_1=\lambda'^\mathsf T T^2/2-(v/2)\nu',\quad
 Q'_2=\lambda'^\mathsf T T^3/3-(v^2/3)\nu'.
\]
At the preceding earlier honest donor \(z\), only \(v\) can receive into this folded block. The first two moments give \(\nu'_z/\lambda'_z=2z-z^2/v\), using nonzero pooled or singleton score as appropriate. Its literal second-degree residual against the third displayed equation is
\[
                           -z(z-v)^2/3 ,
\]
nonzero since the nine earlier labels are nonzero and distinct. Thus the terminal-repeat layout has no ordinary order twelve. The proof has neither fixed the terminal tap in advance nor assumed an artificial identical-row repeat.

## 3. Exact rational small core: strict order ten with real coupling

Use \(a=9/50\), first contact \(b=a+Q(a)/Q'(a)\), and eight other earlier honest clocks
\[
  (7/100,21/100,8/25,12/25,29/50,3/4,83/100,19/20).
\]
Take \(u=29/50\), with its later copy terminal and the mirror immediately before that terminal. Split the ordinary cardinal pool for \(u\) evenly across the two copies. The scalar rule uses the nine nonendpoint labels and the two old endpoints, exact through degree ten.

In the folded early block (which excludes the later repeat), use
\[
 \alpha=\frac{2(u-a)}{2u-v},\quad
 \omega=-\frac v2\alpha,\quad
 \kappa=\frac{\omega+a}{\lambda_+u},\quad
 B_{u^+}=B_{u^-}-\kappa\nu,\qquad \nu=\nu'/\alpha .
\]
The weighted early columns pay the pure zeroth and first rows above, but **do not** impose the impossible pointwise second row. Instead pay
\[
 Q'_2=\lambda'^\mathsf T T^3/3-(v^2/3)\nu'+\beta (T-v)L,
 \qquad \beta=-\frac{\lambda'_z z(z-v)}{3L_z},
\]
where \(z\) is the penultimate earlier donor. The added source vanishes at \(v\), earns the literal \(z\) moment, and annihilates the scalar short \(EH_7\). It is a genuine additional cofactor, not an ignored residual.

Choose \(\nu'=L p_3\) with an arbitrary cubic initially, matching the last two literal values. The third-last literal column makes one linear scalar restriction on its remaining two coefficients. Fixing the last free cofactor parameter \(y\) makes all further row tests linear in the actual weighted strict entries. Specifically enforce early local \(H_5\) honesty, \(\nu'\widehat B V=0\), \((T-v)L\widehat B V=0\) and the pure \(Q'_3\) on \(V=EH_6+\mathbb R e_r\). The \(H_5\) parts of the two extra transports already follow from the exact local honesty and their annihilation of the smaller scalar source spaces. After the rank-two subsolve, its *actual* scalar compatibility (the augmented determinant divided by the nonzero linear pivot minor) has a single rational zero
\[
           y=-\frac{18067649402247094994725651881997508233417}
                    {16540424028292158282456250575124502640000000}.
\]
The standalone rational replay checks the rank-forty-three solution and all full raw equations exactly; it does not evaluate a near root.

These finite tests make \(\nu\) and the added \((T-v)L\) vanish on the actual discrepancies through size seven, not just on their short polynomials: the only continuing size-seven source is \(\widehat B V\), plus the size-six mask and its marks. Thus \(d=\Delta=0\) through size eight. At size nine a real mirror difference can occur only on an unmarked unary source from size eight; the exact row relation gives \(\Delta=\kappa d\) there as well, since the input difference still vanishes. This supplies the true \(d_0\) grade-nine coupling for ordinary order ten; \(d_1\) through eight, \(d_2\) through seven, and \(d_3\) through six use the stated rows. The size-five and smaller requirements follow from local honesty and scalar quadrature. The accompanying independent rational recursion checks all **1,205 original rooted weights** exactly, and an original order-eleven chain fails.

The nonduplicate coupling is measurable in the literal recursion. The first affected grade is nine, with a mirror discrepancy about \(-0.0022938991\) and its honest-pair discrepancy about \(0.0645601985\), related exactly by \(\kappa\) on all grade-nine profiles. Blocking the direct physical terminal tap changes a definite order-ten unary weight by approximately \(0.0373577853\), because every smaller source profile is unaffected. This is a genuinely compensated repeated clock, not a copied tableau row.
