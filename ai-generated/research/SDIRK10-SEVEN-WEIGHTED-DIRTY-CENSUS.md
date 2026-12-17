# Seven weighted dirty labels: a real moment reduction

**Scope.** Real strict 15-stage SDIRK of ordinary rooted order at least 10. A stage is individually weighted if its literal output weight \(q_i\) is nonzero. A weighted label has one or more individually weighted stages, even if its pooled weight is zero. If exactly seven such labels carry some nonzero quadratic stage defect \(g\), the 15 individual weights must all be nonzero. Either there are seven dirty pairs and a separate clean singleton label, or there are six dirty pairs and one three-stage dirty fibre. The exceptional label is a five-point Gauss node and none of the ordinary pair labels are Gauss nodes. If the exception contains a clean stage, it is the sole clean stage, its individual output weight is the corresponding five-point Gauss weight \(w_a\), and the common diagonal is \(\gamma=w_a/2\). Otherwise its three actual defects are distinct and nonzero. These are restrictions, not a general exclusion. The same first-moment argument rules out exactly eight weighted dirty labels; it does not rule out nine or more.

**Location of the sole clean stage.** In the unique-zero branch above, the [central-singleton theorem](sdirk-ten-fifteen-central-singleton/README.md) forces that stage to be physical row 8. Its hypothesis is exactly one zero in the actual stage defect, not that the clean abscissa is a separate label. Thus it applies also when the clean stage shares an abscissa with a dirty pair. The row 6–10 restriction proved below is a weaker intermediate result; the all-dirty exceptional triple is outside the singleton theorem. The [half-clock constraints](sdirk-ten-fifteen-half-clock/README.md) further restrict the central case but do not exclude it.

Use the actual physical abscissa \(c=A\mathbf1\) and any fixed nonzero normalization of the true quadratic defect \(g\), whose rooted grade is 2 and scalar model is zero.

The powers \(0,\ldots,7\) of the physical clock against \(qg\) are paid because its grade is 2. On seven weighted dirty labels retain the seven powers \(0,\ldots,6\). Each pooled first moment is zero, so each such label needs at least two weighted sites. With eight dirty labels use all eight powers and get sixteen sites, impossible. The argument for eight does not apply to nine or more labels.

With seven dirty labels there are at most eight weighted numerical labels total, since a label outside the seven would cost one more individually weighted stage. The incidence is either seven ordinary dirty pairs (and possibly a dead physical stage), six dirty pairs and one triple (all 15 weighted), or seven dirty pairs and one entirely clean singleton (all 15 weighted). A two-site dirty group has two nonzero defects by its zero first moment. If its total weight is zero then its two defects coincide and its pooled \(\omega=qg^2\) is zero. Conversely \(\omega=-(\text{pooled weight})g_1g_2\), by the two actual defect reads and zero first moment. The six paid pure powers \(0,\ldots,5\) of \(qg^2\) on the seven dirty labels give a one-dimensional cofactor line with no zero coordinate. If any ordinary pair had \(\omega=0\), all seven \(\omega\)'s would be zero, so all ordinary pair masses would be zero. Only the single possible exceptional label could then have nonzero mass. This is impossible: ten scalar orders require at least five nonzero pooled labels, by the integral of the square of their putative degree-at-most-four nodal polynomial. Therefore every \(\omega\ne0\) and every ordinary pair has nonzero pooled weight, with no external premise to that effect.

Write \(b_s\) for pooled weight at label \(s\), and \(\omega_s\) for its pooled \(qg^2\). The four paid moments of \(qg^3\), powers \(0,\ldots,3\), show that the ratios \((qg^3)_s/\omega_s\) interpolate a polynomial \(S(c)\) of degree at most two: the weighted nullspace has dimension three and already contains evaluations of all quadratics by the six moments of \(\omega\). Likewise the two paid moments of \(qg^4\), powers \(0,1\), give a polynomial \(T(c)\) of degree at most four interpolating \((qg^4)_s/\omega_s\). Thus \(P=S^2-T\) is degree at most four. At an ordinary pair the identity \(g^2=(u+v)g-uv\) gives \(S(s)=u+v,\ T(s)=(u+v)^2-uv\), and \(P(s)=uv\ne0\).

On every ordinary pair \(\omega_s=-b_sP(s)\). At the sole exceptional label \(a\), if present, write \(\Delta=\omega_a+b_aP(a)\) with \(\omega_a=0\) at a completely clean singleton. It follows by the actual scalar quadrature through degree nine that for every \(r\) of degree at most five,
\[
             \int_0^1 P(c)r(c)\,dc=\Delta r(a).
\]
Without an exceptional label the right side is zero, and \(r=P\) is impossible as \(P\) is nonzero. For the same reason \(\Delta\ne0\). Testing the shifted Legendre quintic makes \(a\) a real five-point Gauss node. Testing all \(r\) of degree at most four and using the exact five-point Gauss rule shows \(P=(\Delta/w_a)\ell_a(c)\), where \(\ell_a\) is the Gaussian degree-four cardinal. The representing polynomial is unique by the positive integral of a nonzero square. In particular \(P(a)\ne0\), while the ordinary pair products \(P(s)\ne0\) prevent any of their other labels from being Gauss.

If the exceptional active group contains exactly one clean site, its dirty sites are either absent or form a pair; its nonzero-defect moment polynomial calculation is unchanged because the clean site contributes zero to every power of \(g\) above. Consequently \(\Delta=q_{\mathrm{clean}}P(a)\), so \(q_{\mathrm{clean}}=w_a>0\). The genuine grade-four vector \(R=g^2-S(c)g+P(c)\) has model \(P\) and has the single actual nonzero value \(P(a)\) at that clean row. The literal causal read \((AR)_a=\gamma P(a)\) and the genuine grade-nine product \(R\odot AR\) give
\[
  w_a\gamma P(a)^2=\int_0^1 P(c)\int_0^c P(s)\,ds\,dc
                  =\tfrac12\big(\int_0^1 P\big)^2
                  =\tfrac12 w_a^2 P(a)^2 .
\]
This proves \(\gamma=w_a/2\) without reflection or a clean-clock chronology.

If the exceptional triple has no clean site, \(R\) is supported on its three constituent rows. The true pairings \(qR=\int P=\Delta\ne0,\ q(gR)=q(g^2R)=0\) follow from their grades four, six and eight. Fewer than three distinct nonzero defects on the triple would make the last two equations an invertible Vandermonde in the one or two defect pools of \(qR\), contradicting \(qR\ne0\). Thus all three actual \(g_i\) differ, and the individual \(q_iR_i\) at all three are nonzero by the same two-by-three Vandermonde. This does not determine the original internal taps or the diagonal in this all-dirty triple case.


## Five or six weighted dirty labels: a signed count and the exact-five-pool boundary

Let a real strict SDIRK tableau have ordinary rooted order at least ten and width fifteen. Let \(m\) be the number of numerical abscissae with nonzero pooled output weight and \(d\) the number of numerical labels that carry a nonzero quadratic stage defect \(g\) at an individually weighted physical stage. The two counts are different: cancelling dirty weighted labels count in \(d\) but not in \(m\). Let \(a\) be the number belonging to both sets.

For \(d\le6\), the actual grade-two \(g\) and grade-four \(g^2\) have zero scalar model. Mark them by the degree-\((d-1)\) cardinals on precisely the \(d\) weighted dirty labels. All terms outside those labels either have zero \(g\) or zero output weight; grades are at most \(4+d-1\le9\). Thus the weighted first and second defect moments vanish separately at every dirty label. A nonzero-mass dirty label needs at least three nonzero individual weights. With two weights the first condition forbids a sole nonzero defect, and two distinct nonzero defects would make the first and second moment matrix invertible. If both defects are equal and nonzero, the first condition forces zero pooled mass. Each cancelling dirty label needs at least two weighted stages, and every other nonzero pool needs at least one. Consequently the number of individually weighted stages is at least
\[
                     3a+2(d-a)+(m-a)=m+2d .
\]
Pure order nine makes \(m\ge5\); otherwise the square of the nodal hull on the nonzero pools is a degree-at-most-eight polynomial with zero quadrature and positive integral on \([0,1]\). It follows that \(d=6\) is impossible, and \(d=5\) is impossible when \(m\ge6\). This does not use Gaussian nodes or any nonzero stage taps.

In the remaining \(d=m=5\) case equality in the count gives fifteen individually weighted stages. Each cancelling dirty fibre has exactly two sites, each nonzero dirty fibre exactly three, and each nonzero clean-only pool a singleton. There are no other physical rows. The five pooled third defect moments have their four actual mark equations of degrees \(0,1,2,3\) by ordinary order ten. The corresponding four-by-five Vandermonde has a one-dimensional kernel whose nonzero vectors have all five entries nonzero. If these third moments do not all vanish, every dirty label must therefore be a nonzero-mass fibre consisting of three dirty stages: a cancelling pair of equal nonzero defects or a triple with a clean site contributes zero third moment by its first two moments. In that branch there are precisely five physical abscissae, independently excluded by the [width-fifteen five-physical-Gauss theorem](SDIRK10-FIVE-GAUSS-CLOCKS.md#five-physical-gauss-clocks-cannot-occur-at-15-stages).

If the third moments vanish, at a nonzero dirty triple the first, second and third moments separate its distinct nonzero defect values (use the scaled Vandermonde). Each nonempty nonzero-defect subgroup requires at least two weights to sum to zero. The nonzero pool requires a clean site; hence there is exactly one such subgroup, an equal-defect opposite-weight dirty pair, and one clean site. At a cancelling pair the equal nonzero defect and opposite weights already follow from the first moment and total. Thus the remaining \(d=m=5\) boundary consists of **five weighted dirty pairs, ten physical dirty rows, and five individually weighted clean rows at the five distinct nonzero pooled clocks**. Such a dirty pair can be at a Gaussian clock or a cancelling outside clock; this alternative is not assumed to have five physical abscissae. The case with no cancelling outside clock is already excluded by the same five-physical-Gauss theorem, but pairs at other clocks are not excluded here.

This is a proof-only consequence, independent of the quadratic-profile exclusion for four weighted dirty labels and the seven/eight census. It does not change the unrestricted real strict SDIRK10 interval 15–17.


## Five weighted dirty pairs: the quadratic profile fails the actual clean chronology

**Result.** In real strict fifteen-stage SDIRK of ordinary rooted order at least ten, in the audited \(d=m=5\) paired boundary, the five common weighted dirty defects cannot fit a polynomial \(U\) of degree at most two. This boundary consists of five equal-defect opposite-weight dirty pairs (ten physical rows) and five individually weighted clean rows, one at each nonzero pooled Gauss clock. Some dirty pairs may be cancelling outside labels. The proof does **not** assume five physical abscissae, the first or last physical abscissa is Gaussian, or any literal placement of the dirty pairs. It does not address the nonquadratic defect profile in this boundary or the unrestricted real interval 15–17.

The useful data are the first three and last two **clean** reads, whichever actual physical indices they have. A null through the preceding clean clocks has zero genuine strict read there; a paid fifth-grade mark then breaks the eight symmetric orders where second clean reads alone coincide.

### What is actually paid at the clean stages

Work in physical coordinates \(c=A\mathbf1,\ C=\operatorname{diag}c,\ Y=I-C,\ q=b^\top,\ N=A-\gamma I,\ g=Ac-c^2/2,\ G=\operatorname{diag}g,\ M=CA-AC-A^2,\ K=qM\). Define \(\mu_\gamma P=JP-\gamma P\) with \(JP(t)=\int_0^tP(s)\,ds\). The diagonal of \(M\) is \(-\gamma^2\), and its scalar model is zero, from \(XJ-JX=J^2\). The standard saturated order-ten identities give \(\dim\operatorname{Ann}E_7=1\) and \(K,qG\in\operatorname{Ann}E_7\). Both are nonzero, so \(K\) is a nonzero multiple of \(qG\). The normalized proof of these identities is unchanged by the common nonzero scale. We use only actual original rooted products and the genuine scalar adjoint integration against \(E_j\), not reflected rooted order.

Put \(f=g-U(C)\mathbf1\in E_2\). It is supported on the five clean sites, with value \(-U(c_i)\) there. All five of these values are nonzero. Indeed \(f\ne0\) since the five numerical labels differ and \(U\) is nonzero of degree at most two. If at most four of those reads were nonzero, the four paid zero-model marks \(q\operatorname{diag}(f)C^j M f=0\), \(0\le j\le3\), isolate the products \(q_i f_i (Mf)_i\) at each nonzero \(f_i\) by Vandermonde (grades \(2+j+4\le9\)). At the first physical nonzero read, \((Mf)_i=-\gamma^2 f_i\ne0\), contradiction.

Let \(Q\) be the shifted Legendre quintic of the five Gauss clocks in its tracked integer scaling \(Q(X)=252X^5-630X^4+560X^3-210X^2+30X-1\). The unique active clean weight at a Gauss node \(t\) equals its positive Gauss pooled mass \(w_t\), because all dirty weights cancel fibrewise. Put \(W(t)=w_tQ'(t)\), a nonzero scalar with \(W(1-t)=W(t)\). For the checker, if \(Q(X)=\sum Q_j X^j\), the exact coefficients need no evaluation of weights separately:
\[
             W(t)=\int_0^1\frac{Q(X)}{X-t}\,dX
                 =\sum_{j=1}^5 Q_j\sum_{i=0}^{j-1}\frac{t^i}{j-i}.
\]
This uses the Gauss cardinal at the node \(t\), not division at an unknown candidate.

For a scalar polynomial \(R\) of degree \(k=0,1,2\), the true forward error
\[
          V_R=N R(C)f+\mu_\gamma(RU)(C)\mathbf1
\]
has grade at most \(k+3\) and zero model. Its \(q\, f\)-weighted clean reads have \(5-k\) zero clock marks, \(0\le j\le4-k\). This is the genuine product of grades \(2+j+k+3\le9\); there are no dirty contributions because \(f\) is supported only on clean. The true reverse calculation uses \(U^\vee(X)=U(1-X)\) and the original row \(H=q\,\operatorname{diag}f=qG-qU(C)\), supported on those same clean sites. The row
\[
          Z_R=H R(Y)N+q\,\mu_\gamma(RU^\vee)(Y)
\]
annihilates \(E_{6-k}\). Indeed \(qG R(Y)N\) is a multiple of \(K R(Y)N\) with \(R(Y)N E_{6-k}\subset E_7\); the remaining terms cancel by the actual pure adjoint primitive (total grade \((k+2)+1+(6-k)=9\)). The scalar adjoint identity is integration by parts, \(\int_0^1 p(1-X)(Jv)(X)dX=\int_0^1(Jp)(1-X)v(X)dX\). Thus the reverse read, normalized only at the five nonzero clean weights by dividing \(Z_R\) by \(q_i\) there, has the same \(5-k\) clock marks against \(q\,f\): test \(Z_R\) on \(Y^j f\in E_{2+j}\subset E_{6-k}\). At the two directions' literal first \(k+1\) clean reads take \(R\) to vanish at the preceding \(k\) clean clocks. The corresponding strict terms are zero: all other possible predecessors for \(f\) or \(H\) have zero read, and the diagonal of \(N\) is zero. No assumption on the number or abscissa of intervening dirty rows is used.

Five distinct clock marks for \(k=0\) force zero on clean because the \(w_i f_i\)'s are nonzero. For \(k=1\) the values \(W(t)U(t)\) times the forward error on clean are constant in \(t\); for \(k=2\) they are affine in \(t\). Indeed the nullspaces of respectively four and three marks on five nodes are spanned by \(1/Q'(t)\), and by \(1/Q'(t),t/Q'(t)\). Their zero marks follow from the leading coefficient in degree-four Lagrange interpolation. The negative sign of \(f=-U\) is common, and the reverse formulas have \(t=1-c_i,\ U^\vee(t)=U(c_i)\), with the same symmetric \(W\).

### Three homogeneous cuts and the actual rank loss

Write \((a,b,c,d,e)\) for the five clean clock values in actual forward order. In the formulas below \(c\) is the third of those five values, not a predetermined physical stage. The first forward and reverse clean marks give two rows in the three coefficients of \(U\):
\[
 L_a(U)=\int_0^a U(t)\,dt-\gamma U(a)=0,\qquad
 R_e(U)=\int_e^1 U(t)\,dt-\gamma U(e)=0.
\]
Write \(\Psi_R(U;t)=W(t)U(t)\,\mu_\gamma(RU)(t)\). The second-clean conditions from the two directions are
\[
 B_F=\Psi_{X-a}(U;b)-\Psi_{X-a}(U;a)=0,\quad
 B_R=\Psi_{X-(1-e)}(U^\vee;1-d)-\Psi_{X-(1-e)}(U^\vee;1-e)=0 .
\]
For the third forward clean use \(R_2=(X-a)(X-b)\). The actual grade-five cut is
\[
 B_3=(c-b)\Psi_{R_2}(U;a)+(a-c)\Psi_{R_2}(U;b)
                  +(b-a)\Psi_{R_2}(U;c)=0 .
\]
Each polynomial is homogeneous quadratic in \(U\), and its coefficients have degree at most one in the real \(\gamma\). No denominator involving an actual defect or an outside clock has been introduced.

Take the cross of the \(L_a,R_e\) coefficient rows, each affine in \(\gamma\). Normally substitute this degree-at-most-two vector for \(U\). The exact exceptional factor occurs when \(a+e=1\): in the centered basis \(1,X-1/2,(X-1/2)^2\) the rows are \((\ell_0,\ell_1,\ell_2)\) and \((\ell_0,-\ell_1,\ell_2)\), with \(\ell_1=a(a-1)/2-\gamma(a-1/2)\). Since \(a\ne e\), \(2a-1\ne0\), and the cross has the exact linear factor \(\gamma-z\), \(z=a(a-1)/(2a-1)\). Off that branch divide this factor exactly, leaving a vector of degree at most one. The projected cross of degree at most two or one, respectively, has no other common coefficient root by the checked gcd with a full leading degree. Hence it spans the actual kernel wherever used.

At \(\gamma=z\) with symmetric endpoints the rank is exactly one: both rows coincide and the constant-monomial coefficient is \(\ell_0=a-z=a^2/(2a-1)\ne0\). In the ordinary monomial basis write the row as \((l_0,l_1,l_2)\). Keep the two full homogeneous basis polynomials \(l_0 X-l_1\) and \(l_0 X^2-l_2\), with projective coordinates \((\alpha:\beta)\); the code tests \(B_F,B_R\) on \(\alpha/\beta\) and also pads degree two so that the point \(\beta=0\) is not lost. No cross-vector argument is used on this branch.

### Exact retention and compact shared replay

At the prime \(10079\), \(Q\) has the five simple roots \((613,2326,5040,7754,9467)\), all nonzero and persisting with their reflection. Its leading coefficient is a unit; Hensel lifting embeds its coefficient splitting field into \(\mathbb Q_{10079}\) with these roots. The only additional coefficient denominators are small integers through five and \(2a-1\) on symmetric distinct endpoints, units at this place. The split equality \(a+e=1\) holds exactly when the two reduced nodes are reflected mates, because the nodes have distinct residues. All projected coefficients are therefore integral at this place, including after exact monic division by \(\gamma-z\). Full top degrees of the chosen coefficient vector and all tested cut polynomials are verified in the residue field, matching the cap \(2\) or \(1\) for the vector, \(5\) or \(3\) for its quadratic substitutions, and \(2\) for the binary fibre. For each coprime check one full-degree polynomial with unit leading coefficient can be made monic; reduction of its finite free quotient certifies the joint unit ideal there, hence in characteristic zero. This is not substitution of any reduced real unknown \(\gamma\). In the binary fibre the checked quadratic top coefficients also rule out the projective infinity coordinate. These arguments cover degree loss and the actual rank-one fibre explicitly.

Enumerate the 120 literal clean permutations. The 96 nonsymmetric rank-two roles have degree-five \(B_F,B_R,B_3\); the 24 symmetric rank-two roles have degree-three cuts after the removed rank factor. Of those, 16 already have coprime second cuts and the 8 mirror roles have coincident second-cut roots, removed by the third forward cut. At the 24 rank-one fibres the two binary second cuts are already coprime with unit degree-two leaders. All considered clean chronological roles therefore fail, without enumerating an outside clock or any row tap.

Run `python -B ai-generated/research/sdirk10-five-gauss-width15.py --five-dirty-pairs-quadratic-clean-bank` from the repository root. Independent replay exits zero with no stderr. The 187-byte stdout SHA-256 is `421851c92b8468d7b34f63a0928dc74f4c741e0f6514e7ae1a6c286ae4e5d42c`. Older modes preserve their behavior. This tests the paired degree-at-most-two case; it does not exclude the nonquadratic five-pair case.


## Five weighted dirty pairs: the nonquadratic clean rank obstruction

**Result.** No real strict fifteen-stage SDIRK tableau of ordinary rooted order at least ten in the \(d=m=5\) paired boundary can have a nonquadratic common dirty-defect profile. This boundary has five equal-defect opposite-weight dirty pairs (ten physical dirty rows) and five individually weighted clean rows, one at each distinct nonzero pooled Gauss clock. A dirty pair can be at a cancelling exterior clock. The proof allows any actual order of all fifteen sites and makes no numerical ordering assumptions. It treats both exact cubic and exact quartic interpolation of the five common nonzero defect values. It is the complement to the separate quadratic clean-bank proof; it makes no width-sixteen or unrestricted stage claim.

The key paid object is a four-dimensional clean-supported grade-four space. The genuine clean block must therefore disagree with the Gauss collocation matrix by a bilinear form that vanishes on one hyperplane in both arguments. Its known upper triangle gives ten small homogeneous quadratics. Six unavoidable boundary values and jets certify that the exact modular rank rules out a physical projective point, not just a well-reducing one.

### Actual grades give a clean hyperplane

Use physical coordinates \(c=A\mathbf1,\ C=\operatorname{diag}c,\ q=b^\top,\ g=Ac-c^2/2,\ G=\operatorname{diag}g,\ M=CA-AC-A^2,\ K=qM\). The roots of the shifted Legendre quintic are the five nonzero pooled abscissae. Because the dirty pair weights cancel at each label, the unique clean row at a Gauss clock carries that clock's positive Gauss mass. Use the genuine full rooted spaces \(E_j\) and standard width-fifteen identities \(\dim E_4=9\), \(\dim\operatorname{Ann}E_7=1\). The usual zero-model pairing gives \(K,qG\in\operatorname{Ann}E_7\), both nonzero, hence proportional. The nonvanishing of \(K\) follows from invertible lower triangular \(M\), whose diagonal is \(-\gamma^2\).

Write \(U\in\mathcal P_4\) for the unique interpolant of the common dirty values on their five distinct labels. In this proof \(U\) has exact degree three or four. The four rows \(K,KC,KC^2,KC^3\) are in \(\operatorname{Ann}E_4\) (zero model of grade two plus marks of degree at most three and test grade four). Use one more genuinely paid row:
* If \(\deg U=4\), take \(qG^2\in\operatorname{Ann}E_4\) (total grade \(4+4=8\)).
* If \(\deg U=3\), take \(qCG^2\in\operatorname{Ann}E_4\) (total grade \(1+4+4=9\)).

Relative to the five disjoint label restrictions of \(K\), the coefficients of the first four rows are \(1,t,t^2,t^3\) at dirty label \(t\); the fifth coefficients are proportional to \(U(t)\) or \(tU(t)\), respectively. This is an exact degree-four Vandermonde basis on the five dirty labels. Thus each label restriction of \(K\) annihilates \(E_4\) individually. Its two nonzero entries on a dirty pair are opposite, so every actual \(E_4\) column has equal reads across the pair. This uses \(qCG^2\) at the exact ordinary grade for the cubic case, not a numerical relabeling.

Consequently the actual \(E_4\) evaluation on the ten dirty sites has rank exactly five: the pair equalities give the upper bound, and the degree-at-most-four pure clock columns separate the five labels. Its four-dimensional kernel consists of true columns supported on the five clean sites. Identify this space with a hyperplane \(W\) in the five clean coordinates, taken in their actual physical order. If \(h\) is any such column with scalar polynomial model \(p_h\) of degree at most four, then \(h_i=p_h(c_i)\) at each clean site. Indeed the ordinary output pairings of \(h\) with the five pure clock marks \(0,\ldots,4\) equal the integrals of the marked model. Gauss quadrature is exact for those products, and the invertible clean Vandermonde with nonzero weights identifies each clean read. There is no assumption about \(h\)'s model values at dirty labels where \(h\) vanishes.

### A known upper triangle becomes a projective necessary system

Order the five clean clocks \(s_1,\ldots,s_5\) by physical chronology, with respective weights \(w_1,\ldots,w_5\). Let \(A_C\) be the actual clean principal submatrix of \(A\) in that order. It is lower triangular with diagonal \(\gamma\). Define the pure Gauss integration matrix \(J_{ij}=\int_0^{s_i}\ell_j(t)\,dt\), where \(\ell_j\) is the usual degree-four cardinal on these five Gauss clocks. Here \(J\) is only a scalar interpolation operator, not an assumption about \(A_C\).

For two genuine clean-supported \(h,k\in E_4\), the ordinary paid grade of \(h\odot Ak\) is at most \(4+5=9\), so its output equals \(\int_0^1 p_h(t)\int_0^t p_k(s)\,ds\,dt\). Evaluating that integral by the same Gauss rule and using the genuine clean reads just proved gives
\[
                    h^\top T k=0,\qquad T=\operatorname{diag}(w)(A_C-J).
\]
This holds for every \(h,k\in W\), with no reflection or positivity assumption on dirty weights. If \(u\ne0\) is a column with \(W=\ker(u^\top)\), this bilinear vanishing implies \(T=u\alpha^\top+\beta u^\top\) for some columns \(\alpha,\beta\). For example choose \(z\) with \(u^\top z=1\); expand \((I-zu^\top)^\top T(I-zu^\top)=0\) and group the two terms with \(u\). In particular \(\operatorname{rank}T\le2\).

The strictly upper \(T_{ij}=-w_iJ_{ij}\) and the diagonal \(T_{ii}=w_i(\gamma-J_{ii})\) are known apart from \(\gamma\). The minor with rows \(1,2,3\) and columns \(3,4,5\) must vanish; it contains exactly one diagonal entry, so is affine in \(\gamma\). The exact coefficient-place checks below give a nonzero slope for each of the 120 chronological permutations. Thus \(\gamma\) is the exact rational function of the five fixed Gauss clocks given by this equation. At that value every \(T_{ii}\ne0\). Consequently each \(u_i\ne0\) because \(T_{ii}=u_i(\alpha_i+\beta_i)\). With projective coordinates \(v_i=1/u_i\), the expression \(T_{ij}v_i v_j=\beta_i/u_i+\alpha_j/u_j\) is additive in \(i,j\). In every ordered triple \(i<j<k\), the genuine necessity is therefore
\[
    F_{ijk}(v)
      =T_{ik}v_i v_k-T_{ij}v_i v_j-T_{jk}v_j v_k+T_{jj}v_j^2=0 .
\]
All ten quadratics use only the known upper triangle, with the determined diagonal. A physical \(v\) has **all five** coordinates nonzero.

### Why projective degree four is enough

In each role all strict upper entries are nonzero by the same coefficient-place test. The ten homogeneous quadratics have four exact boundary points: the axes \(e_1,e_5\), and
\[
 b_1=(1,T_{12}/T_{22},0,0,0),\qquad
 b_5=(0,0,0,T_{45}/T_{44},1).
\]
At \(b_1\), only the triples \(i=1,j=2\) might contribute, and their two surviving terms cancel; at \(b_5\) the possible triples \(j=4,k=5\) cancel in the same way. In addition there is one explicit nonzero first jet at each axis. Over the dual-number ring with \(\epsilon^2=0\) they are
\[
              v_1=1,\quad v_j=\epsilon/T_{1j}\ (j>1);
      \qquad v_5=1,\quad v_i=\epsilon/T_{i5}\ (i<5).
\]
At the first jet all triples not containing index one have order two; the two linear terms for a triple \(1<j<k\) in \(F_{1jk}\) cancel. At the second jet the identical cancellation is for \(F_{ij5}\). Hence evaluations at the four boundary points and the two first-jet coefficients all annihilate the degree-four ideal generated by the \(F_{ijk}\).

These six functionals are independent already in degree four. For the first axis, first-side point, and first-axis jet use \(v_1^4,\ v_1^2 v_2^2,\ v_1^3 v_3\), respectively; their values give a triangular nonsingular three-by-three matrix, and they vanish under all three opposite-end functionals. For the other end use \(v_5^4,\ v_5^2 v_4^2,\ v_5^3 v_3\). All used slopes and side coordinates are nonzero. The degree-four polynomial \(v_3^4\) vanishes under all six known functionals, but would not vanish at a physical projective solution. Thus such a solution would give a **seventh** independent functional on the degree-four quotient. This is an exact boundary-jet argument and does not assume simplicity, a saturated chart, or integrality of the unknown \(v\).

### Exact coefficient place and replay

At \(10079\) the Gauss quintic has the five nonzero simple residues \((613,2326,5040,7754,9467)\) with unit leader; its splitting field embeds in \(\mathbb Q_{10079}\) by the simple Hensel lifts. All coefficient denominators are fixed distinct Gauss differences or the integers through five (cardinals and integrals), or the unit slope of the upper corner for the exact \(\gamma\) substitution. We check every weight, strict upper read, the 120 slopes, and all 600 diagonal entries at the solved \(\gamma\) are nonzero. The degree-four coefficient matrix has 150 rows (all ten quadratics times the fifteen quadratic monomials) and 70 quartic columns. Its residue rank is 64 in all 120 actual clean orders. Thus in characteristic zero some rank-64 minor is nonzero in each role; the dimension of the degree-four quotient is at most six. The six exact boundary functionals above consume that dimension and a seventh is impossible. The argument only reduces coefficient data and never reduces an unknown real \(\gamma\) or \(v\).

Frozen shared function insertion '/agent_notes/sdirk10-five-dirty-pairs-nonquadratic-clean-rank-insert.py', 2,405 bytes SHA 05e0d152644e11946a9cd91e4885025184a7ea680668b893d1fce59c1d7a9551. It only reuses the existing five-Gauss split place and polynomial/determinant helpers. Tested on main 9863b3d966ea298c3905f7361e0cd84f7861cde0, exact runner 206,753 bytes SHA 76e3c0989a0af0f57fc28f408667165b15c80f4b0c6e080bf0627787a6d63110. Insert the function before the top-level selector chain and append '--five-dirty-pairs-nonquadratic-clean-rank' as an 'elif' calling 'five_dirty_pairs_nonquadratic_clean_rank()' directly before the default 'else'. No prior selector or priority changes. Exact virtual postimage 209,268 bytes SHA 8e4b4eaafa4d7613b132eb6c3b2b38a9d47a921d83454969b984d0461dbf4f8f. The new option exits zero, empty stderr, 171-byte stdout SHA 017e09eec05efb34692d19978eb0b1ba5385873728fe38b7110b7543dfc635ea, residue unit products (1791,3035). Literal extraction restores all earlier source bytes; the default, five-pair quadratic and AP lost-degree branches were additionally replayed byte-identically on this exact virtual runner.

This settles only the nonquadratic paired limb. With the separate quadratic limb and the initial signed \(m+2d\) census, the precise combined consequence is that exactly five weighted dirty labels at real strict order ten and width fifteen are impossible, including the nonzero third-pool route via its independent five-physical-abscissa theorem. It is not a conclusion about other \(d\), unweighted labels in other censuses, or unrestricted width fifteen.

Run `python -B ai-generated/research/sdirk10-five-gauss-width15.py --five-dirty-pairs-nonquadratic-clean-rank` from the repository root. Both independent replays exited zero, with no stderr and identical stdout SHA-256 `017e09eec05efb34692d19978eb0b1ba5385873728fe38b7110b7543dfc635ea`. The existing default, quadratic and lost-degree modes retain their outputs. Combined with the quadratic exclusion above and the signed counting bound, this rules out both five and six weighted dirty labels at width fifteen.


## Seven weighted dirty labels: the sole clean row is not in either end five

**Result.** In the audited seven-weighted-dirty-label width-fifteen census for real strict SDIRK of ordinary rooted order at least ten, suppose the sole exceptional numerical fibre contains a clean stage. That clean stage is unique, and it must be one of the physical rows **6 through 10**. Both a clean-only singleton at its Gauss clock and a clean stage sharing the exceptional dirty-pair clock are allowed. This rules out neither the middle five positions nor the all-dirty exceptional triple, and it is not an unrestricted width or five-pooled-Gauss result.

The proof combines genuine moment reads at the clean row with the actual first-three chronological head. Only a one-variable graph check and two first-three defect crosses are needed. The late bound uses the actual weighted transpose, not reflected ordinary rooted order.

### Paid clean reads in both directions

Use the preceding signed seven-label proof. All fifteen weights are nonzero. In the one-clean branch the clean clock \(a\) is a shifted five-point Gauss node, its own weight is \(w_a>0\), and the strict diagonal is \(\gamma=w_a/2\). The paired-product polynomial in that proof is denoted here by \(P_*(X)\). Its true grade-four column
\[
       R=g^2-S(C)g+P_*(C)\mathbf1,\qquad g=Ac-c^2/2,\quad C=\operatorname{diag}c,\quad c=A\mathbf1
\]
is zero everywhere except at the clean site \(i\), where \(R_i=P_*(a)\ne0\). Moreover,
\[
                 \int_0^1 P_*(x)p(x)\,dx=w_aP_*(a)p(a)
                 \qquad(\deg p\le5).
\]
This is the already paid real cardinal identity, including the branch in which \(a\) also has a dirty pair. The other nonzero pooled clocks are not required to be Gaussian.

For any genuine \(h\in E_5\) with scalar model \(p_h\), the product \(q\,\operatorname{diag}(R)h\) is paid by grade at most \(4+5=9\), so \(h_i=p_h(a)\) by this identity. In particular, the actual right row applies \(A\) to the pure columns through degree four exactly as integration from zero at \(a\), and it applies \(A\) to \(C^jg\) with value zero at \(i\) for \(j=0,1,2\). The diagonal contribution in the last three tests is zero.

For the actual reverse row, all weights are nonzero, so the original weighted transpose in reverse physical order is defined literally. Put \(Y=I-C\), \(q=b^\top\), \(M=CA-AC-A^2\), and \(K=qM\). The saturated original order marks give \(qA=qY\), so its reflected clocks are \(1-c\). Its quadratic defect is \(-K_i/(2q_i)\), proportional by one common nonzero factor to \(g_i\), because \(K,q\operatorname{diag}g\) are nonzero in the one-dimensional \(\operatorname{Ann}E_7\). Thus the reflected row has exactly the same one clean position read in reverse. Pair the genuine pure adjoint row \(qY^jA\) with the pulse \(R\), \(0\le j\le4\). Integration by parts gives the scalar identity
\[
 \int_0^1 (1-x)^j(JP_*)(x)\,dx
       =\int_0^1 P_*(x)(1-x)^{j+1}/(j+1)\,dx .
\]
The paid cardinal evaluation on the right proves the corresponding actual reverse pure read at \(1-a\). Similarly \((K Y^j A)R=0\) for \(0\le j\le2\), since \(Y^j A R\in E_7\); here the row \(-K/2\) represents the weighted reflected defect. Thus the reverse clean row obeys exactly the analogous three dirty-moment equations. The reflected clean clock \(1-a\) is Gaussian with the same \(w_a\) and diagonal. No reflected ordinary tree conditions were invoked.

### At most three predecessor labels: a two-node moment argument

Consider either actual orientation before the sole clean physical row. There is no earlier clean site; write \(\lambda_j\) for its actual strict taps on dirty predecessors and \(a\) for the clean Gaussian clock in that orientation. The three paid equations \(\sum_j\lambda_j g_j c_j^k=0\), \(k=0,1,2\), isolate each pooled strict-tap defect sum if the predecessor clocks occupy at most three distinct labels. Therefore a predecessor label occurring only once cannot receive a nonzero tap, since its defect is nonzero. With at most four physical predecessors, there are consequently at most two labels with any nonzero strict taps. If at most one of these is different from \(a\), the polynomial \((a-X)\prod_{\ell\ne a}(X-\ell)^2\) has degree at most three and a strictly positive integral on \([0,a]\), but zero read at every contributing clock and at the diagonal, contradicting the actual pure moment. If two different labels contribute away from \(a\), they consume all four predecessors, two each, so no predecessor at \(a\) contributes. The pure moment rule is exact through degree four on those two nodes and the diagonal \(a\) with weight \(\gamma\).

For such a three-node rule let \(Q_2(t)\) be the monic hull of the other two nodes scaled by \(a\). Testing \((1-t)Q_2\) and \(t(1-t)Q_2\) makes \(Q_2\) orthogonal to \(1,t\) for weight \(1-t\) on \([0,1]\). The two-by-two moment solve gives \(Q_2=t^2-\tfrac45t+\tfrac1{10}\), \(Q_2(1)=3/10\), \(\int_0^1 Q_2^2=1/100\). Testing its square gives \(\gamma=a/9\), contrary to \(\gamma=w_a/2\): the five exact node roles below check \(9w_a-2a\ne0\). This also handles the case where the clean Gaussian clock occurs among dirty predecessors: if it contributes as a repeated effective label, at most one other label can contribute in this branch.

### Four distinct predecessors: actual head versus pure clean taps

The sole residual early placement has four distinct dirty predecessors and the clean row is the literal fifth in the orientation considered. Normalize to diagonal one. The first three clocks are \(1,y=1+u,z\), with \(u\ne0\), \(z=3-u\) for the actual no-mutual-tap STAR, or \(z=1+2u\) for the actual AP. Use the established first-three signed head comparison: \([L,M]\mathbf1=0\), \((X-I)g=\kappa(L-I)g\), \(\kappa=1+2u-u^2\ne0\). Its forward proof uses \(F_3=ME_1\) detected on the distinct first two; its reflected proof uses \(D_1M=\operatorname{Ann}E_6\) detected on the distinct first two active reverse rows. The relevant premise for \(\kappa\ne0\) is true defect support at more than one label (equivalently \(K\) support on the reflected side), not a nonquadratic fit or Gauss endpoint. In the actual AP case \(H=-2+u+4u^2-u^3\ne0\) from the true head tap comparison. The defect numerators of the three actual rows can be taken as
\[
 (G_1,G_2,G_3)=(1,\kappa,\kappa)\quad\text{(STAR)},\qquad
 (H,\kappa H,-\kappa D_3)\quad\text{(AP)},\qquad D_3=4u^3-12u^2+3u+2 .
\]
These are a common nonzero scaling of the true reads in each case, with no guarded fourth-defect parametrization.

Put \(v=a/\gamma=2a/w_a\), let \(w\) be the fourth normalized clock, and put
\[
 T=(X-1)(X-y)(X-z),\qquad \Phi(p)=Jp(v)-p(v),\qquad F_3=\Phi(T),\quad F_4=\Phi(XT).
\]
The strict taps \(\lambda_j\) into the four predecessors satisfy \(\lambda(p)=\Phi(p)\) for \(\deg p\le4\). In particular \(F_4=wF_3\) from their vanishing nodal hull. The full degree-two graph pair \(F_3,F_4\) has no common root at any actual clean node, so \(F_3\ne0\) at any physical frame. The three defect marks say the four coordinates \(\lambda_j g_j\) lie in the Vandermonde cofactor line on the distinct predecessor clocks. Let \(Q_i=T/(X-x_i)\) for \(x_i=1,y,z\). Because \((X-w)Q_i\) vanishes on the other three predecessors, \(g_i\Phi((X-w)Q_i)\) has the same value for all three old \(i\). Multiplying by the paid \(F_3\) yields
\[
         G_1 A_1-G_2 A_2=0,\qquad G_1 A_1-G_3 A_3=0,\qquad
         A_i=F_3\Phi(X Q_i)-F_4\Phi(Q_i).
\]
The cofactor implication does not require dividing by a strict tap or by the fourth defect. These are exact necessary comparisons at literal first clean, and no unknown clean or fourth clock has been reduced.

Both graph degrees in \(u\) are at most two. For \(A_1\) the cap is four. For \(i=2,3\), the top \(u\)-coefficient of \(Q_i\) is a scalar multiple of \(X-1\), while the top \(u^2\)-coefficient of \(T\) is another scalar multiple of \(X-1\). Hence the apparent degree-three terms of \(A_i\) cancel before any specialization; their cap is two. The resulting crossed polynomials therefore have cap four in STAR and seven in AP. In AP both are exactly divisible by \(u\) before specialization, since at \(u=0\) the \(Q_i\)'s all agree and the three head numerators agree. Divide only this paid monic factor, leaving cap six.

### Exact receipt and scope

At the prime 211 the shifted quintic has the simple split nodes \(55,82,106,130,157\) with unit leader. Their Gauss weights are the exact integrals of the cardinals, using only unit differences and integral denominators through five. Thus those specialized coefficients live at the corresponding split \(211\)-adic place. The five endpoint inequalities \(9w_a-2a\ne0\) hold there. For every actual clean Gauss node and both chronological head types, the two graph degrees are exactly \(2,2\) in the residue, and the retained crossed degrees are \(4,4\) or \(6,6\), matching the proved characteristic-zero caps. Each pair is coprime there. These padded resultant units prove the exact contradictions in the fixed coefficient field; neither the real \(u\) nor the unknown fourth clock is evaluated at a residue value. This excludes occurrences among the first five in either orientation, giving physical rows 6–10 in the original tableau.


Run `python -B ai-generated/research/sdirk10-five-gauss-width15.py --seven-weighted-dirty-one-clean-head` from the repository root. The independent replay exits zero with assertions, no stderr, and stdout SHA-256 `02b3395522a2d14af626718cf9f56a161cb1cb78bee9c673a0768d6f96a5b2e3`.


## Seven weighted dirty labels: a central clean stage cannot split exactly one pair

**Result.** In the real strict order-ten width-fifteen seven-weighted-dirty census, suppose there is one clean physical stage, in row 8. The fourteen dirty stages are seven pairs at distinct numerical labels, each with two unequal nonzero actual quadratic defects. A pair is split if one of its rows precedes the clean stage and one follows it. Then **at least three pairs split**. The clean Gaussian clock can be separate or equal to one of the dirty labels. The older general unique-zero theorem supplies row 8 regardless of the dirty clock count, but this proof needs only the literal central position. It does not address the all-dirty exceptional triple or exclude all widths 15 or 16.

### Three necessary pure equations, independent of the dirty values

Fix the clean abscissa \(a\), its Gauss mass \(w\), and \(\gamma=w/2\) from the actual grade-four clean pulse. Normalize to diagonal one and write \(X=c/\gamma\) for the forward normalized clock, \(\lambda=1/\gamma=2/w\), \(t=a/\gamma\), and \(X^-=\lambda-X\) for the actual reflected clock. These are the true reverse normalized quantities by the all-weighted reflection lemma; alternatively the pure reverse clean moments and chronological head identities are already paid in the tracked sole-clean-head proof without invoking full ordinary reflection. The same real Gauss weight occurs at \(1-a\). In each orientation the literal first three stages are dirty, have three distinct clocks, and have one of the two chronological head types
\[
                (1,1+u,3-u)\quad\hbox{or}\quad(1,1+u,1+2u)
\]
with the orientation's own gap \(u\). These statuses are about actual first rows, not a numerical sort; no tap equality or defect division is used below.

The number of split pairs is odd, because there are seven dirty rows on either side. If exactly one pair splits, each side has three complete pairs and one row from the split pair. Thus there are exactly four distinct dirty predecessor labels in either orientation, and their union consists of seven labels. For one orientation let \(t'\) be its clean clock, let \(T(X)\) be the monic cubic hull of its first three clocks, and put
\[
 \Phi_{t'}(h)=\int_0^{t'}h(X)\,dX-h(t'),\qquad
 F=\Phi_{t'}(T),\qquad W=\Phi_{t'}(XT).
\]
The pure clean strict read through degree four is \(\Phi_{t'}\), including the actual diagonal subtraction. If \(z\) is the fourth distinct predecessor clock, \((X-z)T\) vanishes at every predecessor row, including all repeats. Therefore \(W=zF\). Both \(F,W\) have degree at most two in the gap, since the first head clock is constant and the other two affine. They are coprime with full cap at every fixed clean Gauss node, in both head types. This is the existing graph unit check; the new replay also checks it at its own split prime. Hence the actual \(F\ne0\).

In physical forward coordinates write the four forward labels as numerator/denominator pairs \(A_i=(n_i,e_i)\), \(i=0,1,2,3\): the three literal head clocks over \(1\), then \((W,F)\). Write the four reversed labels similarly, but use \((n,e)\mapsto(\lambda e-n,e)\) to return each to physical forward coordinates, giving \(B_j=(m_j,f_j)\). Denote the backward gap by \(v\) and the forward one by \(u\). For the unique shared label role \((i,j)\) necessity gives \(E=n_if_j-m_je_i=0\). The role \((0,0)\) would give \(\lambda=2\), impossible since \(0<w<1\) (or check its unit there). Removing only its duplicate forward factor, form the polynomial
\[
 H(X)=\prod_{k\ne i}(e_k X-n_k)\prod_{\ell=0}^3(f_\ell X-m_\ell).
\]
On a physical candidate \(H\) is a nonzero scalar multiple of the union hull; no quotient by a physical clock difference was taken. Since \(H\) vanishes at all fourteen dirty rows, exact original quadrature through degree nine gives two further necessary equations:
\[
              M_k=\int_0^\lambda X^k H(X)\,dX-2t^k H(t)=0,\qquad k=0,1.
\]
The coefficient \(2\) is \(\lambda w\), not a normalized individual tap. The formula remains valid if \(t\) itself is a dirty label, in which case \(H(t)=0\). In particular these are pure quadrature equations; no assumption on the two signs within a pair, dirty-defect interpolation, or a mixed forward–adjoint product is needed.

### Projective retention with only fixed coefficient data

Put \(d=(0,1,1,2)\). The exact bidegree cap in \((u,v)\) is \((d_i,d_j)\) for \(E\) and \((4-d_i,4)\) for each \(M_k\): each factor for an old clock has gap degree at most its entry of \(d\), and the cleared fourth label has cap two. Integration in \(X\) adds no gap power. Bihomogenize each equation to its indicated cap in \(\mathbb P^1_u\times\mathbb P^1_v\). No top degree has to survive at any actual \(u,v\).

At \(p=10079\) the shifted quintic \(252X^5-630X^4+560X^3-210X^2+30X-1\) has unit leader and simple split roots \((613,2326,5040,7754,9467)\). The five mass values are integrals of their cardinal polynomials, using only Gauss differences and small integer denominators, and are units in the replay. Thus all fixed coefficients of \(E,M_0,M_1\) are integral locally at this place for every choice of \(a\). The coprimality of the auxiliary \(F,W\) check lifts by their full degree-two caps. No unknown gap, fourth clock, or tableau coefficient was assumed integral.

In each of the 300 nontrivial cases (five nodes, four ordered head-type pairs, fifteen shared-label roles), the replay cuts all four projective residue charts:
* At finite \(u,v\), the three pairwise Sylvester resultants in \(v\) have gcd 1 as polynomials in \(u\). Their degrees are the degrees of the polynomials over the residue polynomial ring before evaluating \(u\); each pair has at least one polynomial of positive \(v\)-degree. A simultaneous finite root forces every such determinant to vanish even if the leading terms drop at that \(u\).
* For \(u=\infty\) or \(v=\infty\) separately, the proper top-coefficient polynomials in the other variable have gcd 1. The top coefficients are taken at the exact proved caps, not at opportunistically smaller residue degrees. At the double infinity the vector of top bidegree coefficients is nonzero.

If a characteristic-zero point of the equations existed, the same polynomial system with its algebraic Gauss coefficients would have an algebraic point: a solution over any extension makes the ideal proper, and over the algebraic closure a proper affine ideal has a point. Choose a finite extension containing its coordinates and extend the place over \(p\). Scale independently each homogeneous pair of gap coordinates so at least one coordinate is a unit and both are integral. Its reduction is a point of the same bihomogeneous equations in one of the four residue charts over a residue extension. All four were excluded as polynomial cuts, not just on \(\mathbb F_p\)-rational roots. Thus there is no characteristic-zero solution. With the odd split count, the remaining central incidences are \(3,5,7\).

### Exact replay and boundary

Run the [shared checker](sdirk10-five-gauss-width15.py) with `--seven-weighted-dirty-central-one-split` and assertions enabled. The independent replay exited zero with empty stderr and matched the expected 173-byte output (SHA-256 `b63a81e4a95f5d8da0e3802f475a56fc7fc44ae64ec2ee0b318ac34e9443f167`). The four ordered old/graph position counts are \((160,60,60,20)\). The default and previous sole-clean-head outputs are unchanged.


## Seven dirty pairs: the two literal first-four clock sets differ

**Result.** In the real strict order-ten width-fifteen seven-weighted-dirty census with one clean stage, the numerical sets of the first four physical stages and the last four physical stages are different. These sets are taken in the same original clock coordinate, not after reflecting one of them. The first three sets also differ. This permits repeated fourth clocks, a clean clock shared with a dirty pair, and all remaining split counts. The all-dirty exceptional triple and the unrestricted real stage interval 15–17 are untouched.

Use the already tracked central singleton theorem for physical clean row eight; only the fact that the two literal first-four banks are dirty is needed. The clean clock \(a\) has Gauss weight \(w_a\), common diagonal \(\gamma=w_a/2\), and the seven dirty pairs have actual products equal to one nonzero constant times \(r(t)=\prod_{b\ne a}(t-b)\), where \(b\) runs over the other four Gauss nodes. All individual weights are nonzero. Normalize \(X=c/\gamma\), \(\lambda=1/\gamma\); the literal reverse clock is \(X^-=\lambda-X\). The genuine reflected quadratic defect has one nonzero common scale relative to the original defect on unreversed coordinates: \(qA=q(I-C)\) gives \(qM=q(I-C)^2-2q(I-C)A\), so its weighted normalized defect is \(-qM/2\), and \(qM\) and \(qG\) span the same nonzero grade-seven annihilator. Equivalently apply the all-weighted actual reflection theorem for the two standard end heads. Thus, if a forward and a reverse stage share an original normalized clock \(x\), they are the two actual members of a dirty pair, and their respective diagonal-one defects satisfy
\[
                     g_+(x)g_-(\lambda-x)=\sigma r(\gamma x)
\]
with **one common nonzero \(\sigma\)** for every matched pair. No equality of forward and reflected defect scales is assumed.

### Two fixed spacings, followed by a true fourth primitive if needed

The actual first-three head clocks in either orientation are distinct. They are \(1,1+u,3-u\) in the literal STAR alternative and \(1,1+u,1+2u\) in the actual AP alternative, with a separate gap in the reverse chronology. Use the genuine head formulas for the quadratic interpolant \(U\) of the three actual normalized defects. In the local normalized variable,
\[
 h(x)=1+(x-1)/\kappa,\qquad d(x)=\tfrac23(x+h(x)),\qquad
 m=(J-I)U,\qquad B=h-1-U_1-U_2d
\]
where \(\kappa=1+2u-u^2\), \(U=U_0+U_1x+U_2x^2\), and \(J\) integrates from zero. The identities \(Lg=hg\), \(Lx=x^2/2+g\) and \(Lx^2=x^3/3+dg\) are the actual first-three commutator formulas extended on the true grade-three flag. The actual strict advance of \(f=g-U(x)\) is consequently \(Nf=Bg-m\), where \(N=L-I\). On the literal fourth row its three earlier reads vanish, giving exactly
\[
                        B(x_4)g_4=m(x_4).
\]
We do not divide by this \(B\), a fourth defect, a dirty pair product, or a putative matched-clock difference.

If the first-three sets are equal they have at least two matches. If the first-four sets are equal, either both fourth clocks repeat and the first-three sets are equal, or both sets have size four and again the first-three sets have at least two matches. Choose any two distinct shared old labels. Write one orientation's three labels as \(A_i+B_i u\) and the other as \(C_j+D_j v\) before reflecting. The two matching roles \((i,j),(k,\ell)\) give
\[
 B_i u+D_j v=\lambda-A_i-C_j,\qquad
 B_k u+D_\ell v=\lambda-A_k-C_\ell .
\]
There are \(\binom32^2\,2=18\) such roles for each of the four ordered head types. A coefficient-singular pair is rejected by an inconsistent augmented row over the fixed coefficient place below, with the ordinary zero-row case included. Every other pair fixes \(u,v\) by a two-by-two determinant with integer entries.

For two matched original clocks \(x_s\), put \(P_s=g_+(x_s)g_-(\lambda-x_s)\), \(r_s=r(\gamma x_s)\). Necessarily \(P_1r_0-P_0r_1=0\). In the exact all-three AP/AP matches (index pairs \(i+j=k+\ell=2\)) the unique gaps are \(u=v=(\lambda-2)/2\), so the unmatched old indices supply the third actual pair comparison as well. Every other retained two-match role has only two shared old labels: the calculated residue labels are distinct in each end and have intersection exactly two, so no further equality can hold in characteristic zero.

If the common old labels number exactly two but the full first-four sets were equal, each fourth would have to match the remaining old label of the other bank. For the forward fourth \(z\) and its actual reverse old mate, use the true fourth primitive and the same paired-product coefficient \(\sigma\). Eliminating \(\sigma\) without division gives
\[
 m_+(z)g_-(\lambda-z)r_0-B_+(z)P_0\,r(\gamma z)=0 .
\]
The analogous reverse fourth equation uses \(x^-\) in \(m_-,B_-\) and the physical forward clock in \(r\). Both equations hold even at an unpivoted \(B=0\). Thus every alleged match, including either repeat status of the actual fourth, has a necessary scalar test.

### Fixed coefficient cut and shared replay

At the split prime 10079 with five simple nodes \((613,2326,5040,7754,9467)\), all coefficient denominators are units: the Gauss cardinal weights pay \(\gamma\), the nonsingular spacing determinants are small integers, and the actual-head \(\kappa,H\) divisors used by the shared evaluator are checked in the corresponding fixed residue frame. All nonzero tests therefore lift as nonzero coefficients to the exact Gauss field. No free unknown is specialized. The equality check on each old triple uses literal normalized denominators; the common-clock factor and the two actual fourth rows are disjoint from the first-three test.

The 360 exact cases have 95 incompatible linear spacings, 15 full old matches rejected by an old product comparison, 240 rejected by the two shared old products, and 10 rejected by one of the two true fourth products. The four products of nonzero residue cuts per node, in those categories, are:
\[
 (173,8849,8981,1),\ (1633,8596,7168,1),\ (2979,5039,1531,7346),\
 (1633,1483,7168,1),\ (173,1230,8981,1).
\]
The ten fourth-product comparisons occur at the central clean node. The first-three statement and the fourth-set statement are both covered. For example, when exactly three pairs split, at least one of the two literal first-three banks contains a member of a complete same-side pair; otherwise both banks would use the same three split labels. No stronger split-count exclusion is made.

Run the [shared checker](sdirk10-five-gauss-width15.py) with `--seven-weighted-dirty-paired-head-mismatch` and assertions enabled. Independent exact replay exited zero with empty stderr and matched the expected output (SHA-256 `483a43f4ce52842bfa84081b82b8f42c54e4ed00466e62f678c4c8ddcc83c8c2`). This is a written proof with an exact replay, not a Lean stage theorem.


## The seven-weighted-dirty sole-clean census is impossible at strict SDIRK10 width fifteen

**Result.** A real strict fifteen-stage SDIRK tableau of ordinary rooted order at least ten with exactly seven weighted dirty numerical labels cannot have an exceptional fibre containing a clean physical stage. In that limb of the signed census the fourteen dirty stages are seven unequal-defect pairs and the clean stage is unique. We exclude the limb for all actual chronological head types, all split counts, and also when the clean clock is one of the dirty labels. The separate **all-dirty exceptional triple** is not excluded. No new unrestricted width bound or Lean certificate is claimed.

### Genuine scalar data used in every case

Use the already tracked seven-label signed census and the general central-singleton theorem. The clean stage is physical eight, at shifted five-point Gauss node \(a\) of weight \(w_a\), with common diagonal \(\gamma=w_a/2\). All individual weights are nonzero. In the forward diagonal-one coordinate \(X=c/\gamma\) write \(\lambda=1/\gamma\); the opposite actual clock is \(\lambda-X\). Let \(\mathcal G\) be the four retained Gauss nodes in \(X\), with their original weights, and \(r\) their monic hull. Define \(\mu^\circ(f)=\sum_{\alpha\in\mathcal G}w_\alpha f(\alpha)\). Every dirty pair has product \(\rho r(X)\) and sum \(S(X)\) with \(\rho\ne0,\deg S\le2\), using original **doubled diagonal-one** defects. These come from the signed census; no retained Gauss node is a dirty label. The actual normalized weighted adjoint is valid by the all-weighted reflection theorem. Its doubled defect in unreversed stage coordinates is the original doubled defect divided by one nonzero \(\tau\): the original \(qM=q(I-C)^2-2q(I-C)A\) makes the adjoint weighted defect a nonzero common multiple of \(qG\) in the one-dimensional grade-seven annihilator. Thus for a true cross-head matched clock, the two independently normalized defects have product \((\rho/\tau)r\). Do not equate the two normalizations.

The first three actual dirty clocks in each orientation are distinct and literal STAR \(1,1+u,3-u\), or literal AP \(1,1+u,1+2u\). Put \(k=1+2u-u^2\), \(H=-2+u+4u^2-u^3\), \(D_3=4u^3-12u^2+3u+2\). The true doubled-defect interpolant in the local variable is \(U=U_n/H_0\), with
\[
 U_*=-2+4X-X^2,\qquad
 (H_0,U_n)=(1,U_*)\ {\rm STAR},\quad
 (H,HU_*+2(3u-2)(X-1)(X-1-u))\ {\rm AP}.
\]
The numerator reads are \((1,k,k)\) and \((H,kH,-kD_3)\). All local divisors used here are nonzero on the actual head.

Let \(V=N/D\) be the quadratic interpolation of \(r_\pm\) divided by the true locally normalized doubled defect at that orientation's three old clocks; \(r_+(X)=r(X)\), \(r_-(X)=r(\lambda-X)\) in the respective local variables. There is a small polynomial provider with no variable divisions after the following exact cancellations:
* STAR: \(Q_k=X^2-4X+k+2\), divide \(r_\pm=Q_k W+R\) monically, and take \(D=k,\ N=R+[r_\pm(1)+W(1)]Q_k\). At the moving roots the value is \(r_\pm/k\); at \(1\) it is \(r_\pm(1)\), because \(Q_k(1)=k-1\). The coefficient cap in the gap for \(N\) is two: written as \(r_\pm+[r_\pm(1)+W(1)-W(X)]Q_k\), the difference \(W(1)-W(X)\) is independent of \(k\).
* AP: denote \(x_j=1+ju\), \(Q_{ij}=(X-x_i)(X-x_j)\). Take \(D=2kD_3\) and
\[
 N=\frac{kD_3\,r_\pm(1)Q_{12}-2D_3\,r_\pm(x_1)Q_{02}-H\,r_\pm(x_2)Q_{01}}{u^2}.
\]
Literal Lagrange interpolation proves this gauge. The numerator's constant and linear coefficients in \(u\) vanish identically: \(kD_3=2+7u+O(u^2)\), \(-2D_3=-4-6u+O(u^2)\), \(-H=2-u+O(u^2)\); also \(r_\pm(1+ju)=r_0+jr_1u+O(u^2)\), and the linear clock-hull coefficients are \(-3(X-1),-2(X-1),-(X-1)\). Thus the monic \(u^2\) division is exact over the coefficient field; \(N\) has gap cap six. No inference from a residue root of a head divisor is used.

Write all forward and opposite fitted functions thereafter in the same physical \(X\) coordinate. The genuine quadratic sum, on its three old labels per end, gives the polynomial identity
\[
      S=U_++\rho V_+ =\tau U_-+(\rho/\tau)V_-.
\]
The true literal fourth also obeys \(B(X)G_4=(J-I)U(X)\) in its local coordinates, with \(G_4\) the actual doubled defect, \(J\) the integral from zero, \(h=1+(X-1)/k,\ d=2(X+h)/3,\ B=h-1-U_1/2-U_2d/2\). This is the strictly lower part of the genuine \(g-U(X)/2\) advance; all three previous inputs vanish. No fourth tap or a possibly zero \(B\) is divided.

### The incidence of the two literal triples

**Three matches** are already impossible by the tracked paired first-four mismatch's first-three statement (including both repeated fourths). Use its existing coefficient test, not its fourth-stage conclusion, in the next case.

**Two matches.** The existing paired-head check fixes the two gaps by two genuine affine equalities; singular spacings are rejected by the augmented rows. Testing just the product relation on the two shared old clocks leaves ten exact rational frames, all at \(a=1/2\). The common matcher now has an optional collector solely for these roles, before its previous fourth cross; every historical mode is unchanged. Let \(D_4\) be the hull of the four known distinct dirty labels in one retained frame. The missing three labels have a monic cubic hull \(K_3\). The three exact quadrature equations \(\mu^\circ(X^j D_4K_3)=0,\ j=0,1,2\), determine its three lower coefficients; the exact rational determinant is nonzero in every frame. They test actual total degree seven through nine even if one dirty label equals the clean clock.

Either shared old pair pays \(b=\rho/\tau\) by its actual product divided by \(r\) at that known label. On a forward-known label with doubled defect \(G\), the genuine sum value is \(G+\tau b r/G\); on an opposite-known label with local defect \(G\), it is \(b r/G+\tau G\). Interpolate the four sums as \(S_0+\tau S_1\), each term cubic by ordinary interpolation. Its cubic coefficient must vanish; the coefficient from \(S_1\) is an exact nonzero pivot in all ten frames, fixing \(\tau\), and then \(S,\rho=\tau b\). The two shared labels already use both actual dirty copies, so neither can be the next forward fourth. The two other old labels give an actual mate whose genuine fourth row comparison is nonzero. A new fourth at a root of \(K_3\) also fails: substitute the true fourth identity homogeneously into \(G_4^2-SG_4+\rho r=0\) and take the exact rational gcd with \(K_3\). It is one in all ten frames. There is no recovery by dividing \(B\).

**One match.** Each of eight initial/moving shared-label roles determines one head gap as an affine function of the other, \(z\); \((0,0)\) is impossible because the physical end labels differ. Let \(D_5\) be the hull of the five actual different old labels, omitting only the already matched duplicate. The missing two labels have a monic quadratic hull. Mark its product with \(D_5\) by \(1,X,X^2\) in the deleted-clean quadrature. A necessary equation is the Hankel determinant
\[
        Q(z)=\det(m_{i+j})_{0\le i,j\le2}=0,\qquad
                  m_j=\mu^\circ(X^jD_5).
\]
The characteristic-zero cap is six if the shared role is initial on either side (only two affine factors vary), and nine otherwise (each end's moving factors vary, but one duplicate factor was omitted, leaving at most three). There are four lower-cap centered roles: a shared initial clock matches the opposite AP third. The fixed other old clocks then make \(D_5\), in centered \(Y=2c-1\), a scalar multiple of \((Y^2-E^2)Y(Y^2+A(z)Y+t(z))\), \(E=161/225\). Under the even deleted-center measure the even-parity Hankel entries are proportional to \(A(z)\), of gap degree zero for the variable STAR head or one for variable AP, while odd-parity entries have degree at most two through \(t(z)\). Each determinant term uses at most two odd-parity entries. The exact caps become four and five, respectively. The fixed affine coordinate change of the Hankel matrix does not affect gap degrees.

One old pair with physical label \(s\) and product \(p_0\) of the two **numerators** of its local defects pays \(b=\rho/\tau=p_0/[H_+H_-r(s)]\). The true sum identity becomes \(U_+-b V_-=\tau(U_--b V_+)\). Without any variable division, its necessary polynomial wedge is the dependence of the coefficient rows of
\[
        r(s)H_-D_- U_{n,+}-p_0 N_-,\qquad
        r(s)H_+D_+ U_{n,-}-p_0 N_+.
\]
At the split prime 10079, all 160 \(Q\)'s have the indicated full caps, and each is coprime to the three wedge minors jointly. The full caps and unit leading coefficients make any characteristic-zero root \(z\) integral at an extension of the matching Gauss place. Its true polynomial comparisons would reduce jointly to a root in a residue extension, impossible. No deflation or reduction of an unguarded denominator is used.

### Disjoint triples: one common projection

Six distinct literal old labels have hull \(D_6\), and \(s\) is the seventh dirty label. The three exact moments of the complete hull give \(m_{j+1}=s m_j,\ j=0,1,2,\ m_j=\mu^\circ(X^jD_6)\). Use the three pairwise minors \(F_0=m_0m_2-m_1^2,\ F_1=m_0m_3-m_1m_2,\ F_2=m_1m_3-m_2^2\). In the oriented gaps \(u,v\), \(D_6\) has bidegree at most \((2,2)\) (two moving factors on each side), so each \(F_i\) has bidegree at most \((4,4)\).

Let \(C_0,\ldots,C_3\) be the signed cofactors of the three coefficient rows of \((U_{n,+},N_+,-U_{n,-},-N_-)\). The genuine sum identity gives kernel vector \((1/H_+,\rho/D_+,\tau/H_-,\rho/(\tau D_-))\). Thus
\[
              E_*=H_+D_+C_0C_1-H_-D_-C_2C_3=0.
\]
This is necessary even if the matrix drops rank, when all its cofactors vanish. The exact cap is eighteen in each variable: the AP caps for \((H,D,U_n,N)\) are \((3,5,3,6)\), the STAR ones at most \((0,2,0,2)\); in each summand one side has cap at most \(3+5+3+6=17\) and the other at most \(2(3+6)=18\). No cofactor or fourth equation is pivoted.

In the chosen residue field take the three pairwise pure resultants in \(v\) using the exact degree-four pads, and the three pure/scale resultants using pads four and eighteen. The latter are computed from the smaller visible residue degree of \(E_*\), restoring exactly the extra power of the pure leading coefficient in \(v\). This equals the padded determinant at the coefficient place, up to an immaterial unit sign: each phantom missing degree is one extra homogeneous root at infinity of the second binary form. Thus there is no false leading-degree assumption even when the scale degree drops. Each pure resultant has full cap \(4\cdot4+4\cdot4=32\) in \(u\) at the place. Any physical common finite root makes these padded characteristic-zero resultants zero. The full pure leader makes the forward gap integral locally; no independent reduction of the backward gap or seventh clock is required.

At 13 roles the joint residue gcd is one: four noncentral STAR/STAR, all five STAR/AP, four noncentral AP/AP. AP/STAR is their actual reflection, with Gauss node \(1-a\). The remaining two centered symmetric-head types are treated as follows.

**Centered AP/AP exception.** In \(Y=2c-1\), write \(E=161/225,\ d=2\gamma,\ A=2E-3du,\ t=E^2-3Edu+2d^2u^2\). Form the explicit monic quartic \(T\) from
\[
 m_2(t^2-5/21)+m_4(2t-A^2+10/9),\quad
 m_2=\mu^\circ[(Y^2-E^2)Y^2],\quad m_4=\mu^\circ[(Y^2-E^2)Y^4].
\]
Its squarefreeness is checked over the rationals. If formally \(v=u\), the two moving hulls in \(Y\) are \(Y^2+AY+t\) and \(Y^2-AY+t\); at each root of \(T\), the even product reduced modulo \(r_Y=Y^4-(10/9)Y^2+5/21\) makes all three moments of the complete hull vanish with missing center label \(Y=0\). This holds over the algebraic closure by the same exact moment identity. So every root of \(T\) gives \(F_i(u,u)=0\); hence the squarefree \(T\) divides all three characteristic-zero pure resultants exactly. Deflate them by that exact quartic, not by a modular ghost. Their degree-28 residue quotients and the padded pure/scale cuts have gcd one. Therefore an actual candidate must have \(T(u)=0\).

For an actual root of \(T\) with \(v\ne u\), the three polynomial quotients \([F_i(u,v)-F_i(u,u)]/(v-u)\) must vanish. Each has \(v\)-cap three; all paired padded resultants are units in the whole residue quotient by \(T\), and the caps are attained there. This excludes the nondiagonal branch without reducing a possibly nonintegral \(v\). On the literal diagonal, the even reduced product is nonzero (no old dirty label is retained Gauss). The moments marked by \(1,Y^2\) force the missing label to be the center, since the \(2\times2\) even moment matrix has determinant \(m_0m_4-m_2^2\ne0\), \(m_0=\mu^\circ(Y^2-E^2)\). This is also the exact source of the quartic just used.

At each of the three old forward labels \(y_i=-E+i d u\) the local doubled defects are \(G_i=1,k,-kD_3/H\). The opposite old labels are their mirrors with the same local defects. If \(\tau\ne1\), the odd part of \(S\) would pay
\[
      G_i^2 - (\rho/\tau) r_Y(y_i)=\ell\,G_i y_i
\]
for a common \(\ell\). The determinant of these three coefficient rows is a unit over the full rational \(T\) quotient. Thus \(\tau=1\) and \(S\) is even. The three equations \(G_i^2+\rho r_Y(y_i)=G_i(S_0+S_2 y_i^2)\) have a unit coefficient determinant over the same quotient and determine the genuine \(S,\rho\). Every one of the six old labels has a known actual doubled defect \(G_i\) on one physical end, so a fourth at that label pays the true mate equation \(B\,\rho r_Y-(J-I)U\,G_i=0\), which is a rational-algebra unit on all six roles. At the one other label \(Y=0\), the homogeneous fourth equation in \(S,\rho\) is a unit there too. The entire centered AP/AP exception is excluded. Neither \(K,D_3,H\) nor the two exact linear-system determinants are inverted without a unit check.

**Centered STAR/STAR exception.** Put \(A=194/225\). The two moving hulls are \(Y^2+AY+t_L,\ Y^2-AY+t_R\). Their product reduces to the nonzero quadratic coefficient vector
\[
 (p_0,p_1,p_2)=(t_Lt_R-5/21,\ A(t_R-t_L),\ t_L+t_R-A^2+10/9).
\]
The three genuine moments with missing label \(\xi\) give the symmetric pencil
\[
 \begin{pmatrix}-\xi m_0&m_2&-\xi m_2\\m_2&-\xi m_2&m_4\\-\xi m_2&m_4&-\xi m_4\end{pmatrix}p=0 .
\]
Its determinant is \(-\xi(m_0m_4-m_2^2)(\xi^2m_2-m_4)\). At nonzero \(\xi\) the kernel is the line \((0,\xi,1)\); requiring the displayed \(p\) shape gives a real quadratic in \(p_2\) with strictly negative exact discriminant, checked over \(\mathbb Q\). Thus \(\xi=0\), \(t_L=t_R=t\), and \(t\) solves \(m_2(t^2-5/21)+m_4(2t-A^2+10/9)=0\). With \(k=(t-1+8\gamma)/(4\gamma^2)-2\) and \(r_0+r_1Y=r_Y\bmod(Y^2+AY+t)\), the odd-part compatibility if \(\tau\ne1\) forces \(r_0-k^2r_Y(-E)-k r_1 E=0\); it is exactly coprime to the quadratic. At \(\tau=1\) the true even sum is obtained by \(D=k r_Y(-E)-r_0+r_1(t+E^2)/A,\ \rho=(k^2-k)/D,\ S_2=-\rho r_1/(Ak),\ S_0=k+\rho r_0/k+tS_2\), with paid units. The same paired fourth primitive on the six actual old labels, plus its homogeneous midpoint version, gives exact units. Thus this centered chart is also excluded.

### Shared replay, strict parity, and scope

The single added mode is --seven-weighted-dirty-sole-clean-close. It reuses the already tracked general paired-head matcher by one optional collector (default use unchanged), the exact centered STAR check, the shared AP/STAR interpolation and moment projections, the two old-match rational cubic and centered AP/AP rational quartic exits. No standalone historical calculator is added. The exact seven-label incidence coverage is 3 matches (tracked prior rule), 2 matches (ten rational frames), 1 match (160 caps with counts \(2,2,76,80\) at degrees \(4,5,6,9\)), and 0 matches (14 split-place padded tests plus the rational diagonal and STAR exits). The 14 padded tests have product 5558 of first pure leaders after the one exact centered deflation.

Run the [shared checker](sdirk10-five-gauss-width15.py) with `--seven-weighted-dirty-sole-clean-close` and assertions enabled. Independent exact replay exited zero with empty stderr and matched the expected 831-byte output (SHA-256 `126c5f9d59e77b348e2e9c9b6cafbc7fe30eebfb22cf33c1d282190414ae0c52`). The paired first-four and central one-pair outputs matched their earlier bytes. The all-dirty exceptional triple remains open.


## All-dirty seven-label triple: a weighted complete intersection and paid end restrictions

**Scope.** Real strict fifteen-stage SDIRK of ordinary rooted order at least ten, in the seven-weighted-dirty all-dirty exceptional-triple limb. Its six ordinary dirty labels are two-stage fibres, and its one exceptional Gaussian label \(a\) is a three-stage fibre, all with individually nonzero weights and true nonzero quadratic defects. These are structural restrictions and an exact feasibility reduction, not an exclusion of this whole limb or a change to 15–17.

The scalar moment data are described by a weighted complete intersection of degrees five and six. The actual support on the triple first appears at grades four, six, and eight. Chronologically the whole triple cannot lie within either end five. If it lies within an end six, its five predecessors in that orientation have four distinct numerical clocks, and the genuine fourth primitive error has nonzero quadratic-in-defect direction.

### The actual fifteen points and the filtered ideal

Use original coordinate \(X=c\), original residual coordinate \(Z=g=Ac-c^2/2\) of weight two, and the already paid signed seven-label pure moments. The true ordinary pair sums and products are \(S(X),P(X)\), \(\deg S\le2\), with \(P\) exactly a nonzero multiple of the quartic Gauss cardinal at \(a\). Put
\[
 R(X,Z)=Z^2-S(X)Z+P(X),\qquad
 D_6(X)=\prod_{\text{six ordinary dirty labels }s}(X-s).
\]
Each ordinary fibre has two unequal nonzero defects, the two actual roots of \(R(s,Z)\). Each of the three true defects at \(a\) is distinct and nonzero. Let \(b\) be the triple's pooled weight, \(\omega\ne0\) its second-defect moment, and \(\Delta=\omega+bP(a)=w_aP(a)\ne0\).

The triple's monic defect cubic is precisely \((Z-h)R(a,Z)-\beta\), with \(\beta\ne0\) and \(h=-\beta b/\Delta\). To verify this, let the elementary symmetric values of its three actual defects be \(s_1,s_2,s_3\), \(s_3\ne0\). Its signed moments through power four are \(b,0,\omega,S(a)\omega,(S(a)^2-P(a))\omega\). The cubic recurrence gives
\[
 h=s_1-S(a)=-s_3 b/\omega,\quad
 s_2=P(a)+hS(a),\quad \beta=s_3-hP(a)=s_3\Delta/\omega\ne0,
\]
including a possibly cancelling triple \(b=0\). In particular \((g_i-h)R(a,g_i)=\beta\) at each of the three literal members.

Thus two polynomials vanishing on all fifteen actual \((c_i,g_i)\) are
\[
 F_1=(X-a)R,\qquad
 F_2=(Z-h)R-\beta D_6(X)/D_6(a).
\]
Their weighted degrees are exactly five and six. Their traces at \(Z=0\) are coprime: \(F_1(X,0)\) is a nonzero multiple of the whole five-Gauss polynomial. At a retained Gauss node \(s\ne a\), \(F_2(s,0)=-\beta D_6(s)/D_6(a)\ne0\) (none of the six ordinary labels is Gaussian). At \(a\) its trace is \(-hP(a)-\beta=-\beta\omega/\Delta\ne0\).

Substitute \(Z=T^2\) over the algebraic closure. If a common nonconstant factor existed, it would restrict at \(T=0\) to a nonzero constant, by the coprime traces (it cannot restrict to zero because neither trace does). The quotient of the degree-five polynomial by that factor would then already have a degree-five restriction, impossible. The curves are therefore coprime. The fifteen distinct actual pairs, all with \(Z\ne0\), give thirty distinct affine intersections. Bézout counts \(5\cdot6=30\) in the projective closure, so every intersection is simple and there are none at infinity. In particular the highest-weight forms are coprime (after \(Z=T^2\) this is the ordinary no-infinity statement).

Consequently the filtered ideal generated by \(F_1,F_2\) has degree-\(j\) dimension of quotient
\[
 \nu_j-\nu_{j-5}-\nu_{j-6}+\nu_{j-11},\qquad
 \nu_j=\#\{X^r Z^s:r+2s\le j\},\quad \nu_{j<0}=0 .
\]
Indeed whenever highest-degree multiples cancel, the coprime top forms give their only syzygy as a multiple of \((F_2^{\rm top},-F_1^{\rm top})\); subtract the same multiple of the exact syzygy and lower the degree. Thus there is no hidden additional graded relation. The formula stabilizes at fifteen. Evaluation on fifteen distinct points is surjective at sufficiently high degree by ordinary polynomial interpolation, so the ideal is exactly their evaluation kernel. The filtered ranks through grade nine are \(1,2,4,6,9,11,13,14,15,15\). They are also the genuine rooted ranks: here \(G\) is invertible, so the genuine \(G E_{j-2}\) fills the saturated zero-model part \(F_j\) in each grade, and the actual clock columns supply the quotient. Induction then identifies the actual \(E_j\) with these polynomial-evaluation spaces through grade nine.

### The supported flag on the triple

Modulo powers of the monic quadratic in \(Z\), a grade-\(j\) polynomial for \(j\le7\) can be written as \(p(X)+Z q(X)+R(X,Z)[c(X)+Z d(X)]\), with degrees at most \(j,j-2,j-4,j-6\) respectively (negative cap means zero). If its actual vector is supported on the triple, \(p\) and \(q\) vanish at the six ordinary labels because both distinct defects occur there. Thus \(q\) vanishes identically; \(p\) is divisible by \(D_6\), and it is zero for \(j<6\). At grades six and seven its triple evaluation is merely a scalar multiple of the triple indicator. That indicator itself is the actual column \((G-hI)R/\beta\), by the true cubic equation, so provides no additional direction at those grades. Therefore the supported dimensions and exact subspaces are
\[
 \begin{array}{c|c}
 0,1,2,3 & 0\\
 4,5 & \langle R\rangle\\
 6,7 & \langle R,GR\rangle\\
 8 & \text{all three triple coordinates}.
 \end{array}
\]
The two displayed middle generators are independent because the residuals are distinct and \(R\ne0\) at each triple stage. In particular no individual triple axis lies in \(E_7\): a nonzero affine polynomial in \(g\) times the nowhere-zero triple \(R\) cannot vanish at two other distinct residuals.

### Exact scalar reconstruction and literal triangular feasibility

The data have a small converse. Fix the discrete Gauss node \(a\). Choose a monic degree-six \(D_6\) with six distinct real non-Gaussian ordinary labels, satisfying the three linear conditions that \((X-a)D_6\) is orthogonal to \(1,X,X^2\) for uniform measure on \([0,1]\). These conditions have rank three on the six lower coefficients: a dependence would make \((X-a)p\) orthogonal to every polynomial of degree at most five for some nonzero \(p\) of degree at most two, contradicting its square test. Integrating the seven ordinary Lagrange cardinals determines the seven pure pools and gives quadrature through degree nine by monic division by \((X-a)D_6\). Choose the scale of the Gaussian \(P\), the three coefficients of \(S\), and \(\beta\ne0\). This is eight scalar coefficients before reality and chronological tests (not a finite-tableau bound). Require actual two distinct nonzero real roots in every ordinary fibre, three in the exceptional fibre, and nonzero ordinary masses. The diagonal is one of the clock labels, because the first physical pair must be \((\gamma,\gamma^2/2)\) with \(\gamma\ne0\).

At an ordinary label its mass and the zero first-defect pool determine its two weights; both are nonzero by the mass and nonzero defects. At \(a\) solve its three weights by \((m_0,m_1,m_2)=(b,0,w_aP(a)-bP(a))\). The cubic recurrence supplies the third and fourth moments stated above. It also gives \(qR=\Delta\) and \(qgR=qg^2R=0\) on the triple. Since the three defect values are distinct nonzero and \(R\ne0\) there, the two-by-three scaled Vandermonde forces each individual \(q_iR_i\ne0\) (otherwise the remaining square minor is invertible); thus all three weights are nonzero as well.

These weights give all weighted-polynomial moments through degree nine, not just the ordinary clock moments. Indeed the first defect pool is zero, and the second pool at each label is \(-b_sP(s)+\Delta\mathbf1_{s=a}\), orthogonal to every mark through degree five by the Gauss cardinal identity and pure quadrature. The third and fourth pools are this second pool times \(S\) and \(S^2-P\), so their marks through degrees three and one vanish. No higher defect power lies within grade nine. Thus the weighted output of every polynomial in \(X,Z\) through weighted degree nine equals the uniform integral of its scalar trace at \(Z=0\).

For an exact physical completion, let \(V_j\) be the evaluation space of the proposed pairs and let \(W_j\) be its kernel of clock-moment tests through degree \(9-j\), using the just-constructed weights. The moment formula and full ranks give
\[
                W_{j+1}=V_{8-j}^{\perp_B},\qquad 0\le j\le8.
\]
Indeed inclusion follows by evaluating the weighted product, and the two dimensions agree by the displayed Hilbert ranks and the nonsingular pure clock moments. Choose one unit-pivot column \(v_i\) at every physical row: zero on preceding rows and one at \(i\), of the smallest grade \(d_i\) permitting that. Choose any scalar model \(\phi_i\) of its polynomial representation. In a fixed physical ordering the necessary and sufficient triangular conditions for a common diagonal \(\gamma\) are the fifteen linear tests
\[
     \left(-J\phi_i(c_1),\ldots,-J\phi_i(c_{i-1}),
                     \gamma-J\phi_i(c_i)\right)
        \in W_{d_i+1}\big|_{\{1,\ldots,i\}},
\]
where \(J\) integrates from zero. These are the same actual pivot tests as in the older singleton feasibility reduction, now in the invariant (5,6) flag.

For sufficiency choose a lift for each row list; the resulting columns \(A v_i\) form a lower triangular matrix with diagonal \(\gamma\), and the input matrix of columns \(v_i\) is lower unit triangular. Their quotient gives actual lower triangular \(A\). The columns with \(d_i\le j\) form a basis of \(V_j\) by prefix pivot ranks. The matrix primitive is therefore \(J\) modulo \(W_{j+1}\); it is independent of the polynomial representative because a zero-evaluation model is orthogonal to all marks through degree \(9-j\), and \(J\) moves to \(J^*\) on those marks. Also \(W_jV_k\subset W_{j+k}\) within the moment budget by the same product formula. Inducting in actual rooted operations proves all rooted outputs through order ten. Since \(W_1=0\), \(A\mathbf1=c\); since \(W_2\) is the line of \(g\), the first actual pair \((\gamma,\gamma^2/2)\) fixes \(Ac-c^2/2=g\), not merely a proportional residual. Necessity follows from the actual rooted flags and primitive moment rule. These tests leave existence open.

### A genuine first/last cut

All fifteen individual weights are nonzero and saturated strict ranks are paid, so the actual reversed weighted adjoint is ordinary order ten by the all-weighted reflection theorem. Its true residual is a common nonzero rescaling of the original under the precise clock reflection \(c\mapsto1-c\); it therefore preserves the exceptional triple and the first-three head tests. In particular if the triple meets a physical endpoint, it meets **both** and \(a=1/2\): the original end clocks are \(\gamma,1-\gamma\), and a Gaussian first or last forces its reflected Gaussian mate to be the same sole Gaussian physical label. No such rule was inferred from mere numerical symmetry.

In one orientation normalize the diagonal to one. Let \(N=L-I\), \(M=XL-LX-L^2\). On the three actual triple rows choose a nonzero row \(\ell\) with \(\ell\mathbf1=\ell g=0\) and zero outside. All three coefficients are nonzero and \(\ell g^2\ne0\) by the distinct residuals. Every \(E_3\) column has affine residual reads on that same clock, so \(\ell N\) annihilates \(E_2\). It is supported strictly before the last of the three triple rows. Moreover \(\ell N\ne0\): otherwise \(\ell M=-\ell\) by the single-clock identity, so \(\ell M E_2=0\), contrary to \(ME_2=GE_2\) containing \(g^2\). If the triple were wholly in the first five, the literal first three distinct clocks imply one copy among first3 and the other two at rows4,5. The true first-four evaluations of \(1,x,x^2,g\) are invertible (three distinct clocks and unequal defects at a repeat). The nonzero row \(\ell N\) could not annihilate them. This excludes the entire first-five placement and, by the true reflection, the last-five placement.

Suppose it is wholly in first6; then its latest is physical6, and the first five have either three or four different clocks. Write \(e=Lx^3-x^4/4\), a true \(F_4=g\mathcal P_2+\langle g^2\rangle\) column. If the first five have only three clocks, \(\ell N\) kills \(x^3\) there by the three paid pure moment marks. Put \(h=x^2-\frac23g\). The genuine low identities \(Lg=H(x)g\), \(Lx^2=x^3/3+\frac23(x+H(x))g\) give
\[
      (X+L)h=4x^3/3,\qquad Mh=-4e/3+2x^2g/3.
\]
Since \(\ell h=\ell Nh=0\), \(\ell M h=-\ell N(X+L)h=0\), so \(\ell e=0\). The distinct triple residuals then force \(e=gP_2(x)\) globally.

The monic old cubic \(T_3\) of the first three different clocks vanishes on every first-five physical row. Strict causality therefore gives \(LT_3=0\) at those rows. Writing \(x^3=T_3+(x^3-T_3)\), the true primitive of the quadratic remainder gives \(e=-JT_3+gQ_2(x)\) there. At either of the two repeated numerical labels in that prefix, two unequal actual defects and \(e=gP_2\) force \(JT_3=0\) at the repeated label. These are two double roots of the quartic \(JT_3\) (its derivative \(T_3\) vanishes there). Its additional root \(0\) is impossible unless the ordinary repeated label is \(0\), since the Gaussian triple clock \(A=a/\gamma\ne0\). In that exceptional case exact multiplicity gives \(JT_3=X^2(X-A)^2/4\), hence the actual first-three clocks are \(0,A,A/2\). Their first one is 1. If \(A=2\), neither real chronological STAR nor AP has the required other two \(0,2\); if \(A=1\), it forces the physical final stage to lie in the same exceptional triple by the endpoint restriction, contrary to a triple already wholly within first6. Thus three labels in that prefix are impossible.

With four labels in the first five, if \(\ell e=0\) the same \(h\) identity forces \(\ell N(x^3)=0\). Four pure marks then kill each pooled coefficient of \(\ell N\) across those four labels. Its only repeated label is the exceptional pair of earlier distinct defects; the genuine \(g\) mark in \(E_2\) forces both remaining components to zero too, contrary to \(\ell N\ne0\). Hence the \(g^2\) coefficient of \(e\) is nonzero in this case. The reflected end-six statement follows by the same literal argument in the genuine opposite tableau. These end restrictions do not exclude a triple spread across later positions or the surviving four-label end-six subcase.


## The all-dirty exceptional triple cannot fit in either end six

**Result.** In the real strict width-fifteen ordinary order-ten seven-weighted-dirty all-dirty census, the three stages at the exceptional Gaussian clock cannot all lie in either the first six or the last six physical positions. If they all lie in an end seven, there must be at least three different ordinary clocks before the last triple member as read from that end. In particular this latter result is not an end-seven exclusion. Neither claim assumes that the numerical clock set is reflection invariant. The unrestricted real bound remains 15–17.

### A supported primitive pays a one-sided quadrature identity

Use the signed census: all fifteen individual weights are nonzero, six ordinary labels each have two unequal nonzero defects, and the remaining Gaussian label \(a\) has three distinct nonzero defects. None of the six ordinary labels is Gaussian. The genuine grade-four evaluation
\[
 R=g^2-S(X)g+P(X)
\]
is supported exactly on the three exceptional rows. Its scalar model \(P\) is a nonzero multiple of the degree-four Gauss cardinal of \(a\), and its pooled evaluation is nonzero. These facts are in the seven-weighted-dirty census and the complete-intersection note.

Normalize the literal diagonal to one and write \(x_i=c_i/\gamma\), \(L=A_{\rm RK}/\gamma\), \(A=a/\gamma\), and \(Jp(X)=\int_0^X p(t)\,dt\). Rescale the whole residual convention and \(P,S,R\) accordingly; the physical clock in the original quadrature is still \(c=\gamma x\). Let \(r\) be the last physical member of the triple, and let \(f\) be a genuine stage profile of grade at most four, with scalar model \(p\), that vanishes through \(r\). Strict causality, including the constant diagonal, gives \(Lf=0\) on the three triple sites. Thus \(q(R\odot Lf)=0\). This is a paid product of grades \(4+1+4\le9\). With the five-point Gauss rule, its scalar integral is the nonzero mass of \(R\) times \((Jp)(A)\): the degree-five polynomial \(Jp\) times the degree-four cardinal is exactly integrated, and the other four Gauss values vanish. Hence
\[
                         (Jp)(A)=0.                 \tag{1}
\]
The normalization is harmless also if \(\gamma<0\): the Gauss integral is in the original \(c\in[0,1]\), and the model primitive for \(L\) is with respect to \(x=c/\gamma\).

The original endpoint identity \(qA_{\rm RK}=q(I-C)\) and the nonzero last individual weight give \(c_{15}=1-\gamma\). If stage one were on the triple, \(\gamma=a\); the last clock would then also be a Gauss node and hence the only Gaussian physical clock \(a\). Therefore stage one is ordinary whenever the whole triple lies in the first seven. The first three physical clocks are distinct by the genuine width-fifteen head theorem. They are \(1,y,z\), with STAR \(y+z=4\) or nonzero-tap AP \(z=2y-1\), in their actual order. All first-three defects are nonzero here, so the head factor \(\kappa=1+2(y-1)-(y-1)^2=2g_2\) is nonzero.

### A short two-clock obstruction

If there are just two ordinary labels \(b,s\) through \(r\), the first-label observation makes \(b=1\), and the first-three distinctness places the first triple member at stage two or three. The two genuine pure models
\((X-A)(X-1)(X-s)\) and its \(X\)-multiple vanish through \(r\) even if either ordinary label repeats. Their two equations (1) force \((X-1)(X-s)=K_A(X)\), where
\[
                         K_A(X)=X^2-\tfrac45 AX+\tfrac1{10}A^2
\]
is the monic quadratic orthogonal to \(1,X\) for the weight \(X-A\) integrated from \(0\) to the nonzero \(A\). Indeed the change \(X=A t\) reduces the equations to the nonsingular moment form for \(1-t\) on \([0,1]\). Thus \(1+s=4A/5,\ s=A^2/10\).

For STAR, \(s=4-A\), so the first equation gives \(A=25/9\), but \(s=11/9\ne A^2/10\). For AP with the triple first at row two, \(s=2A-1\), so the sum forces \(A=0\). For AP with the triple first at row three, \(s=(A+1)/2\); the sum gives \(A=5\), and \(s=3\ne A^2/10\). This excludes two ordinary labels through \(r\); fewer are impossible by the distinct first three. It covers the three-clock configurations through physical seven.

### At three ordinary labels before and including physical six

If \(r\le6\), the only remaining case is \(r=6\), with three distinct ordinary labels, each occurring just once through \(r\). There are exactly two chronological alternatives. If the first three already contain a triple member, that member is stage two or three (stage one is ordinary), and the next triple member is stage four or five. Otherwise the first three are all ordinary, and the triple is literally at stages four, five and six. The latter case has its own cut below.

First consider the triple already encountered in the first three. Write the three ordinary labels as \(1,s,v\) in physical order. Let \(V_2\) interpolate their three actual normalized defects.

The genuine profiles \((X-A)(g-V_2)\) and \(X(X-A)(g-V_2)\) have grades three and four and vanish through the triple. Apply (1) to their scalar models, \(-(X-A)V_2\) and \(-X(X-A)V_2\). Since \(V_2(1)=1/2\ne0\), the same two moment rows force
\[
                      V_2(X)=K_A(X)/(2K_A(1)),\qquad K_A(1)\ne0.           \tag{2}
\]
Apply (1) also to the pure product \((X-A)(X-1)(X-s)(X-v)\). With \(d(X)=(X-A)(X-1)(X-s)\), it gives
\[
                  v=\frac{(J(Xd))(A)}{(Jd)(A)}.                         \tag{3}
\]
This has no unhandled zero denominator: if \((Jd)(A)=0\), the same equation gives \((J(Xd))(A)=0\), so \((X-1)(X-s)=K_A\) by the two weighted moments, contrary to \(K_A(1)\ne0\).

The literal end head fixes \(s\) and its actual value via \(1,y,z\). Write \(u=y-1\), \(H=-2+u+4u^2-u^3\). If \(U\) is the true first-three quadratic defect interpolant, then
\[
 U=2X-1-X^2/2
 \quad(\mathrm{STAR}),\qquad
 U=2X-1-X^2/2+(3u-2)(X-1)(X-y)/H
 \quad(\mathrm{AP}).
\]
These are actual head identities (the nonzero-tap AP has \(L_{32}H=2u(3u-2)\), so \(H=0\) would give \(u=2/3\), where \(H=4/27\)). The primary scalar condition from (2) is
\[
                       K_A(s)-2U(s)K_A(1)=0.                            \tag{4}
\]
Use the standard true fourth fit \(B(x_4)g_4=(J-I)U(x_4)\), where
\[
 h_1=1+(X-1)/\kappa,\qquad
 B=h_1-1-[X]U-\tfrac23[X^2]U\,(X+h_1).
\]
Indeed \(Lg=h_1g\), \(Lx^2=x^3/3+\frac23(x+h_1)g\), and \(g-U(x)\) is zero through the first three, so the diagonal-one fourth term is its fourth value. The same fit holds at all three old labels with their actual \(U\)-values.

If row four is the second triple member, its defect differs from the old defect at \(A\); subtraction of the two true fourth/old fits earns \(B(A)=0\). If the second triple member is row five, row four is the ordinary label \(v\); (2) and the true fourth fit earn \(B(v)K_A(v)-2K_A(1)(J-I)U(v)=0\). No equation on a fake fifth tap is used.

Take primitive integer numerators \(C,R_4,F_4\) of (4), \(B(A)\), and the latter fourth comparison with (3). All rational function denominators are units on the actual chart: only numerical scalars, \(\kappa\), the AP \(H\), and the denominator of (3) occur, apart from the already paid \(K_A(1)\) used to state (2). The two STAR orientations have the same \(s,U,B,v\); setting \(y=A\) for computation changes only the sign of the gap around \(y=2\), not \(\kappa=2g_2\). The three exact polynomial receipts are:
\[
\begin{array}{c|ccc|cc}
&\deg C&\deg R_4&\deg F_4&
 \operatorname{Res}(C,R_4)\bmod 11&\operatorname{Res}(C,F_4)\bmod11\\\hline
\mathrm{STAR}&4&3&13&6&7\\
\mathrm{AP},\ y=A&7&6&16&10&1\\
\mathrm{AP},\ z=A&4&3&16&4&5
\end{array}
\]
The degrees are full before and after reduction, and each resultant is a unit. Equivalently the two pairs in each row are each coprime over \(\mathbb Q\). This is a coefficient certificate, not reduction of the hypothesized real \(A\). It excludes both fourth choices in every head. It does not require \(\eta\ne0\) in AP.

### The remaining triple at rows four, five and six

The supported profile and normalization are the same as above. Put \(W=qR\ne0\), and \(\alpha_i=q_iR_i/W\) on the three actual triple stages. The paid moments of \(R,gR,g^2R\) give \(\sum\alpha_i=1,\ \sum\alpha_i g_i=\sum\alpha_i g_i^2=0\).

For the remaining literal triple at rows four, five and six, the three ordinary first clocks are \(1,y,z\), pairwise distinct and all different from \(A\). Let \(U\) be their true quadratic defect interpolant and \(T=(X-1)(X-y)(X-z)\). As in the supported-primitive proof, the genuine grade-three and grade-four inputs \((X-A)(g-U)\), \(X(X-A)(g-U)\) vanish through row six. Pairing their images with \(qR\) reduces their model primitives at \(A\) to zero. Hence
\[
 U(X)=K_A(X)/(2K_A(1)),\qquad K_A(X)=X^2-\tfrac45 AX+\tfrac1{10}A^2 .
\]
In STAR, \(U=-1+2X-X^2/2\). The linear-to-quadratic coefficient ratio gives \(A=5\), but the constant-to-quadratic ratio would be \(5/2\) instead of \(2\).

In AP, let \(y=1+u,z=1+2u,\ H=-2+u+4u^2-u^3,\ k=1+2u-u^2\). The genuine head has \(u,H,k\ne0\) and \(U=2X-1-X^2/2+(3u-2)(X-1)(X-y)/H\). Since \(U_2\ne0\), coefficient equality gives
\[
 A=-5U_1/(4U_2),\qquad 32U_0U_2-5U_1^2=0 .
\]
The latter has numerator \(-u^2(u-2)(4u^3-12u^2-3u+6)\), up to the paid \(H^2\); the \(u-2\) factor is nonzero because \(U_2\ne0\). Thus \(C=4u^3-12u^2-3u+6=0\), and \(A\equiv 2u+3\) in its rational quotient. The degree-four pure primitive through the six stages and the naive cross of the two fifth errors do not by themselves cut this cubic.

### The true defect at row five

Set \(f=g-U\), \(m=\mu U\), \(h_1=1+(X-1)/k\), \(D_1=2(X+h_1)/3\), and \(B=h_1-1-U_1-U_2D_1\). Then the genuine \(Nf=B(X)g-m(X)\) gives \(c=g_4=m(A)/B(A)\). The cubic quotient checks \(B(A),c,\delta=c-U(A),T(A)\) as units, in particular the first-four \(V=(1,x,x^2,g)\) is invertible and \(F_4=GE_2\). At the next literal member of the triple, \(b=g_5\ne c\), its actual fourth tap is \(N_{54}=B(A)(b-c)/\delta\).

Let \(e=Lx^3-x^4/4\) and let \(P_e\) fit the three old \(e/g\) reads. Set \(S_e=X^3-T,\ C_e=(S_e)_1+D_1(S_e)_2-P_e\), and \(e_0=-\mu T\). The true \(F_4\) column \(e-gP_e\), zero on the first three, is proportional to \(g f\). Its actual fourth/fifth values are \(E_v=e_0(A)+c C_e(A)\) and \(e_0(A)+b C_e(A)+N_{54}T(A)\). The latter includes the actual fourth tap on the old cubic. Compare the two rows in \(g f\) and cancel the true nonzero \(b-c\):
\[
 c\delta\big(C_e(A)+B(A)T(A)/\delta\big)=E_v\,\big(b+c-U(A)\big).
\]
The cubic quotient checks \(E_v\) as a unit, and the formula gives \(b\equiv -2u^2+10u-11/2\).

### The supported grade-four sixth comparison

Use the true profile
\[
 Z=g f-[b+c-U(A)]f+\sigma T,\qquad
 \sigma=(b-U(A))(c-U(A))/T(A).
\]
It vanishes on the first three ordinary rows. On the triple it is exactly \((g-b)(g-c)\), so its first possible nonzero read is row six. Its scalar model is \(p=[b+c-U(A)]U+\sigma T\), as \(g f\) has zero scalar model. At the three triple coordinates \(LZ\) is zero at the first two and is \(Z_6\) at the final one by the true unit diagonal. Therefore the genuinely paid grade-nine product gives
\[
 W(Jp)(A)=q(R\odot LZ)=W\alpha_6(g_6-b)(g_6-c)=W b c .
\]
The first equality uses the supported Gaussian cardinal \(P\) and the scalar primitive, not a normalization assumption on \(W\); the last equality is the \(0,1,2\) moment identity for the \(\alpha_i\) applied to \((Z-b)(Z-c)\). It does not require a value or tap solve for \(g_6\). The exact scalar condition \((Jp)(A)-bc=0\) has remainder \((9276u^2-35382u+21531)/1291\) modulo monic \(C\), of resultant \(49275/1291\ne0\) with \(C\). Thus the literal rows 4,5,6 placement is ruled out as well.

For the last six/seven read, use the genuinely weighted reflected ordinary tableau, not a numerical reversal ansatz. The all-weighted grade-zero-to-four reflection theorem applies by the original ordinary order, width saturation and the nonzero weights. It preserves the number of physical labels, nonzero defects, the triple/ordinary fibre type and distinctness of defect values (the reflected defect is a common nonzero multiple under coordinate reversal). It sends the Gaussian label to \(1-a\). The first-end proof therefore applies in that actual reflected order. A spread-out triple, and a triple wholly in an end seven with three or four ordinary labels in that prefix, remain open.

### One short exact replay

Run the [shared exact checker](sdirk10-seven-weighted-dirty-all-dirty-end-six-check.py) with `python -B`, assertions enabled, and SymPy. An independent run reproduced the 120-byte stdout (SHA-256 `7a8c8303f3e22e416d3eeb743e2a419c4d788de9fe5e5c0be68c935d8c8a67dc`). It checks the three univariate opening roles and the separate cubic quotient for a triple at rows 4, 5, and 6.


## No exceptional triple in an end seven with only two or three ordinary labels

**Result and scope.** In real strict fifteen-stage SDIRK of ordinary rooted order at least ten in the seven-weighted-dirty all-dirty census, if the three stages of the exceptional Gaussian fibre all lie within one end seven, the physical prefix through its last member, read from that end, must contain **four distinct ordinary numerical labels**, in addition to the triple label. The existing combined end-six proof already forbids either end six. This result does not exclude four distinct ordinary labels in the end-seven prefix, or a spread-out triple. It makes no unrestricted stage-count claim.

### The same support produces two shared primitive reads

Use diagonal-one \(L=A_{\mathrm{RK}}/\gamma,\ x=L\mathbf1,\ X=\operatorname{diag}x,\ G=\operatorname{diag}g,\ N=L-I,\ M=XL-LX-L^2\). Write \(A=a/\gamma\) for the normalized exceptional Gaussian clock and \(Jp(X)=\int_0^X p(t)\,dt,\ \mu=J-I\). The signed census pays all fifteen individual weights and all defects nonzero, two unequal actual defects at each ordinary label, and three distinct defects at \(A\). The actual grade-four column \(R=g^2-S(x)g+P(x)\) is supported precisely on the triple; \(P\) is a nonzero multiple of the quartic Gaussian cardinal at \(A\), and \(W=qR\ne0\). Put \(\rho=q\operatorname{diag}(R)/W\), \(r=\rho L\). Its triple coefficients are the degree-two evaluation weights at residual zero, since the paid \(qR,qgR,qg^2R\) moments are \(W,0,0\).

For every genuine \(f\in E_4\) with scalar model \(p_f\),
\[
        \rho f=p_f(A),\qquad r f=(Jp_f)(A),\qquad \rho N f=(\mu p_f)(A).       \tag{1}
\]
The middle equality is the genuine grade-nine pairing \(q(R\odot Lf)\) and Gaussian exactness on the quartic cardinal times \(Jp_f\). Normalization uses \(J\) in \(x\) and Gaussian quadrature in \(c=\gamma x\), also when \(\gamma<0\). The left equality also follows directly from the three residual evaluation moments. All \(E_j\) are the actual rooted spaces.

If the triple lies in the first seven, physical one is ordinary, since \(qA_{\mathrm{RK}}=q(I-C)\) and a nonzero last weight send a Gaussian first clock to a Gaussian last clock, necessarily the same lone Gaussian physical label. Use the exact first-three head: actual distinct \(1,y,z\), STAR \(y+z=4\) or AP \(z=2y-1\), and \(k=2g_2\ne0\). The audited end-six proof and its two-ordinary-label corollary reduce the case at hand to a triple ending at physical seven, with exactly three ordinary labels through seven. Those four ordinary stages are one complete pair and two singletons.

A true \(E_4\) column has representation \(p_4(X)+Gq_2(X)+cR\). If supported through seven, its reads on the three complete ordinary suffix pairs force \(p_4,q_2\) to vanish at their three distinct labels, so \(q_2=0\); then the two further singleton suffix labels force \(p_4=0\). This support space is exactly the line \(R\). With \(B_q=\operatorname{diag}q_i\), actual \(M^\dagger=B_q^{-1}M^TB_q\) satisfies \(M^\dagger R\in E_3^{\perp_{B_q}}=GE_4\). The inclusion pays the true zero-model grade of \(M E_3\) paired with \(R\), and the equality follows from the invertible \(G,B_q\), the \(g E_4 E_3\) marks and dimensions \(9=15-6\). Its support is through seven by upper triangularity. Hence the genuine seventh diagonal of \(M^\dagger\) determines
\[
                         \rho M=-\rho G/g_7.                              \tag{2}
\]
No reflected dynamics are needed for this forward direction.

### If physical six is ordinary

The component six of (2) is
\[
                              (A-x_6-2) r_6=0,                           \tag{3}
\]
because \(\rho_6=(\rho G)_6=(\rho N^2)_6=0\), \(\rho X=A\rho\), and \(L^2=I+2N+N^2\).

**Sixth is a prefix ordinary singleton.** Then \(r_6\ne0\): otherwise \(r\), supported through seven, uses only the other three numerical labels. The other ordinary prefix singleton has coefficient equal by (1) to the nonzero integral of its quadratic cardinal square on \([0,A]\); the grade-four pairing of \(g\) against the same quadratic cardinal makes that coefficient times its nonzero defect zero. Thus \(x_6=A-2\). First five have only three labels, so first three are \(1,A,s\) in some actual order with \(A\) second or third, and fourth repeats one of those clocks with an unequal defect. The true fourth fit \(B_0(x_4)g_4=m(x_4)\) and its old-label fit force \(B_0(x_4)=0\). The pure polynomial \((X-A)(X-1)(X-s)(X-A+2)\) vanishes through seven, so its primitive at \(A\) is zero by (1). Its three cubic numerators have the following full-degree resultant residues modulo 13 against \(B_0(A),B_0(1),B_0(s)\), respectively: STAR \((5,12,4)\), AP with \(y=A\) \((8,7,7)\), AP with \(z=A\) \((2,9,2)\). This is a coefficient certificate with nonzero leaders, not reduction of any unknown clock.

**Sixth is the ordinary mate.** First five have the earlier two triple members and three distinct ordinary clocks. Let \(V_2\) interpolate the three actual ordinary defects there and \(f=(X-A)(g-V_2)\). The actual sixth read \(f_6=(x_6-A)(g_6-V_2(x_6))\) is nonzero. Suppose \(r_6=0\). Then (1) with \(f,Xf\) forces \(V_2=K_A/(2K_A(1))\), where \(K_A=X^2-4AX/5+A^2/10\). The pure product on all four prefix labels gives the same ordinary-clock integral as in the combined end-six proof. If the first three include \(A\), the already audited two actual fourth comparisons of that proof now give exactly the same three-head coprime cuts: its scalar conditions have just been re-earned, not its old chronology assumed. If the first three are ordinary, rows four and five are the first two triple members. The audited literal 4,5,6 proof fixes exactly the same two defects and constructs the same \(Z\) vanishing through five. Its possible ordinary sixth value does not enter \(rZ\) because \(r_6=0\), and \(r_7=\rho_7\), so the same \((Jp_Z)(A)=g_4g_5\) contradiction follows from the three actual triple moments. This proves \(r_6\ne0\), hence again \(t=x_6=A-2\).

If first three contain \(A\), write their other ordinary label \(s\). The new ordinary label \(v\) among rows four/five is given by
\[
 d=(X-A)(X-1)(X-s),\qquad
 v=(J(Xd))(A)/(Jd)(A).
\]
A zero denominator and the physical pure product would force both moments zero, hence \((X-1)(X-s)=K_A\); the two-ordinary-label STAR/AP arithmetic already excludes this. If \(t=1\) or \(s\) use \(t=A-2\); if \(t=v\) use the same pure cubic as the singleton case. When row four is the repeated \(A\), the actual unequal repeat forces \(B_0(A)=0\), which is coprime to the old polynomial in every nonduplicate role. Four remaining regular roles with an ordinary fourth use the cut below. The two old STAR \(t=1,s\) roles give \(s=1\), excluded by actual first-three distinctness. The three AP lost-degree roles have \(u=1\) or \(2\); here \(U=X/2\) or \(1/2\), respectively, and the actual \(N(g-U)=B_0(X)(g-U)\) forces its first departure to occur at clock \(2\) or \(1\). Neither the actual fourth \(v\) nor fifth \(A\) is that clock, contrary to the unequal fifth triple repeat. If the first three are all ordinary, put \(t\in\{1,y,z\}\), \(A=t+2\). Substitute in the same pure product \((X-A)T_3\), where \(T_3=(X-1)(X-y)(X-z)\). The STAR role \(t=1\) is already constant nonzero; the five remaining one-variable algebras use the same cut below.

#### One true crossed fit for an ordinary repeated sixth

Use \(U\) for the true first-three quadratic and \(B_0= h_1-1-U_1-U_2D_1\), with \(h_1=1+(X-1)/k\), \(D_1=2(X+h_1)/3\), \(m=\mu U\). Here \(U_j=[X^j]U\) and \(U=2X-1-X^2/2\) in STAR, with the additional \((3u-2)(X-1)(X-y)/H\) in AP, \(u=y-1,H=-2+u+4u^2-u^3\). In the regular roles row four is fresh with clock \(v_4\); the exact finite old quotients pay nonzero \(B_0(v_4),c=g_4=m(v_4)/B_0(v_4),\Delta=c-U(v_4),T_3(v_4)\), and the three old defects. Thus \(F_4=GE_2\). Let \(a_0\) be the first triple defect, \(U(A)\) if within the old head or \(c\) otherwise, and let \(b_5\ne a_0\) be the fifth defect. The actual fourth tap in row five is \(N_{54}=B_0(A)(b_5-a_0)/\Delta\).

Let \(P_e\) interpolate the literal first-three \(e/g\) reads for \(e=Lx^3-x^4/4\). With \(S_3=X^3-T_3\), \(C_e=(S_3)_1+D_1(S_3)_2-P_e\), the true fourth value is \(e_4^*=-\mu T_3(v_4)+cC_e(v_4)\). The actual \(e-gP_e\) is proportional to \(g(g-U)\) by its old three zero reads. Subtract its values at the fifth and the earlier triple label, retaining the genuine strict contribution \(N_{54}T_3(v_4)\). Cancellation of the actual \(b_5-a_0\) gives
\[
 b_5=U(A)-a_0+c\Delta[C_e(A)+B_0(A)T_3(v_4)/\Delta]/e_4^* .
\]
The exact old quotients also pay \(e_4^*\ne0\) wherever used.

Keep \(f=(X-A)(g-V_2)\), with model \(p_f\). The true \(Nf=\mu p_f+g[\Lambda_2+\xi(g-U)]\), where the old three strict zero reads give \(\Lambda_2=-\mu p_f/g\) there and the true fourth zero strict read fixes \(\xi\) using \(c\Delta\ne0\). Let \(h=g_6\) and \(g_0=V_2(t)\). The actual sixth strict zero and its old mate, after cancellation of \(h-g_0\ne0\), give
\[
                  \Lambda_2(t)+\xi(h+g_0-U(t))=0 .
\]
Let \(T_{\rm ord}\) be the three-ordinary-clock hull, \(d_0=a_0+b_5-V_2(A)\), and
\[
 Z=(g-V_2)(g-d_0)+\sigma T_{\rm ord},\qquad
 \sigma=(a_0-V_2(A))(b_5-V_2(A))/T_{\rm ord}(A).
\]
This is the genuine grade-four null through five, with model \(p_Z=d_0 V_2+\sigma T_{\rm ord}\). Its sixth read is \((h-g_0)(h-d_0)\). Equation (1) with \(N\) gives \((\mu p_f)(A)=r_6 f_6\) and \((\mu p_Z)(A)=r_6 Z_6\), because only the final triple strict row can read physical six. Using (3) and eliminating \(h\) gives the single exact cut
\[
 \xi(t-A)(\mu p_Z)(A)+[\Lambda_2(t)+\xi(g_0-U(t)+d_0)](\mu p_f)(A)=0.
\]
The four regular early roles and four regular nonexceptional all-ordinary first-three roles have exact rational quotient gcd one. The remaining AP all-ordinary \(t=z\) role is the previously audited cubic \(4u^3-12u^2-3u+6\), where \((\mu p_f)(A)=0\) identically; this contradicts the already paid \(r_6 f_6\ne0\), without the crossed equation.

### If physical six is the second triple member

Let \(g_a\) be the first triple defect. Equation (2) at column six gives
\(\rho_7N_{76}=\rho_6(g_6/g_7-1)/2=g_a/[2(g_6-g_a)]\), using the actual Lagrange evaluation weights at residual zero. For any grade-at-most-four first-five null whose read at \(A\) is affine in \(g\), first-triple vanishing gives \(f_6=-p_f(A)(g_6-g_a)/g_a\). The sole strict contribution to \(\rho L f-\rho f\) is \(\rho_7N_{76} f_6\). Thus
\[
                              (Jp_f)(A)=p_f(A)/2 .                       \tag{4}
\]
Write \(b\) for the repeated ordinary label among the first five, and \(V_2\) for the quadratic through the other three literal numerical labels and actual defects (including \(A\)). The true first-five nulls \(f=(X-b)(g-V_2), X f\) in (4) give the two scalar moments of \(Q=(X-b)V_2\):
\[
                (JQ)(A)=Q(A)/2,\qquad (J[(X-A)Q])(A)=0.                 \tag{5}
\]

**First three already contain \(A\).** The fourth distinct clock \(v\) in the first five is given by the same pure moment ratio already guarded above. If \(b=v\), \(V_2=U\); the two univariate moments (5) have no root after the paid factors. If \(b\) is one of \(1,s\), the two equations are affine in \(c=g(v)\). For their exact coefficient construction, at nodes \(A,d,v\) with \(d\) the other old ordinary label, multiply \(V_2\) by the nonzero Vandermonde \((A-d)(A-v)(d-v)\) using ordinary Lagrange coefficients. If row four repeats \(b\), add the true \(B_0(b)=0\) to the determinant of the two affine rows. If row four is fresh \(v\), add the affine row \(B_0(v)c-m(v)=0\) and take all two-by-two minors. No inverse of \(B_0(v)\) is required. The six retained determinant degrees are \(4,6;\ 7,6;\ 7,9\), and both literal fourth alternatives have gcd one for each; the three \(b=v\) roles also have gcd one. Discarded factors are only units from \(A\ne0\), distinction of \(1,A,s,v\), \(k\ne0\), \(H\ne0\) in AP and the proved pure ratio denominator \((Jd)(A)\).

**First three all ordinary.** Write \(T_3=(X-1)(X-y)(X-z)\) and let \(u=y-1\). If \(\ell_A(F)=-J[(X-A)F](A)/A^2\), the pure hull condition is \(\ell_A(T_3)=0\). The second equation in (5) is \(\ell_A((X-b)U-U_2 T_3)=0\), because \(V_2-U\) is a multiple of the product of the two old clocks other than \(b\), and the \(T_3\) moment vanishes. If the fourth repeats \(b\), use \(B_0(b)=0\). If it is fresh \(A\), use the true \(B_0(A)g_4=m(A)\) and \(m-B_0U=\eta T_3\). The first equation in (5) then gives, without an inverse of \(B_0(A)\),
\[
 B_0(A)[J((X-b)U)(A)-(A-b)U(A)/2]
      +\eta(A-b)[JT_3(A)-T_3(A)/2]=0 .
\]
The exact \(A\)-caps are \(3,\le2,5\) for the three polynomials. The pure and second moments' padded resultant and the fourth repeat factor have no old root after \(u,k, y-z,z-1\) and AP \(H\). For the fourth fresh resultant there are four remaining old roles, STAR \(u=-1,3\) and AP \(u=-1,-1/2\) (the literal repeated ordinary \(b=0\)); restore each and the three \(A\)-polynomials have gcd exactly \(A\), impossible. No specialization degree loss is used to remove a true branch.

These four situations exhaust a triple ending at seven and three ordinary labels: ordinary sixth singleton/repeated, or sixth triple with or without an initial triple in the old first three. For the last end, apply the same argument in the actual ordinary weighted reflection, allowed by the nonzero individual weights and saturated width-fifteen ordinary flags; the reflected quadratic defect is a common nonzero multiple of the original under coordinate reversal. No assumption of mirror numerical symmetry is needed.

### Exact replay and historical scope

The one separately frozen provider checks all five arithmetic blocks. It requires only Python 3 with assertions and SymPy, no external inputs. It reuses one true fourth/fifth helper for the crossed roles. Its unit checks are over exact characteristic-zero old quotient rings except for the optional full-degree p13 table. The earlier exact end-six manuscript and combined runner, which pay the \(r_6=0\) reuse and the lower-case chronology, remain unchanged. The four-distinct-ordinary-label end-seven case is not part of this provider.

Run the [exact checker](sdirk10-seven-weighted-dirty-all-dirty-end-seven-check.py) using `python -B` and assertions. The independent replay reproduced the expected 853-byte output (SHA-256 `d20aff847e83b2700310e4dc03bdaae77a1d3265e399f4178f6ccb3d7d071353`) with empty stderr.

## Complete end-seven exclusion: the four-ordinary-label complement

**Result.** A real strict fifteen-stage SDIRK tableau of ordinary rooted order at least ten, in the seven-weighted-dirty all-dirty census, cannot have its exceptional Gaussian triple entirely within either end seven. The preceding end-seven proof excludes all lower prefix label counts, so this adds only the four-distinct-ordinary-label complement. This is a physical chronological restriction on a weighted census, not an exclusion of a spread-out triple or a change to the unrestricted 15–17 interval.

### The inherited weighted row and the new quadratic exit

Use original notation and normalization from the cited two/three-ordinary proof: diagonal-one \(L,x,N,G,M\), normalized triple clock \(A=a/\gamma\ne0\), genuine triple-supported grade-four \(R=g^2-S(x)g+P(x)\), \(\rho=q\operatorname{diag}R/(qR)\), \(r=\rho L\), \(Jp=\int_0^X p\), \(\mu=J-I\). In particular for every true grade-at-most-four \(f\) with scalar model \(p_f\),
\[
 \rho f=p_f(A),\qquad r f=(Jp_f)(A),\qquad \rho Nf=(\mu p_f)(A).
\]
The first equality follows from the genuine residual moments of \(\rho\); the second is the grade-nine paired Gaussian-cardinal rule; neither reduces a putative unknown to finite characteristic. The opposite direction is obtained only by the genuine all-weighted ordinary reflection and its nonzero common scaling of defects.

Suppose the triple ends at physical seven with four other labels in that prefix. They are four distinct ordinary reads. **If their defects fit \(V\) of degree at most two**, then \(f=(X-A)(g-V)\) and \(Xf\) vanish through seven and their true paired integrals force \(V\) proportional to
\[
                         K_A=X^2-\tfrac45 AX+\tfrac1{10}A^2 .
\]
The scalar \(V\) is not zero because each ordinary read is nonzero. Every \(Nf\) write is \(\mu p_f+g\Lambda_2+e g^2\) by the true \(F_4=GE_2\). At the three triple sites all reads are zero. Three distinct defects force all coefficients in that fibre polynomial to vanish, in particular \(e=0,\Lambda_2(A)=\mu p_f(A)=0\). At the four ordinary clocks, \(\mu p_f+V\Lambda_2\) vanishes as well. It is degree at most four with five distinct roots, so \(V\mid Jp_f\). This is impossible because
\[
 J[(X-A)K_A]=X(X-A)^2(5X-2A)/20
\]
is coprime to \(K_A\) for \(A\ne0\). This argument even forbids a quadratic fit to all ordinary reads through any last triple member if at least four ordinary labels occur.

For the remaining nonquadratic case, \(E_4\) supported through seven is exactly \(\langle R\rangle\). To see this, write an actual grade-four profile as \(p_4+gq_2+cR\). The suffix contains two complete ordinary pairs and the four mates of the initial ordinary singletons. The pair hull divides both \(p_4,q_2\), leaving a quadratic and a constant. If the constant is nonzero, the last four singleton defects must lie on a quadratic; by the true pair sums \(S\) (degree at most two), the four early ordinary defects would also be quadratic. If the constant is zero, the quadratic vanishes at all four singleton labels. This proves the support assertion. The previously checked adjoint argument applies unchanged:
\[
                 \rho M=-\rho G/g_7.                       \tag{1}
\]
It is a consequence of the genuine \(M^\dagger R\in GE_4\), not of full reflection at an intermediate suffix.

### The common actual fourth/fifth model

Write \(U\) for the true first-three quadratic, \(T=(X-1)(X-y)(X-z)\), \(k=1+2u-u^2=2g_2\), \(u=y-1\), \(H=-2+u+4u^2-u^3\), \(h_1=1+(X-1)/k\), \(D_1=2(X+h_1)/3\), and \(B=h_1-1-U_1-U_2D_1,\ m=\mu U,\ m-BU=\eta T\). Here \(U=2X-1-X^2/2\) in STAR, and add \((3u-2)(X-1)(X-y)/H\) in actual nonzero-tap AP. The old distinctness and nonzero actual defects pay \(u,k,g_3\ne0\) and AP \(H\ne0\). Whenever a first new ordinary clock is to carry a deviation from \(U\), an AP lost degree \(u=1,2\) is either tested by the stated exact moment or excluded by the true \(N(g-U)=B(g-U)\): the first departure can only be at old clock \(2\) or \(1\), respectively. Neither fresh clock can do so. At \(v=x_4\), \(B(v)c=m(v)\) for the actual \(c=g_4\). Write \(\delta=c-U(v)\) and \(\tau=N_{54}\); the actual fifth \(b=g_5,\ w=x_5\) satisfies
\[
                   \tau\delta=B(w)(b-U(w))-\eta T(w).       \tag{2}
\]

When \(\delta\ne0\), the genuine \(V_4=(1,x,x^2,g)\) pivot is full, and the two actual grade-four errors \(e-gP_e,\ f_z-gP_z\) belong to \(\langle g(g-U)\rangle\). Here \(e=Lx^3-x^4/4,\ f_z=L(Xg)\), and \(P_e,P_z\) are the two true first-three error/defect quadratic fits. Put
\[
 E_0=-\mu T,\quad S_e=X^3-T,\quad S_z=XU-U_2 T,\quad F_0=\mu S_z,\qquad
 C_e=(S_e)_1+D_1(S_e)_2-P_e,\quad C_f=(S_z)_1+D_1(S_z)_2+X-P_z .
\]
Their true fourth reads are \(E_0(v)+cC_e(v),F_0(v)+cC_f(v)\); the true fifth reads are
\[
 E_0(w)+bC_e(w)+\tau T(v),\qquad
 F_0(w)+bC_f(w)+\tau[v\delta+U_2 T(v)] .                     \tag{3}
\]
These follow by the degree-two primitive of \(S_e,S_z\), with the actual strict contributions from row four to \(T\) and \(Xg-S_z\). Cross each against the actual two \(g(g-U)\) values \(c\delta,b(b-U(w))\). The formulas do not call a fake fifth fit or assume two labels with the same value are a duplicate.

### Sixth ordinary (the fourth fresh ordinary clock in the prefix)

As in the earlier packet, (1) gives \((A-x_6-2)r_6=0\). If \(r_6=0\), first five have the older two triple members and three distinct ordinary clocks. Their actual \(V_2\) quadratic gives the same true \(f=(X-A)(g-V_2),Xf\) and pure hull in the old end-six restoration; the scalar conditions with \(r_6=0\) are identical. If the first three contain \(A\), use the old two fourth fits on that scalar data. If first three are ordinary and the triple is \(4,5,7\), use the old \(4,5,6\) supported \(Z\) fit: its possibly nonzero ordinary sixth read is multiplied by \(r_6=0\), and \(r_7=\rho_7\), so again \((Jp_Z)(A)=g_4g_5\). Thus \(r_6\ne0\) and \(t=x_6=A-2\). Nonquadraticity says \(g_6\ne V_2(t)\).

Let \(T_o\) be the three ordinary clocks' hull in first five. Set
\[
 p=-(X-A)V_2,\quad P=(\mu p)(A)=A^2\ell_A(V_2),\quad
 J_0=J[(X-A)T_o](A),\qquad
 \ell_A(f)=-J[(X-A)f](A)/A^2 .
\]
The true \(f=(X-A)(g-V_2),Xf\) give \(P=r_6(t-A)(g_6-V_2(t))\ne0\) and the scalar moment \(\ell_A((X-t)V_2)=0\). Pure \((X-A)T_o\) gives \(r_6=J_0/[(t-A)T_o(t)]\), so \(J_0\ne0\) and \(g_6=V_2(t)+P T_o(t)/J_0\).

Fit the genuinely paid \(Nf=\mu p+g[\Lambda+\zeta(g-U)]\) from the first-three zero strict reads and the fourth zero strict read (denominator \(c\delta\), paid whenever used). Thus \(\Lambda\) is the old quadratic fit to \(-\mu p/g\). The sixth strict zero requires
\[
                  \mu p(t)+g_6[\Lambda(t)+\zeta(g_6-U(t))]=0.           \tag{4}
\]
The two older triple zeros also imply the product of their defects times \(\zeta\) is \(P\): this is the constant coefficient of the genuine quadratic in \(g\) on that fibre.

**First-three ordinary.** Then the triple is \(\{4,5,7\}\), \(T_o=T\), \(V_2=U\). Lost AP is impossible: the first departure is one of \(4,5\) on the new clock \(A\), not the old kernel clock. Use (4) and the actual fifth \(e\) equation (3). For the latter, at the repeat \(A\), subtraction followed by true cancellation of the unequal pair's defect difference gives
\[
                      b\,e_4^*=-\delta E_0(A)+c B(A)T(A),
\]
with \(e_4^*=E_0(A)+cC_e(A)\). Using \(\zeta c b=P\) and \(c\delta\zeta=-P-c\Lambda(A)\), this reduces without an \(e_4^*\) inverse to
\[
 \eta[\Lambda(A) E_0(A)-P C_e(A)]-B(A)[P B(A)+m(A)\Lambda(A)]=0.
\]
The checked projection is modulo the pure cubic \(\ell_A((X-A+2)U)\). Both remaining conditions have \(A\)-degree at most two after exact remainder, with only paid denominator factors (in particular the cubic's leader is a nonzero constant multiple of \(U_2\)). In STAR the exact old resultants of degrees 12,6 leave two cubic old factors, whose actual restored \(A\)'s are \(y,z\). In AP the degrees 72,39, after the paid old factor \(u\), leave degrees \(1,2,3,5,6\). The restored common \(A\)'s are \(1,1,2u+3,y,z\); the cubic factor's \(2u+3\) has \(\ell_A(U)=0\), forbidden by \(P\ne0\). The physical triple is not an old clock. No field factor is thrown away on a merely modular equality.

**First-three include the triple.** Then \(s\) is the other old ordinary clock, and \(V_2=U+\theta Q,\ Q=(X-1)(X-s)\). The paid moment fixes
\(\theta=-\ell_A((X-t)U)/\ell_A((X-t)Q)\).
If row four repeats \(A\), it pays \(B(A)=0\). The exact retained old factors have degrees \(3,1,5,3\) across STAR, AP2, AP2, AP3. The denominator of \(\theta\) is a unit on each. With physical fifth clock \(v\), use (3), with \(T(A)=0\), \(E_0(A)+U(A)C_e(A)=F_0(A)+U(A)C_f(A)=0\), and \(\tau\delta=Q(v)[B(v)\theta-\eta(v-A)]\). This gives two affine equations in \(c=g_4\); a third comes from \(Nf(v)=0,\ \zeta=P/[c U(A)]\). For a fourth affine equation let \(a_0=U(A)\), \(d_0=a_0+c-V_2(A)\), \(\sigma=(a_0-V_2(A))(c-V_2(A))/T_o(A)\). The true grade-four null
\[
 Z=(g-V_2)(g-d_0)+\sigma T_o
\]
vanishes through five. On the sixth, \(\rho NZ=r_6 Z_6\), so \(\mu p_Z(A)=r_6Z_6\) with \(p_Z=d_0V_2+\sigma T_o\). Its cleared form, with no \(g_6\) pivot, is
\[
 T_o(A)J_0[(t-A)d_0\mu V_2(A)-P(V_2(t)-d_0)]
 +(a_0-V_2(A))(c-V_2(A))J_0[(t-A)\mu T_o(A)-J_0]
 -T_o(A)P^2T_o(t)=0.
\]
With every row stored as (coefficient of \(c\), constant), the six pairwise minors of the four affine equations have greatest common divisor of degree three on each old factor; the remaining roots violate the paid guards \(v\ne A,1,s,t,\ J_0\ne0,\ V_2(v)\ne0\).

If fourth is the new ordinary \(v\), its true fit \(B(v)\theta=\eta(v-A)\) fixes \(v\) by a linear row. Its two coefficients never vanish together except AP2 \(A=3\) (lost \(u=2\)); there first departure cannot be at either \(v\) or the older repeated triple \(A=3\), so fails. The other AP lost \(u=1,2\) candidates have nonzero \(\ell_A((X-t)U)\) when \(\theta=0\), hence are also excluded. The three \(\theta\) denominators have no common numerator roots. Use \(c=V_2(v),\delta=\theta Q(v)\); both nonzero and \(V_4\) is full. At fifth \(A\) phase (2) and (3) allow cancellation of \(b-U(A)\ne0\). Replace \(b\) by the genuine two-triple-zero identity \(\zeta U(A)b=P\), with \(c\delta\zeta=-\mu p(v)-c\Lambda(v)\). The two resulting exact old numerators have degrees \((28,31),(69,75),(56,59)\). Their joint gcd after the listed physical units has degrees \(6,29,22\), respectively. Restore them in exact rational quotient rings: the now earned \(J_0,c,\delta\) are units, and the true sixth equation (4) is a unit. This completes every ordinary sixth.

### Sixth is also a triple member

Write \(g_a\) for the first triple defect. The equation at column six of (1) is the same actual one already paid in the two/three-ordinary case:
\(\rho_7N_{76}=g_a/[2(g_6-g_a)]\).
Thus every true first-five null affine in \(g\) at \(A\) satisfies
\[
                           (Jp_f)(A)=p_f(A)/2.              \tag{5}
\]
This follows by substituting its actual \(f_6\) and computing \(\rho L f-\rho f\) from the sole strict contribution \(\rho_7N_{76}f_6\). All five first-clock labels are distinct here.

**First-three already include \(A\).** Write the actual fourth and fifth distinct ordinary two new clocks as \(v,w\) and \(\xi_i=(g_i-U(i))/T(i)\). For any \(q_2\in\mathcal P_2\), the true
\(q_2(g-U)-\ell T\), with affine \(\ell\) interpolating \(\xi_v q_2(v),\xi_w q_2(w)\), is a first-five null. This is grade at most four, including its pure model. Applying (5) gives a two-node moment on \(v,w\), with moments
\[
 M_j=-J(X^jU)(A)+A^j U(A)/2,\quad
 D_0=JT(A),\ D_1=J(XT)(A),\quad
 F_v=\xi_v(D_1-wD_0)/(v-w),\quad F_w=\xi_w(vD_0-D_1)/(v-w).
\]
Put \(\Delta_M=M_0M_2-M_1^2\). Old AP \(\eta=0\) would force the two fresh ordinary deviations to stay zero by the true first-change rule, contradicting nonquadraticity. For \(\Delta_M\ne0\), the moment system and true fourth \(B(v)\xi_v=\eta\) give
\[
 w=(vM_1-M_2)/(vM_0-M_1),\quad
 \xi_w=(vM_0-M_1)/(vD_0-D_1),\quad
 \eta[D_1(vM_0-M_1)-D_0(vM_1-M_2)]=B(v)\Delta_M .
\]
The two displayed denominators are nonzero by the two-node moment and its two nonzero effective weights. The last equation is **linear** in \(v\); its two coefficients' joint old factors are paid powers of \(A\) and (in one AP role) the already excluded \(\eta=0\). If \(\Delta_M=0\), all three \(M_j\) cannot vanish by their exact old gcd; \(M_0\ne0\) follows from the two-node representation. The joint condition \(D_1 M_0-D_0 M_1=0\) and \(\Delta_M=0\) has only forbidden \(A=0\), so the zero weight is not \(F_v\): that choice would force \(w=M_1/M_0=D_1/D_0\), with \(\xi_v\ne0\). Thus \(F_w=0\), \(v=M_1/M_0\), \(\xi_w=0\). The same affine equality of \(F_v\) yields \(w=(\eta D_1-B(v)M_1)/(\eta D_0-B(v)M_0)\), whose denominator is coprime to the singular projection. Apply the two true fifth cuts (3) on these paid graphs. The raw generic numerator degrees are \(76/76,142/142,135/135\) in STAR/AP2/AP3. The exact joint gcd after the displayed paid factors and nonzero geometry is one in all six generic/singular roles. Nothing about real roots is inferred from a reduction of the unknown.

**First three are ordinary.** One of rows four/five is the first triple \(A\), the other is the fourth ordinary label \(v\). Set \(D=\ell_A(U), S=\ell_A(XU), W=\ell_A(T)\). Nonquadraticity gives \(\xi_v=(g_v-U(v))/T(v)\ne0\). Apply (5) to the genuine degree-four first-five nulls
\((X-A)(X-v)(g-U)\), \((X-A)(g-U-\xi_v T)\) and \((X-v)(g-U-\xi_A T)\), where \(\xi_A=(g_a-U(A))/T(A)\). In the generic case \(D\ne0\) they give
\[
 v=S/D,\quad \xi_v=-D/W,\quad \mathcal U+\xi_A\mathcal T=0,\qquad
 \mathcal F=J[(X-v)F](A)-(A-v)F(A)/2 .
\]
In particular \(W\ne0\). Also \(\eta\ne0\), since otherwise the first departure cannot occur at either of the two new clocks by the same actual first-change rule. If \(D=0\), the first null gives \(S=0\) and so \(U\propto K_A\); STAR is impossible, and AP gives the audited cubic \(4u^3-12u^2-3u+6\), \(A=2u+3\). Here \(W=0\) on that cubic, but the third null factors out \(A-v\) and fixes \(\xi_A=[U(A)/2-JU(A)]/[JT(A)-T(A)/2]\) exactly with a unit denominator. For fourth \(A\), \(\xi_A B(A)-\eta\) is an exact unit. For fourth \(v\), the true fifth fits with this fixed \(g_A\) have exact \(v\)-gcd \(T(v)\) (degrees 7,7), forbidden because \(v\) is fresh. This retains the lost projection fibre explicitly.

For \(D\ne0\), use the literal fourth fit \(B(v) D+\eta W=0\) if fourth is \(v\), or \(B(A)\mathcal U+\eta\mathcal T=0\) if fourth is \(A\). The resulting primary polynomials have \(A\)-degree three and seven. Use homogeneous evaluation at \((S,D)\) to form the two necessary fifth equations (3), paying only nonzero \(D,W\), head units, and \(B(A)\) in the actual fresh fourth \(A\) case (here \(B(A)\xi_A=\eta\ne0\)). When fifth is \(A\), keep \(\xi_A\mathcal T=-\mathcal U\) homogeneously, **not** an inverse of \(\mathcal T\).

For clarity the source's homogeneous lift uses \(U_h,T_h,B_h\) in degrees 2,3,1 at \((S,D)\), \(c_h=U_h W-T_h\), so \(g_v=c_h/(D^2 W)\), \(\delta_v=-T_h/(D^2W)\). Write \(L_F=D\mathcal F\), \(b_h=U(A)L_T-T(A)L_U\), \(O=T(A)[B(A)L_U+\eta L_T]\). When fourth is \(v\), clearing the two fifth comparisons by \(D^5 W^2 L_T^2\) in the generic chart gives terms
\[
 -D c_h T_h[\mathcal E_0(A)L_T+b_h \mathcal C(A)]L_T
 -c_h O\,Q_h L_T
 -D W\mathcal E_{4h} b_h[b_h-U(A)L_T] .
\]
Here \((\mathcal E_0,\mathcal C)=(E_0,C_e)\) or \((F_0,C_f)\); \(Q_h=T_h W\) or \(T_h[-S+U_2W]\) respectively; and \(\mathcal E_{4h}\) is the corresponding fourth scaled value of denominator \(D^4 W\). This expression is an exact necessary homogenized identity even when \(L_T=0\): it follows by multiplying the true fifth identity and substituting \(L_T b=b_h\) without division. When fourth is \(A\), the physical \(\delta_A=\eta T(A)/B(A)\) and \(c_A=m(A)/B(A)\) give the analogous two polynomials directly by (2)–(3), clearing \(B(A)^2 D^4 W^2\); in the actual strict-tap term the factor \(T(A)\) cancels against \(\delta_A=\eta T(A)/B(A)\), with \(T(A)\ne0\). This spells out why no projected polynomial is from a fictitious fifth input.

The exact in-\(u\) padded resultants of the primary against the two fifth polynomials determine a finite old factor set. The hardest AP fourth-\(A\) role has \(A\)-degrees \(7,24,24\) and padded old caps \(368,354\). After removing only already paid flat head factors, the two resultants' old gcd has degree 107 with nine irreducible factors of degrees \(1,1,3,5,11,11,14,21,21\). Restore *every* irreducible factor in its exact characteristic-zero coefficient algebra, strip only exact common primary factors of the required real units \(A,A-1,A-y,A-z,D,W,S-D,S-yD,S-zD,S-AD\), and, only for the literal fourth-\(A\) branch, \(B(A),m(A)\). Indeed there \(B(A)\xi_A=\eta\ne0\) and \(m(A)=B(A)g_4\ne0\). In the ordinary-fourth branch \(A\) is fifth; neither \(B(A)\) nor \(m(A)\) is assumed to be a unit, and neither is used to deflate. All four STAR and eight AP ordinary-fourth old factors retain primary degree two using the common guards alone. The resulting finite-free quotient by the monic primary is certified to have the two fifth cuts generate its unit ideal by a full-rank coefficient minor over a good rational prime. In the hard role the retained \(A\)-degrees are \(6,6,4,5,5,5,5,5,5\), with prime 211 giving full rank in each. The precise scalar read at each fixed algebra is restored rather than judged from a zero outer polynomial alone.

In the replay, integer polynomial padded resultants are interpolated at deterministic consecutive integers where both actual leading coefficients are nonzero. The degree cap is the Sylvester determinant cap from the literal \(A,u\) coefficients; the falling-factorial coefficient algorithm verifies exact integral division and compares one separate evaluation. Integer scalings come only from rational constants and known head denominators; the checker verifies this before forming the integer polynomials. In the restored finite free quotient, full modular rank does not require the unknown actual \(A,u\) to be integral: monic normalization and integral coefficient reductions give a nonzero determinant minor in characteristic zero, so the equations cannot have a common root there even over the reals. No actual potentially physical guard zero is dropped without the preceding derivation.

This exhausts the four-ordinary-label case. Combined with the earlier two/three-ordinary and end-six theorems, both original orientations exclude a triple contained entirely in an end seven. The exhaustive order is: quadratic ordinary profile; nonquadratic with ordinary sixth (old head all ordinary or already triple, the latter split by fourth); nonquadratic with triple at sixth (old head already triple or all ordinary with its independently restored zero denominator). None of these proofs excludes a spread-out triple.

### Exact immutable receipt

The standalone [exact checker](sdirk10-seven-weighted-dirty-all-dirty-end-seven-four-ordinary-check.py) is 27,037 UTF-8 bytes, SHA-256 `4c36efa10ae74a310dabd95c73c828a582b33920653f28fb16b676a0b87bc341`. Run assertion-enabled Python 3 with SymPy and no arguments. It exits zero with empty stderr and has 3,357-byte stdout SHA-256 `fd4a4d3004776e30a8d2b4e2ea20c30eb567cc4cb5ddd2a1ecaa359371779482`. Its final homogeneous blocks have the following \(A\)-degree and padded outer degree receipts and restored factor counts:
\[
\begin{array}{c|c|c|c}
 &(\deg_A C,\deg_A E,\deg_A F)&(\deg_u R_E,\deg_u R_F)&\text{restored factors}\\\hline
 {\rm STAR,\ fourth\ ordinary}&(3,36,35)&(30,30)&4\\
 {\rm STAR,\ fourth\ triple}&(7,24,24)&(56,42)&6\\
 {\rm AP,\ fourth\ ordinary}&(3,36,35)&(219,225)&8\\
 {\rm AP,\ fourth\ triple}&(7,24,24)&(368,354)&9
\end{array}
\]
Every restored retained quotient used prime 211. Their vector spaces are taken over \(\mathbb Q\) using \(1,u,\ldots,u^{d-1}\) from each exact monic old factor and the powers of \(A\) below the retained monic degree. The checker verifies the distinct formal modulus of each algebra before restoration. It builds the ideal span by starting at the two residues and closing under the two literal companion actions \(u,A\); a full-rank span modulo 211 certifies the same rank in characteristic zero. The standalone checker needs no external input. The previous two/three-ordinary proof and exact provider are unchanged. The corrected checker was independently reviewed and reproduced this complete output. This corrected packet supersedes the earlier four-ordinary proof and checker (`c0d6da9e` / `e6edaff5`); their matching historical output is not a substitute for the corrected run.

## A spread all-dirty triple with two early sightings needs a middle-straddling ordinary pair

**Result.** In the real strict width-fifteen ordinary order-ten seven-weighted-dirty all-dirty census, suppose both physical endpoint clocks are ordinary and the exceptional Gaussian clock is read in the first three actual stages from each end. At least one of the six ordinary two-stage fibres must cross each physical seven/eight separator. Thus the six ordinary pairs cannot all lie entirely on one side or the other of such a cut. This does not treat a head missing the exceptional clock, endpoints on that clock, or the possible spread placements with an ordinary pair crossing. It does not change the unrestricted real interval 15–17.

Use the tracked all-dirty census/complete intersection, the independent end-seven exclusion, and `SDIRK10-WIDTH15-ALL-WEIGHTED-REFLECTION.md` (census on main `886d3f5b9`). In the original physical coordinates let \(a\) be the exceptional Gaussian clock, let \(\gamma\ne0\) be the common diagonal, and put \(Jf(X)=\int_0^X f(t)\,dt\) and \(If=\int_0^1 f(t)\,dt\). In particular all weights and defects are nonzero; the six ordinary labels are pairwise different and not Gaussian. On the Gaussian triple the three defects are different, and for \(R=g^2-S(X)g+P(X)\), with \(S\) quadratic and \(P\) a nonzero multiple of the Gauss quartic cardinal at \(a\), we have
\[
  (g-h)R=\eta,\qquad h=-\eta b/\Delta,\qquad
  \Delta=w_aP(a)\ne0,\quad\eta\ne0.
\]
Here \(b\) is the triple's pooled weight and \(w_a\) the five-point Gauss weight at \(a\). \(R\) is a genuine grade-four stage profile supported exactly on the triple, with scalar trace \(P\), and none of its three actual reads is zero. No numerical ordering of the clocks is used.

### The two pure supports give one shared small projection

Use the genuine reflected tableau if the seven-stage side is last: the reflection preserves the original numerical fibres under \(X\mapsto1-X\), gives the literal reverse order with the same diagonal, and multiplies the true defects by a common nonzero scalar. Assume the first seven do not split an ordinary pair. Their number of triple members is odd, and cannot be three by the already proved end-seven theorem. Thus they have one triple member and three whole ordinary pairs; the last eight have two triple members and the other three pairs.

The physical first and last clocks are \(\gamma,1-\gamma\). The ordinary head companions, when the third label in each head is \(a\), are
\[
 \begin{split}
 r&\in\{4\gamma-a,\ 2a-\gamma,\ (a+\gamma)/2\},\\
 s&\in\{2-4\gamma-a,\ 2a+\gamma-1,\ (1+a-\gamma)/2\}.
 \end{split}
\]
These are the true STAR, AP with \(a\) second, and AP with \(a\) third, in forward and reverse head coordinates respectively, with the second line pulled back to original clocks. For STAR the two successor values can be interchanged because the relation is their sum. All earlier literal distinctness and AP guards are those of the paid order-ten head theorem; no interpolation claims that these scalar clock equations suffice.

Let \(v,w\) be the remaining ordinary labels in the first and second halves, respectively. Write
\[
 Q_L=(X-\gamma)(X-r),\quad Q_R=(X-1+\gamma)(X-s),\quad
 D_L=Q_L(X-v),\quad D_R=Q_R(X-w).
\]
The necessary scalar system below uses only these hulls and the genuine separate supports. First, \(m_k=I[X^k(X-a)Q_LQ_R]\) for \(0\le k\le4\) satisfies
\[
 m_{k+2}-(v+w)m_{k+1}+vw\,m_k=0\quad(k=0,1,2),
\]
by the actual degree-nine pure quadrature since the whole seven-label hull vanishes on all stages. Second, the two true pure grade-four profiles \(F_L=(X-a)D_R\), \(F_R=(X-a)D_L\) are supported respectively on the first and second halves. The true primitive of \(F_R\) is zero on the left half by literal triangularity; hence the genuine grade-nine paired product gives
\[
                             I[F_L JF_R]=0.                    \tag{1}
\]
Write \((v_0,v_1,v_2)=(m_0,m_1,m_2)\times(m_1,m_2,m_3)\). It is proportional to \((vw,-(v+w),1)\) on any physical candidate, allowing the zero cofactor vector. The third moment equation gives \(v_0m_2+v_1m_3+v_2m_4=0\). Put \(L=(X-a)Q_L,\ U_R=(X-a)Q_R\), and let
\[
 (c_0,c_v,c_w,c_p)=I[XU_RJ(XL),\ XU_RJL,\ U_RJ(XL),\ U_RJL]
\]
entrywise. Equation (1) is \(c_0-vc_v-wc_w+vw c_p=0\). With \(A=c_w-c_v,\ C=v_2c_0+v_1c_w+v_0c_p\), it gives \(C+v_2A v=0\). Together with \(v_2v^2+v_1v+v_0=0\), this pays
\[
                           C^2-v_1 A C+v_0v_2 A^2=0.          \tag{2}
\]
No Cramer or slope inverse is needed: the proportional cofactor identity gives (2) including the zero cofactor vector. The two exact univariate polynomials have gcd one in all nine noncentral roles over the quartic Gauss field (degrees \(12,24\)), and in all six unequal centered roles over \(\mathbb Q\) (degrees \(11,24\)). The noncentral field is the irreducible factor of the literal five-point Gauss polynomial other than \(2a-1\); this is one exact calculation for all its conjugate real labels. There are no discarded roots in these fifteen gcd checks.

### Same centered head types: locate the only remaining left clock

Now \(a=1/2\) and both end formulas have the same type. Centered AP with \(a\) second puts \(r=1-\gamma\), which is the other endpoint's ordinary label and already splits a pair across the cut. The other two cases have \(r-a=d_*=4u+1\) (STAR) or \(d_*=u/2\) (AP with \(a\) third), where \(u=\gamma-a\); their opposite ordinary companion is \(s=1-r\).

Set \(Y=X-a\). Reflecting the two remaining roots of \(D_LD_R\) gives another monic quadratic with the same three pure moments, since \((X-a)Q_LQ_R\) is odd about \(a\). Uniqueness is exact: evaluate the moments by the five-point Gauss rule. The centered value is killed and the other four multipliers \((X-a)Q_LQ_R\) at the Gaussian nodes are nonzero. The three-by-four matrix of marks is Vandermonde with nonzero diagonal scaling, so its kernel is a line, and evaluation on four distinct nodes is injective on quadratics. Thus the two remaining roots are \(a+z,a-z\) in their actual left/right roles. This also shows that, writing
\[
 D=I[Y^2(Y^2-u^2)(Y^2-d_*^2)],\qquad
 N=I[Y^4(Y^2-u^2)(Y^2-d_*^2)],
\]
we have \(D\ne0\): if \(D=0\), the constant polynomial would satisfy the same three pure moment rows, contrary to uniqueness of their projective quadratic. The middle moment pays \(Dz^2=N\).

The pure primitive (1), with
\(F_R=Y(Y-u)(Y-d_*)(Y-z)\), \(F_L=Y(Y+u)(Y+d_*)(Y+z)\), is a quadratic \(f_0+f_1z+f_2z^2\). Set \(C_0=D f_0+N f_2,\ C_1=D f_1\). The necessary old polynomial \(D C_0^2-N C_1^2\) has exact degree twenty in both roles. Strip only factors of
\[
       DN\,u\,\gamma\,d_*(u^2-d_*^2)(N-Du^2)(N-Dd_*^2).
\]
All are actual units: \(z^2=N/D\), and the six ordinary labels \(a\pm u,a\pm d_*,a\pm z\) are all different and noncentral. Each retained monic polynomial has degree sixteen. All following pivots are tested in each entire finite algebra; no real root is selected or dropped. In particular \(C_1\) is a unit there, and \(z=-C_0/C_1\) restores the literal left choice.

### A true mixed grade-four support pays the final triple relation

Write \(P=p Q\) with \(Q=1008Y^4-280Y^2+15\), so \(w_a=I Q/Q(a)=64/225\). Let \(g_0,g_r,g_*\) be the genuine known original defects at the first head's \(\gamma,r,a\), with the physical normalization \(g=A_{\rm RK}c-c^2/2\). The opposite head is the same STAR or AP type, has the same \(\gamma\), and uses the same three values in its own reflected coordinates. Its true defects there are consequently these very three values; in original coordinates the corresponding defects are \(g_0/k,g_r/k,g_*/k\) for the single genuine nonzero reflection scale \(k\). The two head observations at \(a\) are on distinct triple stages, and their actual defects differ, so \(k\ne1\).

At each of the two symmetric pairs of ordinary labels, the other defect within a fibre is its product \(pQ\) divided by the one just read. The odd part of the genuine quadratic \(S\), after cancelling \(k-1\), then gives
\[
 T=kp=\frac{g_0/u-g_r/d_*}{Q(\gamma)/(g_0u)-Q(r)/(g_r d_*)}.
\]
The even part evaluated at \(u,d_*\) gives \(S(a)=(1+k)C/(2k)\), where
\[
 C=\frac{[g_0+TQ(\gamma)/g_0]d_*^2-[g_r+TQ(r)/g_r]u^2}{d_*^2-u^2}.
\]
The additional odd denominator is actually a unit on the entire restored quotient, as certified. Set \(A_*=g_*^2-C g_*/2,\ E_*=TQ(a)-C g_*/2\). For the two chronological head reads at \(a\) the true values of \(R\) are
\[
                   R_1=(kA_*+E_*)/k,\qquad R_2=(A_*+kE_*)/k^2 .
\]

The true grade-four profile \(D_L-D_L(a)R/R_1\) is zero on the first seven (all three ordinary pairs and the one literal triple member), so its paired primitive against \(F_L\) is zero by the same causal argument as (1). Its scalar trace gives a single affine equation for \(k\):
\[
 (kA_*+E_*) I[F_L JD_L]-D_L(a)T I[F_L JQ]=0.
\]
The actual slope is a unit on the restored quotient; no assumption on its sign or on the triple's pooled weight enters. Recover that weight as \(b=I(D_LD_R)/(D_L(a)D_R(a))\) from the ordinary degree-six scalar cardinal. The triple identity quoted at the start implies the following necessarily zero quantity from these two actual head reads, by eliminating \(\eta\) without dividing by \(b\) or \(\Delta-bR_i\):
\[
             g_*R_1(\Delta-bR_2)-(g_*/k)R_2(\Delta-bR_1),\qquad
             \Delta=w_a TQ(a)/k .
\]
The exact checker proves this quantity is a **unit** in both retained algebras. All coefficient denominators and all pivots are units at the good prime 211. Reducing the monic degree-sixteen coefficient algebra gives a finite free module of unchanged rank, and a modular unit has invertible multiplication determinant in characteristic zero. This is not reduction of an actual unknown real clock or defect. It closes the two same-type centered roles and proves the scoped statement.

### Exact immutable replay

Run assertion-enabled Python 3 with SymPy, no arguments. The standalone source [exact checker](sdirk10-seven-weighted-dirty-all-dirty-middle-pair-straddler-check.py) is 6,162 UTF-8 bytes, SHA-256 `c0e4e101bb5879c984da20c487a0fa305d2c0ef16caaad3e1b8287ba6a97ec88`. Independent replay exited zero, empty stderr, four lines / 434 bytes stdout SHA-256 `4671536d34f11262a13cb6b259e1230dd3d28141e4e0a6ee23447f0c61bc02c0`: nine offcenter \((12,24)\), six mixed centered \((11,24)\), and two centered same-role \(20\to16\) restorations with the p211 units. It does not import or change old runners. The necessary cut (1) and the cofactor argument work without either early sighting, but the finite role sets above do not.

## Middle no-straddler continuation: a missing head

**Result.** Under the same real strict width-fifteen, ordinary order-ten seven-weighted-dirty all-dirty census, retain **ordinary physical endpoints**. If no ordinary pair crosses a seven/eight separator, and at least one true end head misses the exceptional Gaussian clock, these heads must **both** miss it and **both** be AP. Combining with the tracked two-sighting middle-cut theorem, the only surviving ordinary-endpoint no-straddler chart has two actual AP heads with neither seeing the Gaussian label. This does not exclude that chart, endpoints on the Gaussian triple, or any straddling chart. The unrestricted real interval remains 15–17.

Use the actual all-weighted reflection, the complete-intersection description and the end-seven exclusion already used in the tracked two-sighting proof (base Git `9904036fd`). At a middle cut with no ordinary split, the two sides contain three complete ordinary pairs each, and one and two members of the triple, respectively; the seven-stage side has one. Indeed that side contains an odd number of triple members and the already proved end-seven theorem forbids three. Let \(a\) be the exceptional Gaussian label, \(t=\gamma\ne0\) the diagonal, and \(e=1-t\) the original final clock. \(D_L,D_R\) denote the monic cubic hulls of the three ordinary labels on each side. The coordinates throughout are the original physical clocks, not ones divided by \(\gamma\) except where explicitly stated.

### The same two paid supports

Use the genuine reflection to put a missing head on the left when convenient. The pure equations below are valid for either order of side sizes: \(F_R=(X-a)D_L\) is zero throughout the left side and \(F_L=(X-a)D_R\) throughout the right. With \(If=\int_0^1 f,\ Jf(X)=\int_0^X f\), pure moment exactness and true causality give
\[
 I[X^j(X-a)D_LD_R]=0\quad (0\le j\le2),\qquad
 I[(X-a)D_R J((X-a)D_L)]=0.                         \tag{1}
\]
The last equality is the genuine grade-nine paired primitive on the two supports, not a comparison of unordered clocks.

A missing STAR head has the three ordinary clocks \(t,y,z\) with \(y+z=4t\), so \(D_L=(X-t)(X^2-4tX+p)\), with actual product \(p=yz\). A missing AP head instead has \(D_L=(X-t)(X-t-v)(X-t-2v)\), with literal physical gap \(v\). For a reverse head that sees \(a\), its other old ordinary label in original coordinates is
\[
       r=2-4t-a,\quad 2a+t-1,\quad (1+a-t)/2
\]
in STAR, AP with \(a\) second, and AP with \(a\) third, respectively. Its right hull is \(D_R=(X-e)(X-r)(X-w)\). At \(a=1/2\) the AP-second case would put \(r=t\) and split that ordinary pair, so is forbidden outright. For a missing STAR reverse head, \(D_R=(X-e)(X^2-(2-4t)X+w)\), now with \(w\) its two-companion product. These are the actual ordered head relations, with STAR swap affecting neither formula.

### Missing STAR: small exact kernel coordinates

With the first shape on the left and either displayed linear shape on the right, (1) is a four-by-four system on \((1,p,w,pw)\), with coefficients polynomial in \(t\). Its determinant must vanish. The cofactor row vector from any three rows is zero, or is proportional to \((1,p,w,pw)\) if rank is three. In both cases its entries satisfy the homogeneous relation \(z_0z_3-z_1z_2=0\); lower rank needs no recovery. Thus the determinant and all four such scalar relations are genuinely necessary. Their gcd is one over the noncentral quartic Gauss field for all three opposite sighting types, and over \(\mathbb Q\) for the two allowed centered sighting types. For neither head seeing \(a\) with both STAR, the same exact gcd excludes the noncentral role; the centered role is restored below. No leading coefficient or exceptional clock factor is removed in these exact gcd checks.

### Missing AP: the leading clusters pay the outer cap

With the literal AP gap \(v\) on the left and either linear right shape, (1) gives four rows on \((1,w)\). The six two-by-two minors have \(v\)-degree at most four. Total degrees in \((t,v)\) are at most \(d=10\) for a sighting on the right, and \(d=9\) for a missing STAR on the right. Indeed the left input has total coefficient degree at most three. For a sighting the two right columns both have \(t\)-degree at most two; for a missing STAR they have degrees at most two and one. Integration and scalar primitivation do not enlarge these bounds.

Use the fixed pair of minors with row numbers \((0,1),(1,3)\) as the primary padded resultant. At \(h=1/t\), write \(v=\xi/h\) and multiply each minor by \(h^d\). Their reductions at \(h=0\) are nonzero constant multiples of
\[
                         (1+\xi)^2(1+2\xi)^2.
\]
The shape follows from the highest coefficient terms of the actual left input; the nonzero coefficients are also verified at the good place below. At either center \(\xi=\sigma=-1,-1/2\), substitute \(\xi=\sigma+hZ\). The scaled left input \(h^3(X-a)D_L(X)\) then has an \(h\)-factor from \(X-t-v\) or \(X-t-2v\), respectively. After scaling the two right columns by their respective degrees, **every entry** in the minor therefore has an \(h\)-factor under this substitution. Thus each scaled minor is divisible by \(h^2\) there.

Here is the paid valuation. In the formal ring in \(h\), monic-normalize each scaled minor using its unit leading coefficient and factor at the two coprime double centers by Hensel. Each monic degree-two factor, evaluated at its own \(\sigma+hZ\), is divisible by \(h^2\), because the other factor is a unit there. Dividing by \(h^2\) gives a monic integral polynomial in \(Z\); simplicity within either double cluster is not assumed. The resultant of the two same-center factors contributes \(h^4\), by this affine variable change; cross-center resultants are units. Thus the scaled resultant has valuation at least eight. Since rescaling \(v=\xi/h\) in two quartics and scaling their values multiplies the original resultant evaluated at \(t=1/h\) by \(h^{8d-16}\), the original \(t\)-degree is at most \(8d-24\), i.e. 56 or 48.

At 211, use \(a=55\) at a simple place of the irreducible noncentral quartic, and \(a=1/2\) for the centered roles. All six inner minor degrees are exactly four there, so their padded resultant reductions are the literal ones. The chosen primary has full degree 56 or 48, attaining the characteristic-zero cap just proved, and the gcd of its reduction and the four other resultants of the same first minor against the remaining minors is one. There are five right-sighting roles and two missing-STAR roles at these places. Localize the algebraic coefficient ring at the chosen prime. The primary is monic after division by a unit, and in its finite free algebra the other reductions generate the unit ideal. Lifting a full coefficient rank minor, or using Nakayama on the finite module quotient, proves unit generation in characteristic zero. A physical common root cannot survive. No root of an unknown real old clock or gap is assumed integral, and no factor is discarded on the strength of residue data.

### Both heads miss \(a\), both STAR, and \(a=1/2\)

For the following restoration orient the **seven-stage** side first, so it has the only left triple member. Put \(Y=X-1/2\), \(u=t-1/2\), \(s=4u+1\). The two physical hulls have the form
\[
 D_L=(Y-u)(Y^2-sY+p),\qquad
 D_R=(Y+u)(Y^2+sY+q).
\]
The odd part of \(D_LD_R\) is \(s(p-q)Y(Y^2-u^2)\). The constant and \(Y^2\) marks on \(Y D_LD_R\) imply either \(s=0\) or \(p=q\): the two moments \(I[Y^2(Y^2-u^2)]\), \(I[Y^4(Y^2-u^2)]\) cannot both be zero (their respective required ratios for \(u^2\) are \(3/20,5/28\)).

In the mirror branch \(p=q\), the remaining pure \(Y\)-mark and the actual primitive in (1) are two quadratics in \(p\). Their \(p\)-resultant has degree 12 in \(u\). Subtract their quadratic-leading cross; its coefficient of \(p\) is a unit modulo that resultant, so the actual product is recovered without losing any root. At the special \(s=0\), \(t=1/4\), the same two equations are bilinear in \(p,q\), and the \(q\)-resultant gives a degree-two monic old polynomial in \(p\). The actual \(q\) is restored by the pure equation with a unit slope. All restoration and following read units are certified at 211 in the entire monic quotients.

Both literal fourths must be at \(a\). To see this, in its own head coordinates the STAR fit uses \(U_{\rm norm}(x)=2x-1-x^2/2\), \(\kappa= y_{\rm norm}z_{\rm norm}-2\), \(B(x)=[4(1+(x-1)/\kappa)+x-9]/3\). \(B(1)=-4/3\); the norm of \(B\) at its two actual other old clocks and \(B(a/t)\) are units in the two finite algebras, in both heads. A fourth ordinary read could only be a repeat from its own half. It has the other, unequal defect of that fibre, and this contradicts \(B(v)(g_4-U_{\rm norm}(v))=\eta T(v)\) with the old hull \(T(v)=0\) and \(B(v)\ne0\). The only new clock is the triple. Its actual fourth value is \(t^2(\mu U_{\rm norm})(a/t)/B(a/t)\) in original physical defect units.

Let \(Q(Y)=1008Y^4-280Y^2+15\), \(P=bQ\) the genuine ordinary defect-product quartic (\(b\ne0\)), and \(k\ne0\) the genuine relative reverse defect scale. In the mirror branch the two heads have the same numeric clocks and STAR shapes **in their own directions**, so the \(t^2U_{\rm norm}(X/t)\) defect reads agree in their own directions. If \(k=1\), their two actual Gaussian fourth defects agree, contradicting distinct values on the triple. If \(k\ne1\), put \(U(Y)=t^2 U_{\rm norm}((Y+1/2)/t)\). At each of the three original left old labels, the opposite read at \(-Y\) is \(U(Y)/k\) in original defect units. The odd part of the true quadratic \(S\), using the product \(bQ\) at both labels and cancelling \(k-1\), forces the three remainders of
\[
                            U^2,\ Q,\ YU\pmod {D_L}
\]
to be linearly dependent: \(U^2-kbQ\) must be a scalar multiple of \(YU\) there. Their actual three-coefficient determinant is a unit on the degree-12 quotient at 211. This eliminates both possible scales.

For \(s=0\) the old companion pairs are each symmetric around \(a\); in the true STAR head \(U(Y)=1/16-Y^2/2\). The values of \(S\) at the two left companion points agree (their actual \(g\) and their product agree), so \(S\) is even. Set \(\xi_0=u^2=1/16,\ \xi_L=-p,\ \xi_R=-q\), all distinct by the literal geometry. If \(k=1\), the affine polynomials \(S\) and \(U\) in \(\xi=Y^2\) would satisfy \((S-U)U=bQ\) at those three distinct squared clocks, hence identically. This is impossible since \(U\) vanishes at \(\xi=1/8\) and \(Q\) does not. For \(k\ne1\), compare the two endpoint \(S\)-values to earn \(T=kb=U(\xi_0)^2/Q(\xi_0)\). Let \(\ell(\xi)\) be the linear interpolation of \(TQ/U\) at \(\xi_0,\xi_L\). Then \(S=U+\ell/k\), and the right companion reads give
\[
       k[U(\xi_R)-TQ(\xi_R)/U(\xi_R)]=U(\xi_R)-\ell(\xi_R).
\]
The indicated affine slope is a unit on the degree-two quotient. With the actual left fourth defect \(g_*\) just determined, \(R_*=g_*^2-S(0)g_*+bQ(0)\) is its nonzero true \(R\)-read. The genuine grade-four profile \(D_L-D_L(a)R/R_*\) is zero throughout the left seven, so the same literal support argument as (1) requires
\[
             R_* I[F_L JD_L]-D_L(a)b I[F_L JQ]=0 .
\]
This actual one-sided primitive is a unit in the retained degree-two algebra at 211. It excludes the special branch without assigning any individual output weight.

## The last ordinary-endpoint no-straddler case: two AP heads missing the triple

**Result.** In the real strict fifteen-stage ordinary order-ten seven-weighted-dirty all-dirty census, assume ordinary endpoints and no ordinary pair split by a physical seven/eight separator. The residual in which both end heads are AP and neither sees the exceptional Gaussian label is impossible. In conjunction with the two-sighting theorem and the separately frozen missing-heads proof, this forces an ordinary pair across each seven/eight separator at ordinary endpoints. Endpoints on the triple, all straddling charts, and unrestricted 15–17 are unchanged.

Use the same literal paired supports as in the missing-heads proof. Orient the seven-side first (using the genuine all-weighted reflection), so it contains one triple site and three whole ordinary pairs, and the eight-side contains two triple sites and the other three pairs. In the shifted physical coordinate \(Y=X-1/2\), put \(u=\gamma-1/2\), \(a_0=a-1/2\). Write \(I\) for integration from \(-1/2\) to \(1/2\), and \(J\) for the primitive from \(-1/2\). If \(D_L,D_R\) are the monic cubics of the respective ordinary labels, pure quadrature and the two genuine degree-four supports give
\[
 I[Y^j(Y-a_0)D_LD_R]=0\quad(j=0,1,2),\qquad
 I[(Y-a_0)D_R J((Y-a_0)D_L)]=0.                      \tag{1}
\]
No chronological position is ordered numerically. Let \(v,w\) be the actual AP gaps in physical coordinates in the two directions. Then
\[
 D_L=(Y-u)(Y-u-v)(Y-u-2v),\quad
 D_R=(Y+u)(Y+u+w)(Y+u+2w).
\]

### One short signed moment relation

Define the companion sums \(A=2u+3v,\ B=2u+3w\), their product \(m=AB\), difference \(z=B-A\), and sum \(s=A+B\). The companion products are \((2A^2+uA-u^2)/9\) and \((2B^2+uB-u^2)/9\). Thus
\[
 D_LD_R=(Y^2-u^2)\big[Y^4+E Y^2+F+zY(Y^2-c)\big],
 \quad c=(2m+u^2)/9,
\]
\[
 E=(2s^2+us-2u^2-13m)/9,\quad
 F=(4m^2+2ums-2u^2s^2+5u^2m-u^3s+u^4)/81.
\]
For \(L_j=I[(Y^2-u^2)Y^{2j}]\), write \(A_j=L_{j+2}+E L_{j+1}+F L_j\), \(B_j=z(L_{j+2}-cL_{j+1})\). The three pure marks in (1) say \(B_0=a_0 A_0,\ A_1=a_0 B_0,\ B_1=a_0 A_1\).

When \(a_0=0\), if \(z\ne0\) then \(B_0=B_1=0\) says the monic \((Z-u^2)(Z-c)\) is orthogonal to \(1,Z\) for the positive measure \(Y^2dY\) in \(Z=Y^2\). The two noncentral Gaussian squares are exactly its two roots: the monic polynomial with those roots is orthogonal by the degree-five Gauss polynomial against \(Y,Y^3\), and uniqueness follows from the positive square test. In particular \(u^2\) would be a Gaussian square, impossible at an ordinary endpoint. Hence every centered candidate has \(z=0\).

When \(a_0\ne0,\ z\ne0\), let \(c_G=5/18-a_0^2\), the other noncentral Gaussian square. In centered moments \(M_j=I[Y^{2j}]\), its orthogonality gives \(M_3-a_0^2M_2=c_G(M_2-a_0^2M_1)\) and \(M_4-a_0^2M_3=c_G(M_3-a_0^2M_2)\). Since \(B_1=a_0^2B_0\), we get
\[
 (c_G-c)(L_2-a_0^2L_1)=0,\qquad
 L_2-a_0^2L_1=(c_G-u^2)(M_2-a_0^2M_1)\ne0.
\]
Indeed if \(M_2-a_0^2M_1=0\) the next such moment is zero too by Gaussian orthogonality, contradicting the same positive square test for \(Z-a_0^2\); and \(u^2=c_G\) would be Gaussian. Therefore \(c=c_G\), giving \(m=(9c_G-u^2)/2\) without any unknown denominator. Also
\[
 \ell=L_2-c_G L_1=(a_0^2-u^2)(M_2-c_G M_1)\ne0
\]
by the same argument. The remaining pure relations are the quadratic and quartic in \(s\)
\[
       A_1-a_0^2 A_0=0,\qquad (s^2-4m)\ell^2-a_0^2 A_0^2=0 .
\]
Their exact resultant in \(u\) has degree 32 over the noncentral Gauss field. The linear subresultant has leading coefficient coprime to the whole old polynomial, so it restores \(s\); then \(z=a_0 A_0/\ell\) restores both literal heads. On the degree-32 monic algebra at 211, with \(a=55\) at the Gauss coefficient place, the true pure primitive in (1) is a unit. This eliminates the skew role without a bank of raw gap resultants.

### The two mirror checks

With \(z=0\), write the common companion sum as \(A=B\). The two hulls are reflections about \(Y=0\). For \(a_0\ne0\), the pure marks from (1) are \(I[D_LD_R]=I[Y^2D_LD_R]=0\). For \(a_0=0\), use the one pure mark \(I[Y^2D_LD_R]=0\) and the true primitive in (1). Each is a pair of quartics in \(A\), with exact degree-24 \(u\)-resultant. In both, the true linear subresultant has unit leading coefficient on the old algebra and restores \(A\). At \(a_0\ne0\) the pure primitive itself is a unit at the same coefficient place 211; no first-four condition is needed.

For the centered mirror, use the signed fourth argument of the centered STAR mirror proof, now with the genuine AP defect interpolant \(U_{\rm norm}\) from the literal normalized gap \((A-2u)/(3\gamma)\). The exact quotient checks the true \(B\) at all three actual old clocks and at the fresh Gaussian clock \(a/\gamma\) as units; the AP \(H,\kappa\) denominators are tested there too. An ordinary fourth in its own half would repeat an old clock with the other unequal defect, contrary to its true relation \(B(g_4-U_{\rm norm})=\eta T\) at \(T=0\). Thus both literal fourths are at \(a\), each with actual defect fixed by the same normalized fourth fit in its own direction.

The genuine reverse defect scale \(k\) cannot be one, since then these two physical triple defects would be equal. Otherwise put \(U(Y)=\gamma^2 U_{\rm norm}((Y+1/2)/\gamma)\) and use the same genuine quadratic \(S\) of ordinary pair sums. At the three original left old roots its odd part, after cancelling \(k-1\), forces \(U(Y)^2-kbQ(Y)\) to be a scalar multiple of \(YU(Y)\) modulo \(D_L\), where \(P=bQ\) and \(Q=1008Y^4-280Y^2+15\) is even. Indeed the opposite observed defect is \(U(Y)/k\) at \(-Y\) and the products at the two mirrored labels agree; no individual signed weight is inverted. The three coefficient remainders of \(U^2,Q,YU\) therefore have zero determinant. That determinant is a unit on the centered degree-24 algebra at 211. This pays the last physical role.

All resultants and linear subresultants stated here are formed in characteristic zero before the monic restorations. At 211 each coefficient polynomial retains the monic rank, and every inverse is a modular unit in the whole finite algebra, so the corresponding characteristic-zero multiplication map is invertible. In particular none of the real gaps is reduced, and neither real old roots nor modular collision factors are dropped.

### Exact shared source and coverage

[shared exact checker](sdirk10-seven-weighted-dirty-all-dirty-middle-pair-straddler-check.py) has 16,096 UTF-8 bytes, SHA-256 `269eba3e070d8aaae78c26f817fd5828c61d00a83f1e9d05c5885e131774e5bd`. This extends the single missing-heads successor, preserving both its existing stdout streams. Run with assertion-enabled Python 3/SymPy. The four exact executions exited zero with empty stderr:
- default 434 bytes, SHA-256 `4671536d34f11262a13cb6b259e1230dd3d28141e4e0a6ee23447f0c61bc02c0`;
- `--missing-heads` 680 bytes, `0a29533be8b89f93e62014d7bd5e329c9b10a532c6cc411d545b39909b31c408`;
- `--both-ap-neither` 633 bytes, `3afa61b449fd30764c27252ad19694509c11a9e9d8561edf0afc3b667905c06b`;
- both flags 879 bytes, `7ecad3dcb6688a9049a97d8580407b76576b1c808f628d58d2addeca2d0d1ff1`.

The preceding two-sighting proof is unchanged. The missing-heads argument covers exactly one sighting and the neither-sighting cases with at least one STAR; the last argument covers the neither-sighting AP/AP. The union only imposes an ordinary pair splitting across the stated cuts in the all-dirty census with ordinary endpoints. Independent replay verified all four modes and preserved historical stdout.

## Triple endpoints: a symmetric STAR pair of half hulls is impossible

**Result.** In the real strict fifteen-stage ordinary order-ten seven-weighted-dirty all-dirty census, suppose an endpoint lies on the exceptional Gaussian triple. At a physical seven/eight separator, suppose all ordinary pairs are confined to one side or the other, the two ordinary cubic hulls are reflections of one another, and both actual end heads are STAR. These conditions are impossible. This uses mirror-related **numerical hulls**, not numerical symmetry of the whole tableau. It leaves the nonmirror and AP endpoint-triple cases open. The unrestricted real interval remains 15–17.

Use the same genuine all-weighted reflection, complete-intersection and grade-four support properties as the tracked middle-cut proof (base `3d65cc3ce`). An endpoint on the only Gaussian physical label puts both endpoints there: the first clock is \(\gamma\), the last is \(1-\gamma\), and the Gauss set is symmetric. Thus \(a=\gamma=1/2\). Orient the seven-side first by genuine reflection if needed. That side contains one triple stage, precisely the first, and three whole ordinary pairs: its number of triple sites is odd, and it cannot already include the other endpoint. In the centered physical coordinate \(Y=X-1/2\), let \(I\) integrate over \([-1/2,1/2]\) and \(J\) take the primitive from \(-1/2\). The two STAR successor clocks in either head sum to \(4\gamma=2\) in that direction. Their centered values therefore sum to \(1\). In the reflected cubic set of three distinct ordinary labels at most one pair has sum \(1\), since two different such pairs would share one value and force equality of the other. Consequently the two actual STAR heads use corresponding pairs in the reflected coordinates. Write their product \(p\) and the unread left label \(r\); the true half hulls are
\[
 D_L=(Y^2-Y+p)(Y-r),\qquad D_R=(Y^2+Y+p)(Y+r).
\]

### One shared degree-eight clock algebra

The \(Y\)-mark on the true node polynomial \(Y D_LD_R\) gives \(D r^2=N\), where
\[
 Q_s=(Y^2-Y+p)(Y^2+Y+p),\qquad D=I(Y^2 Q_s),\quad N=I(Y^4 Q_s).
\]
Here \(D\ne0\). If it were zero, \(N=0\) also; then \(Q_s\), a monic quadratic in \(Y^2\), is orthogonal to \(1,Y^2\) for the positive measure \(Y^2dY\). Uniqueness of that monic quadratic (by the positive square test) identifies it with the monic centered Gaussian quartic, since the centered Gaussian quintic is orthogonal to \(Y,Y^3\). Its roots would make the two ordinary heads Gaussian, forbidden.

The literal grade-four profiles \(F_L=Y D_R\) and \(F_R=Y D_L\) are supported on opposite halves. The true paired primitive, using the stage-zero reads of \(F_R\) on the left, therefore pays \(I(F_L J F_R)=0\). This is quadratic in \(r\), say \(f_0+f_1r+f_2r^2=0\), so
\[
 C_0+C_1r=0,\quad C_0=D f_0+N f_2,\quad C_1=D f_1,\qquad
 D C_0^2-N C_1^2=0.
\]
The last polynomial has degree ten in \(p\). Remove only the exact factors of the proved unit \(D\). The retained monic polynomial has degree eight, with \(C_1\) coprime to it; thus \(r=-C_0/C_1\) is the actual left choice. No root is dropped on residue evidence.

### Signed endpoint readings on that algebra

Put \(Q=1008Y^4-280Y^2+15\) and write the true ordinary defect-product quartic \(P=bQ\). Let \(k\ne0\) be the true reversed-to-original defect scale. The two head readings at their own first (triple) coordinates are both \(g_*=\gamma^2/2=1/8\), so their original defects are \(g_*,g_*/k\) at different triple sites. In particular \(k\ne1\).

At either ordinary STAR companion on the left the genuine physical defect is \(g=1/8+p/2\): the physical STAR model is \(1/8+Y/2-Y^2/2\). Its mirrored companion observed from the other head has original defect \(g/k\). All these values are nonzero by the census. Modulo \(Y^2-Y+p\), the quartic \(Q\) is \(A Y+B\), with \(A=728-2016p,\ B=1008p^2-728p+15\). Set \(T=kb\). The true quadratic pair-sum polynomial \(S\) satisfies at those two companion values
\[
 S(Y)=g+bQ(Y)/g,\qquad S(-Y)=g/k+kbQ(Y)/g .
\]
Their odd parts, dividing by the nonzero \(Y\)'s and cancelling only \(k-1\), force \(g^2=TB\). Thus \(T=g^2/B\) is determined, including the unit \(B\). Their even parts give
\[
 S(0)=\frac{1+k}{2k}\,C,\qquad C=2g+TAp/g .
\]
Indeed \(Y=Y^2+p\) on the companions, and their squared values differ. This uses no inverse of \(k+1\).

Write \(A_*=g_*^2-Cg_*/2,\ E_*=15T-Cg_*/2\). For \(R=g_{\mathrm{site}}^2-S(Y)g_{\mathrm{site}}+P(Y)\), the two actual endpoint values are \(R_1=(kA_*+E_*)/k,\ R_2=(A_*+kE_*)/k^2\). The true grade-four input \(D_L-D_L(0)R/R_1\) vanishes through the left side (three ordinary pairs and precisely the first triple site, with \(R_1\ne0\)). Thus its paired primitive against \(F_L\) gives the actual affine scale equation
\[
    (kA_*+E_*) I(F_L JD_L)-D_L(0)T I(F_L JQ)=0 .
\]
Its slope is a unit on the retained degree-eight quotient, so the true scale is recovered with no hidden exceptional real fibre.

The actual triple cubic gives \((g_{\mathrm{site}}-h)R=\beta\) with \(h=-\beta b_a/\Delta,\ \Delta=w_a P(0)\ne0\), where \(b_a=I(D_LD_R)/(D_L(0)D_R(0))\) is the true pooled triple weight and \(w_a=I Q/Q(0)\) is its Gaussian weight. Eliminating \(\beta\) by the **two literal endpoints** now requires
\[
       g_* R_1(\Delta-b_a R_2)-(g_*/k)R_2(\Delta-b_a R_1)=0 .
\]
No inverse of \(b_a\) or \(\Delta-b_aR_i\) is used. The exact checker proves all used pivots and this final expression are units in the retained monic degree-eight algebra at 211. Unit multiplication determinants at this good place lift to characteristic zero, so the two actual readings contradict. Nothing is inferred from reduction of an unknown real \(p,r,k\).

### Exact single insertion

The [shared checker](sdirk10-seven-weighted-dirty-all-dirty-middle-pair-straddler-check.py) is 17,530 UTF-8 bytes, SHA-256 `0bd373d7928aa456a9211822037ba4af83b139cabc444fffffbf63eb50db0aec`. It adds one function and optional dispatch to the tracked 16,096-byte shared runner `269eba3e070d8aaae78c26f817fd5828c61d00a83f1e9d05c5885e131774e5bd`; the monic quotient provider is reused and no old function or selector is changed. Assertion-enabled Python 3/SymPy with `--endpoint-triple-mirror-star` exits zero, empty stderr; stdout 508 bytes SHA `2d3de841082889cdbe0f89b67bcf01c649d7ba609c3da9357f3c1d3e78d85009`, including the unchanged 434-byte default prefix `4671536d34f11262a13cb6b259e1230dd3d28141e4e0a6ee23447f0c61bc02c0`. The added line alone is 74 bytes, `4104b28d440da7c5292fd9bed84ddb2b66c4f594d6d80ff2e92f8dbe7e0c6f92`. Independent replay matched that output and reproduced the default and previous combined modes byte-for-byte.

## Triple endpoints with no ordinary straddler: the nonmirror STAR exit

**Result.** In the real strict width-15 ordinary order-ten seven-weighted-dirty all-dirty census, suppose an endpoint is on the exceptional Gaussian triple and no ordinary pair straddles a physical seven/eight cut. If both actual end heads are STAR, the previously excluded mirror case is not the only obstruction: the nonmirror case is impossible as well. This does not exclude endpoint heads with AP at either end, or any straddler. The unrestricted real interval remains 15–17.

Use the same all-weighted reflection, complete-intersection census, and paid grade-four support as the published mirror case (main 10d2622c2). An endpoint on the triple puts both endpoints there and gives \(a=\gamma=1/2\). By true reflection orient the seven side first; it has one triple site (the first), and three complete ordinary pairs. In \(Y=X-1/2\), let \(I\) be integration on \([-1/2,1/2]\) and \(J\) the primitive from \(-1/2\). The two literal STAR companions in their own centered orientation sum to one. Thus the actual half hulls, not presumed mirror-related, have the form
\[
 D_L=(Y^2-Y+p)(Y-v),\qquad D_R=(Y^2+Y+q)(Y-w).
\]

### A degree-eight projection with a two-sheeted lift

Put \(u=p+q,\ s=v+w,\ t=v-w,\ z=s^2,\ H=u-13/18,\ d=vw\). The actual node polynomial \(Y D_LD_R\) pays its three marks \(\int Y^j\,Y D_LD_R=0\) for \(0\le j\le2\). The odd part of \(D_LD_R\) must be \(-s(Y^5-5Y^3/18+5Y/336)\): this is the unique odd polynomial with that leading term orthogonal to \(Y,Y^3\), by the positive square test on \(\operatorname{span}(Y,Y^3)\). Comparing coefficients gives
\[
 p-q=sH,\qquad (p-q)d=s(pq-5/336).
\]
If \(s=0\), then \(p=q,w=-v\), precisely the mirror hulls. Otherwise \(H\ne0\): if \(H=0\), then \(p=q=13/36\) and \(pq=5/336\), a contradiction. Hence in this branch
\[
 p,q=(u\pm sH)/2,\quad d=((u^2-zH^2)/4-5/336)/H,
 \quad t^2=z-4d,\quad v,w=(s\pm t)/2.
\]
The remaining pure mark is \(I(Y^2D_LD_R)=0\). Also \(F_L=YD_R,\ F_R=YD_L\) are genuine grade-four profiles supported respectively left and right. Lower triangularity gives \(I(F_L JF_R)=0\) because \(F_R\) is zero through the left. After the above substitutions the pure mark is a rational function of \(u,z\), while the paired primitive is \(f_0(u,z)+t f_1(u,z)\). Odd \(s\) coefficients vanish in both. Let \(F,G\) be the exact reduced numerators of the pure mark and \(f_0^2-(z-4d)f_1^2\); the only variable denominator is a power of the proved unit \(H\). Their degrees in \(z\) are 2 and 3. The exact resultant in \(z\) has degree 20 in \(u\), with exact factor \((18u-13)^{12}\); remove only this proved nonzero factor and take the retained monic degree-eight polynomial \(O\). No root is discarded at a degree drop. The pseudo-remainder of \(G\) by \(F\) is \(L_1(u)z+L_0(u)\), a polynomial combination without any denominators in the parameters, and therefore vanishes on the actual pair.

Use the local coefficient ring \(\mathbb Z_{(211)}\). The checker verifies \(O\) integral here and that \(L_1\) is a unit in the degree-eight quotient, by its reduced gcd. Thus \(z=-L_0/L_1\) is the exact lifted element in this quotient. The columns of \(1,z,\dots,z^7\) in the old power basis are invertible modulo 211, hence the same change of basis is invertible locally. Write \(u\) and \(z^8\) in this basis. On setting \(z=s^2\) the latter gives a monic degree-16 polynomial for \(s\); the former recovers \(u\) from \(s\). The replay uses the reduction of this exact rank-16 algebra, so both choices of \(s\) are retained. It verifies all denominators used below in that quotient, in particular \(f_1\), and recovers \(t=-f_0/f_1\), not a free square-root choice. These unit tests use a free finite algebra over the local ring: an integral multiplication matrix invertible after reduction is invertible before reduction. Nothing asserts reduction of a particular real solution.

### One signed comparison

Let \(P=bQ\) be the true ordinary defect-product quartic, \(Q=1008Y^4-280Y^2+15\) and \(b\ne0\). The true pair-sum \(S\) is quadratic. Let \(g_*=1/8\) be the actual first defect, and \(k\ne0\) the true reversed-to-original defect factor, so the last defect in the original orientation is \(g_*/k\). For the true profile \(R=g_{\rm site}^2-S(Y)g_{\rm site}+bQ(Y)\), write its first and last readings \(R_1,R_2\). The first reading is nonzero by the already paid triple cubic. The genuine grade-four \(D_L-D_L(0)R/R_1\) vanishes through the seven side, including its single triple site. Pair it against \(F_L\) as above. Its model uses \(bQ\) for \(R\), hence
\[
 \Omega=R_1/b=D_L(0)\,I(F_LJQ)/I(F_LJD_L).
\]
The denominator is an exact unit on the retained algebra; no inverse of the pooled triple mass is used.

The physical left STAR defects at its two companions both equal \(g_p=g_*+p/2\). The corresponding right STAR readings are \(g_q/k\) in original units, with \(g_q=g_*+q/2\). Define \(A(x)=728-2016x,\ B(x)=1008x^2-728x+15\), the remainders of \(Q\) being \(B(p)+A(p)Y\) on the left pair and \(B(q)-A(q)Y\) on the right pair. The first triple reading and the two left pair readings fit the **actual** sum as \(S=U+bV\), where
\[
 U=g_*+Y/2-Y^2/2,\quad
 V=\frac{B(p)+A(p)Y}{g_p}
   +\eta(Y^2-Y+p),\qquad
 \eta p=\frac{15-\Omega}{g_*}-\frac{B(p)}{g_p}.
\]
Indeed the three clocks used are distinct, \(p\ne0\), and \(g_p,g_q\ne0\) by the census. Write \(v_0+v_1Y\) for \(V\bmod(Y^2+Y+q)\), and \(q_0+q_1Y=(B(q)-A(q)Y)/g_q\). The two actual right fits require \(U+bV=g_q/k+kb(q_0+q_1Y)\) on that pair. Because \(U\bmod(Y^2+Y+q)=g_q+Y\), the slope and constant give
\[
 b^{-1}=H_k=kq_1-v_1,\qquad
 C(k)=g_q(k-1)H_k+k v_0-k^2q_0=0 .
\]

Let \(m=I(D_LD_R)/(D_L(0)D_R(0))\), the actual pooled triple mass, and \(I_Q=I(Q)\). The previously paid signed triple invariant is \(\Delta=b I_Q\), \((g_i+\beta m/\Delta)R_i=\beta\) on the triple. The true terminal reading has \(k^2R_2/b=Z_2\) with
\[
 Z_2=g_*^2(1-k)H_k-(15-\Omega)k+15k^2.
\]
Eliminating \(\beta\) by the two **literal** endpoint readings gives \(g_*R_1(\Delta-mR_2)-(g_*/k)R_2(\Delta-mR_1)=0\), equivalently
\[
 E(k)=\Omega I_Q k^3 -Z_2(I_Q-m\Omega+m\Omega k)=0 .
\]
No division by \(m\), \(k+1\), or either bracket. The padded degree-(2,3) Sylvester determinant of \(C,E\) is an exact unit in the rank-16 algebra at 211 (its residue polynomial has degree 15 and constant 81). A shared actual \(k\) would annihilate the rows on \(1,k,\ldots,k^4\) regardless of leading-degree drops, a contradiction. Together with the mirror result this closes precisely the both-STAR scope above.

### Immutable additive exact replay

## Exceptional triple endpoints: mixed STAR/AP cannot have a no-straddler cut

**Result.** In the strict real width-15 ordinary order-ten seven-weighted-dirty all-dirty census, assume an endpoint is on the exceptional Gaussian triple and a physical seven/eight cut splits no ordinary pair. A mixed STAR/AP pair of actual first-three end heads is impossible. Both placements of the STAR head relative to the seven side are covered by one signed comparison. This says nothing about AP/AP, genuine straddlers, or the unrestricted real interval 15–17.

As in the mirror and nonmirror STAR proofs, the actual all-weighted reflection applies. Both endpoints are on the exceptional triple, \(a=\gamma=1/2\). Each half consists of three ordinary pairs and its one or two triple stages. Both literal heads have three distinct clocks. In \(Y=X-1/2\), use \(I\) on \([-1/2,1/2]\) and \(J\) from its left endpoint. For the geometry orient the STAR head first, regardless of the side sizes. The actual old hulls are
\[
 D_L=(Y^2-Y+p)(Y-r),\qquad D_R=(Y+u)(Y+2u)(Y-w),
\]
where the centered AP gap \(u\) is literal in its own reflected orientation. The two paid profiles \(F_L=YD_R,F_R=YD_L\) vanish on opposite sides, and lower triangularity gives \(I(F_LJF_R)=0\). The pure moments \(I(Y^j D_LD_R)=0\) for \(j=1,2,3\) follow by the actual support hull and order ten. All these marks still hold if the seven side is made first: reflection swaps the pairings and \(J\) becomes the right primitive under change of variable; Fubini gives the same paired scalar.

### One clock projection; its only singular gap is directly excluded

Put \(s=r+w,\ d=rw\), \(K=(Y^2-Y+p)(Y+u)(Y+2u)\). The three pure marks are \(I(Y^j K(Y^2-sY+d))=0\) for \(j=1,2,3\). Let \(F\) be their \(3\times3\) determinant on \((s,d,1)\). From the rows \(j=1,3\) take the \(2\times2\) slope determinant \(\lambda\) and Cramer numerators \(s_n,d_n\); actual \(s_n=\lambda s,d_n=\lambda d\) hold without any division. Write the genuine primitive as \(c_{00}+c_{10}r+c_{01}w+c_{11}rw\). Set
\[
 N=c_{00}\lambda+(c_{10}+c_{01})s_n/2+c_{11}d_n,\qquad
 B=(c_{10}-c_{01})/2,\qquad G=N^2-(s_n^2-4d_n\lambda)B^2.
\]
The paired primitive gives \(N+\lambda B(r-w)=0\), so \(F=G=0\) on all true candidates, including \(\lambda=0\).

Use \(Q(Y)=1008Y^4-280Y^2+15\). The exact resultant of \(\lambda,s_n\) in \(p\) is a nonzero rational constant times \(u^2(3u-1)^2 Q(u)Q(2u)\). Here \(u\ne0\) and \(Q(u)Q(2u)\ne0\) because the two AP companions are distinct ordinary non-Gauss labels. At \(u=1/3\), the exact gcd of \(F,G\) in \(p\) is \(p-2/9\). There the pure rows give \(s=0,\ d=-411/1300\); the genuine primitive at \(w=-r\) has nonzero linear coefficient in \(r\). In conjunction with \(r^2=411/1300\), it makes \(r\) rational, whereas \(411/1300\) is not a rational square. Thus \(u=1/3\) is impossible and \(\lambda\ne0\) in the remainder.

The exact polynomials \(F,G\) have bidegrees \((3,6),(6,12)\) in \((p,u)\). Their resultant in \(p\) has degree 68 in \(u\); divide out precisely \([u(3u-1)Q(u)Q(2u)]^2\), which is a proved unit at any surviving real solution. The retained monic polynomial \(O(u)\) has degree 48. The linear subresultant in \(p\) is an exact polynomial combination of \(F,G\); its leading coefficient is a unit on \(O\) at 211. Thus the true \(p\) is recovered by that line, and \(s,d,r-w\) by \(s_n/\lambda,d_n/\lambda,-N/(\lambda B)\), using unit tests over the whole quotient. All degree claims and factorizations here precede the modular checks.

### One signed comparison, with the seven side first

Orient the actual seven side first, so there is a single left triple site. In the AP-first role this merely replaces \((D_L,D_R)\) by \((-D_R(-Y),-D_L(-Y))\) in the clock algebra above. Write \(U_L(Y),U_R(Y)\) for the true quadratic defect fits interpolating the first three in their **own** centered orientations. Set \(g_*=1/8\), the common physical first defect in each direction. STAR has \(U_S=g_*+Y/2-Y^2/2\). For AP put \(\rho=2u,\ H_\rho=-2+\rho+4\rho^2-\rho^3,\ \theta=(3\rho-2)/H_\rho\); then
\[
 U_A=g_*+(1/2-\rho\theta/2)Y+(\theta-1/2)Y^2.
\]
For clarity, the actual normalized first-two reads pay \(Lg=(1+(X-1)/\kappa)g\) with \(\kappa=1+2\rho-\rho^2\) in the AP role. Its literal third row forces the tap \(2\rho\theta\), without dividing by an unearned zero: \(\rho\ne0,\ \kappa\ne0\) and \(H_\rho=0\) would force \(3\rho-2=0\), but \(H_{2/3}=4/27\). This gives the displayed physical fit after \(X=1+2Y\). In STAR, with normalized offsets \(\alpha,\beta\) and \(\alpha+\beta=2\), the same row forces \(\alpha(2-\alpha)(\kappa-2)\) times its third tap to vanish. All factors are nonzero by the two distinct companions, so that tap is zero and the displayed STAR fit follows.

Let the true ordinary product be \(P=bQ\) with \(b\ne0\), sum polynomial \(S\), and profile \(R=g^2-Sg+bQ\). Let \(R_1,R_2\) be its literal endpoint values and \(k\ne0\) the reversed-to-original defect factor. In original units the endpoints have defects \(g_*,g_*/k\). As in the preceding nonmirror STAR proof, \(R_1\ne0\) by the triple cubic, and \(D_L-D_L(0)R/R_1\) vanishes through the left seven. Its model paired against the genuine \(F_L=YD_R\) requires
\[
 \Omega=R_1/b=D_L(0)\,I(F_LJQ)/I(F_LJD_L).
\]
The denominator is a unit in the retained algebra. Fit \(S=U_L+bV\) using three distinct clocks: \(V(0)=(15-\Omega)/g_*\) and \(V(y)=Q(y)/U_L(y)\) at the two actual left companions. These are paid nonzero defects, not an assumed interpolation for other ordinary sites.

Write \(G_R(Y)=U_R(-Y)\) and let \(K_R\) be the right companion quadratic. At its two distinct roots \(G_R\) is the true reflected defect, so the true \(S\) satisfies \(S=G_R/k+kbQ/G_R\) there. Equivalently, with \(\zeta=b^{-1}\), the two coefficients of the remainder
\[
        (k U_LG_R-G_R^2)\zeta+kVG_R-k^2Q\bmod K_R
\]
are zero. This produces two actual rows on \((\zeta,1)\), without an inversion involving the right companion polynomial. Let \(m=I(D_LD_R)/(D_L(0)D_R(0))\), the actual pooled triple mass, and \(I_Q=I(Q)\). As before the actual signed triple equations at the two literal endpoints give a third row
\[
  E(k,\zeta)=\Omega I_Q k^3 -
   [g_*^2(1-k)\zeta-(15-\Omega)k+15k^2]\,(I_Q-m\Omega+m\Omega k)=0.
\]
It uses \(\Delta=bI_Q\) and the same two-endpoint cubic comparison as the nonmirror STAR proof. It does not divide by \(m\), \(k+1\), or either triple bracket.

Take two determinantal consequences: the minor of the two companion coefficient rows, and the minor of the constant-coefficient row against \(E\). Each is divisible by \(k\) before any specialization, since the second column of every row has that factor; only this actual nonzero unit is removed. The two resulting polynomials have degrees at most 2 and 3. The single padded \(5\times5\) Sylvester determinant is a unit over the rank-48 algebra at 211 in **each** literal STAR/AP orientation. Each input division is unit-checked in the finite module, so the tests lift to the local characteristic-zero algebra, not by reducing unknown real roots. A common actual \(k\) annihilates the five rows on \((1,k,\ldots,k^4)\), even at a dropped leading degree. This contradiction closes the mixed case without changing the AP/AP scope.

### Immutable single-provider replay

Replay both exclusions with `ai-generated/research/sdirk10-seven-weighted-dirty-all-dirty-middle-pair-straddler-check.py` using `--endpoint-triple-nonmirror-star --endpoint-triple-mixed-star-ap`. All previous selectors retain their historical output. The mixed determinants have degree 47 and nonzero constants 11 and 28 at the tracked place; no AP/AP exclusion is implied.
