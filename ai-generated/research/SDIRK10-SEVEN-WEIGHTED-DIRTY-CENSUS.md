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
