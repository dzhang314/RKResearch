# Seven weighted dirty labels: a real moment reduction

**Scope.** Real strict 15-stage SDIRK of ordinary rooted order at least 10. A stage is individually weighted if its literal output weight \(q_i\) is nonzero. A weighted label has one or more individually weighted stages, even if its pooled weight is zero. If exactly seven such labels carry some nonzero quadratic stage defect \(g\), the 15 individual weights must all be nonzero. Either there are seven dirty pairs and a separate clean singleton label, or there are six dirty pairs and one three-stage dirty fibre. The exceptional label is a five-point Gauss node and none of the ordinary pair labels are Gauss nodes. If the exception contains a clean stage, it is the sole clean stage, its individual output weight is the corresponding five-point Gauss weight \(w_a\), and the common diagonal is \(\gamma=w_a/2\). Otherwise its three actual defects are distinct and nonzero. These are restrictions, not a general exclusion. The same first-moment argument rules out exactly eight weighted dirty labels; it does not rule out nine or more.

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
