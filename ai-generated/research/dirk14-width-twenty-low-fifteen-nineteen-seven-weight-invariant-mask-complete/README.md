# The seven-weight Gaussian edge cannot have an invariant four-dimensional mask

**Theorem.** In the [normalized seven-pair width-twenty real DIRK14 flag](../dirk14-width-twenty-low-fifteen-nineteen-seven-pair-mask-prefix/README.md) of ranks \((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\), assume exactly seven ordinary weights are nonzero. The actual rank-four space \(U=F_6^0\) cannot be clock-invariant. This excludes the entire two-exterior-weight branch, and the one-exterior-weight branch when the literal first row is exterior, by the [invariant-mask conclusions already paid for those branches](../dirk14-width-twenty-low-fifteen-nineteen-seven-weight-mixed-gaussian-prefix/README.md#3-which-mixed-cases-inherit-the-invariant-mask). The remaining noninvariant Gaussian cases and cases with eight or nine ordinary weights are not excluded.

## 1. The paid compensation and the embedding at grade eight

The actual mask \(K\) has rank five and is the span of the unweighted class indicators except the literal first class. Thus \(U\subset K=F_7^0\), \(F_6=U+\mathbb Rh\), and \(F_7=K+h\mathcal P_1(C)\), for a genuine sixth head \(h\) with nonzero \(q\)-profile proportional to the seven-label barycentric vector. The seven weighted effective classes have distinct proper Gauss labels; every true \(F_7\) vector vanishes at their weighted raws. All true \(F_6\) also vanish at such raws. Use the actual causal class-pivot reduction \(\pi\) from the prefix theorem, with scalar base \(\beta=\pi\mathbf1\) and projected head still denoted by \(h\) when reading retained rows.

Invariance makes the annihilator of \(U\) inside \(K\) a clock eigenrow \(\alpha\), supported at one actual numerical clock \(\sigma\). The [first-three proper gate](../dirk14-width-twenty-low-fifteen-nineteen-seven-weight-mixed-gaussian-prefix/README.md#2-invariant-u-a-fixed-primitive-obstruction-at-every-first-three-proper-role) pays all of the following:
* the first three proper retained base-live heads are nonzero, at distinct proper Gauss labels \(a_1,a_2,a_3\);
* \(\sigma\) differs from \(0,a_1,a_2,a_3\);
* no dirty pair has completed before the fourth proper retained base-live debut.

In particular, before the fourth proper debut the retained physical rows consist of the literal zero row and these three proper rows, aside from removed pivots. The only possible retained scalar-dead rows are the later peers of masked pairs; they would be completed pairs, already excluded. An additional unmasked zero at the origin would be the second member of its excluded first pair, also a completion. A proper exterior weighted row has head zero, so the three first proper rows are helpers.

There is at most one masked dirty pair in the remaining seven-weight cases, and if present it is at \(\sigma\). Indeed the number \(m\) of exterior weighted singleton rows equals the number of unweighted dirty pairs and is at most two. For \(m=2\) the literal first class is the excluded unweighted origin pair and the single other unweighted pair is the missing mask direction, as in the Gaussian edge. For \(m=1\) either the origin pair is excluded, or the literal first row is exterior, and the lone unweighted pair then supplies the missing direction. For \(m=0\) there is no unweighted dirty pair. This exhausts the possible head-only labels used below.

We will use a slightly larger pure trace at grade eight. The true \(q\)-weighted fibre sums of any \(f\in F_8\) annihilate \(\mathcal P_3\) by \(M_5=q\mathcal P_3\). They are realized exactly by \(h\mathcal P_2(C)\subset F_8\): the seven nonzero barycentric profile entries give three independent clock powers. Subtract the corresponding head multiple from \(f\). The result has zero \(q\)-sums, so its two values on each actual pair coincide. Its values on the seven weighted Gaussian raws annihilate \(\mathcal P_5\) by the true \(8+5=13\) pairings, so are a multiple of
\[
         v_\tau=\frac{\mu^{G}_\tau}{B_\tau},
\]
where \(\mu^{G}_\tau\) is the seven-Gauss reciprocal nodal derivative and \(B_\tau\) the actual Gaussian weight. Under \(\pi\), the constant values on masked pairs disappear. At the excluded unweighted literal first class the zero-profile pure remainder vanishes: it vanishes at the actual first row, and if it is a pair the other value agrees. The only other retained rows are the proper base-live Gaussian rows, with equal remainder at both members of a weighted dirty pair. Therefore
\[
          \pi F_8\ \subset\ (\pi h)\mathcal P_2(C')+\mathbb R g,
\tag{1}
\]
where \(g\) has value \(v_\tau\) on each retained proper Gaussian row (both members when present) and zero at the literal origin class and any scalar-dead peer. No equality of eighth pure spaces or direct grade-eight decomposition is assumed.

For a scalar input \(p(c)\), or \(p(c)+\gamma h\) of true grade at most six before reduction, remove its values on the \(K\)-pivots up to the physical prefix in question as actual \(K\) indicators. The omitted vector is in \(U\) precisely when its \(\alpha\) value is zero. For prefixes containing the first three proper debuts the included \(\alpha\)-coefficient sum at \(\sigma\) is nonzero. In the invariant case the full coefficient sum is nonzero as well: the three-detector test of the prefix theorem applies with the full \(K\)-projection, which gives zero compensated input on that same prefix. We may therefore use the **full** mask projection throughout and write its single cut for a marked input as
\[
                           p(\sigma)+\gamma\theta=0
\tag{2}
\]
with one fixed real \(\theta\). Full mask clearing agrees with prefix mask clearing on the actual prefix; later indicator pivots only affect later inputs. This avoids changing \(\theta\) when new mask rows appear. All such degree-six compensated primitive discrepancies after reduction belong to \((\pi h)\mathcal P_1\). At an unmasked Gaussian row whose strict prefix input is zero, its actual numerical output is just its original diagonal times its current input. At the grade-seven scalar probes below the mask lies in \(K\subset F_7\) (in fact it lies in \(U\)), so the true next discrepancy is in (1).

## 2. The marked first-three calibration

Write \(J\) for primitive from zero, let \(G=x\prod_{i=1}^3(x-a_i)\), and put
\[
       \phi=(x-\sigma)G,\quad \psi=x\phi,\quad
       A_i=J\phi(a_i),\quad B_i=J\psi(a_i),\quad
       L=(A_i)_{i=1}^3\times(B_i)_{i=1}^3 .
\]
The vectors of three primitives are independent by four double roots in degree at most seven. The actual prefix equations for both scalars imply that their span is \(\operatorname{span}\{(h_i),(a_i h_i)\}\), because the three actual heads \(h_i\) are nonzero and distinct clocks are used. Write \(c_i^*=\prod_{j\ne i}(a_i-a_j)\). Orthogonality of \(L\) implies \(L_i h_i\) is a nonzero multiple of \(1/c_i^*\) at these three labels. In particular all \(L_i\ne0\). Scale the actual head so
\[
                       h_i=\frac1{c_i^* L_i}\quad(1\le i\le3).
\]
The corresponding \(\theta\) in (2) rescales with the head. Let \(U_1,V_1\) denote the affine interpolants of \(A_i/h_i,B_i/h_i\); their affine degree is paid by the true pure band, or by \(L\cdot A=L\cdot B=0\) in ordinary Lagrange interpolation.

There is a unique scalar polynomial \(p_0\) of degree at most six satisfying
\[
           p_0(0)=0,\qquad p_0(a_i)=-h_i,\qquad Jp_0(a_i)=0 .
\tag{3}
\]
The homogeneous conditions give four double roots in degree at most seven for its primitive, so the seven square linear conditions are independent. Moreover the actual mask parameter is \(\theta=-p_0(\sigma)\). To see this, allow \(p\) of degree at most six and a scalar \(\gamma\) in a marked input \(p(c)+\gamma h\). Impose \(p(0)=0\), \(p(a_i)=-\gamma h_i\) and (2). The resulting linear subspace has dimension at least three. Its three primitive values must lie in the two-dimensional head span. Thus there is a nonzero member with all three primitives zero. If \(\gamma=0\), four double roots force the zero input; hence scale \(\gamma=1\) and recover (3). This calculation uses the actual first-three rows, with no hidden input on a completed pair.

Define \(K_0=\prod_i L_i\), and \(P_0=K_0p_0,\ H_0=JP_0\), treating all these as polynomials in \(\sigma\) with scalar polynomials as coefficients where appropriate. Explicitly \(H_0=x^2\prod_i(x-a_i)\) times the degree-two interpolant of \(-K_0 h_i/(a_i^2 c_i^*)\) at \(a_i\). Thus no variable denominator remains in \(P_0,H_0\).

## 3. The true fourth equations and pre-fifth completions

Let \(d\) be the fourth proper retained base-live clock, which exists since there are seven. Its actual projected head is \(h_d\), possibly zero, and its actual diagonal is \(\delta_d\). Define, all as polynomials in \(\sigma\),
\[
 \begin{split}
 D&=dU_1(d)-V_1(d), & N&=dJ\phi(d)-J\psi(d), & B_d&=\phi(d),\\
 R_1&=J\phi(d)D-NU_1(d), & R_2&=P_0(d)D+K_0N .
 \end{split}
\]
There is no pair completion before this fourth row by the prior gate. At that row the true equations for \(\phi,\psi\), whose strict compensated prefix inputs are zero, are
\[
     \delta_d\phi(d)=J\phi(d)-h_d U_1(d),\qquad
     \delta_d d\phi(d)=J\psi(d)-h_d V_1(d).
\]
Thus \(N=h_dD\). If \(\sigma=d\), both scalar inputs also vanish at the fourth row and \(R_1=0\) there. This specialization is excluded by the fixed-role certificate below. The branch \(D=N=0\) is likewise excluded. Therefore \(B_d,D\ne0\) and \(h_d=N/D,\ \delta_d=R_1/(B_d D)\).

The true marked input \(p_0(c)+h\) with mask cut (2) has zero strict prefix at the fourth. Its projected discrepancy belongs to the affine head band and is already zero on the first three live heads by (3), so vanishes at the fourth. Therefore \(\delta_d[p_0(d)+h_d]=Jp_0(d)\). Equivalently
\[
                  R_4=R_1R_2-H_0(d)B_dD^2=0 .
\tag{4}
\]
This equation does not require \(h_d\ne0\).

Put \(\Phi=(x-d)\phi\), \(W_1=V_1-dU_1\). The compensated scalar input \(\Phi\) vanishes throughout any prefix strictly before the fifth proper debut. Its projected primitive multiplier is \(W_1\) from the first three live heads. An unmasked completed pair with its two equal primitive values forces \(W_1\) to vanish at its clock; a masked completed pair forces the same by its scalar-dead nonzero-head peer. The only possible clock of such a completion is \(0,a_1,a_2,a_3,d,\sigma\). At \(d\), \(W_1(d)=-D\ne0\); the other five tests are coprime to \(R_4\) by the exact fixed-role arithmetic. Thus no pair has completed before the fifth proper debut. This includes interpositions after the fourth and the literal origin pair.

## 4. The true fifth equations and the degree-seven obstruction

Let \(e\) be the fifth proper retained base-live clock, \(y=h_e\), and \(\delta_e\) its true diagonal. Let
\[
 S_0=K_0D B_d,\qquad g_0(x)=B_dD P_0(x)-R_2\phi(x),\qquad
 p^\star=g_0/S_0 .
\]
The marked input \(p^\star(c)+h\) satisfies the same genuine cut (2) and vanishes after compensation through the first four proper rows, along with the actual zero origin. With no completed pairs before the fifth its strict compensated prefix input is zero. On the first three rows its primitive multiplier is \(-(R_2/S_0)U_1\) by (3); the multiplier for the scalar \(\Phi\) is \(W_1\). Their two true fifth identities are thus
\[
 \begin{aligned}
       \delta_e\Phi(e)&=J\Phi(e)-y W_1(e),\\
       \delta_e\bigl(p^\star(e)+y\bigr)&=Jp^\star(e)+y(R_2/S_0)U_1(e).
 \end{aligned}
\]
Eliminating \(\delta_e\) and clearing the paid \(S_0\ne0\) gives a genuine quadratic
\[
   C(y)=\bigl(J\Phi(e)-yW_1(e)\bigr)\bigl(g_0(e)+S_0 y\bigr)
                -\Phi(e)\bigl(Jg_0(e)+yR_2U_1(e)\bigr)=0 .
\tag{5}
\]
No division by \(\Phi(e)\) is made, so this includes \(\sigma=e\) and possibly \(y=0\).

Now use the genuine degree-seven scalar \(P=(x-e)\Phi\). It vanishes throughout the fifth prefix after full mask clearing, and its omitted mask is in \(U\) since \(P(\sigma)=0\). The actual primitive errors at those five proper rows are therefore the negatives of \(JP\) there and are in the space (1). In particular the five-row determinant with columns \(h,xh,x^2h,v,JP\) is zero. Clear the first three row denominators \(c_i^*L_i\) and the fourth row denominator \(D\). The resulting rows are
\[
 \begin{array}{ll}
 [1,a_i,a_i^2,c_i^*L_i v_{a_i},c_i^*L_i JP(a_i)] &(i=1,2,3),\\
 [N,dN,d^2N,D v_d,D JP(d)],\\
 [y,ey,e^2y,v_e,JP(e)] .
 \end{array}
\]
The determinant is \(A_5 y+B_5\). If \(C(y)=C_2 y^2+C_1y+C_0\), a necessary condition at any fifth row is
\[
                  R_6=C_2 B_5^2-C_1 A_5 B_5+C_0 A_5^2=0 .
\tag{6}
\]
This follows by multiplication and cancellation when \(A_5\ne0\); if \(A_5=0\) the determinant requires \(B_5=0\) and (6) still holds. Hence no inversion of a possible exceptional determinant coefficient is needed. But the exact fixed-role check finds \(R_4\) and \(R_6\) coprime in every role, so (4) and (6) are impossible. Seven proper weighted Gaussian labels guarantee a fifth proper retained base-live row, completing the contradiction.

## 5. Exact specialization and role coverage

The first three labels enter symmetrically as a set (permute the normalization of the head by the corresponding common scalar if needed). For a three-element set there are four choices of \(d\), giving 140 fourth roles, and three distinct choices of \(e\) after that, giving 420 fifth roles. The two split primes used here are \(3877\) and \(6709\). The monic Gauss hull has seven distinct simple reductions at each place, with nonzero roots and all cardinal-integral and Gaussian weight denominators units. The finite calculations verify, in each place:
* \(R_1\) at \(\sigma=d\) never vanishes, and \(D,N\) have full degrees three and one and are coprime in all 140 fourth roles.
* \(R_4\) has full degree eleven in every fourth role. It is coprime to \(W_1(0),W_1(a_i),W_1(\sigma)\) in all roles. These completion tests have degrees three at fixed clocks and four at \(\sigma\), and the fourth clock uses \(D\ne0\).
* \(R_6\) has full degree twenty-one and is coprime to \(R_4\) in all 420 roles.

The degree bounds used for lift are direct: \(L_i\) quadratic, \(K_0\) of degree at most six, \(P_0,H_0\) at most four; \(D\) at most three, \(N\) affine, \(R_1,R_2\) of degrees at most four and seven. Hence \(R_4\) has degree at most eleven. In (5) the three coefficient bounds for \(C_0,C_1,C_2\) are nine, eleven and thirteen. In the determinant the fourth row and the two remaining scalar columns give degree bounds six for \(A_5\) and four for \(B_5\), so (6) has degree at most twenty-one. These agree with every indicated full modular degree. The already paid nonzero \(L_i\) (true first-three head argument), nonzero \(B_d,D\) (separate guards), and nonzero fixed weights and cardinal denominators account for all divisions.

For transfer, adjoin the seven roots of the monic hull over the localization of \(\mathbb Z\) at either prime. At a maximal ideal above that prime their reductions are the seven simple split roots, so every characteristic-zero role specializes to one of the enumerated roles. Fixed algebraic constants used as denominators specialize to units. For each coprime test of full degrees, the resultant has nonzero residue in that quotient field, hence is nonzero in characteristic zero. This rules out a common value of the unknown real \(\sigma\); no arbitrary tableau parameter is itself reduced. The two arithmetic modes use polynomial gcd or quotient multiplication-rank checks, and coefficient determinants or exact interpolation of numerical determinants.

## Replay

This is a scoped original-tableau proof with exact replay, not a Lean-native certificate or an unrestricted stage bound.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
