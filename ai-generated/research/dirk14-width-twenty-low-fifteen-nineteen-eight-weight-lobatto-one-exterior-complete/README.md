# The eight-weight fixed Lobatto edge with one exterior weight is impossible

**Theorem.** Consider the [normalized seven-pair real DIRK14 width-twenty chart](../dirk14-width-twenty-low-fifteen-nineteen-seven-pair-mask-prefix/README.md) of ranks \((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\) with exactly eight ordinary nonzero weights, weighted literal first class, literal terminal clock one, and exactly one ordinary weighted exterior singleton. This entire case is impossible. Here "exterior" means outside the actual fourteen raw \(q\)-support, and "weighted first class" is the \(k=5,\varepsilon=0\) first-class case when there are eight weights. Other eight-weight cases are not asserted, nor a general stage bound.

## 1. The actual fixed Lobatto data

The eight weights have [distinct numerical clocks](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-distinct-clock/README.md). The seven dirty pairs all carry an ordinary weight, since one weighted exterior row and eight total leave seven weighted pairs. The literal first clock is zero. The first class being weighted makes the **actual first raw** weighted: if this class is a dirty pair and only its later peer were weighted, the true sixth head \(h\) would be zero there and at the literal first raw, contrary to its nonzero pair difference. The terminal row is weighted by the exact terminal trim exclusion; the [terminal-one rank mark](../dirk14-width-twenty-terminal-one-cubic-normalization/README.md#2-the-minimal-cubic-obstruction-pays-one-more-terminal-rank) places its coordinate vector in \(E_7\), hence \(q_s=0\). So the sole weighted exterior raw is the literal last stage at one. The other five exterior raws are precisely the ghost axes \(K\). The origin is the first raw of a weighted dirty pair.

The ordinary rule is therefore the eight-node Lobatto rule. Indeed after factoring \(x(x-1)\) out of the degree-eight hull, exactness through degree thirteen gives the degree-six monic orthogonal polynomial for \(x(1-x)\,dx\), the monic multiple of the derivative of shifted \(L_7\). Its six roots are in \((0,1)\). There are six distinct interior unmasked debuts and the last singleton at one. The latter cannot be one of the first six proper retained debuts even if a deleted ghost has clock one.

Let \(Q_K\) be the actual coordinate projector onto the five ghost axes, and \(\pi\) delete them. Use the paid pure grades
\[
 U=F_6^0=\ker_K\alpha,\qquad F_6=U+\mathbb R h,\qquad F_7=K+h\mathcal P_1(C).
\]
Every \(F_7\) vector vanishes on all eight weighted raws: it vanishes at the literal first row, and the moment tests through degree six invert on the seven remaining weighted clocks. Since \(\Phi\)-weight products add grades and \(A,C\) advance at most one grade, on retained proper rows we also have
\[
                      \pi F_8\ \subset\ h\mathcal P_2(C)+\mathbb R v .
\tag{1}
\]
Here \(v_r=\mu_r/B_r\) at the seven nonzero ordinary clocks, with \(\mu_r\) the reciprocal derivative of their monic hull and \(B_r\) the ordinary weight. The value at a proper helper agrees with that of its weighted peer; the origin value is zero on both of its raws. For (1), subtract an \(h\mathcal P_2(C)\) multiple from a pure eighth vector to cancel its three-dimensional \(q\)-profile, using \(M_5=q\mathcal P_3(C)\). The remainder agrees on every pair and vanishes at the first row and then its origin peer. Its seven remaining weighted moment equations through degree five give precisely the line \(v\). This uses no equality claim about \(\pi F_8\).

All of the first three distinct interior debuts occur before any pair completion. In fact, write \(a_1,a_2,a_3\) for them and on
\[
               p\in x\prod_{j=1}^3(x-a_j)\mathcal P_2
\]
impose the single cut \(\alpha(Q_Kp(c))=0\). It puts the omitted ghost input in \(U\). The actual compensated input and output are zero throughout the strict prefix before the fourth distinct interior clock, including any repeated or origin peers. The projected primitive discrepancy lies in \(h\mathcal P_1(C)\). The three primitive values have rank three before the cut, by four double roots in degree at most seven, and at least two afterward. If a pair completes, equal primitive values and unequal heads force an affine multiplier root at that class clock, reducing the rank to at most one. The same rank-two argument rules out having fewer than two live heads among the first three debuts.

## 2. The lost scalar condition and the genuine replacement

Write \(P=x\prod_{i=1}^5(x-r_i)\) at the first five distinct interior debuts, and let \(r_6\) be the remaining interior clock. The two scalar probes \(P,xP\) used on the seven-weight Gaussian grid lose their independent elimination here: \((x-r_6)P\) is a scalar multiple of \(xL_7'\). Its primitive evaluated at the nonzero Lobatto nodes is proportional to \(xL_7(x)\), since the shifted Legendre equation gives
\[
             \int_0^r L_7(x)\,dx=r(r-1)L_7'(r)/56=0
\]
at each such node \(r\). The values \(rL_7(r)\) lie in the fixed line \(v\) by ordinary degree-thirteen quadrature against \(x\mathcal P_5\) and Legendre orthogonality. Thus the corresponding determinant is identically zero. We use just the scalar \(P\) and two other, genuinely marked inputs.

For \(j=5\) or \(6\), let \(p_h\) be the interpolant of degree at most \(j\) satisfying \(p_h(0)=0\) and \(p_h(r_i)=-h_{r_i}\) at the first \(j\) distinct interior debuts. If no pairs complete strictly before the last of these debuts, the two inputs
\[
                  p_h(c)+h,\qquad C[p_h(c)+h]
\tag{2}
\]
are numerically zero throughout the original prefix after clearing the full ghost mask. The literal origin has \(h_1=0\); a ghost at either endpoint is cleared on its own raw; and the literal terminal singleton is later than all these probes. Strict firstness ensures no unaccounted proper raw in this prefix. If instead all completed pairs in the prefix are at one clock \(r\), the single input \((C-rI)[p_h(c)+h]\) has the same zero-prefix property, since both copies at \(r\), including an origin peer when \(r=0\), are then zero. These are grade-at-most-seven inputs. Full mask clearing omits a genuine \(K\subset F_7\) vector and does not require a degree-six cut. Their actual \(A\)-output minus the primitive of the scalar part is in \(F_8\) by (1) and the true advance of \(h\) and \(Ch\).

For each admissible such mark, its primitive column on a selected five of the retained proper rows therefore lies in \(h\mathcal P_2(C)+\mathbb R v\). The determinant with first four columns \(h,Ch,C^2h,v\) is zero. At the fifth these determinants are quadratics in its head \(\eta\): the interpolation defining \(p_h\) is linear in \(\eta\), and the first three columns involve \(\eta\) only in that one row. The scalar \(P\) is zero on **all** actual raws up to the fifth (after ghost clearing), whether or not peers complete; its determinant is linear \(T\eta+B\). For any marked quadratic \(Q_0+Q_1\eta+Q_2\eta^2\), eliminating \(\eta\) gives the necessary polynomial condition
\[
                  Q_0T^2-Q_1TB+Q_2B^2=0.
\tag{3}
\]
It does not divide by \(T\) or require \(\eta\) to be integral. Denote the two marked eliminants in (2) by \(M,N\), respectively; the single mark for an intervening completion at \(r\) gives \(N-rM=0\).

We also use \(P\) through the **strict pre-sixth** prefix. Even with completed pairs there its compensated actual inputs and outputs are all zero (every retained clock is zero or one of the five roots). Its grade-eight discrepancy has form (1). If any pair completes in that prefix at \(r\), its two scalar primitives and \(v\)-values agree, whereas the heads differ, so the quadratic head multiplier vanishes at \(r\). Thus on the five firsts the scalar primitive belongs to
\[
                         h(C-rI)\mathcal P_1(C)+\mathbb R v .
\tag{4}
\]
This entails vanishing of each \(4\times4\) minor with columns \((C-rI)h,C(C-rI)h,v,JP(c)\). The minors are affine in \(\eta\), so their elimination with \(T\eta+B\) is again division-free. This is a necessary condition for *each* completed clock in \(0,r_1,\ldots,r_5\); it does not assume there is at most one completion before the sixth.

## 3. An early dead head is impossible

Suppose \(t\) is head-dead among the first three. It is an actual weighted raw, since a proper unweighted helper has unequal head from its weighted peer. Its actual tap row on \(K\) annihilates \(U\) because \(AU\subset F_7\), so is \(\kappa\alpha\). It is nonzero: if ghost taps were all zero, \(x(t-x)\prod_s(x-s)^2\), over proper retained clocks \(s\) prior to \(t\), would have actual value zero on every input but positive primitive at \(t\). This uses degree at most six and exact scalar integration at that weighted row. For a marked input with zero retained values at the origin and the three firsts, its true degree-six mask cut is consequently \(Jp(t)=0\), from the actual row as in the [early-dead calibration](../dirk14-width-twenty-low-fifteen-nineteen-five-clock-gauss-first-three-live/README.md#3-the-first-three-calibration). The other two heads \(a,u\) are live by §1; use \(h_a=1,z=h_u\ne0\). No assumption on the fourth or fifth head is spent.

Use the same calibrated \(\phi,\psi,p_0\), affine numerator multipliers \(U_\phi,U_\psi\), and fourth notation \(F,G,I_\phi,I_\psi,N_4,D,X,Y,R_4\) as that proof (its \(H\) is \(G=\psi(d)\) here). Explicitly
\[
 \begin{gathered}
 N_4=F I_\psi-G I_\phi,\qquad
 L_*(r)=F U_\psi(r)-G U_\phi(r),\qquad D=L_*(d),\\
 h_dD=zN_4,\qquad \delta_dD=X,\qquad
 R_4=X[p_0(d)D+zN_4]-Jp_0(d)D^2=0.
 \end{gathered}
\]
All role checks use interior Lobatto nodes and do not depend on ghost clocks. The fixed \(N_4\) is nonzero, so \(D\ne0\). The genuine degree-six scalar \(F\psi-G\phi\) vanishes through \(d\); if any pair completes before the fifth, equal primitive values force its affine multiplier \(L_*(r)/z\) to vanish at that clock. A completion at \(d\) is impossible since \(D\ne0\); the other clocks \(0,a,t,u\) are checked.

At both places the cubic \(R_4\), whose characteristic-zero degree is at most three, has unit leading coefficient. Thus its actual root \(z\) is integral, and checking \(\gcd(R_4,zD)=1\) and \(\gcd(R_4,L_*(r))=1\) in every fourth role shows \(D,z\) are units and rules out all pre-fifth completions. For the fifth scalar and marked determinants use scaled actual heads \((D,0,zD,zN_4,Dh_e)\), an allowed common scaling, so no variable denominator is used. In all 720 roles \(R_4,M,N\) generate the unit ideal over the residue field. The equations would have to hold at the reduction of the integral \(z\), without any integrality premise on the fifth head. This excludes every early dead position.

## 4. All first three live: the actual fourth equations and possible fifth interpositions

Use the [three-live first-three calibration](../dirk14-width-twenty-low-fifteen-nineteen-five-clock-gauss-complete/README.md#1-the-three-actual-live-heads-determine-the-mask-cut-on-their-prefix), which uses only the rank-four mask \(U\subset K\) and not the weighted grid. The actual first-three heads define \(\phi,\psi,p_0\); their genuine compensated discrepancies have negative affine multipliers \(1,x,0\), with the marked input \(p_0(c)+h\) in the last case. For fixed fourth clock \(d\), put \(F=\phi(d)\), \(\chi=\psi-d\phi\), \(L=\chi(d)\), \(I=J\chi(d)\). With no pre-fourth completion, the actual diagonal \(\delta_d\) satisfies
\[
 \delta_d F=J\phi(d)-h_d,\qquad
 \delta_d L=I,\qquad
 \delta_d[p_0(d)+h_d]=Jp_0(d).
\tag{5}
\]
In particular
\[
          [J\phi(d)-h_d][p_0(d)+h_d]-Jp_0(d)F=0.
\tag{6}
\]
This is monic up to sign in \(h_d\).

Before the fifth proper debut there can be at most one **completed clock**. Indeed \(F\psi-\psi(d)\phi\) is a genuine degree-six compensated scalar vanishing through \(d\), and all repeats before the fifth are still roots of its compensated input. If \(F,\psi(d)\) do not both vanish, its affine multiplier \(Fx-\psi(d)\) is nonzero, and each completed clock is a root. If both vanish, use \(\phi\) alone, with multiplier \(1\); then no completion is possible. In particular a completion at any \(r\in\{0,a_1,a_2,a_3,d\}\) always entails \(Fr-\psi(d)=0\). This establishes that (3) can use \(M,N\) in the no-completion situation and \(N-rM\) for each possible completed clock, with no assumption on \(L\).

## 5. All-live valuation guards and the fifth equations with \(L=1\)

At either declared split prime extend a place of the algebraic Lobatto-node field to a field containing the actual tableau. For possible transcendental coordinates one can use the Gauss valuation over a transcendence basis and then extend across the finite algebraic extension. Scale \(h\) by the inverse of a first-three head of least valuation, so those heads are integral and not all zero in residue. Equation (6) makes \(h_d\) integral; a negative valuation of \(h_d\) would give its square strictly least valuation. The first-three interpolation coefficients are integral at the chosen place.

If \(\delta_d\) is nonintegral, (5) gives \(\bar F=\bar L=\overline{p_0(d)+h_d}=0\). The first two independent coefficient rows fix a projective head vector, and the third equality fixes the corresponding reduced fourth head. In all 120 roles the replay excludes \(M=N=0\) on this fixed point and excludes \(N-rM=0\) for each possible completed clock. If \(\delta_d\) is integral but \(\bar L=0\), then \(\bar I=0\). The coefficient rows of \(L,I\) again fix a projective first-three head. With the reduced fourth head as variable, (6) is an exact monic quadratic up to sign. The replay excludes its joint zeros with \(M,N\) and with \(N-rM\) for all surviving completion roles. If the fixed \(F\) is nonzero, \(Fr-\psi(d)=0\) at this residue point forces \(r=d\), the only completion test needed there. These tests are polynomial gcd or quotient rank, not enumeration of prime-field values. Fifth-head integrality was not used in either branch.

Thus \(L\) is a valuation unit; normalize \(L=1\) preserving all integral first-four heads. Put \(H=J\phi(d)-IF=h_d\), \(Y=p_0(d)+H\), and \(R_4=IY-Jp_0(d)\). If a pair completes before the fifth, \(F(r-d)=1\), so \(r\ne d\). The two independent affine constraints \(L=1\), \(F=1/(r-d)\) leave a single head parameter. The replay tests \(R_4,N-rM\) and the eliminated minors of (4) on this line, excluding all 480 completion roles in each place. Thus no pair has completed strictly before the fifth.

In this no-completion situation the two degree-six inputs \(\Xi=\phi-F\chi\) and \(\widetilde p(c)+h\), where \(\widetilde p=p_0-Y\chi\), satisfy the initial cut and vanish after full ghost clearing on the actual strict prefix to \(e\). Their actual equations at \(e\) are
\[
 \delta_e\Xi(e)=J\Xi(e)-\eta[1-F(e-d)],\qquad
 \delta_e[\widetilde p(e)+\eta]=J\widetilde p(e)+\eta Y(e-d).
\]
Eliminate \(\delta_e\) to get a quadratic in \(\eta\), and then use (3) for its eliminant \(E\). Thus in the valued affine plane \(L=1\), the residues of the two independent head coordinates satisfy the fifth constraints
\[
                          R_4=M=N=E=0.
\tag{7}
\]
Here the head \(H\) is quadratic, the scalar coefficients \(T,B\) have degree at most three and four, and the marked equations in (7) have degree at most twelve in the two free coordinates. The fifth constraints alone are not asserted to be the unit ideal.

## 6. The physical sixth obstruction

For each fifth role the replay verifies two further statements from (7). First, appending \(T=0\) gives the unit ideal. Hence the actual integral \(T\) is a **unit**, not merely nonzero, and \(\eta=-B/T\) is integral. Second, for each \(r\in\{0,a_1,a_2,a_3,d,e\}\), appending all eliminated minors of (4) gives the unit ideal. This exhausts possible pre-sixth completions, since every retained raw in that strict prefix is at the origin or one of the five distinct interior debuts. Each actual completion would have forced all those minors for its label \(r\), even if other completions had occurred. It follows that none occurs strictly before the sixth.

Now put the last interior label in the sixth physical role. For the six-first interpolant \(p_h\) of §2, both genuine marked inputs (2) have grade at most seven and vanish after ghost clearing throughout the literal sixth prefix. There is no interposed head-only or origin peer there. Scale all heads by \(T\); the first-five tuple is \((Th_1,Th_2,Th_3,TH,-B)\), with integral coefficients. The unknown scaled sixth head may be nonintegral. Each five-row minor formed from four of the first five rows and the sixth, for either mark, is a polynomial of degree at most two in that head. The last primitive column is linear in the sixth head and the first three columns involve it only in the sixth row. It follows that the binary degree-two homogenizations of any two such determinants have a common projective root (the actual sixth head with homogeneous coordinate \(1\)), and their Sylvester resultant is zero. This implication holds even if a determinant drops degree or is identically zero; no root or leading coefficient is discarded at reduction, and we never divide by the sixth head.

In every role (7) plus these division-free pairwise resultants gives the unit ideal in residue. Thus the true integral head coordinates cannot reduce to a point satisfying them. This excludes the entire specified all-live case and completes the fixed Lobatto edge.

## Replay

Over \(3203\) and \(4253\), the fixed monic nonzero-node hull splits into the endpoint one and six simple nonzero interior residues. Its weights use
\[
                   v_r=\frac{r}{J[x\prod_{s\ne r}(x-s)](1)} .
\]
All node differences, primitive denominators through eight, weight denominators, rank pivots and affine line denominators actually used are checked at each place. Denominators are therefore units in each selected stage valuation. The first three roles are ordered with a distinguished dead head in §3 and symmetric as a set in §§4–6. Rotation of the first three rows changes determinants only by a common sign. No real sorting of residue roots is used.

The standard replay uses interpolation linear systems, univariate Euclidean gcd, and bivariate Gröbner bases. The direct replay uses the Hermite cardinal formulas, quotient multiplication rank, and exact Macaulay row spaces of total degree at most eighteen. Its reductions subtract polynomial rows explicitly in the necessary fifth ideal, and its unit checks express \(1\) in the resulting row span. Both use quadratic interpolation to extract the determinant coefficients, valid by the proven degree bounds. The exact replay does not presume agreement of characteristic-zero and modular sixth-head degrees. This is a written proof with two finite arithmetic replays, not a new Lean-native certificate or an unrestricted DIRK stage improvement.

The standard mode requires SymPy. The direct mode also uses python-flint for the finite row spaces.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
