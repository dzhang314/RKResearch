# The first exterior origin excludes both remaining full-fourth-rank nonzero-coupling cells

**Theorem (real, scoped).** In the original ordinary real lower triangular twenty-stage order-fourteen rank window \((e_6,e_7,e_{11})=(13,14,19)\), there is no tableau with \(\dim U_r=2,\dim M_4=4\) and nonzero ordinary moving coupling.

The [previous reduction](../dirk14-width-twenty-rank-two-nonzero-moving-square-reduction/README.md) left only a two-mask rank-two forward core with \(f_4=3,f_5=4\), and a two-mask rank-three forward core with a varying exceptional origin and an affine moving multiplier vanishing there. Rather than eliminating their remaining square-residual polynomial directly, use the first literal exterior origin. It forces the fifth pure space to see a nonzero origin direction. This is already impossible in the first residual and pays the missing grade-nine square pairing in the second.

## 1. A causal obstruction at the first exterior origin

Use the original \(A,C=\operatorname{diag}(\mathbf c),B=\operatorname{diag}(\mathbf b)\), genuine \(E_j,F_j\), \(M_j=\operatorname{Ann}E_{13-j}\), and grade equal to rooted tree size minus one. In each residual there are two disjoint literal indicator masks \(\boldsymbol\chi_1,\boldsymbol\chi_2\in F_3\), each supported at a single numerical clock. Their span is the true cubic space \(F_3\). The original full \(E_6\) profiles are constant on each mask because all invariant directions other than these indicators, if present, have been cleared on the masks, the moving head \(\mathbf w\) has been cleared there, and the scalar clock is constant there.

The *exterior* consists of all physical rows outside these masks. At all nonzero exterior clocks \(a\), every actual \(E_6\) profile has the form
\[
                            H(a)+w_j Q(a)
\]
at row \(j\) of that clock. Indeed in the invariant forward rank-two case \(U_f\) consists just of these masks; in the invariant rank-three exceptional-origin case its extra direction \(\mathbf u_0\) is supported at the exterior origin and clear on both masks. The true \(E_6\) bands from the previous proofs are the scalar degree-six polynomials plus \(U_f+\mathbf w\mathcal P_3(C)\) or \(U_f+\mathbf w\mathcal P_2(C)\), respectively.

The actual two-cubic forward projection arguments in those proofs give a physical exterior origin before the second distinct nonzero exterior label. For clarity, the causal projection removes earliest pivots only on the two grade-three indicators; its scalar base becomes zero on retained mask rows and one on precisely the original exterior rows. Thus the projected base-live firstness is exactly physical exterior firstness, not first occurrence of a numerical clock among all rows. The two-cubic determinant uses the true constant error line through scalar degree three and preserved scalar quadrature; without a base-live origin before the second distinct nonzero exterior witness, the two-dimensional space \((x-a)(x-b)\mathcal P_1\) would contain a nonzero error-kernel polynomial with both primitive values zero, contrary to its nonzero determinant \(a^2b^2(a-b)^3/24\). At any earlier base-live origin the anchored cubic \(x(x-a)(x-b)\) has zero input prefix and zero scalar primitive there; consequently the projected error-line generator must vanish there, since its two proper primitives cannot both vanish. These facts concern true exterior rows (the projection does not change their values).

Let \(i\) be the first literal exterior origin in original forward order. There is at most one distinct nonzero exterior clock \(a\) on its strict prefix; the prefix may also have no exterior rows. There are no preceding exterior origins. Suppose *both* \(F_4,F_5\) vanish at \(i\), and that the marked head \(\boldsymbol\psi\in F_4\) is either \(\mathbf w\) or \(C\mathbf w\). We show this impossible in either residual.

First the actual \(\mathbf A\boldsymbol\chi_\ell\in F_4\) gives
\[
                 \sum_{j<i,\ j\in\operatorname{supp}\chi_\ell} a_{ij}=0,\qquad \ell=1,2.
\]
These are tap sums into entire physical masks, not a claim that their individual coefficients vanish. The true quadratic defect \(A\mathbf c-\mathbf c^{\odot2}/2\in F_2\subset F_3\) is zero at \(i\), so \((A\mathbf c)_i=0\) as \(c_i=0\). The preceding mask contributions cancel by their clock constancy and tap sums. If there are preceding exterior rows, all have the single nonzero clock \(a\), hence their total tap sum is zero:
\[
                        a\sum_{\substack{j<i\\ j\ {\rm exterior}}}a_{ij}=0 .
\]
If there are none, this sum is empty. The true row sum \(c_i=(A\mathbf1)_i=0\) therefore also gives \(a_{ii}=0\).

Next the genuine extension \(A\boldsymbol\psi\in F_5\) vanishes at \(i\). The marked head is zero on both masks by clearance, and the diagonal is already zero. Its preceding exterior values are either \(w_j\) or \(a w_j\). Thus
\[
                        \sum_{\substack{j<i\\ j\ {\rm exterior}}}a_{ij}w_j=0
\]
in both cases (if the prefix has exterior rows, \(a\ne0\)). Together with the constant mask tap sums and the ordinary exterior tap sum, this proves
\[
                              (A\mathbf v)_i=0\qquad(\mathbf v\in E_6).
\]
Indeed on each mask \(\mathbf v\) is constant, and on the preceding exterior label it is affine in \(w_j\) as just established; the diagonal and all later entries contribute nothing by lower triangularity.

Every positive-grade rooted weight of grade at most seven consequently vanishes at \(i\). For a rooted tree of size at most eight with at least one child, the Butcher weight is a coordinatewise product of extensions of its child weights, whose grades are each at most six; every such extension is zero at \(i\) by the displayed identity. The grade-zero leaf has actual value one. Thus every tree weight through grade seven agrees at \(i\) with its scalar profile evaluated at zero (all positive grades have scalar monomial profile proportional to a positive power of the clock). Every pure zero-profile combination in \(F_7\) then vanishes there. This contradicts the genuine \(L_7(\mathbf c)\in F_7\), because \(L_7(0)\ne0\).

## 2. The rank-two forward-core residual is excluded

In the first remaining case of the previous reduction, \(z=\dim U_f=2,F_3=U_f\) and \(f_4=3,f_5=4\). The [actual invariant-cubic geometry](../dirk14-width-twenty-small-reverse-invariant-cubic-zero-moving-exclusion/README.md), with its coupling-independent transfer in the [small-forward theorem](../dirk14-width-twenty-small-forward-coupling-independent/README.md), makes \(U_f\) exactly the two grade-three masks and provides the cleared head \(\mathbf w\). It also gives a physical exterior origin before the second nonzero exterior witness, and the true \(C\mathbf w\in F_4\) from the forward origin slope argument. More precisely, its invariant-fourth projection gives \(F_4=U_f+\mathbb R(\mathbf w L(C))\) for nonzero affine \(L\) of degree at most one. At an actual exterior origin \(L_7(0)=w_i S(0)\ne0\), while the anchored cubic forces \(w_i L(0)=0\). Thus \(L(0)=0\), and \(F_4=U_f+\mathbb R C\mathbf w\). The genuine clock advance \(C F_4\subset F_5\), with the true independence of the two moving monomials \(x,x^2\) on the forward effective labels, then gives
\[
                            F_5=U_f+\mathbf w\operatorname{span}\{x,x^2\}(C)
\]
because its actual dimension is four. Both spaces therefore vanish at every exterior origin. Apply §1 with \(\boldsymbol\psi=C\mathbf w\), obtaining the contradiction. No remaining square-residual or actual ordinary-pool hypothesis is needed.

## 3. The exceptional rank-three forward core earns its missing grade-nine product

In the second remaining case, \(z=3\) and there is the genuine K-algebra exceptional geometry of the [full-fourth-rank proof](../dirk14-width-twenty-three-forward-fourth-rank-four-coupling-independent/README.md). Here \(K=F_3\) is the two cleared grade-three masks, \(f_4=3\), \(F_4=K+\mathbb R\mathbf w\) with the actual cleared grade-four head \(\mathbf w\), and the extra pure vector \(\mathbf u_0\in U_f\) is supported at the exterior origin. The actual exterior origin before the second proper base-live label has zero head, by the same anchored cubic argument recalled in §1. In particular the first physical exterior origin \(i\) does have \(w_i=0\): any earlier exterior origin with nonzero head before the second proper witness would force the same cubic error multiplier to vanish, which is impossible.

If \(f_5=4\), genuine clock advancement and the independence of its first two moving monomials imply
\[
                              F_5=K+\mathbf w\mathcal P_1(C).
\]
Both \(F_4,F_5\) then vanish at the actual first exterior origin, and §1 applies with \(\boldsymbol\psi=\mathbf w\), giving a contradiction. Therefore \(f_5=5\). The actual forward moving numerator cap there is degree one; its invariant dimension is three, so the true five-dimensional fifth pure space saturates the cap:
\[
                             F_5=U_f+\mathbf w\mathcal P_1(C).
\]
Consequently \(\mathbf u_0\) is a **genuine grade-five** pure vector. The head \(\mathbf w\) is still grade four in this K-algebra geometry (clearance used just the two grade-three masks). Thus
\[
                           \mathbf u_0\odot\mathbf w\in E_9
\]
by its actual grade \(5+4=9\). This is the required missing pairing: the earlier reduction had only its grade-ten membership available, which could be tested by \(M_3\) but not by \(M_4\).

Now use exactly the actual row \(\mathbf d=\eta\in M_4\) of the previous rank-four reduction. The true \(M_4=U_r+\eta\mathcal P_1(C)\) contains both \(\eta,C\eta\), so the actual square and first marked square in \(E_9\) give the three moments of \(\mathbf d\) against \(w^2 c^j\) for \(j=0,1,2\). The new genuine grade-nine product also gives \(\sum_{\rm ext,\ c_i=0}\eta_i u_{0,i}w_i=0\). In the true exceptional origin relation
\[
                         \lambda u_{0,i}+S(0)w_i=L_7(0)
\]
multiply by \(\eta_i w_i\) and sum on the actual exterior origin. The previous effective \(\theta\)-relation gives \(\sum \eta_i w_i=\theta_0 P_*(0)\). Thus the new pairing pays precisely the missing square sample:
\[
 S(0)\theta_0 Z(0)=L_7(0)\theta_0 P_*(0),\qquad
 S_*(0)Z(0)=P_*^2(0),
\]
where \(G=\gcd(S,L_7)\) is monic, \(P_*=L_7/G,S_*=S/G\) and \(G(0)\theta_0\ne0\). No nonzero assumption on the moving multiplier at zero was made.

All other off-pole samples were already paid in the previous reduction. Its polynomial difference \(S_* Z-P_*^2\), of degree at most \(14-2\delta\) with \(\delta=\deg G\le3\), now has at least \(15-2\delta\) distinct roots, including the just restored sample. Thus it vanishes identically. The post-identity argument of the full-fourth-rank proof applies to this genuine nonzero constant moving numerator: coprimality and degree force \(S_*\) constant, \(\delta=3\); at every ordinary varying pole the two actual head groups become formal and zero via the true local square and weighted group pairing. Its uniform correction at the exceptional origin matches the formal polynomial value, and the actual exterior rank supplies a proper zero-head receiver. The first marked primitive there, with its paid scalar and marked degree budgets, is nonzero by the pinned exact quartic Gauss factor check, contradiction. This is precisely the earlier full-fourth post-identity contradiction, now with the exceptional origin pairing earned even when \(p(0)=0\).

This closes both remaining nonzero-coupling full-fourth-rank cases, completing the theorem.

## Replay and scope

The new replay checks the actual pure-rank counts and root/degree budgets in this proof. The earlier exact two-cubic projection determinant and quartic Gauss primitive roles are pinned through the preceding reductions. No new heuristic polynomial residual solving or unearned diagonal restriction has been used: the vanishing diagonal at the literal first exterior origin follows from its true scalar and mask tap sums.

The theorem concerns precisely the original \((13,14,19)\) window and the rank-two nonzero-coupling full-fourth cell. The separate published zero-coupling, other reverse-core and rank-three fourth-adjoint exclusions can then be combined, without extrapolating to other original rank windows. This is a written real mathematical proof, not a whole-tableau Lean-native theorem.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
