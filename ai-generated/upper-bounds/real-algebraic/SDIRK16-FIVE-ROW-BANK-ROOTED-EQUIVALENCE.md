# The five-row reverse bank is sufficient for ordinary order ten in the three-port chart

**Result.** In the fixed-head causal three-port SDIRK construction, scalar precision nine and the full five-row reverse word bank are equivalent to ordinary order ten under the architecture below. Thus another rooted tree of order at most ten cannot add a constraint beyond the full bank. This does not say that partial terminal and early-row consequences exhaust the bank or that a current scalar survivor is a tableau.

## Actual architecture and notation

Work in unit-diagonal variables, with physical common diagonal \(G>0\), \(H=1/G\), forward clock \(x=c/G\), and reverse clock \(X=H-x\). Before the exact twin redirects, the virtual head has zero output weights, forward port rows are explicitly isolated in the actual forward suffix block \(B\), and the actual head-to-suffix feed is
\[
  (E_fJ_f-BE_f)D .
\]
Here \(E_f\) evaluates at the physical virtual suffix clocks, \(J_f\) integrates polynomials in \(x\) from zero, and the fixed linear head return \(D\) has degree at most four and is exact on actual elementary stage profiles of tree size at most four. For a tree \(t\), its normalized model \(f_t\) is the usual product of the primitives of its child models and has degree \(|t|-1\). Twin redirects preserve every rooted weight, so use the virtual tableau throughout.

At each of the three distinct protected sites, the head evaluation \(E_{f,p}D\) is its literal coordinate row. Its full head row is literally \(E_{f,p}J_fD\) on arbitrary head inputs (equivalently, its strict row is \((E_{f,p}J_f-E_{f,p})D\)). The corresponding protected suffix row of \(B\) is its unit coordinate row. Therefore actual head and suffix values at the paired ports agree for every tree: start with the constant profile, apply the literal row identities to each child and multiply at the root. This makes no purity assertion at high grades.

The actual reverse \(L\) is the adjoint of \(B\) for \(\langle u,v\rangle_b=\sum_i b_i u_i v_i\); diagonal clock multiplication is self-adjoint. The protected reverse columns have no entries into unprotected rows. Consequently unprotected reads of words in \(L,X\) are unchanged by deleting the protected rows and columns. These are assumptions on the actual tableau, with no comparison tableau or positivity. The scalar functional is \(\mathcal I_f F=G\int_0^H F(x)\,dx\), or \(\mathcal I_r F=G\int_0^H F(X)\,dX\) after reflection. Scalar precision nine refers to literal virtual suffix weights on polynomial evaluations through degree nine, whether or not coordinates are duplicated. Multiplying a normalized tree identity by \(G^{|t|-1}\) restores the physical identity.

## Why the sealed head meets these hypotheses

Use the tracked [four-row bank and first two forward ports](sdirk14-order9-movable-double-merge/README.md), §§1–2. On the first four rows the actual defects \(g=A_hx-x^2/2\) and \(d=A_hx^2-x^3/3\) satisfy \(A_hg=g+(C_h-I)g/\eta\) and \(3d=2(A_h+C_h)g\). The first three satisfy them with the prescribed old tap; row four enforces both by prescribing its three clock moments and solving the scalar affine equation for \(g_4\). Thus the actual deviations through size four are spanned by \(g,xg\). The next two rows at \(v,w\) are locally pure through size five; the inverse of the actual six-column frame \((1,x,x^2,x^3,g,xg)\) returns the degree-three polynomial part \(D_f\) and kills \(g,xg\). In particular \(D_f\) is exact on all actual profiles through size four on these six rows.

The third sealed head port \(z\) uses the literal strict row \(\mu_zD_f\), with \(\mu_pF=(J_fF)(p)-F(p)\) and unit diagonal. It is locally pure through size five by induction on child size, since all its strict reads through child size four are reconstructed exactly. Set \(R=(x(x-v)^2(x-w)^2)'\). The double roots give \(R(v)=R(w)=0\) and \(\mu_vR=\mu_wR=0\); the chosen third clock satisfies \(\mu_zR=0,\ R(z)\ne0\). With \(D_f\) extended by a zero column at \(z\), the actual return is
\[
       D=D_f+\frac{R}{R(z)}(e_z^\mathsf T-E_zD_f).
\]
The contrast is zero on every actual profile through size four, so \(D\) is still exact there. It evaluates literally at \(v,w,z\), and the three literal strict rows are \(\mu_pD\) since \(\mu_pR=0\). Forward isolation is explicit in the virtual construction: these three suffix rows have only their unit diagonal inside \(B\); we do not infer this from weighted adjoint at a potentially zero weight. The construction and exact sealed parameters are recorded in the [three-port archive](../../research/real-sdirk9-triple-port-altered-grade/README.md) and its [literal feed replay](../../research/real-sdirk9-triple-port-altered-grade/triple.py).

The two null sources can also be obtained directly. On the actual head put \(U=C_h A_h-A_h C_h-A_h^2\). It kills the formal model by the primitive commutator identity and carries the four columns \(1,x,x^2,U1\) to true zero-model columns \(U1,Ux,Ux^2,U^21\) through size five. Their first-four restrictions are independent: \(U\) is lower triangular with diagonal \(-1\), \(U1=-2g\), and the original four-row frame \((1,x,x^2,g)\) is invertible. At all three head ports the four pure columns are zero by the actual local purity through size five. For either polynomial \(P_r(H-x)\) or \((H-x)P_r(H-x)\), its literal clock polynomial column is an actual combination of bushes through size five, vanishing at the head ports. Subtract the unique combination of the four zero-model columns that cancels its first-four reads. The result is an actual head-null source with exactly the desired model. This necessity argument is independent of the later sufficiency argument.

## Full reverse bank and its paid cone

Let \(P_r(X)=\prod_p(X-X_p)\) be the protected hull in reverse coordinates, and \(q_i=b_iP_r(X_i)\) on unprotected physical coordinates. Write \((v,K)\) for any actual and model pair of length at most four from \((\mathbf1,1)\) in \((X,L)\) and \((X,J_r)\), respectively, with \(J_r\) integrating from zero. The full bank is
\[
 (q^\mathsf Tv,\ q^\mathsf TXv,\ q^\mathsf TX^2v,\ q^\mathsf TLv,\ q^\mathsf TXLv)
 =
 (\mathcal I_r(P_rK),\,\mathcal I_r(P_r XK),\,\mathcal I_r(P_rX^2K),\,
 \mathcal I_r(P_rJ_rK),\,\mathcal I_r(P_rXJ_rK)).
\]
Necessity uses the sealed head's two actual head-null sources of size at most five, whose models are the reflected \(P_r,XP_r\). Their suffix profiles are their evaluations by the degree-four feed. Apply clock marks or primitive extensions, each costing one vertex, and transpose the actual suffix words (and formally their integral models). The sources pay \(q^\mathsf T,q^\mathsf TX\) on all words of length at most five. This is equivalent to the displayed bank: for an outer \(X\) use the rows \(qX,qX^2\) on the shorter word, and for an outer \(L\) use \(qL,qXL\). These are actual physical words, not laws obtained only on grouped means.

We will use the following consequence. If \(F\in\mathcal P_d\) vanishes at all forward ports with \(d\ge4\), and \(A_f\) is a forward word of \(r\) letters (literal clock marks and \(B\)-primitives) with \(d+r\le9\), then
\[
        b^\mathsf T A_f E_fF=\mathcal I_f(\mathcal A_f F),                 \tag{*}
\]
where the polynomial word on the right replaces \(B\) by \(J_f\). Transposition reverses the actual word with \(x\) replaced by \(H-X\) and \(B\) by \(L\). The formal version follows by integration by parts, equivalently by interchanging the primitive integral and the output integral; the adjoint primitive in \(X\) integrates from zero. Now \(F(H-X)=P_r(X)Q(X)\) with \(\deg Q\le d-3\). Its constant term in \(Q\) uses \(q^\mathsf T\) on a word of length at most \(r\le5\). A term \(X^j\), \(j\ge1\), uses \(q^\mathsf TX\) on a word of length at most \(r+j-1\le r+d-4\le5\). Expand affine marks into powers of \(X\), introducing only shorter words. The final weighted read vanishes on the protected coordinates because of \(P_r\), and prior reverse word reads on the unprotected coordinates are unchanged by the crop. This proves (*).

## Abstract single-defect-child lemma

Let the same feed and exact port identities hold for a degree-at-most-\(m-1\) head return \(D\) exact on actual head profiles through tree size \(m-1\). Let the output be on the suffix, with scalar precision through degree \(2m-1\). Suppose that (*) holds for every port-vanishing injection \(F\in\mathcal P_d\), \(d\ge m-1\), under any word of \(r\) forward letters with \(d+r\le2m-1\). Then ordinary rooted order \(2m\) holds. Here \(m\) is the first size of a child whose head return may be imperfect; the suffix profiles themselves are pure through size \(m\).

Write \(D_t=D\Phi_{\rm head}(t)\) and \(k_t=\Phi_{\rm suffix}(t)-E_fD_t\). We have \(k_t=0\) on all protected ports for every tree. The feed makes the suffix pure through size \(m\) by induction; in particular \(k_t=0\) for \(|t|\le m-1\).

For a parent \(t\) of size at most \(2m\), at most one child \(u\) has size at least \(m\), since two would cost \(1+2m\). If there is none, the suffix profile is pure, so \(k_t=E_f(f_t-D_t)\), a port-vanishing polynomial of degree at most \(|t|-1\) whenever this injection is nonzero. Otherwise all other primitivized child profiles have pure product \(E_f p\), with \(p\) a scalar monomial of degree the sum of their sizes. The suffix primitive on \(u\) is \(E_fJ_fD_u+B k_u\), so
\[
   k_t=(E_fp) B k_u+E_fF_t,\qquad F_t=pJ_fD_u-D_t.
\]
The polynomial \(F_t\) vanishes at every port because \(k_t,k_u\) vanish there and \(B\)'s port rows are isolated. Its degree is at most \(|t|-1\), since \(\deg D_u,\deg D_t\le m-1\) and \(|t|-1=|u|+\deg p\) with \(|u|\ge m\).

Each nonzero injection arises at a subtree \(v\) of size at least \(m\), so assign \(d=|v|-1\ge m-1\). Its later primitive and clock letters cost exactly the size difference \(r=|t|-|v|\). Hence \(d+r=|t|-1\le2m-1\) even if the injected polynomial drops below degree \(d\). By (*) we can replace all \(B\)'s in the recursion by formal \(J_f\)'s for the purpose of computing its output. The resulting polynomial for \(k_t\) is \(f_t-D_t\): in the one-large-child case this is
\[
     pJ_f(f_u-D_u)+pJ_fD_u-D_t=pJ_ff_u-D_t=f_t-D_t,
\]
and in the other case it is the explicit injection. Finally scalar precision pays the literal \(E_fD_t\), so the suffix output is \(\mathcal I_f(f_t-D_t)+\mathcal I_f(D_t)=\mathcal I_f(f_t)\), the ordinary rooted target.

For the sealed three-port head take \(m=5\). The degree-four return and literal twin rows satisfy exactly the preceding hypotheses, and the three-port hull plus the paid reverse bank supply (*) when \(d\ge4,\ d+r\le9\), as proved above. No new source or moment proof is required.

The necessity of the five rows also appears in [the fixed-head rank obstruction](sdirk16-ap-spacing.md#a-rank-obstruction-before-the-grouped-reverse-equations). Sufficiency uses neither a prescribed reverse decoder nor a mean-kernel hypothesis. It is not a word/rooted equivalence for general SDIRK methods. At order eleven the size count no longer forbids two imperfect children.
