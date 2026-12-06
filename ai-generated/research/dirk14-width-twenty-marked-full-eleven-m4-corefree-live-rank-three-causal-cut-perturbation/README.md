# M4-double live rank three: causal pure perturbations and the missing-carrier chronology

**Scoped theorem.** Consider the original real ordinary width-twenty order-fourteen chart
\[
              (e_6,e_7,e_8,e_9,e_{10},e_{11})=(13,15,16,17,19,20)
\]
with zero reverse invariant core, \(C(2)\), live numerical \(q\)-pools, forward invariant rank three and invariant \(F_4\subset U\) of rank two. These last fourth-space conditions are necessary when there is at most one nonterminal weighted clean, by the [anchored-cut reduction](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-three-anchored-cut/README.md). They remain explicit premises when there are two cleans.

Every surviving chart satisfies a causal restriction: any actual covector annihilating \(E_5\) and nonzero on the missing \(U/F_4\) direction must have a nonzero coordinate **after** at least four distinct earlier retained live-head labels. Here retained coordinates mean the true earliest-pivot invariant projection. In the case of one literal joint-zero axis, the nonliteral invariant core must be a single ordinary-zero dirty triple with nonzero \(q\)-pool, at the unique root of the reflected cubic multiplier \(L\). The first physical member is the first nonzero-clock stage outside the literal axis. Before the second physical member there have been two or three distinct retained live-head labels (including at least two distinct nonzero external labels other than the triple clock), and before the third there have been at least four. In particular an early completed triple is impossible. The late third remains open. With two literal axes, the fourth space equals their span, and both axes have distinct nonzero clocks and precede every nonzero-clock nonmask stage.

## 1. A triangular pure perturbation

Use the [M4 common flag](../dirk14-width-twenty-marked-full-eleven-m4-corefree-low-products-nine-zero-regular-singleton/README.md) and the anchored-cut reduction. In a missing-refund survivor the true data are
\[
 \dim U=3,\quad W=F_4,\quad \dim W=2,\quad
 F_5\cap U=W,\quad f_5=4,\quad
 F_6=U+h\mathcal P_2,\quad F_7=U+h\mathcal P_3 .
\]
The projected \(F_5\) is the whole affine moving plane. In the actual earliest-pivot projection \(\pi\), with causal zero reinsertion \(E\), write \(Q=I-E\pi\) and \(g=\pi h\); nonzero scalar bases are normalized. Put \(\lambda(u)=[x^3](\pi Au/g)\) for \(u\in U\), meaning the cubic coefficient in the unique polynomial multiplier, **not** pointwise division by a possibly zero head. Then \(\lambda\) vanishes on \(W\), and \(\lambda(Q\mathbf1)\ne0\) by the anchored-cut reduction. The actual clock on \(U/W\) is nonzero. We will show that a suitably placed covector can cancel \(\lambda\) by a genuine order-preserving change of tableau.

For clarity, let \(\psi_t(x)\) be the exact scalar polynomial model of a rooted tree \(t\), starting with one at the one-vertex tree, applying integration from zero at extension, and multiplication at rooted sum. Grade means tree size minus one. The true pure spaces are spanned by \(\boldsymbol\Phi_t(A)-\psi_t(\mathbf c)\) of their indicated grades or less, with the true scalar powers also available in \(E_j\). Consequently
\[
       AF_j\subset F_{j+1},\quad CF_j\subset F_{j+1},\quad
       F_i\odot E_j\subset F_{i+j}.
\]
These facts follow directly by linearity from rooted extension, rooted sum and the same scalar operations. Genuine order fourteen gives \(\mathbf b^{\mathsf T}F_j=0\) for \(j\le13\).

Suppose a real covector \(r^{\mathsf T}\) annihilates \(E_5\) and is nonzero on \(U\). It kills \(W\), so \(r|_U\) is proportional to the nonzero \(\lambda\) on the one-dimensional quotient \(U/W\). Let \(j\) be its last original physical nonzero index. Suppose there are at most three distinct retained live-head labels strictly before physical index \(j\). Choose a monic cubic \(P\) with all those labels as roots, multiplying by extra factors as necessary. Define the actual original vector
\[
                         v=E\pi\bigl(hP(C)\bigr).
\]
It belongs to \(F_7\), since \(hP(C)\in F_7\) and its omitted correction belongs to \(U\subset F_6\). Its projected cubic coefficient is one. It vanishes at every physical index strictly before \(j\): all omitted coordinates are zero by reinsertion, and every earlier retained row has zero head or a root of \(P\). Thus \(v r^{\mathsf T}\) is lower triangular.

Choose the unique scalar \(\theta\) such that \(\lambda=\theta r|_U\), and consider the genuine tableau
\[
                          A'=A-\theta v r^{\mathsf T},
                         \qquad \mathbf b'=\mathbf b .
\tag{1}
\]
The clock is unchanged because \(r^{\mathsf T}\mathbf1=0\). This is not an assertion that a projected matrix itself is a Runge--Kutta tableau.

Here is the exact preservation argument. Every true stage weight vector through grade six is unchanged: induction for extension uses that \(r\) kills every original input of grade at most five; rooted products of unchanged lower vectors remain unchanged. At any subsequent grade \(a\), induction gives
\[
                       \boldsymbol\Phi_t(A')-\boldsymbol\Phi_t(A)\in F_a.
\tag{2}
\]
For extension, apply \(A\) to the preceding difference and add the new term in \(\mathbb R v\subset F_7\subset F_a\). For rooted sum, expand the difference of the two products and use \(F_i\odot E_j\subset F_{i+j}\), noting that previously modified vectors belong to the original \(E_j\). Thus (2) holds through grade thirteen, so all elementary weights through order fourteen agree.

The **spaces themselves**, not merely the order, are unchanged. Through grade six they are unchanged pointwise. Since \(F_7=F_6+CF_6\) and the clock is unchanged, \(v\) belongs to the new \(F'_7\). The reverse induction with \(A=A'+\theta v r^{\mathsf T}\), the same covector killing \(E'_5=E_5\), and \(v\in F'_7\), gives \(\boldsymbol\Phi_t(A)-\boldsymbol\Phi_t(A')\in F'_a\) at every subsequent grade. Together with (2) this gives \(F'_a=F_a\) and \(E'_a=E_a\) (the scalar polynomials are unchanged). This also follows by recursively generating the spans by extension and rooted sum. In particular all the stipulated ranks, the invariant core and \(q\)-band are unchanged.

The original terminal is untouched: since its head is zero, rank four of \(g\mathcal P_3\) supplies at least four distinct live labels before it; therefore \(j\) cannot be the terminal under the assumed causal count. Hence \(r_s=0\) and the last column, clock and ordinary weight are unchanged. The ordinary reflected low relations are unchanged as well: \(\mathbf b^{\mathsf T}C^a v=0\) for \(a\le6\) from its actual pure grade seven. The condition \(C(2)\) is unchanged pointwise. We may therefore apply all the original chart prerequisites to (1), with the same live \(q\)-pools and true projection. Its cubic coefficient on \(U\) is
\[
             [x^3](\pi A'u/g)=\lambda(u)-\theta r^{\mathsf T}u=0 .
\]
It has the forbidden anchored quadratic grade-five bank of the anchored-cut reduction. This contradiction proves the stated causal restriction.

## 2. Local classification of the missing invariant line

Let \(K\) be the space of literal joint-zero axes and \(k=\dim K\). The actual invariant core is \(K\) together with the full local \(q\)-kernels on ordinary-zero dirty coordinates. We have \(1\le k\le3\), since the genuine line \(F_3\subset K\). A vector in \(W=F_4\subset U\) is supported on \(K\) and at most the unique root of \(L\), where \(d=qL(C)\) is the actual cubic reflected defect. For one or no clean this is the common invisible quartic contrast. With two cleans and the stipulated \(F_4\subset U\), a visible quartic polynomial \(P_5\) from \(Lf=P_5\) on dirties would vanish at every dirty label outside the at most three local invariant labels; there are at least thirteen nonzero \(q\)-pools, so its degree at most five forces \(P_5=0\). Thus the same support conclusion holds under the present premises.

No nonliteral component of \(W\) can be supported on an ordinary-zero dirty **pair**. Indeed its nonzero kernel vector \(u\) on the pair satisfies \(\sum q_i u_i=0\) and \(\sum q_i u_i^2=0\), the latter by the actual grade-eight product of the \(W\)-vector with itself. Other dirty components of the \(W\)-vector are zero, as just proved; literal components have zero \(q\). Since both \(q\)-entries and both kernel entries are nonzero, these equations force an opposite-\(q\) pair with equal kernel entries. The pair's indicator is its full local \(q\)-kernel. Its retained zero-base head is nonzero by the full local trace. Hence its local \(qh\)-sum is nonzero. The full moving \(F_5\) plane supplies a genuine \(f=h+u'\in F_5\), \(u'\in U\). Pairing the grade-nine product of the \(W\)-vector with \(f\) against \(q\) is then nonzero (the local \(U\)-correction is constant on the pair). This contradicts the genuine \(q\perp E_9\).

If \(k=2\), all nonliteral invariant rank consists of one pair, so the preceding argument proves \(W=K\). Its two literal mask clocks must be nonzero, distinct, and both masks physically precede the first nonzero-clock nonmask row. Here are the elementary guards. The first nonzero physical clock \(a\) has diagonal \(a/2\) by \(C(2)\), so its genuine cubic stage defect \(Ac^{\odot2}-c^{\odot3}/3\) there is \(a^3/6\ne0\). It lies on a literal mask since \(F_3\subset K\). Any first nonmask nonzero row before the other mask could not use a tap from this initial mask, since \(AF_3\subset W=K\); its own diagonal would then have to integrate both \(x\) and \(x^2\) exactly at its nonzero clock, impossible. Thus the other mask precedes this first nonmask. If its clock were zero, \(C(2)\) there forces its tap from the first mask zero, so its cubic defect is zero. The first nonmask again cannot read the first mask (and the second has zero clock). If the two mask clocks were equal to \(a\), \(C(2)\) would instead make their cubic defects both \(a^3/6\); \(AF_3\) forces the sum of the two mask taps at the first nonmask zero. That too is incompatible with the two exact nonzero-clock primitives. This proves the two-clock claim.

If \(k=1\), the single literal axis belongs to \(F_3\subset W\). Thus \(W\) has a nonliteral line at the root of \(L\). Two distinct ordinary-zero pair fibres cannot contain it, by the previous pair argument and its single-pole support. Consequently the remaining invariant rank two is entirely the full \(q\)-kernel \(U_\sigma\) on one ordinary-zero dirty triple at a common clock \(\sigma\). Write
\[
                  W=K+\mathbb R u_0,\qquad
                  U=K+U_\sigma,\qquad u_0\in U_\sigma,\ u_0\ne0 .
\]
On the triple use the nondegenerate ambient diagonal form \(B(x,y)=\sum q_i x_i y_i\). The actual grade-eight square gives \(B(u_0,u_0)=0\). The triple \(q\)-pool is nonzero: otherwise \(U_\sigma\) has two-dimensional rank and the restriction of \(B\) has one-dimensional radical spanned by the triple indicator. Its quotient form is nondegenerate of dimension one over the reals, so every isotropic vector is radical. Then \(u_0\) is a nonzero multiple of the indicator. Its projected zero-base head would be nonzero; hence \(B(u_0,h+u')\ne0\) for a genuine \(F_5\)-lift \(h+u'\), \(u'\in U\), contradicting the grade-nine pairing. This proves the nonzero pool.

The restriction of \(B\) to \(U_\sigma=\ker q\) is now nondegenerate, and the orthogonal complement there of the isotropic line \(\mathbb R u_0\) is that very line. Define the actual localized covector
\[
                            r=q\odot u_0 .
\]
It annihilates \(E_5\) because \(u_0\) is genuinely in \(F_4\) and \(q\perp E_9\). Its restriction to \(U_\sigma\) is nonzero and kills \(\mathbb R u_0\). Thus \(r|_U\) is proportional to the actual missing functional \(\lambda\).

The moving plane can even be lifted without a twist. Pick the representative \(h\in F_5\) with projected multiplier one (subtracting an invariant vector from the original head if necessary). Since \(q\odot u_0\) pairs to zero with \(h\) and with \(Ch\) on this one-clock triple, and a true lift of \(Cg\) in \(F_5\) differs from \(Ch\) by an invariant vector, their difference belongs to \(W\) by nondegeneracy. Hence \(Ch\in F_5\) and \(F_5=W+h\mathcal P_1\). For any original input \(p(\mathbf c)+hR(C)\), \(\deg R\le1\), its value under \(r\) is zero. In particular
\[
      r^{\mathsf T}Q\bigl(p(\mathbf c)+hR(C)\bigr)
        =-r^{\mathsf T}E\pi\bigl(p(\mathbf c)+hR(C)\bigr).
\tag{3}
\]
In the earliest-pivot projection of the full triple kernel exactly its last physical member \(j\) is retained, with nonzero base because its \(q\)-pool is nonzero. The covector \(r\) is zero outside the triple. Thus (3) is exactly a scalar multiple of the numerical combined input at \(j\), with nonzero scalar because \(\lambda(Q\mathbf1)\ne0\). In particular \((u_0)_j\ne0\). The last nonzero original coordinate of \(r\) is \(j\), so §1 proves that at least four distinct retained live-head labels precede \(j\). This does not require all of them to be proper or to have nonzero ordinary weights. It excludes the early completed triple. The actual missing clock is \(\sigma\), necessarily nonzero.

## 3. The first two physical triple members

The one literal mask, say at clock \(a\), is again the first nonzero physical clock, with cubic defect \(a^3/6\ne0\). Since \(F_3=K\), \(AF_3\subset W\) forces the taps from that mask into every row outside the triple and mask to be zero. The first nonzero-clock nonmask stage must therefore be a triple member; otherwise only its own diagonal could integrate the first two positive powers, impossible. At this first triple member, exact \(C(3)\) (the cubic pure defect vanishes outside \(K\)) forces its tap from the literal mask nonzero; otherwise it again has only one nonzero-clock node. As \(A K\subset W\), the first component of \(u_0\) is nonzero.

Normalize all clocks and coefficients by \(\sigma\ne0\), so the triple clock is one, and use \(a\) for the normalized literal-mask clock. Exact \(C(2)\) and \(C(3)\) at the first triple give \(a\ne0,1\). Its mask tap \(z_1\) and diagonal \(\delta_1\) satisfy
\[
             z_1 a+\delta_1=1/2,\qquad z_1 a^2+\delta_1=1/3,
             \qquad z_1=-\frac1{6a(a-1)} .
\]
Denote the mask tap into an arbitrary original triple row \(i\) by \(z_i\); its fourth scalar defect is \(\gamma z_i\) for a common \(\gamma\), since \(A K\) and that fourth defect both lie in \(W=K+\mathbb R u_0\), with first triple tap nonzero. The first row determines
\[
                 \gamma=\tfrac12 a(a-1)(2a-1).
\tag{4}
\]
At every triple row the actual first three positive-power equations (third including this fourth defect) therefore give
\[
             \sum_{\ell\text{ outside mask and triple}}
                         A_{i\ell}c_\ell(c_\ell-1)(c_\ell-\tfrac12)=0 .
\tag{5}
\]
Indeed the projected polynomial \(x(x-1)(x-\tfrac12)\) has zero integral from zero to one; its value at \(a\) is (4), and at triple clock one is zero. This uses the exact physical row including all its earlier external inputs, not a declared tap deletion.

Consider the first distinct nonzero external clock \(t\ne1\) after the first triple, outside the mask and triple. Before that row its only accessible nonzero clocks, apart from its own, are one and the literal mask clock (whose tap there is zero). If a prior nonmask outside row at clock one had occurred before this first external label, the same two-positive-powers test would already forbid that row. Thus the exact fourth stage order outside \(W\), tested on \(x(x-1)(x-t)\) of degree three, gives \(J[x(x-1)(x-t)](t)=t^3(2-t)/12=0\). So \(t=2\). All its available earlier/current taps at clock one can be summed for scalar inputs. Their total is \(4/3\), and its own diagonal is \(1/3\), by the first and second positive-power equations. Its fifth scalar defect is \(4/15\ne0\). Thus this retained external row is genuinely head-live.

If the second physical triple member were earlier than the second distinct nonzero external label other than one, its earlier external scalar inputs could have clocks only zero, one and two. Equation (5) forces its total tap from clock two to be zero (if that label has appeared). The exact first and second positive-power equations at that triple then give \(z_i=z_1\), so its \(u_0\)-component equals the first one and is nonzero. But with the first two components equal to \(\alpha\ne0\) and the last component \(\zeta\ne0\), the two true equations \(B(1,u_0)=B(u_0,u_0)=0\) imply
\[
       (q_1+q_2)\alpha+q_3\zeta=0,\qquad
       (q_1+q_2)\alpha^2+q_3\zeta^2=0 .
\]
Subtract \(\alpha\) times the first from the second. Since \(q_3\zeta\ne0\), we get \(\zeta=\alpha\), which makes the numerical \(q\)-pool zero, contradiction. Thus two distinct external nonzero labels other than one precede the second triple member.

The second such external label, say \(t\ne0,1,2\), also gives a genuine head-live row: outside \(W\) the first three positive powers are exact, the literal-mask tap is zero, and all accessible other positive clocks are one and two. Testing \(x(x-1)(x-2)(x-t)\) gives its fifth scalar defect
\[
                       \frac{t^3(3t^2-15t+20)}{60}\ne0 .
\]
The quadratic has negative discriminant \(-15\) and positive leading coefficient. There is no assumption about signs or numerical ordering of the actual retained clocks. The exact primitive formulas used above and (4) are replayed below.

Finally, since the first physical \(u_0\)-component is nonzero, the kernel contains a missing-direction representative supported on just the second and third physical triple rows: take their nonzero two-coordinate \(q\)-kernel vector. It is independent of \(u_0\). If four distinct retained live-head labels were strictly before the second physical triple member, its actual \(A\)-image and projected image would be zero there by triangularity. The cubic projected multiplier would then vanish identically, contrary to nonzero \(\lambda\) on the missing line. Hence there are at most three distinct earlier live labels at that second member, and by the preceding two external head reads at least two. At least four precede the final member by §2.

This completes the claimed structural and chronological reduction. No claim is made that the late third member is impossible. The literal-only missing case, the two-mask nonliteral pair after its initial masks, the genuinely visible two-clean fourth, and lower invariant ranks remain separate.

## Replay

The two exact modes verify the rational formulas from the original triple and the first two external scalar primitives. The causal perturbation and preservation of the full true filtration are mathematical proofs, not numerical search, and no new whole-tableau Lean certificate or unrestricted lower-bound improvement is claimed.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh         | diff -u replay.txt -
bash replay.sh direct  | diff -u replay.txt -
~~~
