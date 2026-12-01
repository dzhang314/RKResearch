# Original real DIRK14 M6 (1,1): the nonlocal zero ordinary-head pools are impossible

**Exact scope.** An original real ordinary 19-stage order-14 DIRK is assumed with full \(E_{11}\), actual \(M_6\) double gain \(E_7\to E_8\), core ranks \((k,z)=(1,1)\), actual nonlocal reflected cubic \(d\), and all numerical pools of the actual ordinary \(bw\) zero. We exclude this case, including constant forward \(L\), nonconstant affine \(L\) coprime to \(Q\), and nonconstant affine \(L\mid Q\). We work with the actual original tableau, not a local projection of \(d\). This proof does not itself concern nonzero ordinary head pools, other ranks or gains, or the unrestricted width.

## 1. Original residual and two literal raw cuts

Take the necessary [zero-bw reduction](../dirk14-m6-one-one-nonlocal-zero-bw-reduction/README.md). Ordinary weights are the eight actual positive Lobatto masses, one at each fixed label, and zero at eleven ghosts. The actual first proper weighted row is at \(a\), the other five proper weighted labels are the actual roots of \(P=(x-\theta)Q\), where \(Q\) is a fixed monic quartic, all its roots are simple and proper and \(\theta\) is distinct from them. All five corresponding positive ordinary rows are strictly later than \(a\). The original mask \(H\) is literal raw2, and \(e\) spans the actual local reverse axis on the nonmask triple at \(\theta\). All three \(e\)-entries are nonzero. There is one \(\theta\) zero-amplitude ordinary row with mass \(\beta_\theta\), one distinct nonzero amplitude \(u_\theta\) strictly before \(a\), and one other nonzero amplitude strictly after \(a\) along with the ordinary row. The earlier amplitude is irregular:
\[
 u_\theta\ne W_\theta:=Q(\theta)/L(\theta),\qquad L(\theta)\ne0.
\]
The later ghost is actually \(d\)-live. No clock order beyond these physical placements is assumed.

The paid true grade-four head is \(v=wL(c)\) and
\[
 R_4=Q(c)-v-Q(c_2)H\in E_4,\qquad R_5=(C-\theta)R_4\in E_5.
\]
Here \(L=1\) if constant; otherwise normalize \(L=x-\nu\). The scalar model of \(R_5\) is \(P\). Its only possible supports are the literal origin, \(a\) and the literal terminal: all exterior heads have actual \(v=Q\), all other proper weighted labels are roots of \(P\), and \(C-\theta\) erases the actual triple. In the divisible case \(Q=L W\), the actual \(\nu\)-ghost has \(v=Q=0\), so also contributes nothing.

Use \(I f(x)=\int_0^x f(t)\,dt\), and the two fixed primitives
\[
 T=I[xP],\qquad S(x)=\int_x^1(1-t)P(t)\,dt .
\]
The actual lower triangle gives \(A(C R_5)\) zero on every physical row strictly before \(a\). Its genuine grade-seven model is \(T(c)+\text{mask term}+w U_4(c)\), \(\deg U_4\le4\). At actual \(a\) the model gives the literal nonzero diagonal \(\delta_a=T(a)/[aP(a)]\). Nonzero \(T(a)\), and all \(T,S\) values at the proper \(P\)-roots needed below, are fixed arithmetic checked in the pinned gates.

Use reverse \(N=A^{\mathsf T}\) with original physical order reversed. The true raw output \(N(b(1-C)R_5)\) is zero strictly after \(a\) in original order. Its genuine model is
\[
 N(b(1-C)R_5)= b S(c)+\gamma e+d V_4(c),\qquad \deg V_4\le4.
\]
Indeed the weighted input here is **actually** \(b(1-c)P(c)\): at every literal positive row \(R_5=P(c)\), while all other ordinary weights are zero. Testing against actual \(E_6\) uses the original Fubini identity and its actual forward advance \(E_7\). The two scalar products use grades at most 13, and the terminal coordinate is zero by \(Ae_s=0\). Thus the discrepancy is in the actual \(M_7^0=\mathbb R e+d\mathcal P_4\). No matching or projection by \(d\) has been made.

Every exterior ghost off \(\theta\) and off the special \(\nu\) in the divisible case is truly \(d\)-live and \(b=e=0\). At such a ghost after \(a\), the exact raw reverse equation forces \(V_4(c)=0\). This, rather than a live ordinary ratio \(d/b\), supplies the reverse cut.

## 2. The actual two-row comparison at \(\theta\)

Write the \(\theta\) amplitude order across the two sides of \(a\) as \(u=u_\theta\) early, and \(0,r\) later, with either chronological order of the last two allowed. Use the subscripts \(0,u,r\) to denote the three actual raw amplitudes. Put \(D_\theta=d_0+d_u+d_r\ne0\). From the actual pooled \(L\mu_{dw}=Q\mu_d\) and \(L(\theta)\ne0\) we have \(u\,d_u+r\,d_r=W_\theta D_\theta\). Since \(e\) annihilates the actual \(1,w\) columns there and \(e_r\ne0\),
\[
 d_0-d_r\,e_0/e_r
   =D_\theta-(u\,d_u+r\,d_r)/u
   =D_\theta(1-W_\theta/u)\ne0 .
\]
Subtract \(e_0/e_r\) times the later ghost zero equation from the actual clean \(\theta\) zero equation. Both are original raw equations from §1, so this gives exactly
\[
 V_4(\theta)=-\frac{\beta_\theta S(\theta)}
                      {D_\theta(1-W_\theta/u)} .
\]
The forward numerator at \(\theta\) has the complementary factor \(1-W_\theta/u\), from the genuine earlier raw zero \(T(\theta)+u\,U_4(\theta)=0\). This remains true when the early ghost has \(d=0\); neither its \(d\)-liveness nor a third later equation is used.

## 3. Constant or coprime affine: all eight exterior ghosts are used

Let \(\Omega,\Xi\) be the simple hulls of the actual eight exterior ghosts strictly before and after \(a\), \(j=\deg\Omega\), \(K=P\Omega\Xi\) the actual simple \(d\) hull. These eight clocks are distinct from each other and from the roots of \(P\), but can include numeric 0, 1, or \(a\) at a genuinely different physical ghost. The pooled \(d\) mass on \(K\) is \(U L(t)/K'(t)\), \(U\ne0\), with \(L=1\) in the constant case. Each \(Q\) root has just one \(d\)-live raw, its positive ordinary row. Thus its actual \(d\) coefficient agrees with this pool. The literal earlier forward zeros and later reverse zeros prove
\[
 L T+Q U_4=\Omega A_* ,\qquad V_4=\Xi B_* ,
 \quad \deg A_*\le 8-j,\quad \deg B_*\le j-4 .
\]
There is no division in the forward fit by a ghost amplitude or by an exterior affine root. At each \(t\) in the four \(Q\)-roots, the later true clean zero gives \(V_4(t)=-\beta_t S(t)/d_t\), while \(\Omega(t)A_*(t)=L(t)T(t)\). Consequently
\[
 (A_* B_*)(t)=-\beta_t P'(t) T(t) S(t)/U .
\]
At \(\theta\) the first numerator is \(L(\theta)T(\theta)(1-W_\theta/u_\theta)\); combine §2 with \(D_\theta=U L(\theta)/K'(\theta)\) to give the identical fifth formula. In particular no external hull is zero at any of the five samples, and genuine \(A_*,B_*\) are nonzero.

## 4. Divisible affine: a separate actual \(\nu\) cut with one ghost and one positive clean

Let \(L=x-\nu\) divide \(Q\), \(W=Q/L\) its fixed monic cubic. The true exterior bank consists of seven pairwise distinct off-mark ghost clocks outside \(P^{-1}(0)\) and one actual \(\nu\) ghost with nonzero amplitude \(u_\nu\ne W(\nu)\) and nonzero \(d\); \(W(\nu)\ne0\). The latter is a different physical row from the positive ordinary \(\nu\) clean. Both have literal \(e=0\). If the \(\nu\) ghost were later than \(a\), then the actual reverse zero there would give \(V_4(\nu)=0\), and the reverse zero at the actual positive \(\nu\) clean (which is later than \(a\)) would force \(\beta_\nu S(\nu)=0\), impossible. Thus the \(\nu\) ghost is strictly **earlier** than \(a\).

With \(D_\nu\ne0\) the actual \(d\) pool, the proved pooled \(dw=W d\) gives \(d_{\nu,\mathrm{ghost}}\,u_\nu=W(\nu)D_\nu\). Hence \(d_{\nu,\mathrm{clean}}=D_\nu(1-W(\nu)/u_\nu)\ne0\). The actual later clean reverse zero gives
\[
 V_4(\nu)=-\frac{\beta_\nu S(\nu)}
                  {D_\nu(1-W(\nu)/u_\nu)} .
\]
The genuine earlier ghost forward zero gives \(T(\nu)+W(\nu)U_4(\nu)=T(\nu)(1-W(\nu)/u_\nu)\). Unlike the live-head branch, this uses an ordinary positive clean and a true ordinary-zero ghost, not a two-live marked Gram identity.

Use \(\Omega,\Xi\) for the actual seven off-mark ghosts before and after \(a\); \(j=\deg\Omega\), \(K=P\Omega\Xi\) is the true 12-site simple \(d\) hull. Its numerical mass is \(U/K'\). Their literal raw readings give
\[
 T+W U_4=\Omega A_* ,\qquad V_4=\Xi B_* ,
 \quad \deg A_*\le 7-j,\quad \deg B_*\le j-3 .
\]
At each \(W\) root the actual positive clean contributes \(d_t=U/K'(t)\) alone, and the ordinary reverse zero and forward value \(T(t)\) give exactly the product \(-\beta_t P'(t)T(t)S(t)/U\). At \(\nu\) the just-paid two-raw formula gives the same product by its true total \(D_\nu=U/K'(\nu)\). At \(\theta\) use §2 with \(W_\theta=W(\theta)\) and actual \(D_\theta=U/K'(\theta)\). The two marked samples thus match the same five fixed data without imposing any relative order on the two marked early ghosts or the other ghost clocks.

## 5. Transfer of the fixed continuation gates, not their live-weight hypotheses

In all three branches the cofactor product has degree at most four and has the five exact fixed values above. Thus it equals \(F_a/U\), where \(F_a\) is the unique degree-at-most-four interpolant at all five \(P\)-roots of \(-\beta_t P'(t)T(t)S(t)\). The pinned exact replays give degree four and all relevant guards. Hence the forward/reverse degree bounds are exact: candidate \(j=4,\ldots,8\) for the first two cases and \(j=3,\ldots,7\) in the divisible case. The respective mathematical continuation proofs are [constant §§3–5](../dirk14-m6-one-one-nonlocal-constant-live-complete/README.md), [affine coprime §§2–4](../dirk14-m6-one-one-nonlocal-affine-coprime-complete/README.md), and [affine divisible §§3–5](../dirk14-m6-one-one-nonlocal-affine-divisible-complete/README.md). We invoke the actual displayed polynomial/chronology implications of those proofs, **not** their overall nonzero-bw hypotheses. Here is the check of each needed input.

* **Constant or coprime low grade.** The earlier actual physical prefix consists only of the literal origin, the literal mask, the \(\Omega\) ghosts, and the one irregular \(\theta\) ghost. At each regular ghost \(v=Q\) and \(w\ne0\). The same genuinely grade-five input \(p_0(c)-v H_1(c)-mH\), \(p_0=Z+QH_1\), with true affine matching of \(H_1\) at \(0,\theta\), erases precisely this prefix for \(Z\) divisible by \(\Omega\); the constant proof uses \(L=1\). The denominators \(Q(0)\) and \(Q(\theta)-L(\theta)u_\theta\) are nonzero. Its \(K_A=CA-AC-A^2\) is truly pure grade seven and vanishes at the actual clean \(a\), whose \(\delta_a\ne0\). Thus the proofs' actual \(p_0(a)=0\) follows. At the last-ghost test when \(j=6\) and \(Z=\Omega/(x-\xi)\), the five *earlier* ghost zeros kill the pure grade-seven head polynomial, since all five have distinct labels and nonzero \(w\); thus the literal \(\delta_\xi=0\) and the \(A\) or \(A^2\) zeros there are paid without any \(b\)-liveness. There is no claimed zero at a \(\theta\) ghost later than \(\xi\). The actual \(Q\)-root and measured \(\theta\) cofactor numerator values are exactly those from §§2–3, which determine the same anchored scalar interpolation. Therefore the prior exact coefficient, quotient-column, and padded determinant gates for \(j=4,5,6\) apply unchanged.
* **Divisible low grade.** The prefix has the same required structure, with seven off-mark ghosts in total, one early actual \(\theta\) marker and one early actual \(\nu\) marker. The true grade-five \(p_0=L(Z+W H_1)\) construction vanishes at \(\nu\) because \(v=p_0=0\) there; the genuine \(w\) value \(u_\nu\ne0,W(\nu)\) still participates in every paid earlier-marker *advance*. The anchors \(0,\nu\), observed \(\theta\) precursor, genuine \(p_0(a)=0\), and actual \(T(i)(1-W(i)/u_i)\) samples agree exactly. If a mark is earlier than the fifth off-mark ghost, four earlier off-mark ghosts plus that mark genuinely kill the grade-seven head polynomial (five distinct nonzero-head evaluations). If both marks are later, the original grade-five \(C R_4\) is zero before the actual \(\theta\) irregular ghost, including the early \(\nu\) when it comes first; the five off-mark earlier zeros instead force the *actual \(\theta\) diagonal* zero. The primitive gates for \(j=3,4,5\) are therefore the same, with precisely the same allowance of nonmonotonic, repeated origin or repeated terminal numeric labels. No common zero at infinity is discarded by narrowing a degree; the published padded checks retain the stated degree caps.
* **Actual grade eight in all branches.** The genuine pure product \(X=vR_4\) has grade at most eight, is supported only on the actual \(\theta\) triple, and satisfies \(bX=0\) literally since \(bw=0\). At that triple \(e(X)=-L(\theta)^2 e(w^2)\ne0\) since the three amplitudes are genuinely distinct and \(e\ne0\) kills just their two-dimensional \(1,w\) span. Thus the actual \(E_8\) is its true dimension-15 numerical spine \(B_8=\mathcal P_7(c)\oplus\mathbb R h\oplus w\mathcal P_5(c)\subset V\), plus \(\mathbb R X\). In particular \(E_8\) has not been replaced by \(V\) or \(B_8\). The true pure grade-eight \(K_A(CR_5)\) is physically zero before \(a\) and nonzero at \(a\), with exact value \(-\delta_a^2 aP(a)\). In the given decomposition the nonscalar parts have actual zero \(b\)-product (\(bh=bw=bX=0\)), so the scalar part is orthogonal to \(\mathcal P_5\) by the original order-14 grade \(8+5\le13\). It is zero at literal origin, hence is a multiple of the fixed \(H_8=L_6+L_7\) (shifted Legendre); the multiple is nonzero by the actual \(a\) value. At exterior ghosts the paid earlier zeros therefore give exactly the normalized polynomial prefix of the pinned gate. In the divisible branch \(X\) is absent at the early \(\nu\) ghost, whose true nonzero \(w=u_\nu\) gives the additional required sample. **No** \(\theta\) sample is used for this grade-eight fit. The fixed leading coefficient and padded quartic tests close the final two counts in each branch.

Thus the change from live ordinary exterior heads to actual ordinary-zero ghosts is confined to the raw cut argument of §§1–4. After that change all hypotheses of each specific pure-forward continuation have been individually verified. The prior live-bw impossibility theorem itself is not used as a theorem about this shape.

## 6. Exact reproduction

Both modes verify the pinned original reduction and all three already published mathematical gate packets, then cold replay each arithmetic gate packet with its own stated mode. Their receipts must match byte for byte. They also check the two additional raw comparisons on a separate exact-rational test grid (convenience check only; the general identities are proved in §§2,4). The complete fixed arithmetic products and degree/infinity guards are thus reused without new parameter specialization. No unknown raw amplitude, head time, pole \(\nu\), or tableau coefficient was reduced modulo a prime.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~

That exhausts the stated nonlocal zero-bw cell. Other full-eleven gains and the unrestricted DIRK14 stage bound are separate.
