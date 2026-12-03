# Real DIRK14: the shared four-amplitude proper carrier has a sharp inverse weight split

**Scope.** Original real ordinary lower triangular order-14 RK, width 19, full \(E_{11}\), actual \(M_6\) gain, \((k,z)=(2,2)\), both numerical \(q,bw\) pools live, twelve actual heads, escaping fourth, unique proper formal clean \(a\) headed, and a genuine headed proper \(d/e\) clock \(\theta\ne0,1,a\). Here use only the **shared four-distinct-amplitude** block, not the equal-\(v\) pair or the opposite signed \(h\) pair. When \(\sigma=\theta\), the additional \(h\) row is the already proved genuine zero-weight singleton and both reverse axes vanish there, so the following four raws are the other ones. This is an actual amplitude/weight classification, not a fifth-prefix or general stage bound.

## 1. The exact charged physical weights without any denominator division

Use the [true carrier charge](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-gap-mask/README.md) and [actual four-amplitude classification](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-fourth-visibility/README.md). The four actual \(v_i\) values are distinct, every \(d_i\) on those four raws is nonzero, and \(d,dv\) are a basis of the local reverse core. The true \(d(v^2)=0\) and \(\mu_{bv^2}(\{\theta\})\ne0\) hold on the original tableau. Put \(F=f(\theta)\ne0,\ G=g(\theta)\). The genuine \(K_\theta=(F+Gv)|_\theta\) has \(bK_\theta\) in the reverse core with a nonzero second component. Therefore unique scalars \(L,B\) satisfy on all four raws
\[
              b_i(F+Gv_i)=d_i(L+Bv_i),\qquad B\ne0 .
              \tag{1}
\]
No \(F+Gv_i\) denominator was introduced. In the optional additional \(h\) singleton there is no ordinary contribution, so the claimed nonzero local square moment is the sum on these four.

Let \(p\) be the original first inverse \(d\)-pivot, the physically **last** of the four raws, since all four \(d_i\ne0\). By the actual nonzero inverse scalar-clock debut \(b_p\ne0\). Let \(C=b_p/d_p\ne0\). The actual compensated inverse weight and head/profile on each other raw are
\[
 \beta_i=b_i-Cd_i,\qquad
 \kappa R_i=b_iv_i-Cd_i v_p,\qquad
 U_i=B d_i(v_i-v_p)\ne0 .                                  \tag{2}
\]
Here \(\kappa R=\pi(bv)\) is the already earned common nonzero normalization. The last identity follows by compensating the original \(bK_\theta\) from (1), not by using numerical \(d\)-pools. It also shows that every one of these three raws has visible \((\beta_i,R_i)\); if \(\beta_i=0\), then automatically \(\kappa R_i=C d_i(v_i-v_p)\ne0\).

## 2. Exactly one of two actual inverse shapes

If any of the three retained weights \(\beta_i\) is zero, (1) at that physical row and at pivot \(p\) gives
\[
       L+Bv=C(F+Gv)
\]
at two distinct \(v\), hence identically as affine polynomials. In particular \(G\ne0\), because \(B\ne0\). Thus \((b_\ell-Cd_\ell)(F+Gv_\ell)=0\) on the entire four-raw block. The difference \(b-Cd\) is nonzero by the actual ordinary square moment and \(d(v^2)=0\), and it is zero at \(p\) by definition. There is therefore exactly one physical retained root \(v_*=-F/G\), and \(b-Cd\) is nonzero only on that raw. It follows from (2) that the other two retained rows have actual \(\beta=0,R\ne0,U\ne0\), with original \(b_i=Cd_i\ne0\). The unique inverse weighted retained row is the root raw, and it too has \(U\ne0\) by (2). This conclusion retains the actual \(g(\theta)\ne0\) guard strictly as a consequence of the pure case.

Conversely, if any retained \(F+Gv_i=0\), then \(G\ne0\) and (1) says \(L+Bv_i=0\). The two affine polynomials are nonzero and proportional. The pivot \(p\) is not that root because values are pairwise distinct, so their common proportionality coefficient is \(C=b_p/d_p\). Again all other retained inverse weights are zero, and the root's is nonzero by the local square. If only the eliminated pivot is a root, this is **not** the pure case: the two polynomials are proportional, but the pivot weight is not that proportionality coefficient times \(d_p\), since otherwise the entire square would be zero. All three retained \(\beta_i\) are then nonzero. If no actual \(F+Gv_i\) is zero, all three inverse weights are nonzero as well by the preceding necessity argument.

Thus either all three retained weights are nonzero or exactly one is nonzero and the other two are actual initially ordinary-live pure compensated rows. No raw \(b_i\) outside the proved pure rows is constrained to have a particular sign or to be nonzero.

## 3. The first forward shared-carrier detection is genuinely charged

In this specific four-distinct chart the forward \(U=\pi K_\theta\) equals \(F+Gv_i\) on each of the four raws: the forward \(h\) is either supported at another clock or is the b-zero singleton at \(\theta\), so its subtraction leaves these four unchanged. All four have first-compensated forward \(\beta=1\). Suppose the first weighted forward \(\theta\) were at a raw where this \(U=0\). If that raw is the original \(d\) pivot, then the inverse first weighted \(\theta\) occurs at a smaller forward index, because the pivot is removed and is the last physical \(\theta\) of the four (the optional \(h\) singleton is first). This contradicts the strict ordering of the two first weighted detections from the [common-live proper head gap](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-gap-mask/README.md). If the root is retained in inverse order, §2 says it is the unique inverse weighted \(\theta\). The two first weighted detections would then be the same physical raw, the same contradiction. Thus the original first forward weighted \(\theta\) has genuinely nonzero \(U\) in the four-distinct chart. The argument does not give the actual order of the two pure raws within the inverse prefix; that requires a separate later-read analysis.

## Replay

The two stdlib modes verify canonical pins and independently exercise the exact signed weight formulas, including zero/nonzero denominator cases and the eliminated-pivot root. The mathematical proof is the complete affine identity and actual sign-independent square reasoning above.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
