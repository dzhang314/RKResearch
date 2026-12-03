# A zero fifth diagonal excludes the literal raw12 unit at the raw16 carrier

**Theorem (real, scoped).** Consider the original real 19-stage order-14 DIRK \(M_6(2,2)\) case with full \(E_{11}\), live numerical \(q,bw\) pools, twelve actual heads, an escaping fourth, a unique proper formal headed mark, and a proper shared headed carrier with sole weighted retained inverse root at raw16. Retain literal raw19 and compensate only the earlier pivot18. If \(A_{13,13}=0\), then \(c_{12}\ne1\), with no assumption on \(A_{15,13}\) or \(A_{12,12}\). The remaining interpositions, and unconditional width 19, are not addressed here.

## Proof

The first five distinct nonzero weighted clocks \(1,x,y,u,v\) are at raws 17 to 13. Suppose the literal next raw12 has \(c_{12}=1\); its normalized inverse clock is \(z=0\). This is an additional actual unit, not literal raw19. The [retained-root geometry](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-retained-root-tail/README.md) makes it exterior with nonzero \(\beta_{12}\), \(U_{12}=0\), and nonzero \(B_0=(\ell R)_{12}/\beta_{12}\). For the ratio, use the full raw trace at the ordinary unit: a second unit with zero head would have the same \(1\), head and forward core values as literal raw19, since the only possible off-carrier forward singleton is raw2. The geometric step of the [earlier literal-unit proof](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-fifth-zero-y-raw12-unit-exclusion/README.md#2-three-constraints-at-the-literal-next-unit-including-zero-scalar-transfer) is independent of its subsequent fifth-tap and diagonal computations.

Use the [causal scalar matching](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-consecutive-zero-fifth-diagonal-exclusion/README.md#1-the-causal-scalar-moment-recurrence) on the five distinct exterior labels \(1,y,u,v,0\). The earlier input match through \(u\) uses the same quadratic on \(1,y,u\) and the same carrier correction at \(x\). At \(v\) its advance agrees because the fifth diagonal is zero. At raw12 the only unmatched contributions are the actual tap from \(v\) and the actual diagonal. The normalized cubic error allowance still holds at zero; no division by the normalized clock occurs in forming the five exterior weights. Thus for the same moments,
\[
 m_n\coloneqq\sum_s\lambda_s s^{n+1}/B_s,\qquad
 \left(\frac1{n+2}-b\right)m_{n+1}=a m_n\quad(0\le n\le5),
\]
where \(\lambda_s\) is the reciprocal product of its four exterior gaps. The coefficient \(a\) is the diagonal at the zero clock but may have either sign or vanish.

The earlier four-node moments are \(d_n=m_{n+1}-z m_n=m_{n+1}\). For \(k=2,\ldots,6\), take \(n=k-1\) and multiply the recurrence by \(k(k+1)\). It takes the form
\[
              L(k)d_{k-1}=k R_0(k)d_{k-2},
 \qquad L(k)=k(1-b(k+1)),\qquad R_0(k)=a(k+1).                  \tag{1}
\]
The polynomial \(L\) is nonzero, so this gives the same homogeneous earlier 5-by-5 determinant as in the [nonzero-clock proof](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-consecutive-zero-fifth-diagonal-exclusion/README.md#2-an-equation-in-the-earlier-fifth-clock-only). The earlier fourth and fifth were unchanged, in particular \(K_2(v)=0\) uses only the actual zero fifth diagonal. The exact [two-curve analysis](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-consecutive-zero-fifth-diagonal-exclusion/README.md#3-close-the-two-earlier-curves) depends only on that earlier equation and determinant. It either already forbids the fifth, or gives
\[
   (\alpha_0+\alpha_1 k)d_{k-1}=\eta k d_{k-2}
\]
with \(\eta\ne0\) and at least three nonzero \(d_{k-1}\). Combining with (1) forces the degree-at-most-two polynomial \(\eta L-R_0(\alpha_0+\alpha_1 k)\) to vanish identically. Its value at \(k=-1\) is \(-\eta\ne0\), a contradiction. This holds for every actual value of the unit diagonal.

## Replay

The pinned preceding certificate supplies the exact earlier curve dispatcher independently of the sixth clock. Standard and direct check the zero-clock elimination from the scalar moments, with exact rational barycentric evaluation or divided differences. No earlier fifth-tap coefficient is set to zero. These are exact arithmetic checks of a written proof, not a Lean formalization.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
