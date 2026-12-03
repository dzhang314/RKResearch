# Real DIRK14: actual raw14 diagonal and successor taps in the retained-root fourth window

**Scope.** Original real ordinary lower triangular order-14 RK, width 19, full \(E_{11}\), actual \(M_6(2,2)\), live numerical \(q,bw\), twelve actual heads, escaping fourth, unique proper formal clean \(a\) headed, and proper shared four-amplitude \(\theta\) with its inverse retained root at literal raw16. Use the case where actual raw14 is interposed between the truly exterior third raw15 and actual fourth raw13. Let \(z\) be raw14's normalized inverse clock, and \(y\) that of raw15. The literal normalized raw14 diagonal is \(z-y\) and \(A_{15,14}\ne0\). If the interposed raw is pure \(\theta\) or oriented unit-zero, both \(A_{15,13}\) and \(A_{14,13}\) are nonzero as well. The repeated formal mark remains different, with no claim on those latter taps. No chart or stage bound is completed.

## 1. Use the whole original third commutator, not only its first diagonal

Keep the [true raw15 and fourth window](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-retained-root-raw15-fourth-window/README.md). Normalize the actual compensated inverse map \(T\) and oriented clocks by \(t=1-c_{17}\ne0\); \(Z\) is the actual normalized diagonal, \(\beta,R\) are the corresponding compensated scalar and head vectors. Use \(p_3=X(X-1)(X-x)\), where \(x=(1-\theta)/t\), and put \(P=\beta p_3(Z)\) (componentwise evaluation). The [actual third-contact commutator](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-third-contact/README.md) says identically on the whole retained inverse bank
\[
             (ZT-TZ-T^2) P=0,\qquad TP=\beta Ip_3(Z)+\ell R,\quad \ell\ne0.
             \tag{1}
\]
Here the normalized literal order starts \(19,17,16,15,14,13\), and raw18 is the already dropped \(d\) pivot. The vector \(P\) is zero before raw15, and \(P_{15}=\beta_{15}p_3(y)\ne0\). The genuine zero diagonal at raw15 gives \(TP=0\) through that row.

Let \(\delta=T_{14,14}\). At raw14, \(TP_{14}\ne0\). For a pure \(\theta\) or oriented unit-zero interposition, the scalar term at that row in (1) is zero, and \(R_{14}\ne0\) by the actual local profile. For a repeated proper \(a\) with first detection at 17 or 15, the first actual copy has zero advance on \(P\). Its ratio \(R/\beta\) and the raw14 ratio differ by true full-trace separation off \(\theta\), so the second copy has nonzero advance in (1). This is the genuine actual ratio, not an affine marked fit.

At actual row14 the commutator in (1) is exactly
\[
   0=(z-y)\,T_{14,15}P_{15}-\delta(TP)_{14}.
             \tag{2}
\]
Indeed \(TP\) vanishes on all preceding raws; the diagonal part in \(ZT-TZ\) cancels; and the only earlier nonzero input of \(P\) is raw15. If \(z=y\) (repeat of the third formal mark), (2) and nonzero \((TP)_{14}\) give \(\delta=0=z-y\). Otherwise \(z\) is \(x,0\), or \(1\), and \(P_{14}=0\) exactly. Then \((TP)_{14}=T_{14,15}P_{15}\ne0\), and (2) gives \(\delta=z-y\). Thus in all cases actually \(\delta P_{14}=0\) and \(T_{14,15}\ne0\). Undoing the normalization, the original diagonal is \(A_{14,14}=t(z-y)\). The tap is \(T_{14,15}=A_{15,14}/t\ne0\), because compensating the physically earlier inverse pivot cannot change any entry whose column is a later inverse raw. This applies even when the interposed carrier's compensated weight is zero.

## 2. The next fourth genuine read forces both strict taps in the pure or unit-zero branches

In these two branches \(P_{14}=0\), and the [actual fourth window](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-retained-root-raw15-fourth-window/README.md) gives the real zero diagonal at raw13. Write \(u\) for its normalized fourth weighted nonzero clock; it is genuinely distinct from \(0,1,x,y\) and from the interposed clock \(z=x\) or \(0\). The actual fourth hull \(p_4=(X-y)p_3\) has scalar error \(\ell R(\phi-y)\) with no \(U\) term at degree four. Its inputs before raw13 are all zero, and the true diagonal is zero. Hence
\[
               Ip_4(u)+\ell(\phi(u)-y)R_{13}/\beta_{13}=0 .
\]
The function \(\phi-y\) is affine with nonzero slope and has its zero at the interposed \(z\), so it does not vanish at \(u\). The third-contact exact factor gives \(I(Xp_3)(u)-\phi(u)Ip_3(u)\ne0\): its only possible roots are \(0,1,x,y\) under the true guards \(q_2=x^2-4x+1\ne0\), \(x\ne1/2,2\). Using \(Ip_4=I(Xp_3)-y Ip_3\) and (1) therefore yields
\[
 \frac{(TP)_{13}}{\beta_{13}}=
 \frac{\phi(u)Ip_3(u)-I(Xp_3)(u)}{\phi(u)-y}\ne0 .
\]
Because \(P_{14}=0\) and the literal raw13 diagonal is zero, \((TP)_{13}=T_{13,15}P_{15}\). Thus \(T_{13,15}\ne0\), not just a row-sum condition. Now read the same *whole* third commutator at raw13. Its \(ZT-TZ\) term is \((u-y)(TP)_{13}\); its \(T^2\) term is \(T_{13,14}(TP)_{14}\), as all earlier \(TP\) entries are zero and the raw13 diagonal is zero. Consequently
\[
               T_{13,14}(TP)_{14}=(u-y)(TP)_{13}\ne0.
\]
Thus both true strict entries \(A_{14,13},A_{15,13}\) are nonzero as well, without reweighting a raw, deleting a stage, or using the unknown sign of any ordinary weight. This conclusion uses neither a vanishing diagonal nor an effective amplitude at the actual inverse root raw16.

## Replay

Both standard-library modes verify the fixed literal lemma pins and reproduce the exact triangular commutator reads by independent scalar formulas and signed matrix application. The universal shape is the raw calculation in the proof.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
