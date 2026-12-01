# Original real DIRK14 M6 (2,2): genuine cube transfer for an escaping fourth flag

**Exact scope.** Original real ordinary width-19 order-14 lower triangular RK, full \(E_{11}\), actual \(M_6\) double gain \(E_7\to E_8\), \((k,z)=(2,2)\), nonzero numerical pools of both \(q,bw\), and saturated \(f_5=4\). Assume the original \(F_4\) has a **nonzero head projection** modulo \(U_f\), including \(w\notin F_4\). Under the regular-origin and coverage guards of the previous 11/12/13-head cube arguments, the same respective exclusions hold without assuming \(w\in F_4\). The isolated headed-origin structural results transfer as indicated below. The invariant \(F_4=U_f\) branch, unsaturated \(f_5=3\), and the unrestricted width are separate.

## 1. Genuine grade-four input, genuine local reverse weight compensation

The [actual full-eleven flags](../dirk14-width-nineteen-full-eleven-dispatch/README.md) give the true \(F_4\subset U_f+\mathbb R w\), and \(f_5=4\) pays actual \(F_5=U_f+w\mathcal P_1\). Thus the nonzero head projection premise is exactly the availability of
\[
 v=w+u\in F_4,\qquad u\in U_f
\]
after nonzero scaling of the new vector. This is not an assertion of \(w\in F_4\). All of \(w,u,v\) are actual grade at most five.

The original \(d\) is genuinely clock-local, and the actual \(M_4=\operatorname{span}(d,r), r=q+\alpha e\), \(M_5=\operatorname{span}(d,r,Cr)\), with \(M_5\cap U_r=\mathbb R d\), come from the original M6 unit grades as reviewed in the [eleven-head proof, §1](../dirk14-m6-two-two-live-bw-eleven-head-cubic-anomaly/README.md). That calculation separately proves \(bU_f\subset\mathbb R d\) from the true saturation and local pooled \(q\) comparison; it does not use \(w\in F_4\) for this fact. Hence \(bv\in M_4\) by genuine grade four, \(bu\in\mathbb R d\), and
\[
 bw=bv-bu=\lambda r+\gamma d\in M_4,\qquad\lambda\ne0
\]
by the live numerical \(bw\) hypothesis. All the same numerical first/second-head relations and the local trace results persist.

Crucially, at each actual numerical label, the two true numerical measures of cubes agree:
\[
       \mu_{bv^3}=\mu_{bw^3}.
\]
Indeed the literal pointwise difference is \(b(v^3-w^3)=(bu)(v^2+vw+w^2)\). The actual \(bu\) is a multiple of the nonzero clock-local \(d\), and \(d\) annihilates \(E_{10}\); now each of \(v^2,vw,w^2\) is a true product of two actual \(E_5\) vectors, so is genuinely in \(E_{10}\). The pairing is zero, and because the difference is supported only at the actual \(d\) clock, its **local** pool is zero, not merely its total. This even permits the actual \(d,e\) clocks to coincide. No other clock localization is assigned an unearned grade.

Therefore \(\mu_{bw^3}\) has zero moments of degrees 0 and 1 from the true \(v^3\) of grade at most 12 and its \(12+1=13\) mixed scalar test. This is the one needed correction for a nonphysical grade-four \(w\); the genuinely grade-five \(w^3\) was not directly tested. Every use of \(d(w^2)=0\) in the older arguments remains valid, since actual \(w^2\) has grade at most ten even here.

## 2. Exact scope transfer of the three existing cube uses

* In the [eleven-head anomaly exclusion](../dirk14-m6-two-two-live-bw-eleven-head-cubic-anomaly/README.md) §§2–3, localization of the origin lift only pairs \(bU_f\) with \(w^2+Ww\) inside \(E_{10}\) and uses the literal \(w_s=0\). Its two cube moments are now paid above. All signed local class and early proper tests are at the original \(F_7,U_f,w\) and actual formal lifts. Thus the same \(m=11\) exclusion applies if the second reverse axis is off both actual proper formal labels and either off origin or origin unheaded. No condition on the \(d\) clock is added.
* In the [twelve/thirteen-head anomaly exclusion](../dirk14-m6-two-two-live-bw-twelve-thirteen-head-anomaly/README.md), the conditions derived from the localized \(d(w^2)=0\) test and genuine \(\mu_{bw^3}\) moments are exactly the same. The coefficient/denominator argument is entirely numerical after those paid moments. Thus \(m=12,13\) are impossible if numeric origin is unheaded or the actual \(e\) clock is nonzero. In particular no additional restriction on the proper overlaps or on the degree of the residual \(P/J\) is imposed.
* In the [headed-origin residual](../dirk14-m6-two-two-live-bw-headed-e-origin-reduction/README.md), the actual nonzero anomaly, numerical residue and physical origin hyperplane are unchanged. When \(d\) is off the numeric origin, the actual \(U_f\) vanishes on all three \(e\)-support coordinates; hence \(e(v^2)=e(w^2)\ne0\) using those true entries. It is **\(v^2\)** that is known to be genuinely in \(E_8\) and provides \(E_8=B_8+\mathbb R v^2\); we do not replace it by unearned \(w^2\in E_8\). The two actual mask classes and literal row2 in the [separate chronology](../dirk14-m6-two-two-live-bw-headed-origin-mask-chronology/README.md) rely only on the existing local algebra, real radical, and three-row support. For an earliest headed row with zero clock, that proof shows every genuine \(F_4\) input zero there; the literal \(u\) is also zero at any headed row, by the two actual mask indicators. Consequently \(v=w\) at that row, the same contradiction. The optional consequence about \(F_4=\operatorname{span}(h,w)\) requires \(w\in F_4\) and is **not** invoked here.

No regularity of the signed ordinary weights is substituted for the verified physical support. If \(F_4\) has zero head projection, it is \(U_f\) by strict pure growth from \(F_3\) and \(U_f\)'s two dimensions. In that remaining invariant fourth case no grade-four \(v=w+u\) is available and this cube refund cannot be used.

## 3. Reproduction

Both modes verify five exact pinned sources and independently check the elementary factored/expanded local cube difference identity on rational controls. The original general transfer and degree inputs are proved above, not inferred from numerical examples. No native Lean or unrestricted width closure is claimed.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~
