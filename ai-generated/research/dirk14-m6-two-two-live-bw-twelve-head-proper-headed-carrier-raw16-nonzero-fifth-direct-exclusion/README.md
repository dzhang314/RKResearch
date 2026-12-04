# Real DIRK14: a nonzero fifth cannot reach a consecutive proper sixth at raw12

**Theorem.** In the real order-14 width-19 \(M_6(2,2)\) chart with full \(E_{11}\), both live numerical pools, twelve heads, an escaping fourth, a unique proper formal headed mark, and a four-amplitude shared proper headed \(d,e\) carrier whose only weighted inverse retained occurrence is raw16, keep literal raw19 and compensate only raw18. If the actual fifth diagonal \(A_{13,13}\ne0\), then raw12 cannot be the consecutive new nonzero weighted exterior sixth. The true strict fifth taps and the sixth diagonal are unrestricted. This does not by itself dispose of the other possible raw12 placements or improve a stage bound.

The main argument in fact uses **only the earlier fifth measurements** on the degree-nine curve. The golden quadratic is the only remaining projection and is excluded by the separately verified earlier moment determinant. No large moment resultant or numerical RK coefficients enter this proof.

## 1. A direct formula for the actual fifth diagonal

Use the [universal fifth equations](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-nonzero-fifth-moment-finite/README.md#1-eliminate-the-fifth-diagonal-without-assuming-it-zero). Let \(1,x,y,u,v\) be the first five actual weighted inverse clocks. With the same \(p_3,p_4,p_5,L,D,\chi,G,W\) and physical ratio \(B\), nonzero normalized fifth diagonal \(\epsilon\) forces the actual equations
\[
 K_2(v)=M(v)=Q(v)=0,\qquad
 \epsilon p_5(v)=Ip_5(v)+B\chi(v),\qquad
 D(v)p_5(v)=\chi(v)\bigl(L(v)+B-\omega p_4(v)\bigr).
                                                               \tag{1}
\]
Here \(p_5(v)\ne0\). Do not suppose in advance that the multiplier \(\chi(v)\) is nonzero.

If \(\chi(v)=0\), (1) forces \(D(v)=0\). This affine polynomial satisfies \(D(u)=(1+\omega)\mu u/\omega\ne0\) by the real earlier fourth equation; its slope is therefore nonzero if it has the root \(v\). Substitute this actual affine-root formula for \(v\) into \(K_2,M,Q/X^3,\chi\), clearing denominators. After stripping **only** original first-four nonzero guard factors, their joint primitive gcd is \(x^2-3x+1\). The similarly substituted numerator of \(Ip_5(v)\) is divisible by that gcd. This gives \(Ip_5(v)=0\); the true primitive in (1) then gives \(\epsilon=0\), a contradiction. This argument neither divides by \(\chi(v)\) nor assumes an earlier quadratic has full degree.

Suppose therefore \(\chi(v)\ne0\). Eliminating \(B\) from (1) yields the actual diagonal without any division by it:
\[
 \mathcal E(X)\coloneqq I p_5(X)+D(X)p_5(X)
                          -\chi(X)\bigl(L(X)-\omega p_4(X)\bigr),
 \qquad \mathcal E(v)=\epsilon p_5(v).                          \tag{2}
\]
It suffices to show \(\mathcal E(v)=0\).

## 2. The earlier projections and their true linear remainders

Let \(K,m,q\) be the cleared guarded primitive numerators of \(K_2,M,Q/X^3\). The [fifth-clock projection](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-nonzero-fifth-moment-finite/README.md#3-the-curve-and-a-finite-exact-projection) gives \((x^2-3x+1)J(x,\omega)=0\) with \(J\) of bidegree \((23,9)\). The golden quadratic is excluded whenever the earlier \(5\times5\) determinant holds: its only physically admissible \(\omega\) after the earlier clock conditions gives a nonzero exact determinant. That determinant was earned for the actual consecutive proper raw12 with **any** fifth diagonal. For the rest of the argument assume \(J(x,\omega)=0\); this part does not use raw12 at all.

Form the padded \(v\)-pseudo-remainders of \(m,q\) against \(K\), clearing and stripping only already nonzero earlier parameter factors:
\[
                r_0+r_1v,\qquad s_0+s_1v .                    \tag{3}
\]
Their \((v,\omega,x)\)-degrees are \((1,9,24)\) and \((1,9,23)\). Both evaluate to zero at the actual common \(v\), including a specialized degree drop of \(K\), since pseudo-division is an undivided polynomial identity. If either slope is nonzero, insert its actual affine-root formula into the numerator of (2). Specifically for either pair \((r_0,r_1)\) or \((s_0,s_1)\) use the homogeneous evaluation \(\rho_1^d E_0(-\rho_0/\rho_1)\), where \(E_0\) is the guarded primitive numerator of \(\mathcal E\) and \(d=\deg_v E_0\). After removing only earlier and that actual slope's nonzero factors, the numerator has bidegree \((56,22)\) and is **exactly divisible by \(J\)**. The same check is performed before reducing \(\mathcal E\) by \(K\), so no leading coefficient of \(K\) is silently assumed. This forces \(\mathcal E(v)=0\).

## 3. Actual degree drops and zero remainders

For clarity, the exact replay treats the following two remaining charts separately. The real nonzero-polynomial theorem for the earlier \(K_2\), independent of either later diagonal, is recorded in the [original quadratic derivation](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-consecutive-zero-diagonals-exclusion/README.md#independent-quadratic-reduction).

* **Zero quadratic leading coefficient of \(K\).** The existing actual root means that \(K\) is genuinely linear at this bank. Its linear coefficient \(k_1\ne0\), so \(v=-k_0/k_1\). Take the three conditions \(k_2=0\) and the homogeneous evaluations of \(m,q\) at this linear root. Their padded \(\omega\)-resultants against \(J\) have joint guarded primitive gcd of degree 63. Its factor support (stored exactly in [support.json](support.json)) is the golden quadratic, the positive \(x^2-x+1\), the cubic \(x^3-4x^2+6x-5\), and one degree-22 polynomial. The cubic's original \(\omega\)-gcd is constant. In the degree-22 quotient, the original \(\omega\)-gcd has one root and the actual common \(v\)-gcd is linear. Exact division there gives \(\mathcal E(v)=0\).
* **Nonzero quadratic leading coefficient with both slopes in (3) zero.** Since (3) vanish on the actual fifth, both constants are zero too. The four coefficient conditions have padded joint guarded primitive gcd of degree 101 after projecting \(\omega\) against \(J\). Its support is the golden quadratic, the positive \(x^2-x+1\), the cubic above, another cubic, and a degree-six polynomial. The first cubic again gives constant \(\omega\)-gcd. The other cubic has one \(\omega\)-factor supported on an actual forbidden earlier guard. In the degree-six quotient one \(\omega\) remains. At it, the actual common \(v\)-polynomial is quadratic; the numerator of \(\mathcal E\) is divisible by the **whole** quadratic, not just one chosen root.

The polynomial projections are padded and no specialized leading coefficient is divided out before knowing it is nonzero. The original quotient calculations use only solutions of the **original** specialized \(\omega\) and \(v\) polynomials, stripping actual guards there. In particular a zero of a projected guard does not by itself remove a physical case. This completes both exceptional charts. Together with (2), every \(J\)-branch forces \(\epsilon=0\), and the golden branch already fails under the consecutive actual sixth. This proves the theorem.

## Replay

The modes independently form the homogeneous evaluation (sum or Horner), build the fixed earlier interpolation, and verify both normalized projections and all original characteristic-zero degree-drop remainders. In direct mode a full-degree-bound list of univariate integer evaluations independently checks each padded \(\omega\)-resultant. Both modes include the genuine \(\chi=0\) case. This is written mathematics and exact arithmetic, not a Lean theorem.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
