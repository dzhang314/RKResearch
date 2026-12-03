# The consecutive fifth and sixth diagonals cannot both vanish at the raw16 carrier

**Theorem (real, scoped).** Consider the original width-19 ordinary lower triangular order-14 Runge–Kutta \(M_6(2,2)\) case with full \(E_{11}\), live numerical \(q,bw\) pools, twelve actual heads and an escaping fourth, a unique proper formal headed mark, and a proper shared headed carrier with weighted retained inverse root at raw16. Keep literal raw19 and compensate only the actual earlier pivot18. Suppose the sixth nonzero weighted detection occurs at the next literal raw12, at a genuine new exterior clock \(z\). Then \(A_{13,13}\) and \(A_{12,12}\) cannot both vanish. **No assumption on \(A_{15,13}\)** is made. If the sixth is not consecutive, its interpositions require a separate analysis. No new width bound follows.

## Proof

The [consecutive fourth](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-consecutive-fourth/README.md) and [fifth equations](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-consecutive-fifth-equations/README.md) give the actual nonzero weighted clocks \(1,x,y,u,v\) at raws 17 down to 13. Only \(x\) lies on the carrier. Write \(T\) for the actual normalized compensated inverse matrix, \(\beta\) for its weighted profile, and \(\ell R\) for the cubic primitive error profile. At an exterior clock \(s\), write \(B_s=(\ell R)_s/\beta_s\), which is nonzero. The extra vector \(U\) is supported only at the carrier and has \(U_x\ne0\). At the literal terminal both \(R,U\) vanish, by the [anchored terminal relation](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-repeat-formal-exclusion/README.md). Let \(I\) denote integration from zero, and use
\[
 \begin{aligned}
  p_3&=X(X-1)(X-x), & p_4&=(X-y)p_3, & p_5&=(X-u)p_4,\\
  L&=Ip_3, & \alpha&=\phi-y, &
  D&=X-y-(1+\omega)\alpha,\\
  G&=(1+\omega)\mu Xp_4, &&&
  W&=G-DL .
 \end{aligned}                                                    \tag{1}
\]
Here \(\delta=T_{14,14}\ne0\), \(\omega=\delta/(u-y-\delta)\ne0\), \(1+\omega\ne0\), and \(N=B_u=\omega p_4(u)-L(u)\ne0\). The earlier fourth relation \(\delta=\omega\alpha(u)+\mu u\) gives
\[
                      D(u)=\frac{(1+\omega)\mu u}{\omega}.         \tag{2}
\]

**The sixth then has no input from the fifth.** Assume \(A_{13,13}=A_{12,12}=0\), equivalently that the two actual normalized diagonals vanish. The actual degree-six primitive/advance allowance gives the commutator \(ZT-TZ-T^2\) on \(\beta p_5\) in \(R\mathcal P_3+\mathbb R U\), where \(Z\) multiplies by the normalized clock and \(\mathcal P_j\) is the space of ordinary polynomials of degree at most \(j\). Its multiplier vanishes at \(1,y,u\) by the zero histories, and at \(v\) by its zero diagonal, as in the [fifth equations](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-consecutive-fifth-equations/README.md). It is therefore zero, including the possible carrier component, which vanishes at the earlier \(x\) where \(U_x\ne0\). The input \(\beta p_5\) is zero through \(u\), and its advance is zero through \(v\). At the sixth, the commutator is exactly
\((z-v)T_{12,13}\beta_v p_5(v)\),
since the sixth diagonal is zero. Its other factors are nonzero; hence \(T_{12,13}=0\). This does not constrain the earlier \(y\)-to-\(v\) coefficient.

**Five exterior ratios have to follow the same quadratic.** For any anchored \(g\) of degree at most four, match \(\beta g\) on the whole earlier prefix through \(u\) with a vector \(\ell R q+\kappa U\), \(q\in\mathcal P_2\). At \(1,y,u\), interpolate \(g(s)/B_s\) with \(q\). At \(x\), match the remaining value with \(\kappa U_x\). At literal raw19 both inputs are zero. These are all physical coordinates of that prefix. Their advances agree at all five exterior coordinates \(1,y,u,v,z\): the two zero diagonals and the absent \(v\)-to-\(z\) coefficient prevent either later row from using an unmatched input.

The [paid advance](../dirk14-m6-two-two-live-bw-twelve-head-headed-five-exterior-reads/README.md#1-genuine-pure-grade-seven-budget-in-both-chronological-orientations) maps \(R\mathcal P_2+\mathbb R U\) into \(R\mathcal P_3+\mathbb R U\), and the [anchored degree-four primitive error](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-third-contact/README.md) is in \(R\mathcal P_1\). Thus \(Ig(s)/B_s\) is fitted by a cubic at the five exterior clocks for every such \(g\). In particular \(s^2/B_s\), \(s^3/B_s\), \(s^4/B_s\), and \(s^5/B_s\) each have a cubic fit.

Let \(r\) be the cubic fitting \(s^2/B_s\). The difference between \(Xr\) and the cubic fitting \(s^3/B_s\) has degree at most four and five distinct roots, so it is zero. Hence \(r\) has degree at most two. The same comparison using \(X^2r\) and then \(X^3r\) shows \(r\) has degree at most one and then is constant. Consequently \(B_s=k s^2\) for all five, with \(k=B_1=-L(1)\ne0\).

**That quadratic is incompatible with the earlier fourth relation.** At \(s=v,z\), the actual third commutator gives
\(D(s)(L(s)+B_s)=G(s)\).
Indeed for either row the only earlier nonzero inputs of \(\beta p_3\) come from \(y,u\); the sixth has no \(v\) input. The third commutator is \((s-y)a+(s-u-\omega(u-y))b\) on the two normalized contributions \(a,b\). Using \(S_3=a+b\), \(S_4=(u-y)b\), and \(S_4=\alpha(s)S_3+\mu s p_4(s)\) gives the stated identity with no restriction on \(a\). At \(1,y\) we have \(W(s)=D(s)B_s\) by \(B_s=-L(s)\); at \(u\) it follows from (2) and \(B_u=N\). Thus \(W-kD X^2\) vanishes at all five exterior clocks. Dividing by \(X^2\) gives a polynomial of degree at most three, so
\(G=D(L+kX^2)\) identically.

Now \(L+kX^2=X^2(X-1)(3X-4x-1)/12\). Canceling \(X^2(X-1)\) gives
\[
            12(1+\omega)\mu(X-x)(X-y)=D(X)(3X-4x-1).
\]
The root \((4x+1)/3\) is either \(x\) or \(y\); the first would give the already excluded \(x=-1\). Therefore \(D=4(1+\omega)\mu(X-x)\). Its slope is also \(1-(1+\omega)\phi'\). The exact earlier coefficients give \(\phi'+4\mu=4/5\), so \(\omega=1/4\). But then (2) gives \(D(u)=4(1+\omega)\mu u\), whereas the polynomial identity gives \(D(u)=4(1+\omega)\mu(u-x)\). This contradicts \(x\ne0\).

## Independent quadratic reduction

The proof did not need to solve for either later clock. A separate low-degree reduction is useful for checking this chronology. For either proposed \(s=v,z\), the true fourth commutator gives
\((s-u-\delta)S_4=-\delta^2u(u-x)(s-1)(s-y)B_s/N\).
Here the only earlier contribution to \(p_4\) is at \(u\), and \(s\ne y\), \(D(s)\ne0\) (the latter follows from \(D(s)S_3=G(s)\) with \(G(s)\ne0\)). Use \(S_4=(s-y)S_3/(1+\omega)\), \(S_3=G(s)/D(s)\), and \(B_s=W(s)/D(s)\). Both \(v,z\) are roots of
\[
 K_2(X)\coloneqq
 \frac{N(X-u-\delta)G(X)+\delta^2(1+\omega)u(u-x)(X-1)W(X)}
      {X^2(X-1)(X-u)} .                                          \tag{3}
\]
This is an exact monic division of degree at most two. The first three factors follow from (1). At \(u\), use \(G(u)=D(u)\omega p_4(u)\), \(W(u)=D(u)N\), and \((1+\omega)\delta=\omega(u-y)\). The numerator then vanishes at \(u\). The denominator in (3) is nonzero at the actual later clocks.

Moreover \(K_2\) is not identically zero for any such earlier real bank. Clear its true coefficient denominators and remove factors of them or of earlier nonzero guards
\(x,x\pm1,x-2,2x-1,\omega,1+\omega,q_2,d_*,N,u,u-1,u-x,u-y\) and the earlier slope. The cleared coefficient polynomials in \((x,\omega)\) have bidegrees \((11,4),(11,4),(10,4)\). Project the constant/leading and linear/leading coefficient pairs to \(x\); the two padded resultants have degree 83 and their gcd has degree 67. The complete products are in [support.json](support.json). The gcd factors are guarded or excluded by \(x^2-x+1>0\), except \(x^2-3x+1\) and \(x^3-4x^2+6x-5\). In each of those original irreducible fields the three cleared coefficients have constant gcd in \(\omega\); the replay verifies this exactly. **No use is made of the earlier two-fifth-zero curve \(F=0\)** or of its own leading-coefficient guards.

Write \(K_2=a_2X^2+a_1X+a_0\). Since a nonzero polynomial \(K_2\) has both distinct roots \(v,z\), necessarily \(a_2\ne0\) and \(z=-a_1/a_2-v\). This supplies a valid quadratic elimination under the proposed diagonals even without the fifth-tap zero.

## Replay

The standard mode forms (3) by monic polynomial division and uses sparse FLINT integer resultants. The direct mode uses the expanded cubic after division by \(X^2(X-1)\), exact synthetic division at \(u\), and univariate integer resultants at all 85 samples of the padded degree bound 84. Both verify the full products, the exact original low-field gcds, and the scalar identities used in the interpolation proof. No native Lean verification is claimed.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
