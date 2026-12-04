# Real DIRK14: neither a proper fifth nor a formal repeat can follow the retained raw14 carrier

**Theorem.** In the real original order-14 width-19 \(M_6(2,2)\) chart with full \(E_{11}\), both live numerical pools, twelve heads, an escaping fourth, a unique proper formal headed mark, and a four-amplitude shared proper headed \(d,e\) carrier \(\theta\) with its sole weighted retained inverse root at physical raw14, retain literal raw19 and compensate only raw18. Actual raw13 cannot be either a new nonzero weighted exterior or a proper formal repeat. The actual head ratio on the fourth carrier may be zero. No claim about an actual raw13 unit/pure interposition or any unrestricted stage bound is made here.

The distinguishing simplification is that the true fourth commutator is supported **only on the carrier**. This makes the eliminated fifth-clock polynomial the square of a *linear* equation, and the true fifth diagonal is then zero. The earlier moment obstruction finishes without a nontrivial parameter projection.

## 1. Actual fourth equations and the vanishing exterior commutator multiplier

The [retained-root geometry](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-retained-root-tail/README.md) gives literal first-four normalized clocks \(1,x,y,u\) at \(17,16,15,14\); only \(u\) is on \(\theta\). In the compensated inverse bank write \(H=\ell R\) for the cubic head error and \(B_s=H_i/\beta_i\) at a physical row. The first-three definitions are
\[
 \begin{aligned}
 q_2&\coloneqq x^2-4x+1,\quad m\coloneqq(x-2)(2x-1),\quad
 y=-x(x+1)/q_2,\quad \mu\coloneqq q_2/(10m),\\
 \phi(X)&\coloneqq(6(1-x)^2X-x(x+1))/(5m),\qquad \alpha(X)\coloneqq\phi(X)-y,\\
 p_3&\coloneqq X(X-1)(X-x),\quad p_4\coloneqq(X-y)p_3,\qquad L\coloneqq Ip_3 .
 \end{aligned}                                                     \tag{1}
\]
The [true third commutator](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-third-contact/README.md) is zero, so the third diagonal is zero and \(\beta p_3\) has zero advance through it. All three actual exterior ratios at \(1,x,y\) are nonzero and equal to \(-L(s)\).

Let \(\delta=T_{14,14}\) and \(S\) be the normalized \(p_3\) advance at \(u\). The \(p_4\) error and the third commutator read
\[
       \alpha(u)S=(\delta-\mu u)p_4(u),\qquad
       (u-y-\delta)S=\delta p_4(u).
\]
The only earlier nonzero input for \(p_3\) is the actual \(y\)-tap, which gives the second equation, and \(p_4\) has only its own input available. Eliminating \(S\) gives the usual quadratic in \(\delta\), whose constant \(\mu u(u-y)\) is nonzero. Thus \(\delta\ne0\), \(u-y-\delta\ne0\), and
\[
       \omega\coloneqq\delta/(u-y-\delta),\qquad
       \delta=\omega(u-y)/(1+\omega)=\omega\alpha(u)+\mu u .
\]
These give \(u=[y+(1+\omega)(\phi(0)-y)]/[1-(1+\omega)(\phi'+\mu/\omega)]\) with nonzero real slope by the [same earlier slope calculation](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-consecutive-fifth-equations/README.md#2-the-two-exceptional-scalar-coefficients-are-guarded), which depends only on the scalar equations and \(x^2-x+1>0\). There was no division by \(B_u\), which can vanish on this carrier.

The true \(p_4\) commutator has head multiplier of degree at most two plus a multiple of \(U\). Its weighted scalar input is zero through \(1,x,y\) while all three exterior head ratios there are nonzero. Its quadratic multiplier has three roots and vanishes identically, so the commutator is a multiple of \(U\) alone.

## 2. A proper fifth has the exact clock \(v=u+\delta\) and zero diagonal

Suppose raw13 is the true new exterior fifth at \(v\), with diagonal \(\epsilon\) and ratio \(B\ne0\). Set
\[
 p_5\coloneqq(X-u)p_4,\quad J_4\coloneqq Ip_4,\quad J_5\coloneqq Ip_5,\quad
 S_3\coloneqq L(v)+B,\quad S_4\coloneqq J_4(v)+\alpha(v)B .
\]
In particular \(S_4=\alpha(v)S_3+\mu v p_4(v)\). Let \(\chi\) be the genuine quadratic \(p_5\) error multiplier, determined by \(-J_5(s)/B_s\) at the actual exterior samples \(1,x,y\). Only the fifth's diagonal acts on \(p_5\) through that row, so
\(\epsilon p_5(v)=J_5(v)+\chi(v)B\). The two actual commutators give
\[
 \begin{aligned}
 E_3&\coloneqq(v-y-\epsilon)S_3-(1+\omega)S_4+\omega\epsilon p_4(v)=0,\\
 E_4&\coloneqq(v-u-\delta)(S_4-\epsilon p_4(v))-\epsilon S_4=0.
 \end{aligned}                                                     \tag{2}
\]
The third equation uses the literal strict taps from \(y,u\), and the second has **zero** right side since it is exterior to \(U\). No normalization by the actual carrier head ratio occurs.

Subtract \(\alpha(v)E_3\) from \(E_4\); the coefficient of \(-\epsilon p_4(v)\) is \((v-u)(1+\mu+\omega\phi')\). Replace this term using the genuine \(p_5\) primitive. This gives the linear equation \(M(v)B+Q(v)=0\) by the [same undivided elimination](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-consecutive-fifth-equations/README.md) with exterior fourth residual identically zero. Explicitly with \(D=X-y-(1+\omega)\alpha\), \(G=(1+\omega)\mu Xp_4\), \(\gamma=1+\mu+\omega\phi'\), and \(f=\alpha(X-u-\delta-D)\),
\[
 \begin{aligned}
 M&=f-\gamma\chi,\\
 Q&=f L+\bigl(X-u-\delta+(1+\omega)\alpha\bigr)\mu Xp_4-\gamma J_5 .
 \end{aligned}
\]
Writing \(\mathcal H=LM-Q\), \(\mathcal V=J_5M-\chi Q\), the polynomial
\[
                   p_5 M(D\mathcal H-GM)-\mathcal V(\mathcal H-\omega p_4M)
\]
vanishes at \(v\), by multiplying \(E_3\) by \(p_5(v)M(v)^2\) first. After exact monic division by \(X^4(X-1)^2(X-x)^2(X-y)^4\) and guarded parameter clearing, its primitive numerator is exactly the square of the guarded linear polynomial for \(X=u+\delta\). Therefore \(v=u+\delta\), even if \(M(v)=0\). All removed clock factors and rational coefficient denominators are nonzero at the physical fifth.

With \(v=u+\delta\), \(E_4\) becomes \(-\epsilon S_4=0\). If \(\epsilon\ne0\) then \(S_4=0\), hence \(\alpha(v)\ne0\) because \(\mu v p_4(v)\ne0\), and \(B=-J_4(v)/\alpha(v)\). The third equation gives
\[
              (\mu v+\omega\alpha(v))\epsilon=\mu v(v-y)\ne0.
\]
Using this in the exact \(p_5\) primitive forces
\[
 (\mu v+\omega\alpha(v))\bigl[\alpha(v)J_5(v)-\chi(v)J_4(v)\bigr]
               -\mu v(v-y)\alpha(v)p_5(v)=0 .
\]
After substituting \(v=u+\delta\), the reduced numerator has only the earlier nonzero-guard factors, distinct physical \(v\)-gaps and the two nonzero factors \(\alpha(v),\mu v+\omega\alpha(v)\) just earned. The replay verifies its stripped numerator is a **nonzero constant**, a contradiction. Thus \(\epsilon=0\). With \(W=G-DL\), \(E_3\) now gives \(D(v)S_3=G(v)\ne0\) and \(B=W(v)/D(v)\ne0\).

## 3. The actual next raw cannot continue, and a formal raw13 was already impossible

After the proposed proper raw13, the actual next raw12 is new exterior, literal unit, pure at \(u\), or a true formal repeat by the retained-root traces. The [four-placement moment transfer](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-retained-raw15-consecutive-fourth-fifth-exclusion/README.md#2-the-four-physical-next-row-possibilities) applies with the four earlier exterior labels now \(1,x,y,v\) and the sole earlier carrier \(u\). It matches scalar inputs at the first three actual exteriors \(1,x,y\) and the genuine carrier via \(U_{14}\ne0\); the assumption that \(\epsilon=0\) is now earned. For the pure transfer two actual carrier rows are used, with a nonzero auxiliary ratio \(-F/G\), never the actual \(B_u\); the formal transfer uses the two actual formal rows. Thus all four cases require the earlier \(5\times5\) determinant with rows \((d_{k-1},kd_{k-1},k^2d_{k-1},-kd_{k-2},-k^2d_{k-2})\) for \(k=2,\ldots,6\), where \(d_n\) is the top four-node divided difference of \(s^{n+1}/B_s\) on \(1,x,y,v\).

Compute with \(v=u+\delta\) and \(B_v=W(v)/D(v)\). The [exact check](checks.py) shows its numerator, after the known denominators and original guards, is a nonzero constant. In particular the only additional fractions used are the actual distinct nonzero \(v\)-clock factors and nonzero \(D(v),B_v\). The necessary determinant cannot vanish, excluding a proper raw13.

Finally, a formal repeat at actual raw13 instead has at most three earlier exterior labels, \(1,x,y\), and the sole carrier \(u\). The [strict-sign degree-six primitive](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-retained-raw15-raw14-interposition/README.md#1-neither-early-formal-repeat-is-possible) applies with these actual labels after correcting the sole carrier by its \(U\). If the repeat is \(a\), the prefix match for \(X(X-a)\) times the two squared other exterior factors forces its nonzero signed integral at \(a\) to vanish. This excludes the formal alternative and proves the stated two placements impossible.

## Replay

Both modes use exact guarded rational arithmetic throughout. Direct reconstructs the elimination in the literal \(S_3,S_4\) form, uses Newton interpolation/divided differences, and expands the original small determinant independently. Neither mode assumes a nonzero fourth carrier amplitude or makes a Lean claim.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
