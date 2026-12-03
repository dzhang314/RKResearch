# The true final-three chronological pivot vanishes quadratically at an excluded affine degeneration

This is a **small exact chronological diagnostic** for an explicit
raw block with a terminal \(T=0=e\), and at least three preceding
distinct off-unit real labels. It assumes the actual normalized
reverse equations
\[
 TM=T^2/2+e,\qquad T^2M=T^3/3+e A(T),\qquad eM=e B(T),
\]
where \(A,B\) are affine and \(M\) is strictly lower triangular in
the physical raw order. The actual nonterminal normalized response
\(e\) is live and its scalar interpolation degree is greater than
two. These are the affine conditions in the
[earlier-contact order-eleven construction lane](../erk12-f12-bad-x-order11-cubic-gate),
not an assertion that every order-eleven tableau has these forms.
There is no existence claim and no lower bound derived here.

Write \(t,u,v\) for the three **physical** last off-unit \(T\)-labels,
with \(v\) penultimate in the full raw chronology. Since the terminal
has zero \(T\), the first equation gives \(e(v)=-v^2/2\).
Let \(a,b\) be the unique pair interpolating the **two actual**
off-unit responses
\[
                         e(s)=s(a+bs),\qquad s=u,v .
\]
Here \(u,v\) are nonzero and distinct, and
\((a+bu)(a+bv)\ne0\) by liveness. Set
\(L(s)=a+bA(s)-B(s)\), an affine polynomial.
At the two physical donor columns \(u,v\) and their predecessor
\(t\), all receiving off-unit rows used in the comparison of
\(eM\) with \(aTM+bT^2M\) have \(T=u,v\); or only \(v\),
or none, respectively. The terminal contributes zero to this
comparison. Therefore at each \(s\in\{t,u,v\}\) the three original
equations give
\[
                  L(s)e(s)=-s^2(a/2+bs/3).
\tag{1}
\]
At \(s=u,v\) substitute the known \(e(s)\), obtaining
\(L(s)=-s/3-as/(6(a+bs))\). The true secant slope is
\[
                 [s]L=-\frac13-\frac{a^2}{6(a+bu)(a+bv)}.
\tag{2}
\]

The polynomial \(a s/2+b s^2/3+(a+bs)L(s)\) is zero
at \(u,v\) and has leading coefficient
\(-b a^2/(6(a+bu)(a+bv))\) by (2). Applying it to (1)
gives the exact **undivided** identity
\[
 L(t)\big(e(t)-t(a+bt)\big)
 =\frac{b a^2 t(t-u)(t-v)}{6(a+bu)(a+bv)}.
\tag{3}
\]
If \(ab\ne0\), every factor on the right is nonzero.
Consequently \(L(t)\ne0\) is not an extra hidden solution
assumption, and the actual three-column pivot for the earlier
column acting on these donors is
\[
 \det\!\begin{pmatrix}t&u&v\\t^2&u^2&v^2\\e(t)&e(u)&e(v)\end{pmatrix}
 =
 \frac{uv(v-u)\,b a^2 t(t-u)(t-v)}
      {6(a+bu)(a+bv)L(t)}.
\tag{4}
\]
In particular, if all of \(|a|,|b|,|t|,|u|,|v|\) and the
three gaps are bounded below by \(\delta>0\), and
\(|a+bu|,|a+bv|,|L(t)|\le D\) with \(D>0\), its magnitude
is at least \(\delta^9/(6D^3)\). This is an actual quantitative
pivot guard rather than a normalized residual check.

If \(a=0\), \(b=-1/2\) and the affine line is \(L(s)=-s/3\)
by (2) and its actual values. If \(b=0\), the line is instead
\(L(s)=-s/2\). In either case \(L\) is nonzero at every
off-unit abscissa. Backward induction uses strict chronology:
once the future \(e\) agrees with \(T(a+bT)\), the same three
original rows earn (1) for the preceding column, and the
zero polynomial in the derivation of (3) forces agreement
there as well. Thus either exceptional case globally makes
\(e\) have degree at most two, contrary to the stated actual
degree guard. A tiny \(a\) therefore approaches a genuine
excluded singularity at **quadratic** rate rather than
making a well-conditioned raw completion.

For orientation, in the exploratory penultimate-contact
basin, a scaled norm around \(2.7\cdot10^{-12}\) hid a
true raw residual around \(2.5\cdot10^{-4}\) behind a tap
norm of order \(1.8\cdot10^9\). This is only a rejected
numerical basin and is not used to prove (1)–(4).

## Replay

Python 3 and SymPy check the exact sign, secant and determinant.

    set -o pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B symbolic.py | cmp - symbolic.log
