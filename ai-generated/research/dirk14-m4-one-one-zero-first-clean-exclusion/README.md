# Original real DIRK14 M4 one-one: zero first-clean diagonal is impossible

**Scope.** Real ordinary lower triangular order 14, width 19,
original full-\(E_{11}\) \(M_4\), invisible \((k,z)=(1,1)\),
with all nine head first representatives before the first
proper forward clean. This is the separate branch where that
original physical clean diagonal is zero. The proof does
not use a grade-eight nonzero commutator or the other
diagonal branch.

Use the
[shared tail kernel](../dirk14-m4-one-one-early-heads-tail-kernel/README.md)
for the true grade-six
\(\Phi=C(P(c)-L(c)v-P(\tau)H)\), supported on actual cleans,
and its raw equation
\(A\Phi=\ell e_s+B_1(C)\Phi\), with \(B_1\) affine.
Let \(a,b_2\) be the first two true proper forward clean
clocks. The first raw diagonal gives \(B_1(a)=0\).
If \(B_1\) were identically zero then
\(J_x[xP]=\ell G\); differentiating at \(0\) gives
\(\ell G'(0)=0\), so \(\ell=0\) and \(P=0\), impossible.
Therefore \(B_1(x)=\lambda(x-a)\) with \(\lambda\ne0\).

The true \(K_A\Phi=(CA-AC-A^2)\Phi\in F_8\) is clean-only
because its input is zero on all prefixes through the last
head representative and mask; raw later copies agree in
\(E_{10}\). Its clean line is a multiple of \(H_8\) but
at \(a\) the actual value is \(-A_{aa}^2 aP(a)=0\).
Since \(H_8(a)\ne0\), this whole vector is zero, including
at the true terminal. With \(\Psi=(C-a)\Phi\in E_7\),
the actual \(Ae_s=0\), \(Ce_s=e_s\), \(K_A\Phi=0\) now give
\[
     (1+\lambda) A\Psi
          =\ell(1-a)e_s+\lambda(C-a)^2\Phi .
\]
Indeed \(A^2\Phi=\lambda A\Psi\) and
\(AC\Phi=A\Psi+aA\Phi\).
At the physical \(b_2\)-row, \(\Phi_{b_2}=b_2P(b_2)\ne0\),
\(b_2-a\ne0\), \(e_s=0\), so \(\lambda\ne-1\).
The first nonzero input of \(\Psi\) is at \(b_2\);
thus its actual diagonal is
\(A_{b_2b_2}=\lambda(b_2-a)/(1+\lambda)\ne0\).

Now use the **true grade-nine** output \(f=K_A\Psi\in F_9\).
It too is clean-only, with raw copies protected by
\(E_{10}\), and zero at the earlier clean \(a\).
Its clean sample is in \(\operatorname{span}(H_8,H_9)\)
and the exact ratio \(3H_9(r)=13(r-1)H_8(r)\) at the proper
fixed knots makes its values \(\chi(r-a)H_8(r)\).
The scale \(\chi\ne0\): at \(b_2\) the actual value
\(-A_{b_2b_2}^2\Psi_{b_2}\) is nonzero.
Since \(q,cq\in M_4=\operatorname{Ann} E_9\), these two
actual signed pairs give
\[
  \sum_{K_a(r)=0}\frac{p(r)}{K'_a(r)}\frac{L_7(r)}{P(r)}=0
  \quad(\deg p\le1),\qquad K_a=\frac{D}{429(x-a)} .
\]
The clean residue is \(W_r=-\eta t/[P(r)G'(r)]\);
it is the **literal clean class** read even at a numeric
head coincidence. Substitute \(H_8(r)=2r L_7(r)\) and
\(G'(r)=429r(r-a)K'_a(r)\). The origin is zero on this
output and the terminal signed mass zero. The omitted
proper \(a\) contributes zero by the actual prefix.
There is no \(c^2q\) claim in grade nine.

These two highest-coefficient tests on the five distinct
remaining proper knots produce a single \(B_2\in\mathcal P_2\)
interpolating \(L_7/P\) there. In retained reverse order these
are exactly the **first five** proper clean rows; the omitted
\(a\) is sixth. The shared kernel applies to the true ratio
\(p(y)=yB_2(1-y)\) on just those five, with \(p(0)=0\).
The extra zero at zero makes the possible degree-five
remainder vanish identically. The monomial relation gives
the three global reads, and the original **zero diagonal**
at the sixth row \(a\) extends the vanishing of \(Z\) there
by the \(k=0\) read. The first two signed head diagonals
now contradict, including a separate head at numerical
reverse zero. This closes the zero-first-clean branch.

The only computations invoked are the fixed exact
rational and stock Lean checks of the
[shared kernel](../dirk14-m4-one-one-early-heads-tail-kernel/README.md)
and the portable raw commutator algebra in the
[Euler shadow](../dirk14-m4-one-one-euler-shadow/README.md).
There is no finite mixed-fit census or approximation:
the sixth polynomial zero comes from the true anchor.
