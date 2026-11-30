# A literal rank-four signed primitive entrance at the Christoffel origin

A strict real 19-stage tableau on the
[fixed affine-family head](../erk12-beta-thirteen-paid-dormant/README.md)
takes all **275 actual rooted flat conditions through eleven
whose immediate children have size at most four**. It is a
true first Beta through five, and has the same actual early
\(\Theta\) null through twelve on all **7,813** shapes.
The two size-five primitive errors have
\[
             \dim E=2,\qquad\dim(E+CE)=4
\]
on the literal active stages. The extra dimension is real and is
measured on actual physical values, not inferred from a moment
count. A size-six unary is truly unpaid in the selected literal,
and the [mixed-flat obstruction](CLOSURE.md) explains why the
present upper degree-four, five-reference ansatz cannot pay that
layer by changing later incoming taps. No ordinary upper improves.

The companion [phase-split construction](../erk12-beta-signed-family-phase/README.md)
pays all 572 flats with children through size five, but has
rank only three for \(E+CE\). These two claims are separate.

## Scalar measure and the signed family

Use \(e=1/2\), \(J=R_6/X\) the five nonzero-node left-Radau
nodal for \(\ell_1\), \(G=J/(X-e)\), and \(F=X(X-e)\).
At the origin take the actual Christoffel mass
\(q_0=\ell_1 J/J(0)\). Let \(q_e=64/525\) be the positive
left-Radau mass at \(e\); the remaining four reference sites
are the simple real roots of \(G\), with positive masses \(q_r\).
Use the finite linear functional
\[
       \Lambda(f)=\sum_{G(r)=0}q_r f(r)/F(r)^2+f(e).
\]
All its five weights are positive. Choose seven ordinary
physical clocks \(3/7,\ 3/7+1/1000,\ -1,-2,-3,-4,-5\).
Their nodal \(B_7\) is positive at all five reference sites.
Choose the last four ordinary clocks as the roots of the
monic quartic \(V\) orthogonal through degree three for
\(\Lambda(B_7\,\cdot)\). All four are real and distinct
and separated from zero, \(e\), and the fixed sites.
The eleven-node nodal \(N=B_7 V\) has
\(\Lambda(N X^j)=0\) through \(j=3\), so its real cardinal
weights \(\beta_i\) reproduce \(\Lambda\) through degree
fourteen. Take ordinary physical \(p_i=F(c_i)^2\beta_i\).
The code verifies all these equalities and guards by rational
arithmetic and exact trace in the real-root quartic.

Across the four family parameters \(u=(1-t)/(1-3)\), choose
the signed moments
\[
         (\mu_0,\mu_1,\mu_2)=(q_e,0,-1).
\]
These are actual physical weights on the four family rows:
fix the weight \(1/7\) at \(u=1\), then solve the invertible
three-point Vandermonde on \(u=-1/2,-1,1/2\) for the remaining
moments. All four weights are nonzero. The moment determinant
is \(-64/525\); the absolute zero first moment is intentional,
not a duplicate phase. The ordinary weights and \(q_0,\mu_0\)
give the exact pure scalar moments through degree ten because
\(F(e)=0\) and the underlying reference is left Radau.

## Literal stage reads and complete replay in the claimed range

At ordinary sites the primitive error of each actual size-four
child shape has numerator
\[
                  G(X)(a_t+b_t(X-e)^2)
\]
over \(F(X)\). At the early family's \(u=1\) row its error
is \(G(e)a_t\) and at every family parameter it is \(u\)
times that value. At the origin it is zero.
Choose the first ordinary clock \(x=3/7\) and pay actual
child sizes through three using the old donors. Use the actual
size-four reads at \(e,x\) to determine \(a_t,b_t\).
They are independent as the child varies: the old-zero
nominal \(X(X-e)(X-e/2)\) requires a nonzero primitive error
at \(x\) but none on that relation at \(e\), and the actual
family's size-four-child error at \(e\) is nonzero.
The rank-six actual through-four donor columns after \(x\)
then permit all later rows to implement the stated targets.

The shape coefficient functions are thus a basis of
\(\{1,(X-e)^2\}\). Their \(C\) multiples give the
four-dimensional numerator space \(G\mathbb R[X]_{\le3}\)
on the ordinary physical sites; four distinct guarded ordinary
values already certify independence. In particular
\(C \cdot G(C)(C-e)^2/F(C)\) equals \(J(C)\) at ordinary
sites and zero at the origin and the whole early family.
Together with the actual rough axes and pure \(J(C)\)
this yields the genuine origin unit in \(\mathcal V_6\).

Linear size-five-error moments through degree six vanish:
the ordinary parts are evaluated by \(\Lambda\) on
\(FG(a_t+b_t(X-e)^2)X^j\) (degree at most 14),
which vanishes on all its reference sites, and the
family linear moment is zero. Quadratic error moments
through degree two are the ordinary virtual \(e\)-contribution
of \(\Lambda\) and its exact negative from \(\mu_2=-1\).
Every actual flat whose children have size at most four
through eleven has at most two size-four children.
These scalar equations pay all its possible errors exactly.

[check.py](check.py) independently solves the low literal rows,
constructs evaluator polynomials for the four real final rows,
and uses exact multiplication and trace to replay the 275
specified shapes. It also tests the genuine nonzero next size-six
unary on this literal array. It separately replays the early
through-twelve null over the rationals. For stricter general
necessity on any new rank-four sign pattern, see [WITT.md](WITT.md).

~~~sh
python3 -B check.py
sha256sum -c MANIFEST.sha256
~~~

The [general block argument](WITT.md) additionally excludes any genuine nondegenerate rank-four continuation to all flats through eleven on this fixed head, and derives the exact remaining rank-three intercept state.

The neighboring **erk12-beta-thirteen-paid-dormant** and
**erk12-twenty-beta-protected-twin** packets supply the
literal rational head and generic exact helper routines.
