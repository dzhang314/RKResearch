# A second fixed fibre varying only at fifth grade cannot supply the missing local dimension

**Theorem.** In the remaining real thirteen-clock minimal-donor chart, either the resonant clean clock \(e=2s\) is fixed (in which case its local dimension is three), or the cubic defect takes different clean values on **two distinct numerical labels**. This rules out a separate fixed exceptional label varying only through its fifth-grade value. It does not require that both cubic-varying labels in the second alternative are nonfixed.

The [six-clock closure](../erk12-late-surplus-one-adjoint-solitary-six-clean-closure/README.md) already excludes one varying cubic fibre if all fixed fibres are one-dimensional. The [dirty-rank theorem](../erk12-late-surplus-one-adjoint-thirteen-dirty-rank-exclusion/README.md) puts all extra feature dimensions on clean stages. Assume \(e\) is nonfixed and is the sole cubic-varying label. The only remaining allocation has a distinct fixed label \(h\) of local dimension two, also two at \(e\), and one everywhere else. On \(h\) the common cubic value is zero, since the localized fixed score has nonzero mass and kills the cubic. Its variation is in \(\chi\) (equivalently \(H\)), as those two features together with constants span the clean restrictions through grade six. This label is nonzero: the fixed label zero can also have a nontrivial fifth-grade feature a priori, and we address that case explicitly below.

There are only five nonfixed clean labels. The cubic is zero on **all** fixed and dirty stages. As in the [dirty-rank proof](../erk12-late-surplus-one-adjoint-thirteen-dirty-rank-exclusion/README.md), the case \(e\) Gaussian would leave at most three active abscissae. For non-Gaussian \(e\), all four signed cubic transfers are nonzero and fix the relative Gaussian values. The first four distinct nonzero clean clocks are cubic-aligned: until a new label appears, the only variable cubic on a repeated label is at 2, where the factor \(z-2\) removes it. Because fixed cubics all vanish, those four labels are nonfixed. The signed square comparison forces both extremes early and \(e=4t/5\), with normalized first four \(1,2,a,c\), \(a,c=(5\mp\sqrt{15})/4\). The remaining Gaussian is \(b=5/4\), with prescribed \(v_b=25/256\); we do **not** assume its fifth-grade value.

Before any mismatch with \(B(z)=z^2(z-2)^2/4\) on \((z-2)v\), the exact formula \(\chi=J(z)+D_0(z)v\) holds on every clean row. In particular, an exceptional fixed label at zero cannot change its initially zero \(\chi\) before \(b\) (all fixed cubics vanish). If \(h=0\), no positive fixed stage is nontruthful; none can precede \(b\). Thus the five nonzero clean sites assemble the previously excluded outer/midpoint prefix, and the [six-clock induction](../erk12-late-surplus-one-adjoint-solitary-six-clean-closure/README.md) also rules out a *later change at zero*. Hence assume \(h\ne0\).

Any positive fixed label other than \(h\) before \(b\) and \(h\) would be truthful but would require its nonzero integral of \(B\) to vanish. If \(b\) comes before \(h\), its fifth-grade value is determined by the aligned prefix, again giving the six-clock closure. Thus \(h\) comes first. Write \(w\) for its normalized value, and \(J,K,D_0\) for the preceding polynomials; at its first occurrence
\[
               v_w=0,\qquad \chi_w=J(w),\qquad
               \Delta_w=(w-2)v_w-B(w)=-B(w)\ne0 .
\]
The possible \(w\) are \(5h/(2t)\) with five donor choices and six nonzero fixed \(h\), all in the fixed number field. The clean clocks \(0,1,2,a,c,w\) are distinct, as are the midpoint and the other five fixed labels.

Use the same three genuine original vectors as in the [six-clock closure](../erk12-late-surplus-one-adjoint-solitary-six-clean-closure/README.md), this time determining the interpolating pairs \(Q_j,D_j\) on \(1,2,a,c,w\) rather than on the midpoint. The scalar quartic interpolants of the three inputs on \(0,1,2,a,c\) are unchanged. The evaluation at \(w\) has \(v_w=0,\ \chi_w=J(w)\). The five-row matrix is invertible in every case (the rows at 2 and \(w\) determine the affine \(D\); the other three determine \(Q\)). If there has been no new feature or new abscissa since, the incoming mismatch with each quartic is confined to \(w\). Substituting \(\beta_j=(g_j(w)-S_j(w))/\Delta_w\) in equation (2) of the same proof consequently gives three linear equations
\[
                       A_j(z)v+B_j(z)\chi=C_j(z)
\]
for the next clean stage. These equations concern grouped incoming coefficients of the original strictly triangular tableau, not independent quadrature choices at the candidate nodes.

For each of the 30 algebraic assignments we find:
* At \(z=w\), \(v=0\) is prescribed and at least one \(B_j(w)\) is nonzero. All three equations already hold for \(\chi=J(w)\), so another physical occurrence cannot change that value.
* At any of the five other nonzero fixed clocks \(z\), individual truth requires \(v=\chi=0\), but at least one \(C_j(z)\) is nonzero. This rejects 150 assignments.
* At \(b\), substituting the required \(v_b=25/256\) gives incompatible equations in the single unrestricted \(\chi_b\): the two columns \(B_j(b), C_j(b)-A_j(b)v_b\) have a nonzero minor in each of the 30 cases.

All of these are nonvanishing statements in the common splitting field. The verifier reconstructs the marked quadrature at the compatible place above \(10,000,019\), checks that all divisions and node differences are units, and finds the stated nonzero values/minors. Thus each conclusion holds in characteristic zero. The known clean labels \(1,a,c,0\) cannot vary by their local rank; on \(2\) the two cubic classes have common \(\chi=1/3\), which preserves every incoming input used here. Dirty stages have \(v=H=0\). Induction therefore prevents either a new label or the required fifth-grade variation at \(h\). This contradiction excludes the separate fixed-fifth case.

If \(e\) itself is fixed, its local dimension cannot be only two by the clean fixed-rank argument; the fifteen-dimensional total then gives precisely three at \(e\) and one everywhere else. No exclusion of this last possibility is claimed.

Run the shared verifier and 'python3 check.py | diff -u check.expected.txt -' with SymPy and python-flint. The unrestricted nineteen-stage question remains open.
