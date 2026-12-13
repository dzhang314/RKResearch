# One actual mask makes the moving regular weighted-origin DIRK14 projection finite

**Exact scope.** Take the original real ordinary twenty-stage DIRK14 [regular chart](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-reduction/README.md): \((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\), \(\dim U=0\), \(f_5=3\), the strict cyclic support \(R\), hidden original cubic, and actual affine \(m\) nonzero on \(R\). Restrict to the three ordinarily weighted non-Gauss cleans with moving \(\lambda\ne0\), one of which is the literal first zero-clock row \(O\). The other two clean clocks \(a,t\) are nonzero and distinct, ordered by **physical** position, not numerical value. The necessary scalar projection to \(\lambda\) is finite; this does not enumerate it or rule out the remaining values.

## 1. Exactly one zero primitive at the actual first proper clean

Write \(L_j(X)=P_j(2X-1)\), \(H=(L_6+L_7)/X\), and \(W_\lambda=H-\lambda L_7\). The nominal polynomial is \(XW_\lambda\), and the physical clean hull is \(X(X-a)(X-t)\). At the two proper cleans \(W_\lambda(a)=W_\lambda(t)=0\). Thus
\[
 G(X)=\frac{W_\lambda(X)}{(X-a)(X-t)}
\]
is a degree-five polynomial. The literal zero clean does **not** require \(W_\lambda(0)=0\); the \(X\) in the clean hull cancels the nominal factor before specifying \(G\). The regular fourth profile supplies an actual \(v\in F_4\) normalized by a single nonzero scalar so that \(m(C)v=G(c)\) on all sixteen singleton actual \(R\) rows. The other four actual raws are \(O\), the unweighted pure axis \(s\), and the two proper cleans.

Use \(U_j=(X^jG)(c)-m(C)C^jv\) for \(j=0,1\). Its first term has scalar degree \(5+j\); its second is in actual \(F_{5+j}\) because \(m\) is affine and clock multiplication raises grade by one. Thus \(U_j\in E_{5+j}\) has scalar model \(X^jG\). Its actual \(A\)-advance differs from the scalar primitive based at zero by a genuine \(F_{6+j}\) error, which vanishes at any proper ordinarily weighted exterior clean. Both masks vanish at every actual \(R\) raw, in particular at the live raw 7 with clock \(a\).

The [tied-clean theorem](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-eighth-clean-tie/README.md) gives physical raw 8 for \(a\) and the exact \(A_{8,s}=A_{8,8}=0\). The actual second proper clean \(t\) is later, so its tap in row 8 is zero by lower triangularity. At the literal origin, \((U_1)_O=0\) because both terms contain the clock factor; \((U_0)_O=G(0)\) by the initial pure zero \(v_O=0\). This proves the exact original reads
\[
 \int_0^a XG(X)\,dX=0,\qquad
 \int_0^a G(X)\,dX=A_{8,O}G(0).
\tag{1}
\]
The regular clean profile is nonzero at every clean, including \(O\). Hence \(G(0)=W_\lambda(0)/(at)\ne0\) in this physical chart. The second equality fixes the *uneliminated* origin tap; it is not a second vanishing primitive. No assertion about that tap's vanishing or sign is used.

## 2. One proper endpoint gives a quintic versus six conjugates

In the field \(F=\mathbb Q(\lambda,a)\) put \(Q_a(X)=W_\lambda(X)/(X-a)\). It has degree six and leading coefficient \(q_6=-\lambda [X^7]L_7\ne0\). The polynomial
\[
 P_a(Y)=\int_0^a X\,\frac{Q_a(X)-Q_a(Y)}{X-Y}\,dX
\]
lies in \(F[Y]\): the difference quotient is polynomial before evaluation. Its \(Y^5\) coefficient is exactly \(q_6\int_0^a X\,dX=q_6a^2/2\ne0\), and lower powers of \(X\) in \(Q_a\) contribute no \(Y^5\) term. Thus \(P_a\) has degree five. Since \(t\ne a\), \(Q_a(t)=0\), and the first equality of (1) gives \(P_a(t)=0\).

The purely polynomial [generic Galois result](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-moving-all-proper-finite-mask-projection/README.md#2-the-generic-seven-root-action-is-3-transitive) establishes a 3-transitive action for \(H-dL_7\) over \(\mathbb Q(d)\) with \(d\) indeterminate. It depends on coprimality and the 2-transitive six-root action for \(H\), not on a tableau or the all-proper masks. If \(\lambda\) were transcendental, \(d\mapsto\lambda\) would carry this action to the splitting field of \(W_\lambda\) over \(\mathbb Q(\lambda)\). The stabilizer of \(a\) is already transitive on the six remaining roots. It fixes the coefficients of \(P_a\) and therefore sends its root \(t\) to six distinct roots of a quintic, a contradiction. This acts only on the scalar equality; it does not conjugate any tableau or assume conjugate real realizations. At a specialized parameter, (1) still bounds the degree of \(t\) over \(F\) by five.

## 3. Finite necessary scalar projection

Take the real scalar system with \(\lambda a t(a-t)\ne0\), \(W_\lambda(a)=W_\lambda(t)=0\), and the first equality of (1). One can optionally add the physical \(W_\lambda(0)\ne0\) guard. Dividing \(W_\lambda\) by the monic \((X-a)(X-t)\) gives a quotient whose coefficients are polynomials in \(\lambda,a,t\) over \(\mathbb Q\). The remainder vanishes on the distinct-root guards. Termwise integration against \(X\) to \(a\) is then a rational-coefficient polynomial in those variables. Thus the system and, by Tarski–Seidenberg, its projection to \(\lambda\) are semialgebraic. The quintic argument applies to every scalar point, so the projection contains only algebraic reals. A semialgebraic subset of \(\mathbb R\) with no interval is finite. Each such nonzero \(\lambda\) also admits only finitely many \(a,t\), as they must be roots of the degree-seven \(W_\lambda\).

This is a written reduction from one original vanishing primitive. It uses no numerical replay, does not assert exclusion of the remaining chart, and does not change the unrestricted stage bound.
