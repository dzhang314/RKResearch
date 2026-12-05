# The aligned head lengths (2,3) are impossible

**Theorem.** No real nineteen-stage explicit Runge–Kutta method of order twelve belongs to the aligned late-surplus full-spread one-adjoint-escape case with head lengths \((2,3)\). This eliminates the **whole named case**, not nineteen stages in general. In particular, the alignment identity \(\mathbf b^\top\!A=\mathbf b^\top(I-C)\) is a hypothesis; so are \(\dim F_5=5,\dim F_6=7,F_6=F_5+CF_5\), the single adjoint escape, and both indicated head lengths. The [precise tableau hypotheses](../erk12-late-surplus-two-three-no-early-clean-terminal/README.md#which-tableau-hypotheses-are-used) include both possible seventh-grade dimensions. No extra nonvanishing assumption on a later coefficient or on its reduction is imposed.

**Corollary.** Under the same ambient aligned full-spread hypotheses, no single adjoint escape has head length three, **irrespective of the forward head length**. The [neutral-case theorem](../erk12-nineteen-late-surplus-neutral-three-complete/README.md) left only nonneutral forward lengths two and four, and [length four was independently excluded](../erk12-nineteen-late-surplus-four-three-complete/README.md). Consequently the [adjoint-head ledger](../erk12-nineteen-aligned-five-seven-full-spread-late-surplus/README.md) now permits only lengths one and four in the single-escape case; its two-escape case is not addressed here.

The proof separates the actual tableau from the arithmetic obstruction. First, every tableau in this case would supply four [real algebraic clocks](../erk12-late-surplus-two-three-finite-inlet/README.md):
\[
 (z,r,t,x)\coloneqq(c_6/c_3,c_8/c_3,c_3,c_{10}/c_3).                 \tag{1}
\]
The six necessary polynomial equations used below are \(M(z,r)=N(z,t)=f_r(z,r,t)=R_3(z,r,t)=C_1(z,r,t)=C_2(z,r,t)=0\): the [primitive projections and two original inlet equations](../erk12-late-surplus-two-three-projective-inlet-reduction/README.md), the [clock-pencil determinant](../erk12-late-surplus-two-three-chow-clock-pencil/README.md), and the [scale-marker-pencil determinant](../erk12-late-surplus-two-three-marker-pencil-boundary/README.md). The last two are computed independently from the physical measurements before specialization. In particular, no denominator is cancelled at a pole. The guard \(t\ne0\) and the distinctness of \(0,1,2,z,r,x\) are required in characteristic zero, **not** in the residue field.

Let \(p=65{,}537\). Take any place of the clock field above \(p\) and extend it to an algebraic closure. By the [base-unit theorem](../erk12-late-surplus-two-three-inlet-base-unit/README.md), \(z\) is a unit and \(r,x\) are integral. Only fourteen geometric values of \(\bar z\) can occur: nine when \(t\) is integral and five when \(t\) has a pole. It remains to exclude their *entire valuation neighborhoods*, including ramified points and arbitrarily large residue fields. This last step is what rules out the characteristic-zero tableau.

## Translate at genuine algebraic centres

The table specifies lifts \(a,b\) of the relevant residues of \(z,r\), not values assigned to the tableau. In its last row, two conjugate pairs give four geometric residues. In the penultimate row the first translated calculation supplies the lift \(b=8\).

| Status of \(t\) | Equation for \(a\) | Centres \(b\) needed |
|---|---|---|
| integral | \(a=1\) | \(b=1\) or \(2b^2-4b-1=0\) |
| integral | \(a=2\) | \(b=2\) |
| integral | \(9a^3-39a^2+50a-12=0\) | \(b=1\) |
| integral | \(3a^2-15a+20=0\) | \(b=a\) |
| integral | \(3a^2-6a-4=0\) | \(a=2-b\) with \(3b^2-6b-4=0\); or \(a=(-12b^3+36b^2+17b-26)/15\) with \(36b^4-144b^3+87b^2+114b-68=0\) |
| pole | \(a=4\) | \(b=8\), then its two refinements below |
| pole | \(135a^4-1173a^3+3808a^2-5420a+2800=0\) | \(b=0\) |

For the integral cases, substitute \(\bar z\) in the six equations. The possible \(\bar r\)'s are roots of the reduction of \(M\). Remove the factors in the listed set from that polynomial **to all multiplicities**. With the complementary factor adjoined, the same six equations have no common affine \((\bar r,\bar t)\) over the algebraic closure of the residue field. Thus the list does not discard a multiple root or a closed point of larger degree. At a pole of \(t\), the highest-\(t\) coefficient of each equation must vanish at \((\bar z,\bar r)\). This already forces \(\bar r=0\) in the quartic row. At \(a=4\) use the full valuation test below instead. All polynomials defining the chosen coefficient-field centres are squarefree modulo \(p\). Hensel's lemma therefore gives the characteristic-zero lifts at the indicated residue embedding. In the fifth row the displayed polynomial in \(b\) satisfies the equation for \(a\) identically and the residue pairs are checked explicitly.

Suppose first that \(w\coloneqq z-a\) is nonzero, and normalize its valuation to one. Write \(R\coloneqq r-b\); at later refinements \(b\) is a polynomial in \(w\). Expand the six equations in \(w,R,t\) **over the exact coefficient field of the centres**. Only then reduce their coefficients at the specified place. The lowest Newton edges of \(M(a+w,b+R)\) and \(N(a+w,t)\) give the possible pairs \((v(R),v(t))\). At every vertex the exact coefficient reduces to a nonzero element. Hence the edge slopes remain exhaustive however the ramification index compares with \(v(w)\).

For each such pair, take \(\pi^D=w\), where \(D\) clears the valuation denominators. The leading residues of \(R/\pi^{Dv(R)}\) and \(t/\pi^{Dv(t)}\) are nonzero; the equations they satisfy are obtained by retaining the terms of lowest weight in each polynomial. The leading residue of \(w\) is one by construction. The two one-variable projections bound the candidate roots; univariate gcds over the resulting finite algebras decide simultaneous vanishing of all six forms. Common monomial factors can be removed because these two leading residues are nonzero. No choice of a residue-field generator for an unknown tableau coefficient is needed.

For every integral row, no pair survives after imposing \(v(R)>0\). For the quartic pole row no pair survives with \(v(R)>0,\ v(t)<0\). At \(a=4\), the successive necessary leading data are as follows. The last column gives the leading residue of \(R\), using \(w\) as above.

| Translation \(b\) | Additional restriction | Surviving \((v(R),v(t);\operatorname{lead} R)\) |
|---|---|---|
| \(0\) | \(v(t)<0\) | \((0,-1;8)\), \((0,-1/2;8)\) |
| \(8\) | \(v(R)>0,\ v(t)<0\) | \((1,-1;5)\) |
| \(8+5w\) | \(v(R)>1,\ v(t)=-1\) | \((2,-1;9/8)\) |
| \(8+5w+9w^2/8\) | \(v(R)>2,\ v(t)=-1\) | none |

Thus each translation is forced by the preceding leading coefficient. To include \(R=0\) **exactly**, after every translation the replay separately evaluates \(M(a+w,b(w))\). Its lowest nonzero \(w\)-coefficient is a \(p\)-unit. Consequently it cannot vanish at nonzero \(w\) of positive valuation.

## Exactly centred clocks

The preceding test used \(w\ne0\). If \(z=a=1\) or \(2\), the distinct-clock guard in (1) already fails. The polynomial \(3a^2-15a+20\) has negative discriminant, so \(z=a\) is impossible for this row over the reals. In the cubic row and the row \(3a^2-6a-4=0\), the lowest nonzero coefficient in \(R\) of \(M(a,b+R)\) is a \(p\)-unit in each indicated field. Hence \(r=b\) exactly. This contradicts \(r\ne1\) in the cubic row. In the quadratic row substitute \((z,r)=(a,b)\) in all the remaining equations and remove each *exact* factor \(t^m\), which is valid before reduction since the actual scale is nonzero. The reductions have gcd one in \(t\) at all six indicated places, contradicting the integrality of \(t\) there. In both pole rows the leading nonzero coefficient of \(N(a,t)\) is a \(p\)-unit; therefore it has no root with \(v(t)<0\).

This exhausts all fourteen base residues, in mixed characteristic, at any possible place of the hypothetical clock field. Every number field has a place above \(p\), so no such field of tableau clocks exists. The proof does not require the other tableau coefficients to be algebraic.

Run `python3 check.py` with SymPy and python-flint. The program rebuilds both characteristic-zero pencils, reuses the primitive projection equations, expands all translated systems over their number fields, and tests every Newton edge and every exact-centre alternative. It is an exact arithmetic certificate, not a native Lean formalization or an unrestricted change of the real stage interval \(19\)–\(20\).
