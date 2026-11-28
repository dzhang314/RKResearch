# Mixed-count disjoint \((2,1)\): forward star vs reverse star or A3

Assume the [mixed-count disjoint chart](../sdirk-eight-all-dirty-seven-quadratic-both-s-mixed-disjoint-rank/README.md) over a characteristic-zero field. Its literal S,D,D end is a genuine star, and its opposite end is reverse A3 or star. Earlier complete boundaries permit \(\lambda\ne1\), \(\Delta\ne0\) and a nonzero centered affine intercept of \(F_*\), in particular no centered D or opposite D pair. This packet excludes the remaining regular part of these two law pairs, not reverse A2 or an arithmetic SDD end.

## A universal beta coefficient

Use the diagonal-one axis and the true scale/clock frame of the previous packets. The forward star has \(p=u,\ q=2-u\), with equal paid defects \(f=k(u)/2=(1+pq)/2\). Both literal orders use their own true second offset \(u\). Let \(W\) be the affine interpolant of \(L_4\) at these two D labels, and set
\[
 D_s(y)=W(y)/f+\frac{2L_4(0)-W(0)/f}{pq}(y-p)(y-q).
\]
Thus \(D_s(0)=2L_4(0)\), and \(D_s(p),D_s(q)\) are the true measured \(L_4/f\). Uniqueness of quadratic interpolation at \(0,p,q\) gives the exact paid quadratic
\[
 T(y)=\lambda D_s(y)+\frac{\beta}{2}(y^2-2y-1),\qquad T=\lambda A_2,\quad \beta=B\lambda .
\]
Indeed the beta coefficient takes values \(-1/2,-f,-f\) at those three clocks, since \(p+q=2\) and \(2f=1+pq\). The actual terminal read yields
\[
 \tfrac12\beta\Theta=K,\qquad
 \Theta=H^2-2H-1+\lambda,\quad K=2L_4(0)-\lambda D_s(H).
\]
This pivot is nonzero exactly when the already proved forward scale coefficient \(\Delta\) is nonzero.

For each actual reverse read \(x=r,t\) with known own-axis defect \(\rho_x\), use the exact independent row
\[
 Y_x=\Theta[\lambda D_s(x)-L_4(x)/\rho_x]+K[x^2-2x-1+2\lambda\rho_x]=0 .
\]
For reverse star the two paid defects are equal. Thus retain \(Y_r\) and the divided difference \((Y_r-Y_t)/(r-t)\), using the distinct literal D and S clock guard; the beta terms depending only on \(\rho_x\) cancel. Reverse A3 keeps both initial rows. In either case retain the true cubic \(M(r)=0\) and actual reverse S graph row. The checker audits that each denominator comes from a true guard.

All four rows depend on the two front D's only through their unordered pair and equal paid values. Hence we can fold using \(w=(u-1)^2\), keeping \(H,r\): reflect the expression by \(u\mapsto2-u\), divide an odd numerator only by \(u-1\ne0\), then substitute \(w\) for the squared variable. The checker verifies each exact parity, including the symmetrized guards. This renames two equal-value anchors in the algebra, not temporal stages.

## Full one-variable projections

Project in \(r\) against the true cubic separately for the reverse S row and the two paid rows. After true \(r\)-independent guards the two paid projections have bidegrees respectively \((67,19),(52,16)\) for reverse star and \((131,42),(77,24)\) for A3, in \((H,w)\). The exact graph projection factors are tested **separately** against both paid polynomials, now eliminating \(w\) to obtain univariate polynomials in \(H\). No conclusion about common bivariate points is drawn from a bivariate gcd.

| Rear | Graph factor bidegree and multiplicity | Univariate projected degrees | Exact common \(H\) fields and joint \(w\)-gcd |
|---|---:|---:|---|
| star | \((8,3)\), 1 | 144,168 | degree 4 to power 4; linear \(w\)-gcd on \(L_4(p)=0\) |
| star | \((9,3)\), 3 | 148,173 | degree 4 to powers 2,5; respective linear \(w\)-gcds on \(k(u)=0,L_4(p)=0\) |
| A3 | \((27,9)\), 1 | 600,944 | degree 2 to power 2 gives unit gcd; degree 4 to power 22 gives cubic \(w\)-gcd supported on \(L_4(p)=0\) |

The replay evaluates those guards exactly in the two or four dimensional abstract \(H\)-fields. Folded guard factors are products of genuine paid pair guards, so the forbidden support remains forbidden for either literal forward order and in every extension of a field. The calculations use no finite residue test or ordering. Leading losses are retained by the ordinary nominal resultant identities.

Run `SYMPY_GROUND_TYPES=flint python check_star_rears.py` with SymPy 1.14/python-flint 0.8. A3 can take about a minute on the univariate projection; select that branch with `A3` or the faster branch with `S`. The [Lean scalar gate](../../lean/RKCert/Research/SDIRKEightDirtySevenBothSingletonMixedDisjointStarEnd.lean) proves the universal beta term, not the complete tableau ingress or exact field census. The stage interval is unchanged.
