# Last quadratic rear-star chart: a smaller exact same-clock projection

**Result (2026-11-28).** Keep the all-dirty eight-clock strict ten-stage SDIRK order-eight conditions over any characteristic-zero field, with D/S endpoints, one doubled label in each literal end triple, different visible labels, true front arithmetic, and a true reflected star. The established exclusions reduce this case to affine \(F\) with nonzero slope, quadratic front \(T\), nonsplit pure quartic, full pure rank, and true quadratic squared-gap equation. In that remaining chart the two actual graph projections must lie on their irreducible \((103,73)\) factors **and** on an explicit additional irreducible \((87,59)\) factor. The other factor of the new same-clock projection is exactly excluded. No point exclusion is inferred for the three remaining curves.

## Same-clock parity, without a new rank assumption

Write \(s=(d-(h-1))^2\) and \(z=d-(h-1)\). Use the actual pure quadratic \(P(s)=P_0+P_1s+P_2s^2\), with \(P_2\ne0\) established in the current chart, and the two true front singleton graph polynomials \(X,Z\) after Cramer's scale clearing. Each has degree at most five in \(z\) and splits into an even polynomial in \(s\) plus \(z\) times an odd polynomial in \(s\). The displayed pair can be reduced to affine polynomials in \(s\) by taking its remainder mod \(P(s)\), multiplied by \(P_2\). Indeed \(x_0+x_1s+x_2s^2\) becomes \((P_2x_0-P_0x_2)+(P_2x_1-P_1x_2)s\). Denote the resulting two actual rows by
\[
 E_X(s)+zO_X(s)=0,\qquad E_Z(s)+zO_Z(s)=0.
\]
The **same actual physical** \(z\) implies \(E_XO_Z-E_ZO_X=0\). Reduce this polynomial once more, after multiplying by \(P_2\), to an affine row \(k_0+k_1s=0\). The replay checks that the common polynomial divisor of \(k_0,k_1\) is, up to a nonzero rational constant, exactly \(u\Delta\), both known genuine nonzero guards. Remove only this common factor and call the resulting row \(a+b s=0\).

No invertibility or nonvanishing of \(a,b\) is assumed. Since it is the same \(s\) solving \(P(s)=0\), the homogeneous projection
\[
    P_0 b^2-P_1 a b+P_2 a^2=0
\]
is necessary even at \(a=b=0\). For example, it is just \(b^2P(s)=0\) after \(a=-bs\). Neither conjugate sign is introduced or discarded by this equation. After removing only known true guards, its two irreducible \((h,u)\)-factors have degrees \((5,3)\) and \((87,59)\), each with multiplicity one.

## Exclusion of the \((5,3)\) factor

The prior [low factor analysis](REAR-STAR-QUADRATIC-LOW.md) forces the two \((103,73)\) factors. Intersect the new \((5,3)\) factor with the high factor from \(X\) by an exact \(u\)-resultant. Its projected \(h\) degree is 654, with irreducibles of degrees \(554,3^4,9^6,1^{34}\). The linear factor is \(h-1\), independently excluded in the prior packet by exact specialization. For the others, keep the new low factor and **both** old high factors as actual \(u\)-rows in the finite check:

* Degree 554: simple \(p=19,\bar h=12\) with preserved nominal \(u\)-degree and joint \(u\)-gcd one.
* Degree 3: at the stable simple place \((p,\bar h,\bar u)=(19,7,13)\), the preserved nominal \(d\)-rows have joint gcd one.
* Degree 9: the stable simple place \(p=19,\bar h=16\) has both a linear and a quadratic irreducible \(u\)-residue factor. At each representative root the retained nominal \(d\)-rows have joint gcd one over the corresponding finite extension.

Stable nominal degree forces successive integral residues as in the prior proofs, so these checks exclude all field extensions of the residue field. The mixed determinant and homogeneous clearing identities are instances of the separately verified native scalar gates; the pure rank ingress and exact resultants here remain source/replay proofs.

## Replay

Use Python 3, SymPy 1.14 and python-flint 0.8:

    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python check_same_sign_low.py

Reuse the optional `RK_MP_LIB` and `RK_BIMP_LIB` backends described by the [quadratic low-factor packet](REAR-STAR-QUADRATIC-LOW.md). Both deterministic coefficient-bound CRT checks remain in place. The remaining high/large intersection is not decided by counting common polynomial factors or by a finite scan.
