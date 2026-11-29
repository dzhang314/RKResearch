# Arithmetic mixed quintic: no Gauss contact at physical 2, 3, 9 or 10

Take the [entire arithmetic clock chart](../sdirk-eight-silent-eighth-entire-arithmetic-clock-finite/README.md), with its physical scope and head, fifth, terminal and derivative rows. For a hypothetical real strict ten-stage order-eight SDIRK tableau on this chart, **none of \(a=c_2,b=c_3,c=c_9,x=c_{10}\) can be a root of the shifted monic Legendre \(L_4\)**. All four sources of live Gauss contacts at those pegs are excluded, also in characteristic zero. This is not a prohibition on Gauss contacts at fourth, fifth, sixth or seventh, a claim about other support charts, or a change to the unrestricted 10–11 interval.

## Which coefficient field covers all conjugates?

Let \(K=\mathbb Q(t,u)\), \(2t^2=1\), \(u^3-4u^2-u+2=0\); the base degrees 2 and 3 are coprime. The integral model has a simple place \((p,t,u)=(167,77,138)\). The coefficients of \(L_4\) are integral there and its monic degree four remains irreducible over the residue field. A hypothetical monic factorization over \(K\) would be integral at that place (its roots, hence its coefficients, are integral), and would reduce to nonconstant monic factors. Therefore \(E=K(\alpha)\), \(L_4(\alpha)=0\), is **one degree-four field over K**. The four disjoint strict thousandth brackets with left numerators 69, 330, 669, 930 exhibit its four real Gauss values; the quartic degree shows completeness. The four diagonal substitutions are
\[
 \gamma=\alpha/A,\qquad \alpha/B,\qquad (1-\alpha)/(1+u),\qquad 1-\alpha,
\]
respectively, for \(A=2+2t\), \(B=3+4t\). The nonzero scalar denominators stay units at the selected test places. A separate characteristic-zero exclusion is required for each *physical site*; within each site one degree-preserving place of \(E\) covers every conjugate. The selected split roots are \((p,t,u,\alpha)=(1129,203,238,100)\) and \((1783,79,191,46)\). We do not assume that specialization preserves a forbidden physical gap.

## The terminal collision is removed in characteristic zero only

Use the original clock parents \(R,C\) constructed from the physical rows; all the settled source-gauge divisions, bidegrees and fixed-size common-root implications are in the [whole-chart proof](../sdirk-eight-silent-eighth-entire-arithmetic-clock-finite/README.md). In the first three substitutions the degree-24 original fourth parent \(R\) is retained unchanged.

For physical tenth, \(L_4(x)=L_4(1-\gamma)=L_4(\gamma)=0\). In the **original** coefficient field \(K[\gamma]/(L_4(\gamma))\) one has \(\gamma^{-1}=20-90\gamma+140\gamma^2-70\gamma^3\). There `contacts_arithmetic.py` reduces the entire source \(R\), performs two exact polynomial divisions in \(s\), and verifies coefficientwise by multiplication-back
\[
 R(\gamma,s)=(1-\gamma-\gamma s)^2 R_{22}(\gamma,s)=(x-q)^2 R_{22}(\gamma,s),\quad\deg_s R_{22}=22.
\]
Thus the repeated factor is exactly the *forbidden equality of physical fourth and tenth clocks*, known distinct by the chart, and can be removed before either test place is chosen. The factored parent is not taken from a residue gcd. Neither a ratio nor an unknown Gauss weight is divided.

## Complete real and characteristic-zero interpretation

In all four selected fields, the fixed \((3,4)\) terminal Sylvester and \((2,18)\) fifth Sylvester specialize at full inner grades. Their companion \(C\) has fourth degree at most 250 and specializes with degree 244. The genuine independent fourth parent has full degree \(n=24,24,24,22\), respectively; its leading coefficients at 1129 are 580, 128, 309, 6. All four residue Bézout identities equal one, also at 1783. The fixed outer \((n,250)\) determinant (if padded) specializes to the ordinary \((n,244)\) resultant times the unit sixth power of the independent parent's leading coefficient. The original determinant is nonzero in \(E\), so no common fourth, and therefore no actual real or characteristic-zero tableau, exists on any of the four contact charts. No inference is made from primes or conjugates where an undivided projection has a residual fiber.

Run `python3 contacts_arithmetic.py` and `python3 direct_gauss.py` with python-flint 0.9.0. The original graph location can be supplied with `--graph DIR`. The independent 1783 replay rebuilds the four projected physical pencils by contemporaneous scalar interpolation. The [stock Lean receipts](../../lean/RKCert/ReviewedNative/SDIRK8ArithmeticFourGaussContacts.lean) check the four full-degree reduced Bézout identities and the four strict real Gauss brackets on 4.34.1 through 4.37.0-rc1. Irreducibility, physical calibration and the terminal collision factorization are source-level.
