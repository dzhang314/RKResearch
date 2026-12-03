# Two true ninth-grade marks exclude the fixed moved-old receivers

This is an independent exclusion for the two fixed old banks in the
[moved old-only construction](../dirk14-degree-eight-inactive-old-move/README.md).
Their positive old profiles and their verified ninth-grade seventh
scalar print remain valid. The exclusion is for the fully disjoint
degree-eight fold with a **first reverse new origin** and six other
distinct proper new labels. This is not an exclusion for moving those
original old marks, for an old-shared or repeated new label, or for
a different degree-eight fold.

## Earned adjoint and trace space

Use the literal degree-eight fold, old measured hull \(B\), decoder,
and rooted residual filtration \(Z_m\) of the
[degree-eight transfer](../dirk14-degree-eight-seven-new-filter-transfer/README.md).
In particular the new stages are individually pure through size
seven and the three true decoded \(d,cd,c^2d\) hull polynomials
give \(BP_2\subseteq Z_9\). True corollas of sizes 10 through 13
then give \(BP_j\subseteq Z_{7+j}\) for \(j=3,4,5,6\).
Let \(w\) be the actual new weights and \(N\) the new forward lower
triangular block. Write \(X=1-c\) and
\[
       D_j=N^\top(wX^j)-wX^{j+1}/(j+1).
\]
For \(j=0,1,2\) the original transfer gives
\(D_j\in W_{13-j}=Z_{13-j}^\perp\). The highest scalar correction
test has size \(8+2+j\le12\); the integration-by-parts
polynomial has degree at most \(9+j\le11\). This does not use
the separate degree-five slack.

All seven new numerical labels are distinct and off \(B=0\).
Thus \(BP_6\) evaluates onto them and \(D_0=0\).
The annihilator of \(BP_5\) on the seven is a cofactor line,
and every coordinate of a nonzero member is nonzero. But \(D_1\)
is zero at the first reverse row, where \(X=0\): literal reverse
lower triangularity leaves only its self in this entry and both
terms have a factor \(X\). Therefore \(D_1=0\).
The same literal argument gives \(D_2=0\) at that origin coordinate.

At least one *proper* new weight is live. Otherwise
the degree-thirteen polynomial \(X B(X)^2\) has zero weighted
read, although its true integral on \([0,1]\) is positive.
At the last forward proper live new row \(i\), future rows have
zero weight or \(X=0\). Hence \(D_{1,i}=0\) implies
\(N_{ii}=X_i/2\), and \(D_{2,i}=w_iX_i^3/6\ne0\).
Now \(BP_4\) on the six proper labels has rank five, so the
restriction of \(D_2\) is a nonzero cofactor vector there and all
six entries are nonzero, without a sign assumption on \(w\).

The actual original leaf-padding transfer
\(X^k Z_9\subseteq Z_{9+k}\) for \(k=0,1,2\)
keeps \(D_2,XD_2,X^2D_2\) in \(W_9\).
Equivalently the old polynomial remainders
\(D(X^k v_o)-X^kD(v_o)\) cost only \(BP_{2+k}\).
These three dual vectors are independent and supported only at
the proper coordinates. Therefore
\[
             Z_9|_{\mathrm{proper}}=BP_2|_{\mathrm{proper}}.
\]
There may be an independent residual value at the first reverse
origin; we do not silently match it to an old polynomial.

For every true profile through size nine, a single polynomial
\(S_v\in P_8\) accordingly reproduces its actual values on the
six measured old and all six proper new rows: take the old
decoder output plus its proper-rows hull residual. For sizes
at most eight, true leaf padding produces the polynomial
\(S_{Xv}\in P_8\) as well. The twelve distinct site equalities
\(S_{Xv}=X S_v\) make this a polynomial identity, so \(S_v\)
in that smaller grade has degree at most seven. In particular a
true size-eight zero-baseline print has zero paid scalar moments
at \(X^j\) for \(1\le j\le6\), degree at most 13. If its old
origin value vanishes, its trace must be proportional to
\((X-1)J_6(X)\), as in the positive old construction.

## The original ninth-grade gates and exact failures

Use the original \(d=c^3(Ac^2-c^3/3)\) and
\(\rho_6=Ac^6-c^7/7\). Their leaf and unary operations show
\(A(cd)\) and \(A\rho_6\) are honest combinations of rooted
size-nine inputs with zero exact continuous baseline. Original
order fourteen pays their weighted \(X^j\) moments for
\(1\le j\le5\). At the first reverse origin the factor \(X^j\)
is zero, so even an unmatched true value there does not
contribute. The scalar degree is at most \(8+5=13\).
Their trace polynomials therefore obey
\(\int_0^1 X^j S_v=0\) for \(j=1,\ldots,5\).
At the physical old origin, \(X=1\) and both literal actions
are zero by its zero row. Thus all such size-nine traces lie in
\[
      (X-1)\langle J_5,J_6,XJ_6\rangle ,
\]
where \(J_k\) are monic shifted Jacobi polynomials for
\(X(1-X)\,dX\).
This uses only original comparisons, not the unearned
\(j=0\) origin replacement or order fifteen.

For each print fit these three required coefficients at the
actual old copies \(a,s,z\). The \(J_5\) pivot at \(a\) is
live; the remaining two-by-two solve is the same live matrix
as in the positive old construction. The following strict
intervals enclose **forced minus actual** values at the
original q copy, before using any thirteenth-row value:

| Held seed | \(A(cd)\) at q | \(A\rho_6\) at q |
| --- | --- | --- |
| 1 | \((-1.946,-1.945)\cdot10^{-8}\) | \((3.617,3.618)\cdot10^{-6}\) |
| 2 | \((-5.317,-5.316)\cdot10^{-8}\) | \((3.606,3.607)\cdot10^{-6}\) |

The exact replay separately verifies a nonzero mismatch at the
appended e row for each print, but that row is not needed for
the contradiction. The four **earlier** literal old values
cannot be changed by moving the appended row or by a new scalar
quadrature or tail. A change to the original old marks or the
fold topology is required. Neither all-zero-weight exceptions
nor an overlap are silently removed from a broader theorem;
all individual new weight patterns are allowed inside the
stated distinct off-site geometry.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
