# A fixed singly vertical diagonal determines the other opening ratio and fourth clock

**Rank theorem.** In either special phase \(x=1,2\), the original three common-point sextics \(H_0(g,V),H_1(g,V),H_2(g,V)\) defined below have at most one common root in any extension of any characteristic-zero field, for every fixed \(g\ne0\). If a root exists, it lies in \(\mathbb Q(g)\), and at least one of the three polynomials has a nonzero \(V\)-derivative there. This holds even if one of the sextics drops degree at \(g\), and it does not assume that \(g\) solves a projected diagonal polynomial.

**Original finite clock consequence.** Suppose the full original affine pencil has a simultaneous solution \((v,a)\), \(v\notin\{0,1,2\}\). Then both \(v\) and \(a\) are unique for this diagonal, selected orientation and phase, and \(a\in\mathbb Q(g)\). The choice at the other end is not an independent algebraic extension. There need not be a solution. The [existing written singly vertical reduction](../sdirk-eight-depth-nine-no-vertical-ends/README.md) identifies this \(v\) as the opposite normalized first shift and \(a\) as its local fourth clock. The [native exclusion of two vertical shifts](../sdirk-eight-nine-chain-simultaneous-vertical-native/README.md) is a separate theorem. This packet certifies the scalar rank and uniqueness, not a new native implication from ordinary order or a stage bound.

## Start with the common point, not three independent resultants

Use the vertical side as the input orientation. With \(x=1\) or \(2\), take the two columns \(N\phi_x,P_3\), where \(N=J-gI\), \(J\) is integration from zero, and \(P_3\) is the monic cubic on \(g,g(1+x),g(1+2x)\). Use the opposite rows \(N\phi_V,(Y-a)\phi_V\), in the opposite local coordinate \(Y=1-X\). In the ordinary-original orientation their three paid two-by-two matrices are the identity, clock and strict-hop reads \(B,K,T\). In the reversed orientation the same three gates hold: transpose and swap ends, and replace the clock read by \(B-K\); the mixed determinant is linear in that argument. The [original pencil](../sdirk-eight-depth-nine-no-vertical-ends/pencil.py) fixes the coefficients and the \(8!\) normalization. The independent replay instead starts from the unsimplified rooted words; it verifies the factor \(-g^9/8\) relating its three full physical determinants to those in the displayed normalization, including the sign of the opposite centered row.

Put \(E=(\det T,[s]\det(B+sT),[s]\det(K+sT))\). Each original gate is affine in the same fourth clock: \(E_i=S_i(g,V)a+I_i(g,V)\). Form the three pairwise determinants \(\Delta_{ij}=S_iI_j-S_jI_i\) in the order \(01,02,12\). The actual common finite point necessarily kills all three, including if their slopes vanish. In the original polynomial ring these determinants are exactly
\[
  \Delta_{ij}=k_x\,g^{2x+2}V^3(V-1)^2(V-2)\,H_\ell(g,V),
  \qquad (k_1,k_2)=(688128,462422016).
\]
At a genuine singly vertical point every displayed factor is nonzero: the diagonal is strict, the opposite shift is nonzero, and the other end is not simultaneously special. No coefficient of a sextic and no fourth-clock slope has been divided out. The three bidegrees in \((g,V)\) are \((16,6),(17,6),(16,6)\) in phase one and \((14,6),(15,6),(14,6)\) in phase two.

## Two minors suffice in each phase

Let \(M_x(g)\) be the \(12\)-by-\(10\) integer-polynomial matrix with row \(4i+j\) equal to the coefficients of \(V^jH_i\), for \(i=0,1,2\), \(j=0,1,2,3\); columns are the ascending powers \(V^0,\ldots,V^9\). All indices below are zero based. Remove only the integer content of each indicated determinant, fixing positive leading coefficient.

| Phase | Rows | Columns | Degree | Order at \(g=0\) |
|:--|:--|:--|--:|--:|
| 1 | 0,1,3,5,7,8,9,10,11 | 0,1,2,3,4,5,6,7,9 | 123 | 17 |
| 1 | 0,3,4,5,6,7,9,10,11 | 0,1,2,3,4,5,6,8,9 | 123 | 16 |
| 2 | 1,3,4,5,6,7,8,9,11 | 0,1,2,3,4,5,7,8,9 | 106 | 13 |
| 2 | 0,1,2,3,4,7,8,9,11 | 0,1,2,3,4,6,7,8,9 | 106 | 12 |

The exact monic gcd of the first pair is \(g^{16}\); that of the second is \(g^{12}\). In particular \(\operatorname{rank}M_x(g)\ge9\) for every \(g\ne0\). The [full four coefficient lists](minors.json) include signed contents and the underlying six sextics, rather than just the pivot values at a test point.

## Why uniqueness also protects the fourth-clock recovery

Write \(z(V)=(1,V,\ldots,V^9)^\mathsf{T}\). At a common root \(v\), \(M_x(g)z(v)=0\). Thus the kernel has dimension exactly one. Two distinct finite \(v\)'s would give independent vectors by the first two coordinates. Moreover the matrix is defined over \(\mathbb Q(g)\); a kernel generator can be chosen in this field. Its first coordinate is nonzero because \(z(v)\) has first coordinate one, so normalizing the generator recovers \(v\) in \(\mathbb Q(g)\).

If all three \(V\)-derivatives also vanished at the root, then the product rule applied to every \(V^jH_i\) would give \(M_x(g)z'(v)=0\). But the first two entries of \(z'(v)\) are \(0,1\), making it independent of \(z(v)\). Therefore this is not a common multiple root. This does not assert each individual sextic is squarefree.

Now suppose \(E_i(g,v,a)=0\) for the same finite \(a\). If all \(S_i(g,v)=0\), all \(I_i(g,v)\) must vanish as well. Then every product defining a \(\Delta_{ij}(g,V)\) contains two factors vanishing at \(v\). All three \(\Delta_{ij}(g,V)\) are divisible by \((V-v)^2\). The displayed common factor is a unit at \(v\), so all three \(H_\ell(g,V)\) would have zero derivative there, a contradiction. Thus for some original row \(S_i(g,v)\ne0\), and only now is the recovery \(a=-I_i(g,v)/S_i(g,v)\) justified.

## Independent exact checks

~~~sh
python3 -B certify.py | cmp - exact.txt
python3 -B direct.py | cmp - direct-exact.txt
~~~

The first script uses python-flint 0.9.0 and checks that every division in the fraction-free polynomial determinants is exact. The independent standard-library script rebuilds the three affine gates from the actual signed and ordinary words with integer-scaled backward integration. It then verifies the whole bivariate common-factor identities. For each selected minor it computes exact integer determinants by a subset expansion at more points than the **a priori** determinant degree bound (the sum of per-row maxima): 147 and 149 points in phase one; 131 and 129 in phase two. Finally it independently checks the diagonal orders, primitive contents, degrees and coprimality modulo both 101 and 1009. All residual polynomials preserve their full leading degrees at these primes, so a common nonconstant primitive rational factor could not disappear on reduction. The modular checks concern only these explicitly recovered univariate integer polynomials, not a hypothetical tableau or its coefficients.
