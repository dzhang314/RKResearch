# Exact exclusion of the zero-third rank-two forward-midpoint contact system

This excludes the last zero placement in the **rank-two** part of the
scaled \(F_8/R_4/S_8\) chart of the
[placement packet](../erk12-f8-r4-s8-forward-midpoint-origin-placement).
The true forward horizon is \(d=1/2\), off the scalar mesh, the true
\(H\subset B_5^d\) has dimension three, the usual actual higher
forward spans and old four-row RK3 decoder are present, and the
only row identifications are the four literal reverse pair folds.
The real eight-label quadrature is distinct, live and exact
through degree eleven. Scalar weights and exterior nodes may have
either sign. Both signs of \(k=\sqrt3\) are treated. In particular
this does not close the cubic rank-one branch or arbitrary
20-stage explicit tableaux; the real ERK12 bound is unchanged.

The placement result and its matched nonsterility prerequisite
already force physical origin second or third. Origin second is
excluded there. If it is third, the original three necessary
equations are \(F=G_1=G_2=0\) in \((\ell,h)\), where
\(h=\rho/(1+\ell)\), from the original moment block and actual
cardinal ratios at the first, second and fourth scalar receivers.
The physical guards are unchanged: \(\ell\ne0,-1,1,-1/2\);
\(\ell+1-\nu\ne0\) and \((\nu-1)\ell-1\ne0\),
\(\nu=2k/3\); the original two ratio polynomials are live;
\(h\ne0\); the four fixed physical sites and the three remaining
sites are nonzero, distinct and off \(1,1/2\); the quadrature
weights and the signed moment determinant \(\Delta\) are
nonzero. The algebra below needs only \(\ell\ne0,-1\) after
imposing the independently derived necessary equations. It does
not divide by \(\Delta\) again or rely on positivity.

## Independent necessary Jacobi/cardinal minor

Let \(J_j\) be monic orthogonal polynomials for
\(\int_0^1 Y f(Y)g(Y)\,dY\). The degree-seven monic nonzero-node
factor \(Q_*\) is orthogonal to degrees 0 through 3 by true
degree-eleven quadrature, so it is in
\(\langle J_4,J_5,J_6,J_7\rangle\), with coefficient one on
\(J_7\). All four original fixed nodes \(y_\rho,y_\ell,y_t,y_w\)
give homogeneous evaluation rows for these four coefficients.
Independently form the second-kind polynomials
\[
 W_j(y)=\int_0^1 Y\frac{J_j(Y)-J_j(y)}{Y-y}\,dY .
\]
Since \(Q_*(y)=0\) at a fixed node,
\(W_{Q_*}(y)=\lambda_y Q'(y)\), with \(Q=YQ_*\), by the
degree-seven exact cardinal rule. Define the linear row at
\(y\) by \(L(y)_j=(1-y)(1/2-y) W_j(y)\).
The two true barycentric ratio equations give two more
homogeneous rows on the four coefficients:
\[
 \begin{split}
 &(1+\ell)^3 L(y_\ell)-(2\ell+1)L(y_t),\\
 &3(4+k)(1+\ell)^3[13\ell^2+(23+4k)\ell+13]L(y_\ell)
   -52(2\ell+1)(5\ell^2+12\ell+5)L(y_w).
 \end{split}
\]
Therefore the actual matrix has nonzero kernel. Use just the
minor \(J\) from the \(y_\rho,y_\ell,y_t\) evaluation rows and
the **first** contact row. This is a different equation from
using a moment-block Cramer numerator, and is necessary even
without assuming that particular Cramer denominator is live.
The script constructs each \(J_j\) by integrating monomials and
independently checks its defining rational orthogonalities.

## Bounded characteristic-zero elimination

Clear rational denominators of \(F,G_1,G_2,J\) into
\(\mathbb Z[k]/(k^2-3)[\ell,h]\), and cancel any common integer
coefficient divisor only. Let their integer versions be
\(f,g_1,g_2,j\). Reconstruct the three signed polynomial
resultants \(\operatorname{Res}_h(f,g_1)\),
\(\operatorname{Res}_h(f,g_2)\), and
\(\operatorname{Res}_h(f,j)\).
Using \(a+b k\) for every coefficient, define
\(\|P\|=\sum(|a|+2|b|)\) over all coefficient slots.
This is submultiplicative, since \(k^2=3<4\). Every row's
sum of entry norms in the \(h\)-Sylvester matrix is at most
the norm of its input polynomial. Expanding the determinant
and allowing all independent entry selections rather than just
permutations bounds the norm of each resultant by
\[
             B=\|f\|^{\deg_h g}\|g\|^{\deg_h f}.
\]
Thus each of its two signed integer parts at every power of
\(\ell\) is bounded by \(B\), and the \(\ell\)-degree is at most
\(\deg_h g\,\deg_\ell f+\deg_h f\,\deg_\ell g\).
The generator uses these literal, proved bounds, not stabilizing
modular values or guessed interpolation lengths.

For every selected rational split prime \(p\), compute the
resultants at both roots of \(k^2=3\), disallowing any prime
where an input \(h\)-degree dropped in either embedding. The
fixed-size Sylvester computation then commutes with reduction.
The sum and difference recover the two integer coefficient
parts modulo \(p\), using \(2\) and \(2k\) invertible. The CRT
uses distinct primes and reconstructs in the symmetric interval
only when the product is **strictly larger than \(2B\)**.
The logs record the bit lengths and exact floor of the ratio
to \(2B\), plus two fresh split primes checked at both embeddings.
If an actual real specialization lowers an input \(h\)-degree,
a finite common \(h\) still annihilates the fixed-size
Sylvester determinant (the vector of powers of \(h\) is in its
nullspace). No physical leading-coefficient or infinity guard
on \(h\) is added.

After exact division by all powers of the forbidden
\(\ell,\ell+1\), the projected degrees are \(144,192,160\).
The first and the sum of the second and third are a
degree-preserving coprime pair over \(\mathbb F_{1000000007}\)
at both embeddings \(k=82062379,917937628\).
Their fixed-degree resultant in \(\ell\) is consequently nonzero
modulo that prime, hence is nonzero over characteristic zero.
These exact polynomials cannot have a common complex, and hence
cannot have a common real, root. This is a characteristic-zero
argument; modular absence of physical tableaux by itself would
not prove it.

## Separate residue-fibre audit

For reproducibility, the scout using just \(F,G_1,G_2\) had a
large projection overlap not explained solely by collisions.
At \(k=82062379\), four noncollision factors have degrees
\(4,6,25,25\). At the conjugate embedding the degrees are
\(2,2,3,3,15,15,20\).
Over the finite field of **each** factor, the actual common
\(h\)-gcd of the three original equations is linear, divides
the actual \(\Delta\), and does not divide the independent
Jacobi/cardinal minor. These are fibre checks, not inferences
from multiplicity and not used as characteristic-zero
exclusion by themselves.

## Replay

Python 3, SymPy and python-flint. The original exact
sibling nodal generator is pinned by SHA-256. No large polynomial
or factorization data is stored. Runtime is seconds to about a
minute on ordinary hardware, with a single process.

~~~sh
set -o pipefail
PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python3 fibres.py | cmp - fibres.log
PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python3 eliminate.py | cmp - eliminate.log
sha256sum -c MANIFEST.sha256
~~~
