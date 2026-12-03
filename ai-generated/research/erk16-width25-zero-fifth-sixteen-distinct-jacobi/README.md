# In the distinct-sixteen zero-fifth chart the seed line has a fixed Jacobi numerator

Consider an original strict explicit width-25 tableau of ordinary rooted
order sixteen over a field with \(16!\ne0\). Let \(F_j\) denote the
pure spaces at rooted grade \(j\) (size minus one). Assume pure ranks
\((f_5,f_6,f_7,f_8)=(5,6,8,10)\), actual zero fifth fit, and **sixteen
distinct numerical labels** of the reflected seed
\(d=2A^{\mathsf T}(yb)-y^2b\), with \(y=1-c\).
Then all sixteen seed sites are physical singletons.
On those sites the true rank-one \(F_7\) seed profile has a fixed
Jacobi numerator over an affine denominator. The terminal weight
is \(1/72\), the last five physical seed rows are stages 20–24,
and the penultimate seed label obeys the polynomial condition
in Section 4. This is a structural statement, not an exclusion
of the distinct-sixteen chart or of the separately treated
fifteen-label counts.

## 1. The original physical count and three weighted polynomials

The [full-eighth census](../erk16-width25-full-eighth-lower-middle-census/README.md)
and the
[zero-fit seventh/eighth structure](../erk16-width25-single-step-zero-fit-seven-seeds/README.md)
give the eight original literal blind axes with \(b=d=0\), the
true terminal \(t\) with \(y_t=d_t=0\), \(b_t\ne0\), and
\(A^{\mathsf T}b=yb\). They also give
\(F_8=\mathcal H+\operatorname{span}(w,Cw)\), with
\(w\in F_7\) spanning the nonzero actual seed read of \(F_7\).
It is pure, thus zero at the original origin, and has zero
terminal read. The sixteen labels already require sixteen
physical seed sites. Eight distinct blind sites and the terminal
exhaust width 25, so there is exactly one physical seed row per
label, and the actual origin is a seed with \(y=1\).
No additional live or silent nonseed row is discarded.

Let \(S(Y)=\prod_{i\ \rm seed}(Y-y_i)\). On sixteen distinct
labels, a weighted vector with zero moments of exponents
\(0,\ldots,r-1\) is \(P(y_i)/S'(y_i)\) at each site
with \(\deg P\le15-r\). Indeed the displayed polynomials
give a subspace of the right dimension by Vandermonde
independence, using the zero leading coefficient of
Lagrange interpolation through degree fourteen.
The backward and ordinary actual moments give
\[
 d_i=\frac{D(y_i)}{S'(y_i)},\qquad
 d_i w_i=\frac{Q(y_i)}{S'(y_i)},\qquad
 b_i w_i=\frac{P(y_i)}{S'(y_i)},\qquad
 \deg D\le1,\quad \deg Q\le8,\quad \deg P\le6 .               \tag{1}
\]
For the first two use the original fourteen powers \(dY^k\),
\(0\le k\le13\), on constants and the seven powers
\(0\le k\le6\) on the actual grade-seven \(w\).
For the third, the ordinary \(bY^k w\) tests through \(k=8\)
cost \(7+8+1=16\). Neither the blind sites nor the terminal
contribute there. All \(D(y_i)\ne0\) since the sites are actual
seed sites. Also \(Q\not\equiv0\), because the actual seed
read of \(w\) is nonzero. Formula (1) is on the original
singleton sites, without shear normalization.

## 2. The numerator and the fixed last mass

The original origin is one of these sites, so \(Q(1)=0\).
For every polynomial \(g\) of degree at most six,
ordinary quadrature on \(YQ(Y)g(Y)\), degree at most fifteen,
and the zero \(b w\) moments give
\[
   \int_0^1 YQ(Y)g(Y)\,dY
      =\sum_{i\ \rm seed} b_i y_i D(y_i) w_i g(y_i)=0 .
\]
The nonseed terminal contributes zero due to \(Y\). Thus
\(Q/(1-Y)\) is orthogonal through degree six for weight
\(Y(1-Y)\); it is a nonzero multiple of the monic beta
Jacobi polynomial \(J_7\). In particular
\[
                           Q(Y)\ \propto\ (1-Y)J_7(Y)
                              \quad\text{and}\quad \deg Q=8. \tag{2}
\]
The uniqueness uses the nondegenerate seven-by-seven
beta Gram in degrees zero through six, with no positivity
hypothesis. The exact companion replay checks that Gram,
the eight-by-eight \(Y\)-weighted Gram below, and the rational
Rodrigues polynomial. The determinants' numerators and
denominators, and all denominators used to define or
integrate \(J_7\), have prime factors at most sixteen. The same
identities and nondegeneracy hold in any paid field.

The ordinary degree-eight moment of \(Q\) at the seed sites
vanishes as \(\sum b_iD(y_i)w_i=0\), and blind masses
are zero. Thus \(b_t Q(0)=\int_0^1 Q(Y)\,dY\).
For the monic Rodrigues normalization
\(J_7(0)=-1/1430\), a paid unit, and
\(\int_0^1 (1-Y)J_7(Y)\,dY=J_7(0)/72\).
Hence the original terminal weight is exactly \(1/72\).
The arithmetic identities transfer here simply by units,
not by reduction of a tableau.

## 3. The ordinary square removes the affine pole from the weighted numerator

If \(D\) is nonconstant, write its unique root as \(\xi\).
It is not a seed label. If \(Q(\xi)=0\) then
\(w_i=(Q/D)(y_i)\) on all seed sites with a polynomial
\(Q/D\) of degree at most seven. Exact quadrature
with \(Y(Q/D)(Y)g(Y)\) and the \(b w\) moments now give
orthogonality of \(Q/D\) for weight \(Y\) against all \(g\)
of degree at most seven, since \(1+7+7=15\).
The paid nondegenerate eight-by-eight Cauchy Gram
forces \(Q/D=0\), a contradiction. Thus \(Q(\xi)\ne0\).

The genuine square \(w\odot w\) has grade fourteen,
so its ordinary \(b\) moment is zero. By (1),
\[
             \sum_{i\ \rm seed}
             \frac{P(y_i)Q(y_i)}{D(y_i)S'(y_i)}=0 .
\]
Divide \(PQ\) by \(D\). The quotient has degree at most
thirteen and vanishes under the Lagrange leading-coefficient
sum. The remainder is \(P(\xi)Q(\xi)\), and
\[
             \sum_i\frac{1}{D(y_i)S'(y_i)}
                            =-\frac{1}{D'(\xi)S(\xi)}\ne0
\]
by the literal partial fractions of \(1/S\) away from
its roots. Hence \(P(\xi)=0\).
If \(D\) is constant, use instead the ordinary
\(b(Yw^2)\) test of grade fifteen. Now \(Y P Q/D\)
has degree at most fifteen and the Lagrange sum kills its
degree-fifteen coefficient. Since \(Q\) has degree eight,
this gives \(\deg P\le5\).
In both cases
\[
                P=D R,\qquad \deg R\le5,\qquad
                b_iQ(y_i)=\frac{D(y_i)^2R(y_i)}{S'(y_i)}.      \tag{3}
\]
For any seed site with \(Q(y_i)=0\), (3) implies \(R(y_i)=0\).
Thus either \(R=0\) and all effective ordinary weights
are supported on the nine nominal Lobatto labels, or
\(R\ne0\) and at most five actual seed labels can be roots
of \(Q\), including the original origin. This is a support
dichotomy; it does not assert that either case is realizable.

## 4. The actual last-five seed suffix

The full-eighth census gives the original \(E_9\) annihilator
\(dK[Y]_{\le4}(y)\). For any blind axis \(e_g\in F_8\),
\(Ae_g\in F_9\subset E_9\). Thus
\[
                        \sum_{i>g}d_i y_i^k A_{i,g}=0
                                     \quad (0\le k\le4).
\]
If \(g\) has at most five later seed sites, their labels are
all distinct, so these five Vandermonde probes force every
later seed tap on that column to vanish. The equation
\((A^{\mathsf T}b)_g=y_gb_g=0\) then kills its terminal tap,
since the terminal weight is nonzero and other blind
weights are zero. Delete together every blind site with
at most five later seeds. No retained row can see any
of their columns: an earlier retained row by strictness,
a later retained row by these deductions.
Such a nonempty crop would violate the
[established nonzero-ring floor of 25](../erk16-arbitrary-ring-floor25/README.md).
So the last five seeds and terminal are exactly physical
stages 20–25.

Let \(\eta=y_{24}\) be the penultimate seed label.
Only the zero-reflected terminal is later, so
\(d_{24}=-\eta^2b_{24}\ne0\), which earns
\(\eta\ne0\) and \(b_{24}\ne0\).
Comparing (1) and (3) at this actual stage gives
\[
                         Q(\eta)+\eta^2 D(\eta)R(\eta)=0 .
\]
This follows without dividing by \(Q(\eta)\),
so it includes a Jacobi root at this physical position.
The polynomial on the left has degree at most eight,
nonzero constant term \(Q(0)\), and a root at the
original origin label one by (2)–(3).
This is a further necessary suffix condition only.

Run the exact scalar unit replay with Python and python-flint:

    python3 replay.py
