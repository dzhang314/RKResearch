# A balanced late origin gives a literal 20-stage DIRK of exact order eleven

This is a **real width-20 ordinary DIRK of exact order eleven**.
All 3,047 original rooted checks through eleven pass in exact algebraic
arithmetic. The order-twelve test
`96 bᵀ[c³ ⊙ A(c⁷)] = 1` fails strictly. The same tableau has scalar
precision thirteen and satisfies every rooted condition through fourteen
whose root children have size at most seven. It is not an order-fourteen
upper bound.

The seven old rows and degree-four decoder come from the
[two proper repeats fixture](../dirk14-seven-old-two-proper-repeats-p4/README.md).
This packet does not use the distinct-site two-helper order-ten tableau
as an executable prerequisite.

## A new scalar chronology

Use the centered variable \(U=2c-1\). Besides \(c=0,1\) take the ten sites
\(U=\pm\sqrt{r_j}\), where the five squared radii, in forward proper-pair
order, are
\[
    \frac19,\quad \frac57,\quad \frac1{100},\quad \frac{49}{100},
    \quad \frac{478979}{845000}.
\]
The two negative/positive members of each pair are used in that order.
Let \(M(Y)=(Y-1)\prod_{j=1}^4(Y-r_j)\) and
\(I(Y^j)=1/(2j+1)\). The fifth squared radius is \(I(YM)/I(M)\).
The denominator, simple real separation, nonzero cardinal integrals,
and all fourteen literal moments are checked. The symmetric degree-12
hull is orthogonal to \(1,c\), so the cardinal rule on the twelve
distinct sites integrates degree thirteen. Split the origin cardinal
weight equally between the old origin and the new **last forward** row
of clock \(c=0\). The old terminal weight stays at \(c=1\). After the
old bank, the two first forward rows have clocks \(1/5,2/5\) and zero
output weights; next come the ten proper sites and then the new origin.
There are thirteen physically nonzero output weights.

Let \(X=1-c\), \(B_2=X(X-1)\), \(z=B_2\) times the hull of the first
four proper forward sites, and \(p\) the hull of the other six
in \(X\). The first two squared radii satisfy
\(r_1r_2-(r_1+r_2)/5+3/35=0\), so \(\int z=0\).
Reflection gives \(\int (J_X p)z=(\int p)(\int z)/2=0\).
This contact is not automatic in the distinct-site geometry:
triangularity makes \(Nz\) supported on those six sites and the late
origin. Once the raw adjoints for degrees zero through six annihilate
\(z\), \(b_*p(1)(Nz)_*=\int (J_Xp)z\). The localized first adjoint and
its next shell require that left-hand side to vanish.

## Literal fold, with no division by a helper weight

Write \(\mathcal D\) for the old decoder and \(J_c f=\int_0^c f\).
For any old and late physical input, define the new rows by
\[
 (Av)_L=E J_c\mathcal D(v_o)+N(v_L-E\mathcal D(v_o)).
\]
The three size-six restore modes equal the space
\(B_2 P_3\cap\ker\int_0^1\), a statement in polynomial coefficient
space (not just on the old sample nodes). The helper rows of \(N\)
are zero. For active rows impose the exact three primitive restores.
The first three late clocks have an invertible evaluation matrix for
the three modes. The baseline uses these three donors and, after the
first active row, the self coefficient \(X_i\).
The actual raw adjoint notation is
\[
 D_j=N^\top(wX^j)-wX^{j+1}/(j+1),
\]
where \(w\) is the physical late mass vector. The baseline satisfies
\(D_0=0\). The replay also checks that lifting each \(D_j\) for
\(0\le j\le6\) through the full residual map is exactly the full
original 20-column adjoint defect.

For each later donor \(\ell\) (outside the first three clocks), let
\(e_\ell\) be its coordinate unit compensated in the first three
positions to kill the three restores. Use all 45 chronological moves
\(\Delta N_i=\mu_{i\ell}e_\ell/w_i\),
\(\Delta N_\ell=-\mu_{i\ell}e_\ell/w_\ell\) for \(i>\ell\).
Both divided weights are live. This preserves all literal restores and
\(D_0\), and the coefficient of \(\mu_{i\ell}\) in \(D_j z\) is
\((X_i^j-X_\ell^j)e_\ell z\).

## The high intersection is exact and nonpolar

Place \(D_1=d=(w_*/2)e_*\) at the last physical origin, and put
\(h=N^\top d\). Impose all \(D_1,\ldots,D_6\) on the actual size-seven
residual space \(B_2P_4+\langle e_{\rm helper,1},e_{\rm helper,2}\rangle\).
Also place \(h\) on the analogous shallow size-eight space
\(B_2P_5+\langle e_{\rm helper,1},e_{\rm helper,2}\rangle\).
These requirements have equal coefficient and augmented ranks 33.
At the first proper reverse clock \(y\), the undivided two chronological
equations for \(D_0=0,D_1|_y=0\) give
\[
 h_y=-w_y y^2/[4(1-y)],\qquad
 (D_2)_y=w_y y^2(y-3)/6.
\]
Set \(\lambda=2(3-y)(1-y)/3\) and impose the linear identity
\(D_2=\lambda h+(4/3-\lambda)d\). The exact field rank is now 37
and the actual image of \(h\) has dimension two. This identity kills
the independent \(D_2\) action once the \(h\) action is paid.
Also \(Xd=d\), so the otherwise independent mixed \(Xd\) action
reduces to an already-paid \(h\) test.

After fixing all of \(h\), the homogeneous rank is 39. For its remaining
action \(N^\top h\) on size-seven residuals, the four equations have
affine coefficients in the two \(h\) ratios selected by the replay,
and a quadratic right side. The 2-by-2 coefficient pivot has degree
two. All excess 3-by-3 coefficient minors vanish as polynomial
identities. The two augmented minors have the whole pivot as their
common factor up to a nonzero constant; their residuals are independent
affine equations. At their exact intersection the pivot is nonzero
and the **original undivided** system has coefficient/augmented ranks
41/41. The new origin has nonzero proper incoming taps, and is not
inserted as a zero-weight or literal duplicate row.

The generators of the shallow spaces through sizes seven, eight and
nine replay with ranks 7, 8 and 9. For a unary or clock-padded heavy
child, the late residual is the corresponding clock multiple of
\(Nz\), modulo a polynomial divisible by \(B_2\) and helper
coordinates. The exact tests consequently give \(D_1\perp Z_9\)
and \(D_2\perp Z_8\). These high placements are checked again on all
actual physical profiles; no closure claim rests on a computed rank
alone.

## Independent original checks

The arithmetic rebuilds the entire lower triangular matrix in
\(\mathbb Q(\sqrt{15},\sqrt{5/7},\sqrt{478979/845000})\), enumerates all
ordinary rooted trees through eleven, and directly evaluates their
original elementary weights. The strict order-twelve witness is the
root with three leaves and one size-eight bush child.

All weighted child primitives through child size six are pure
monomials. For the claimed order-fourteen family, at most one child
can have size seven: two would already require total size at least
fifteen. The 48 original size-seven child profiles, each with all
seven admissible scalar padding exponents, give 336 original
mixed read checks; the source evaluates every one on the literal
matrix. The other sibling primitives are pure monomials and the
remaining ordinary condition is the degree-thirteen scalar rule.

Run with Python, SymPy and python-flint:

    python3 -B replay.py | diff -u expected.txt -
    sha256sum -c SHA256SUMS
