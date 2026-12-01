# A full real 20-stage order-13 polar-repeat tableau and fixed-data order-14 exclusion

Starting with the
[certified actual ninth reverse row](../dirk14-eight-old-two-active-copies-polar-repeat-nine/README.md),
this packet completes all twenty literal DIRK rows. With the
given scalar geometry and polar-repeat prefix, it has **exact
ordinary order 13** and a strict mixed order-14 failure, and
no reordering or low-compatible choice of the remaining
three rows in this fixed fold can reach order 14.
This does not improve the project's existing
[eighteen-stage order-13 construction](../dirk13-eighteen-repeated-pair-real/README.md)
or resolve the real twenty-stage order-14 search.

## Actual last three rows

There are exactly three unassigned scalar filler sites
after the fixed ninth. Keep the individual physical weights
and heights, including both old/new overlap shares and the
two independently live weights at the proper repeat.
The two shared columns are fixed by the real affine ratios,
so at each of these three new reverse rows solve six true
scalar powers and the two true marked actions on its
available off taps. The available off donor counts are
8, 9, 10, **including the two separate repeated coordinates**.
The rank is eight in every case, with explicit outward
nonzero minors, for every one of the six tail permutations.
Take the first certified ordered minor and set the free
taps to zero for the concrete witness. Its chosen reverse
tail uses the three remaining physical roots in increasing
order. This is a linear solve on the actual rows, with
no unproved high tests in the construction of this
ordinary-order-13 witness.

Undo the signed weighted reverse:
in reversed physical coordinates
\(N_{ij}=\rho \widehat A_{ji}w_j/w_i\), where
\(\widehat A\) uses normalized \(Y=X/\rho\).
Restore \(N\sigma=B^2\), \(\sigma=-(B^2)'(X)\),
by correcting the first forward raw late column; its
divisor is strictly nonzero. Finally in forward order
feed the genuine old decoder to the matrix by the
lower block \(JD-NED\). The replay uses precisely the
[pinned eight-old literal A,D](../dirk13-two-free-copy-eight-bank/README.md)
and guards every one of its denominators. No diagonal
conjugation is performed through a zero weight. There are
twenty real physical stages, with all entries above the
diagonal exactly zero and fifteen live physical weights,
at twelve distinct scalar sites.

The restore does not alter the low reads. For \(D_j\),
\(0\le j\le5\), its only possible change in the weighted
transpose is the correction dot \(wX^j\) at the last
reverse site. That dot is zero: \(D_j^\top\sigma=0\),
and scalar integration by parts gives exact
\(\sum w X^j B^2=\sum w X^{j+1}\sigma/(j+1)\).
Here the old active labels kill both polynomials and
the total degree is at most eleven. For the axes and
\(S,XS\) the same dot vanishes, because these read
targets already annihilate the appropriate \(B^2\)
and \(\sigma\) multiples (the true \(BP_6\) test for
\(S\) suffices). In particular \(H=D_2\) and its
actual transpose \(S\) stay fixed, not just their
group averages.

## Exact order thirteen, not interval inference

The old bank's established copy and decoder identities,
the pure small-stage induction and the literal restore
give pure stage profiles through size seven on the late
rows and the three old active rows. The residuals at
size seven span the evaluated \(BP_3\) for the chosen
regular old ratio. For the lower order target use
\[
 U_7=(BP_3)^\perp,\quad
 U_8=\langle e_a,e_b,SP_1\rangle,\quad
 U_9=\langle e_a,e_b,S\rangle,\quad
 U_{10}=\langle H\rangle .
\]
Each \(U_m\) annihilates the pure band \(BP_{m-4}\).
Multiplication by \(X\) pads each \(U_m\) into \(U_{m-1}\)
(using \(S\perp BP_6\)). The actual transpose \(N^\top\)
does the same by the true two overlap columns and true
actions on \(S,XS\). Specifically the inputs at grade
eight use the two axes, \(S,XS\); their outputs are axes
plus \(SP_2\), which annihilates \(BP_3\). At grade nine
only axes and \(S\) act, with outputs axes plus \(SP_1\).
At grade ten only \(H\) acts, giving \(S\).
No condition on \(N^\top(X^2S)\) is needed.

For the short rooted induction, a tree of stage size
at most ten but above the pure band either has all pure
inputs (size at most six), or has a unique heavy child
of size \(t\ge7\). In the all-pure case the stage
product differs from its decoder only by a polynomial
in \(BP_{m-4}\), since they agree on all old active
copies. In the heavy case its other siblings have pure
product a constant times \(c^k\). In the nonpure case,
its residual equals \(c^kN Z(\Phi_t)\) plus a polynomial
in \(BP_{m-4}\), from the degree-five old decoder,
its primitive, and agreement of literal evaluation and
integration on every active copy. Since \(m=t+k+1\),
the \(k\) clock pads and one transpose step prove the
pairing with \(U_m\) by induction. The true \(D_2,D_3,D_4,D_5\)
belong to \(U_{10},U_9,U_8,U_7\), respectively; true
\(D_0,D_1\) are zero.

For ordinary order through 13, any heavy child of size
\(t\ge7\) has sibling budget \(k\le5\). Expand the
pure sibling factor \(c^k\) into \(X^j\).
The old-copy identities, scalar primitive comparison
and the just-proved \(D_j\) tests give
\[
 \sum b\,X^j A\Phi_t
       =\frac1{j+1}\sum b\,X^{j+1}\Phi_t .
\]
The integration comparison for the decoder term is
exactly within degree 13. Expanding \(X^{j+1}\) on the
right gives rooted readouts formed by adding leaves
to the root of the heavy child; all their children
have size **strictly less than \(t\)**. Induction on the
largest child size (within all orders at most 13)
therefore proves agreement with the continuous
primitive and hence ordinary order at least 13.
All-small inputs use only the original scalar moments.
The independent physical tree census reads every
one of the 20,299 ordinary rooted conditions through
13 with finite outward enclosures. It does not supply
the equalities in place of this exact argument.

For the concrete completed tableau the first omitted
size has a strict defect. Take a root with six leaf
children and one seven-node bush child; its density
is \(14\cdot7=98\). The original matrix, actual row sums
and actual weights give the normalized error
\[
       1.8\cdot10^{-6}
       <98\,b^\top[c^6\odot A(c^6)]-1
       <2.0\cdot10^{-6}.
\]
This proves exact order 13.

## Separate fixed-data obstruction at order fourteen

For any order-fourteen continuation of the same fixed
ninth data in this fold, actual \(D_6\) must annihilate
\(Z_7=BP_3\). Indeed the rooted readout of every size-seven
child against \(X^6\) after one application of \(A\) is
equivalent, at order fourteen by expanding in leaves,
to the primitive comparison against \(X^7/7\).
The old-copy decoder terms cancel by signed scalar
exactness, leaving precisely \(D_6^\top Z(\Phi_7)=0\).
This is a **necessary** condition, not an optional
high-target assignment to the last rows.

For a given tail order, let \(x_\ell,x_p\) be its
last and penultimate reverse labels. Test the polynomials
\[
 P(X)=B(X)(X-x_\ell)(X-x_p),\qquad XP(X).
\]
Both are in \(BP_3\) and annihilate both adjustable
late rows. They also ignore the raw restoration change
to the last reverse coordinate. Therefore their true
\(D_6\) values depend only on the first ten reverse
rows: the first nine are fixed, and the tenth is unique
by its eight-by-eight low pivot. In normalized scale
the tested sum differs only by the common nonzero
factor \(\rho^7\). The replay establishes a strict
nonzero masked \(D_6\) pairing for each of the six tail
orders. This excludes every completion at these
**fixed** literal scalar and head data, regardless
of its last-row and penultimate-row free coefficients.
It does not exclude a moving polar law, a new old bank,
another pattern of overlap, or an unrestricted order-14
twenty-stage method.

## Replay

Requires SymPy and python-flint.
From this directory run python3 -B replay.py, compare
with expected.txt, and use sha256sum -c SHA256SUMS.
All interval tree reads, high strict defects and tested
causal pivots explicitly require finite values.
