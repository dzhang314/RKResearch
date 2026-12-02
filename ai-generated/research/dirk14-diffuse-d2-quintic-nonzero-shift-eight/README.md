# Exact signed scalar plus eight actual zero-self rows with nonzero quintic shift

This is a genuine alternative positive prefix: **eight literal reverse rows**,
fourteen all-live signed scalar sites in the eight-old plus twelve-new budget,
and the original moving old restore geometry. The true eighth self is zero,
with an independent incoming direction beyond the scalar \(P_6\) columns.
There are no repeated clocks or zero weights in the late block.
This does not give a ninth, both future forward restores, an actual
ordinary order-fourteen tableau, or a new width bound.

The
[nonzero-shift scalar kernel](../dirk14-diffuse-d2-quintic-nonzero-shift-scalar/README.md)
fixes \(z,\eta,X_*,X_b\) and all six residual proper scalar roots,
including the true old orientation. Its six illustrative head choices
are not used. The true dimensionless chronology here is
\[
             0,\ 1,\ 1/2,\ u,\ 3/5,\ -6/5,\ -12/25,\ t,
   \qquad     t=(1-z)/(2z+1).
\]
The new \(u\) and a true third-row height ratio \(g\) are solved together:
\(u\in(-.64618,-.64617)\), \(g\in(4.16658,4.16660)\).
All original scalar weights are recomputed on these different labels.
This is distinct from the
[origin-jet eighth](../dirk14-diffuse-d2-reciprocal-quintic-scalar-eight/README.md):
the first six reciprocal cofactor sites follow the monic nonzero-shift
denominator, and the eighth has the true zero-self continuation.

## Bind the scalar and marked original actions in chronological order

Write \(\Phi\) for the first six proper hull and use the exact prescribed
Laurent jet from the
[nonzero-shift gate](../dirk14-diffuse-d2-quintic-nonzero-shift-gate/README.md).
The monic quintic \(M\) is obtained by applying the six fixed inverse
Laurent coefficients to \(\Phi\). This fixes the actual dimensionless
cofactor \(c_i=Y_i/M(Y_i)\) on the first six proper, and \(c_0=0\).
At the eighth use \(c_*=t/(M(t)-\lambda\Phi(t))\), with \(\lambda\)
exactly as in the gate, and actual self zero. No division uses the
origin. The physical true cofactor differs from this dimensionless
one by a single common live factor; its numerator is rescaled
inversely, not fitted to a new target.

Use \(a_{ij}=\mathcal M_{ij}b_j/(\eta b_i)\) and scalar
\(a(Y^j)=J(Y^j)+cP_j\), \(P_0=P_1=0\).
The \(G\) numerator \(P_2\) is affine, fitted to the actual first
proper height \(1/6\) and actual second proper height
\(g(1/2)^3/6\). The actual leading two marked inputs \(P_3,H_n\)
are in \(P_2P_1\) and are determined from their first two proper
true outputs; \(H=\mathcal M G/\eta-G/2\).
The fourth chronological scalar square determines its literal row.
The first remaining equation is that this row's actual \(G\)
action agrees with its honest \(H+G/2\), with no slack tap.
The second is that the actual \(YG\) incoming numerator's
quartic coefficient vanish.

At each of the fifth and sixth chronological rows, first fit
\(P_j\) through its earlier proper literal scalar outputs
(\(j=4,5\), respectively). There is one leading coefficient left.
The scalar interpolant \(f\) of the actual \(G/b\) values on the
current available donors has live leading coefficient \([Y^j]f\).
The exact identity
\[
         a(G/b)=Jf+c\sum_k [Y^k]f\,P_k
\]
sets that one leading coefficient of \(P_j\) to pay the actual
new \(G\) read. The fifth and sixth pivots are respectively in
\((1.98,2.00),(1.17,1.20)\); no approximate inverse is used as
a presumed exact row. The seventh \(P_6\) through five proper
outputs has its top coefficient determined by the complete
Laurent grade gate, not by an invented seventh \(G\) tap.

In detail, the five coordinates \(E=1,Y,\ldots,Y^4\) of the
earlier quotient carry the linear fifth coefficient \(T\).
The independent symbolic check here verifies
\(T_k=\alpha\ell_k\) for \(k\le3,\ \alpha=(2z+1)/(6z)\).
For \(k=4\), compute \(T_4\) by the same exact formal expansion.
Thus choosing \([Y^5]P_6=T_4-\alpha\ell_4\) makes the normalized
original image of every \(q\in P_3\) have degree at most four.
In particular the actual \(G\) image differs from \(H_n+P_2/2\)
by a polynomial of degree at most four. Agreement at the first two
proper rows and the literal fifth and sixth gives four zeros.
The solved fourth gives the fifth distinct zero. Therefore the
seventh \(G\) read follows by exact polynomial uniqueness; it
is not a third unproved early residual.

## Same real point and literal eighth

The two original low residuals have an outward contraction on
a true radius-\(10^{-49}\) box in \((u,g)\),
uniformly over the certified scalar \(z\) interval. The checker
uses fixed rational decimal centers and fixed invertible rational
preconditioning matrix, derivative enclosure on the entire box,
infinity row-sum bound \(<10^{-22}\), and center inclusion.
Thus for the exact scalar root the two low equations hold at the
same exact real point. Degree-four image equality plus the exact
regular zero-self gate proves all four literal eighth image
comparisons. The \(P_6\) scalar equation system at the eighth is
the square on the seven *earlier* distinct donors, with its actual
self zero. The exact nonzero difference at the eighth between
its cofactor and the previous seven scalar interpolation values
certifies an additional physical input pivot.

The genuine \(G,YG,H,D_3\) input numerators span only
\(P_2P_1\), while their actual images have the claimed grade bounds.
The true image of \(YG\) has numerator \(S\), with
\(|S(-P_2(0)/[Y]P_2)|>.006\), giving the independent fourth
grade-nine direction beyond \(P_2,YP_2,Y^2P_2\).
All four polynomial numerator incoming actions have output
degree at most four. The raw replay binds individually live
signed weights and checks 56 literal scalar comparisons, the
actual \(G,H\) relation and eight graded input families.
The exact identities above establish equality; Arb comparisons
corroborate them independently.

For the moved head, all fourteen scalar sites have pairwise
gap \(>.020\). All signed cardinal weights are live, the
fourteen ordinary scalar moments are exact, and the size-fifteen
scalar defect is strictly nonzero. The same old 72/200 and
future restore-divisor checks are replayed by the pinned scalar
kernel dependency. This does not posit future forward actions or
a completed order-fourteen tableau.

Requires Python 3, SymPy and python-flint, with the stated module
and predecessor pins.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B identities.py | diff -u exact_expected.txt -
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
