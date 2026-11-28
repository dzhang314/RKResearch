# Uniform 3-adic tests for moving origin-root outer cubics

This is an exact criterion on the cubic carrying \(g,h,R\)
in the [moving split-\(q\) origin-root chart](../erk10-fifteen-moving-outer/README.md).
It makes **no assumption that either rational anchor is an \(S\)-unit**.
It does not cover the other affine-cofactor branch or general ERK10.

Let \(\mathbf m\) be the one-dimensional signed minor vector
of the actual \(3\times4\) outer moment matrix. Its homogeneous
binary cubic must split if \(g,h,R\) are rational. In particular
the discriminant must be a nonzero square in \(\mathbb Q_3\).
Scaling the coefficient vector changes the discriminant by
a fourth power. A rational square has even 3-adic valuation and,
after removing that power of 3, residue 1 modulo 3.

## Complete fixed-c exclusions, even with rational poles in f

The table gives the exact stable pair
\((v_3(\operatorname{Disc}),\, \mathrm{unit}\bmod 3)\) of the
four disjoint 3-adic \(f\) charts, after a common integer
coefficient normalization of \(\mathbf m(c,f)\).

| \(c\) | \(f\equiv0\) | \(f\equiv1\) | \(f\equiv2\) | \(f\) has a pole |
|---|---|---|---|---|
| \(2\) | (3,2) | (3,1) | (3,2) | (4,2) |
| \(3/11\) | (8,2) | (4,2) | (4,2) | (4,2) |
| \(11/2\) | (4,2) | (5,2) | (3,1) | (4,2) |
| \(5/16\) | (3,2) | (3,1) | (3,2) | (4,2) |
| \(7/11\) | (3,2) | (3,1) | (3,2) | (4,2) |

In each cell the first nonzero constant of the discriminant
after translating the chart has valuation \(v\), and every
nonconstant term has valuation strictly larger than \(v\).
The table therefore applies to the full 3-adic cylinders.
For the pole column put \(f=1/u\), \(u\in3\mathbb Z_3\), and
reverse the quadratic coefficient vectors in \(f\) first;
no lost leading coefficient is treated as a finite root.
Every cell is impossible for a square. In particular this
closes the previously open \(c=2\) outer slice for **every**
rational \(f\), and closes four nonunit anchor choices.

## Bivariate 3-adic sieve without a bound on rational height

The common cleared minor vector has bidegree \((8,2)\).
Its binary-cubic discriminant has bidegree \((32,8)\) and
integer content \(108\). Dividing by \(36\) preserves its
square class. The discriminant can be homogenized to these
even degrees, so taking either reciprocal chart does not
change the square test. The replay begins with all \(16\)
pairs of projective residue charts, including poles in either
parameter. It bisects no rational height: it partitions the
3-adic parameters by their residues. It refines up to depth
four on each coordinate, using binomial shifts of the exact
integer polynomials modulo \(3^{20}\). A box is excluded
only when either the square class is constant and impossible
or the actual normalized binary cubic is constant modulo 3
and nonsplit. Missing leading terms are legitimate roots
at infinity. Every unstable box, lost scale and repeated
root not ruled out by a square-class test is retained.

Under these rules, any 3-integral \(c\) that could still admit
a split outer cubic, uniformly over **all** projective \(f\),
has residue modulo \(81\) in
\[
 \{0,4,7,13,25,27,31,34,40,52,54,58,61,67,70,79\}.
\]
In particular no \(c\equiv2\pmod 3\) survives. This finite
valuation statement is rigorous but not a global rational
nonexistence result. There are genuine local split boxes
with poles: at \(1/c\equiv3\pmod9,\ f\equiv0\pmod9\) the
primitive binary cubic reduces, up to scale, to coefficients
\((0,1,1,0)\). Its three distinct projective roots lift over
\(\mathbb Q_3\). This assertion concerns the outer cubic,
not the complete physical tableau.

## Replay

    python3 -B fixed3.py ../erk10-fifteen-moving-outer | diff -u fixed3-exact.txt -
    python3 -B bivar3.py ../erk10-fifteen-moving-outer | diff -u bivar3-exact.txt -

The replays are exact integer/rational computation. They
check the stated valuation cuts, not native tree-order or
unrestricted existence.
