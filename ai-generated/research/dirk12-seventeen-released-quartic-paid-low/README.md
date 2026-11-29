# Releasing an affine quartic gives paid low blocks at width 17, not order 12

AI-generated mathematical research against RKResearch main
`b765e7b046ad2b1891bec8cbe5bcfab2c13597e8`. Let
`S = Z[1/12!]`; “paid” means a reduced rational lies in S.

**What is new.** In the usual weighted reverse formulation, relaxing just
the pointwise quartic profile changes the answer to the low-block problem:
there are 24 explicit, fully paid, triangular low blocks on a single
12-distinct-site mesh at physical width 17. There are four distinct affine
quartic profiles and six chronologies for each. Their top six affine
conditions have rank 5 and augmented rank 6 over Q, so **none is an
order-12 witness by this interface**. For one chronology we satisfy four of
the six top equations over S; five is impossible over S for any choice of
that block's low-preserving taps. We fold this representative to a physical
tableau and check every rooted tree through grade 12: it is of **exact
order 11 on every nonzero S-algebra**. No order-12 stage bound moves.

## Released equations

The twelve scalar sites are
`0, 1/6, 1/4, 1/3, 3/8, 4/9, 1/2, 2/3, 3/4, 5/6, 1, 2`.
Scalar weights integrate powers 0 to 11. The terminal is 1. The three
copied clocks are `1/6,1/4,1/3`, supplied by the nine-row Boole old
bank at scale `1/6`. There are 11 reverse rows; the origin carries a
separate scalar weight. Write `x` for their abscissae, `y=1-x`,
`W_j=w y^j` pointwise, and `K` for their lower triangular tap matrix.
We impose

    K W0 = W1                 K W1 = W2/2
    K W2 = W3/3 + G           K W3 = W4/4 + J
    K G  = H                 J = (u+v y)G,    H=(s+t y)G.

Here `sum x^i G=0` for `i=1,...,8`, hence `J,H` annihilate powers
1 to 7. The older branch has `J=(3/2)yG`, `H=yG/2`;
here every example still has `H=yG/2`, but J need not equal the older
choice. Indeed the representative has `(u,v)=(425/648,73/162)`.
The other three multipliers are listed in `portfolio.txt`. Exactly one
unordered mesh gap is a nonunit: `2-3/8=13/8`. The companion one-gap
obstruction for the *older fixed profile* therefore does not transfer.

**Discovery equation (not needed to trust the witnesses).** If the first
two proper reverse ordinates are a and b, let r be the second normalized
cubic `G_b/w_b`. The first is `a^3/6`. For a nonzero live chart the
second row's renormalized predecessor and self taps are

    t0 = (r-b^3/6)/(a(a-b)),    d=b/2-t0*a/b.
    J_b/w_b = t0*a^3+d*b^3-b^4/4,  H_b/w_b=t0*a^3/6+d*r.

The first quartic multipliers are `3a/2` and `a/2`; when r is nonzero,
interpolating the multipliers affinely to the second row fixes each across
the mesh. The vector G on the ten proper sites, with zero terminal and
origin, consists of a linear polynomial in x times
`1/(x prod_{z != x}(x-z))`, the product taken over the other proper
sites. Its first two values determine that polynomial. Solving the next
three moment rows and imposing `KG=H` gives a polynomial of degree at
most three in r after clearing r. This analytic search is not asserted
exhaustive here: the accompanying portfolio is positive data.

## The top obstruction and a scalar test for tuning clocks

Set `P(x)=x(x-1/6)(x-1/4)(x-1/3)` and `F_k=x^kP(x)` for k=0,1,2.
The six projected residuals alternate

    E_(2k)   = <F_k, K W4 - W5/5>,
    E_(2k+1) = <F_k, K(xG)>.

The same pair suffices to read `KJ` and `KH` once `KG` is fixed,
since both profiles are in the span of G and xG. We do not claim a
general sufficiency/equivalence theorem: the literal is also tested
against the original tree conditions.

For the first chronology the reverse clocks are
`1,3/8,4/9,2,1/2,2/3,3/4,5/6,1/3,1/4,1/6`. The last three, being
copies, vanish in every F. The first five rows have no low-null directions;
the next three rows have respectively 1,2,3. Only two top reads occur per
row, so the top variation rank is at most `1+2+2=5`. Rational reduction
shows it is exactly 5. This bound holds for any such rank profile, not
necessarily this data. The abstract shortcut is from the earlier [top-line analysis](../dirk12-boole-twelve-scalar-one-release/TOP-LINE.md); the new results here are the explicit certificates and sharp four-of-six payment for the released profile. One structural construction of the dual is to take
the two quadratic dual moment polynomials proportional to
`(x-x_7)(x-x_8)` (one-based indexing). Their scalar ratio cancels the one
read direction at row 6. Thus a new mesh with these row ranks and top rank
5 need only pass *one scalar rational compatibility condition*, before
integrality checks.

In this literal the dual is fixed by its final coordinate 1:

    c = (-589875/21251072, 5/8, 747175/10625536,
         -19/12, -117975/2656384, 1).
    <c,E> = 1186309/7931920121856 != 0.

If only residual j survived, it would be `<c,E>/c_j`. After reduction
the prime-to-12! parts of these six denominators are respectively
`13,20753,247,394307,13,20753`; none is 1. All genuine E are necessarily
in S for a paid block. Thus even five vanishing residuals are impossible
over S, though any five are compatible separately over Q. Four are attained:
`E_0=E_1=E_3=E_4=0`. The exact other two are in `interface.txt`.

## Full physical replay

`fold.py` decodes the scaled Boole bank, constructs 20 literal rows,
verifies the three copy equalities before folding them, and removes them
to give 17 rows. `tableau17.json` is the resulting physical A,b,c. Its
common denominator `115862216497596232131958485811200000` divides
`(12!)^7`. The first two diagonal entries are 0 and 1/48 (ordinary
DIRK, not SDIRK or explicit).

Two different integer-arithmetic rooted-tree algorithms agree exactly:
3,047/3,047 equations through order 11; 3,086/4,766 at order 12. The
first enumerates canonical multisets recursively and uses one common
denominator. The other enumerates partitions by child sizes and clears
A and b denominators separately. For a rooted tree t the defect printed
is `gamma(t) * b.Phi(t) - 1`. Two explicit order-12 tree defects have
reduced numerators `n0=73693400406650707` and
`n1=20860666459781823469`, with
`6850416097404210947*n0 - 24200111601969112*n1 = 1`. Both
denominators are paid. Thus no nonzero S-algebra, including those with
zero divisors, can rescue all order-12 equations of this literal. This
is not a restriction on any other literal.

## Replay

Python 3.10+ standard library; Lean file uses stock `import Init`.
Run from this directory:

    python3 -B interface.py
    python3 -B portfolio.py
    python3 -B fold.py reverse17.json /tmp/released-quartic-rebuilt.json
    cmp tableau17.json /tmp/released-quartic-rebuilt.json
    python3 -B verify-graft.py tableau17.json
    python3 -B verify-partitions.py tableau17.json
    lean ReleasedQuarticArithmetic.lean
    sha256sum -c SHA256SUMS

The Lean file certifies the concrete denominator bound, both fixture
denominator payments, the numerator Bézout identity in Z, non-common
vanishing over an arbitrary nonzero commutative ring, and six concrete
unpaid denominator parts; it is *not* a Lean formalization of the complete
tree enumeration. `lean-four-releases.txt` records runs on 4.34.1, 4.35.0,
4.36.0 and 4.37.0-rc1.
