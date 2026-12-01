# An exact 20-stage order-eleven root of the three moving Jacobi gates

This completes a genuine real depth-four solution in the
[open \(F_8/R_5/S_8-1\) chart](../erk12-twenty-r5-moving-jacobi-depth-four/README.md).
It gives a **strict 20-stage tableau of exact ordinary order
eleven**, not twelve. Its numerical discovery is not used
as an equality certificate. A separate depth-five test
concerns this particular mesh and its remaining tail orders.

## Exact common root of the actual equations

Use \(Q=J_7+\alpha J_6+\beta J_5+\chi J_4\) for the three
moving parameters, and seven actual nonzero nodes
\(y_1<\cdots<y_7\), all in \((0,1)\), with the unpaired
reverse origin zero. Use the actual chronology
\[
          (y_4,y_7,y_3,y_1,y_2,y_5,y_6)
\]
after that origin. The two truthful old horizons are
\(\rho=y_5,\ r=y_2\). The old rough clocks in the
literal tableau are \(a=y_1,\ b=y_3\). The parameter
summary \((0.043093602608262,-0.005570457832168,
-0.001845200223938)\) is only orienting information.

The root certificate uses **ten unknowns**: the three
actual mesh parameters and the seven separate physical
nodes. The ten exact equations are \(Q(y_i)=0\), the
two original collinearity minors of the third recipient,
and the original fourth-recipient plane determinant.
These are imported from the frozen actual row reduction,
not renormalized or selected approximate equations.

The decimal strings in the center fixture are used as
exact rationals. Over the closed radius \(10^{-34}\)
box centered there, the checker evaluates interval
derivatives for all ten equations with explicit outward
rounding to a \(2^{-320}\) grid. It constructs a rational
approximate midpoint Jacobian inverse \(V\) and verifies
\[
 \sup_{\rm box}\|I-V DF\|_\infty<10^{-12},
   \qquad \|VF(\text{center})\|_\infty<10^{-55}.
\]
Consequently \(x\mapsto x-VF(x)\) is a strict contraction
mapping the whole box into itself. Since \(V DF\) is
invertible there by the norm bound, its unique fixed
point is the unique real common root in this box.

All seven node intervals are strictly disjoint and
interior, all original \(Q'\) values are separated,
and every physical cardinal mass, including at the
reverse origin, exceeds \(1/100\) throughout.
The original first cubic deficit, its first-probe value,
first donor coordinate, first-two donor minor and
three-donor determinant are all nonzero. The old frame
is genuinely strict at the guarded positive clocks; its
three-row cardinal divisor and later quadratic solve
are checked with their actual pivots in the literal replay.

## Paying the original rows, not merely the minors

The fixed cubic payment uses the actual
\(\sigma=Y(Y-\rho)(Y-r)\) and the true \(B_7\) carrier.
At the third receiver the first live component of \(D_1\)
solves the one free tap; the two exact collinearity minor
zeros prove the remaining two physical equations.
At the fourth receiver the first two components solve for
two taps, and the plane determinant proves the third
equality. At each later receiver the live full three-donor
determinant solves all three. The possible additional late
taps are fixed to zero for this literal sample.

Reassemble the first-probe tap using the original cubic
payment in each row, then divide by its actual mass to
obtain the strict causal scalar innovations. The exact
first-probe equations and those guarded solves give
all three right-hand sides in the actual \(B_6\) recipient
basis, hence by interpolation on all of \(B_6\).
The direct literal replay independently encloses the
uncompressed seven cubic and twenty separate/paired
\(B_6\) conditions, including the actual old
\(Y^4/4-D_R L c^3\), not just its quotient. The enclosure
radii are \(<10^{-18}\). These interval checks are
corroboration; **equality** follows from the exact
root and the exact causal linear solves.

The physical forward head is the exact rational
[Owren–Zennaro prefix](../erk-continuous-five-eight/prefix.json).
The two signed old banks have identical incoming rows;
the normalized negative/scalar columns bind algebraically
by the paid signed innovations. The zero reverse origin
folds with \(I_1D_F\). The replay verifies the original
26→20 strict physical row count, and separates every other
potential equal-clock pair by genuine literal entries.

## Actual ordinary-order check

Use the
[one-large-child source expansion](../erk12-twenty-one-real/README.md#exact-order-proof-and-the-coupled-conditions).
The first large source has size six for the fixed true
forward decoder. Through ordinary eleven only its paths
through depth four can matter, and the old quadratic
decoder pays shorter words automatically through their
nominal scalar induction. At depth three the actual cubic
carrier is annihilated by the true endpoint-zero
forward spaces. At depth four the clock prefixes and
nominal-zero cubic primitive words are exactly the two
separate tests in the proved old-word decomposition.
For a primitive with nonzero cubic nominal part, the only
additional length-three source is the unary size-seven
parent; their **combined** actual equation is the third
paid tap row. All later-ancestor sources in this range
have a shorter auto-paid path. Scalar quadrature and
polynomial Fubini are exact through eleven throughout.
Thus every rooted equality through order eleven holds
by the exact actual equations.

The original size-twelve tree with five leaves and a
size-six bush has the raw residual
\(b^{\mathsf T}[c^5\odot(Ac^5)]-1/72\) strictly between
\(-2.45\cdot10^{-6}\) and \(-2.43\cdot10^{-6}\), so the
literal tableau is **not** order twelve.

A separate independent leaf-graft outward audit evaluates
all **7,813** original rooted shapes on the actual 20-row
array. All **3,047** enclosures through eleven contain their
exact targets. At size twelve, **1,900** residual enclosures
are separated from zero; the other 2,866 are not classified
by those intervals. Containment is not used to infer
exact equality; that is the source proof above.

## Replay

    sha256sum -c MANIFEST.sha256
    python3 -B root_cert.py
    python3 -B literal.py
    python3 -B tree_audit.py

The root and literal certificates use exact standard-library
fractions. The optional independent tree audit uses
python-flint (checked with 0.9.0) for outward balls, and
first checks both exact endpoints of each supplied rational
coefficient enclosure.
