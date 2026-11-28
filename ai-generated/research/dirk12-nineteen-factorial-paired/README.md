# An exact 19-stage DIRK12 over the factorial localization

This literal ordinary diagonally implicit Runge–Kutta tableau
has exact order twelve over every nonzero commutative ring
inverting \(12!\). It is a single tableau, not a choice of
local score branches. Its common coefficient denominator is
\(16907942895782400000\), which divides \((12!)^5\) but not
\((12!)^4\). The diagonal is genuinely implicit and not shared:
\(A_{00}=0\) and \(A_{11}=1/60\) with zero-based indexing.
The previous single-tableau factorial-only upper was 20.

## A paired scalar quadrature

The seven signed nontrap clocks are
\[
 C=\{1/18,1/6,1/4,1/3,1/2,2/3,5/6\}.
\]
Their already-paid signed cubic offset \(\boldsymbol\Delta\)
has eight exact moments. Add fixed head clocks \(17/18,3/4\),
the missing reflections of two clocks in \(C\). Together with
0 and 1 this gives an eleven-node symmetric base, not a
symmetric seven-node remainder. The two more heads
\(-1/6,7/6\) are a reflected pair. On the six fixed squared
nodes \((1-2x)^2\), construct the unique six-moment weights
for moments \(1/(2j+1)\), \(0\le j\le5\). Prescribing the
literal terminal score \(\theta=3/440\) requires an added
pair mass \(33/140000\) at the squared node \(16/9\).
Subtract its cardinal reads from the fixed six masses.
This exactly pays all twelve scalar moments despite the
unpaid endpoint gaps of the unreduced mesh.

In the reverse order \(17/18,-1/6,7/6,3/4\), the four head
scores are
\[
 (11160261/96800000,\ 33/280000,\ 33/280000,\ 118784/721875).
\]
The first three and \(\theta\) are units. Only the fourth
has an unpaid factor, a single 29. All gaps within the
five physical donor positions consisting of the terminal
and four heads are units.

## The one unpaid top direction is absorbed exactly

Write \(x\) for the clocks in reverse order, \(y=1-x\),
\(\mathbf W_j=\mathbf w\odot\mathbf y^j\), and
\(\mathbf G=\mathbf W_3/6+\boldsymbol\Delta\). The literal
lower-triangular reverse operator \(\mathit K\) first uses
four actual trapezoids. For later rows start with diagonal
\(y_i/4\) and solve the first four power actions with the
terminal and the three unit head donors. This pays
\[
 K\mathbf W_0=\mathbf W_1,\quad K\mathbf W_1=\mathbf W_2/2,\quad
 K\mathbf W_2=\mathbf W_3/3+\mathbf G,\quad
 K\mathbf W_3=\mathbf W_4/4+(3/2)\mathbf y\odot\mathbf G,\quad
 K\boldsymbol\Delta=\mathbf y\odot\boldsymbol\Delta/4 .
\]
The first two nontraps are \(g=1/6,k=1/4\), both having unit
offsets. The next is \(d=1/18\). Corrections to either
nontrap coefficients or to the fourth head can preserve the
four power inputs by a literal compensated read on the first
four unit donors. Three such row directions have
\((\mathbf W_4,\mathbf x\odot\boldsymbol\Delta)\) responses:
\[
 (\alpha,0)=(-464/151875,0),\qquad(\beta,1)=(94661/540,1),
 \qquad(\lambda,0)=(-1571967/6160000,0).
\]
The first two directions are available starting at the second
nontrap \(k\); the third starts at \(d\).
The unpaid part of \(\alpha\) is 29, but \(\lambda\)
is \(23\bmod29\). A two-term integer Bézout after clearing
only paid denominators gives a pure unit \(\mathbf W_4\)
response on all rows at or after \(d\).

The three whole copies use \(r=1/3,z=1/2,u=2/3\).
The corrected actual old residual polynomials through the
size-seven band satisfy \(f(0)=f(z)=0\) and
\(f(u)=-2f(r)\), and their span has dimension four.
Evaluations at \(k,d,5/6,r\) split this band over the
localization via a five-site decoder for \(f/[X(X-z)]\).
At \(k\) the required remaining correction along \(\alpha\)
is already divisible by \(\alpha\); the constructor checks
that whole ideal exactly. The later three corrections use
the pure unit response. Thus both top pairings with
\(K\mathbf W_4-\mathbf W_5/5\) and
\(K(\mathbf x\odot\mathbf G)\) hold on the entire actual
old residual band.

## Literal stage count and exact order

The standalone constructor verifies the actual ten-row old
bank's low elementary differentials, six genuine size-six
ports, and size-seven band. The Jacobi injection is the
actual difference of old row \(r\) and its integrated decoder;
its silent child orders are checked. Reverse transposition
and the corrected forward cross block give 22 raw rows.
Their first three suffix rows differ from old rows \(7,8,9\)
only by exact multiples of copy-coordinate differences.
Hence three literal redirects fold to 19 actual lower-
triangular rows, without filling a later column.

An independent scaled-integer replay verifies **all 7,813**
rooted conditions through order twelve for the literal
folded tableau. The normalized next bush and tall defects
are respectively
\[
 496733/139676866560,\qquad
 -3749711712530761561452796931/50812751001600.
\]
Their numerator gcd is 1, so they cannot both vanish in a
nonzero commutative ring inverting the paid denominators.
The smaller mixed size-thirteen tree obtained by adding
a size-ten bush child to the root of the size-three bush
has normalized defect \(-485825/27935373312\). Together
with the next bush it gives the integer check
\(-208128\cdot496733-212801\cdot(-485825)=1\).
The upper bound is therefore exact-order and applies over
all such rings, without a field or ordering assumption.

This packet freezes the reproducible exact mathematical and
arithmetic result. It does not itself claim a native Lean
theorem for the new literal tableau.

## Reproduce the literal and the two exact checks

From this directory, run:

1. **python3 -B construct.py** to regenerate the two checked-in JSON literals.
2. **python3 -B verify.py tableau19.json** for the exact recursive-tree audit.
3. **python3 -B independent_partition.py tableau19.json** for a separate
   catalog using integer partitions and multisets of child trees.

The two catalogs check the same 7,813 equalities by exact integer
arithmetic. The corresponding transcripts are included. To preserve
the checked-in files during regeneration, run the constructor by its
absolute path from an empty temporary directory and compare both JSON files.
