# Real DIRK13 research: eight old rows, nine new rows, zero grade-six bridge

Two literal ordinary 17-stage real algebraic tableaux attain **exact order 11**.
The second passes 3,902 of the 4,766 conditions of grade 12. Neither establishes
a new bound for the real order-13 minimum (still 17–18); in particular no
order is inferred from a partial pass count. This is a different allocation
from the nine-old-plus-eight obstruction.

## Physical forward construction

Take the first eight rows of the Boole bank in
`../dirk13-seventeen-one-exception-bridge/boole-old.json`, at scale one.
Its old exact-copy ports are 0, a=1, and b=3/2. Set B=X(X-a)(X-b),
F=B², sigma=F'. The nine-old degree-five decoder's discarded ninth
column is the polynomial sigma/sigma(2). Recover its scalar value by
the unique eight-input functional L that evaluates degrees 0 through
5 at 2, and kills the old cubic defect h=A c²-c³/3 and c h.
The eight-input decoder is then D=D9[:,:8]+D9[:,8] L. Its evaluation
and integration at each retained copy are still literal physical rows:
both F and sigma vanish there. On true elementary inputs of size 6 its
only missing mode is sigma, whereas it is exact through size 5. This is
not an eight-row order-six dense decoder.

Use ten scalar sites: 0 and the following nine new clocks, in forward order:
1/4, (1-v)/2, (1-u)/2, 1/3, 2/3, (1+u)/2, (1+v)/2, 3/4, 1.
Here u,v are positive, with u<v and u²,v² the two roots of
z²-6z/7+37/429. Cardinal quadrature is exact in degrees 0 through
13, checked in the real degree-eight field. In the JSON literals,
elements are ascending rational coefficients in theta=u+2v, the
unique real root in (2,21/10) of the included irreducible polynomial.
Only old origin and these nine new rows have nonzero weights.

Write E for evaluation at the nine new clocks and J for integration from 0.
For an arbitrary physical column z the full new rows are

    (A z)_new = E J(D z_old) + N (z_new - E(D z_old)).

Require the lower-triangular block N to satisfy N sigma=F at new sites.
This cancels precisely the discarded Hermite mode when integrating all
size-six elementary inputs. All nine new rows and the three genuine old
copies consequently have the exact elementary profiles through size seven,
independently verified in `low-replay.py`. At size seven the difference
Z(z)=z_new−E D z_old spans *all* evaluations of B times degree ≤3.
The full tableau is lower triangular. Its first diagonal entry is zero
but its second is 1/8; it is neither explicit nor SDIRK.

## Reverse construction and low-order repair

On only the nine new sites let y=1−x and Wj=w y^j. Let Dp be the
nodal polynomial of the eight proper new clocks. Fix G_terminal=0,
G_i=kappa/(B_i Dp'(x_i)) on the other eight, with
G_7=w_7 y_7³/6 at the last proper site (zero-based new indexing).
Thus G kills B times every polynomial of degree ≤6. Enforce

    Nᵀ W0=W1,    Nᵀ W1=W2/2,    Nᵀ W2=W3/3+G.

Three taps (own row, last proper and terminal) suffice before imposing
N sigma=F. The residual F−N sigma kills W0,W1,W2, by exact integration
by parts and G sigma=0. Add that vector *only to the first forward column*,
divided by sigma(x0). Each JSON records this exact intermediate correction
column; the later nullspace repairs legitimately modify it.

For each j=1,...,5 and l≥j+3 through 8, put nodes S={j,j+1,j+2,l}.
In column j put Delta_ij=1/(w_i product_(h in S, h≠i)(y_i−y_h))
at i in S, and compensate the same rows of column 0 by
−sigma_j/sigma_0 times that column. These 15 variations form a basis of
all causal changes preserving the three adjoints and N sigma: the
zero-moment vectors in each column j≥1 have the indicated divided-
difference basis, columns j≥6 have no freedom, and the first column is
forced. These statements use only distinct clocks and the displayed
nonzero divisors.

Write J3=NᵀW3−W4/4, H=NᵀG, J4=NᵀW4−W5/5. The first literal enforces
J3,H perpendicular to T=(B,xB,x³B), where T and sigma span B P3.
For the second literal additionally enforce seven of eight higher
linear tests: J3,H perpendicular to x⁴B; J4 perpendicular to T;
Nᵀ(yG) perpendicular to the first two vectors of T. At scale one the
fourteen-test system has rank 13, augmented rank 14.

These are actual rooted necessary tests, not just flags. For an elementary
z of size m define the full live defect
L_j(Az)−L_(j+1)(z)/(j+1), L_j(z)=sum b(1-c)^j z.
It is (NᵀWj−W_(j+1)/(j+1)) dot Z(z), since J(D z_old) and D z_old
obey the exact scalar quadrature integration-by-parts identity, including
the true old origin. At order p this vanishes if m+j+1≤p, by expanding
the scalar polynomial and using the corresponding rooted grafts.
Z(Az)=N Z(z)+E[J(D z_old)−D(A_old z_old)], whose correction is in
B P3 by the physical copy identities. The analogous difference for
Z((1-c)Az) is in B P4 after extracting (1−x)N Z(z). Thus H on grade
7/8 and Nᵀ(yG) on grade 7 are genuine nested defects. The star c⁷ is
pure even at the old copies and contributes a degree-seven polynomial
of leading coefficient one to Z, extending B P3 to B P4. J4 sigma=0
and (NᵀyG) sigma=0 follow from N sigma=F, scalar integration by parts,
and G annihilating B P6. Fourteen tests do not suffice for order 12:
in particular also necessary are NᵀJ3,NᵀH perpendicular to B P3.

## All 40,320 chronological permutations, fixed clocks and unit scale

The obstruction to the fourteen simultaneous tests persists for *every*
permutation of the eight proper new clocks, with the terminal last and
the normalized G recomputed each time. The matrix rank is always at most
13 in characteristic zero: there are two independent invisible rank-one
directions among the 15 variations. The first uses input (−sigma_1/sigma_0,
1,0,...) and an output vector on rows 1 through 8 killing the seven
functionals W0,W1,W2,W3,W4,G,yG. The other uses input supported on the
first six sites that annihilates B P4 (the fifth divided difference,
divided pointwise by B), and output the third divided difference on the
last four sites divided by w. Its nonzero input in column 5 proves
independence. It annihilates sigma since sigma/B is quadratic.
`chronology.py` separately checks coefficient/augmented ranks (13,14)
for each permutation at the good prime 1019 with theta mapped to 929.
All localized denominators divide units at this specialization; a nonzero
augmented 14-minor there is nonzero in the real number field. This is
not an inference that an unknown real coefficient has a finite reduction.
The theorem is restricted to this scalar quadrature, old scale, family
of physical rows, and specified cubic G and adjoints.

## Literal verification

With Python 3, python-flint and SymPy (`chronology.py` additionally uses
NumPy), in this folder:

    python -B branch.py            # writes actual17.json and replays through 13
    python -B next.py              # writes repaired17.json and replays through 13
    python -B literal-replay.py actual17.json
    python -B literal-replay.py repaired17.json
    python -B low-replay.py actual17.json
    python -B chronology.py

The two literal replays use different complete rooted catalogs: integer
partitions with multisets of equal-size children versus recursive
minimum-child forests with an independent tree factorial. Both agree:
all 3,047 trees through grade 11 pass. At grades 12,13 the first
tableau passes 2,215, 3,982; the repaired one passes 3,902, 3,982.
`replay.txt` and `repair.txt` give the first normalized actual failure
as a nonzero degree-≤7 rational polynomial in theta. The first failure
of the baseline is c⁴ A(c⁶); the repaired literal pays that specific test.
