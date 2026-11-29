# The 9049 unramified construction at every exponent

Let $p=9049$ and $D=\mathrm{D360}$. With its leading coefficient
inverted in $\mathbb Z_p$, set
$$
 \mathcal O=\mathbb Z_p[Z]/(D),\qquad
 R_e=\mathcal O/p^e\mathcal O
       =(\mathbb Z/p^e)[Z]/(D).
$$
For all $e\ge1$, all **twelve** choices of the ordered old cubic roots
and Radau orientation give 13-stage ordinary DIRK tableaux of exact
order eleven over $R_e$, and over **any nonzero commutative
$R_e$-algebra**. The tuples lift to $\mathcal O$ itself. A ring merely
having characteristic $p^e$ need not admit a unital $R_e$ map. In
particular this does not supply an order-eleven tableau over
$\mathbb F_{9049}$.

**Exact place, not a finite extrapolation.** The primitive polynomial
$D$ has unit leader and irreducible, separable degree-360 reduction at
$p$. Thus $\mathcal O$ is the integer ring of the unramified degree-360
local field, with residue field $\mathbb F_{p^{360}}$; the base field
$K=\mathbb Q[Z]/(D)$ embeds by sending $z$ to its canonical class.
Running the existing cofactor construction in the **entire** residue
field gives the exact branch seed for $a,p_0,r,s,\tau$; the chosen
minor denominators are units and the triangular derivatives are
nonzero. [audit_cofactor.py](audit_cofactor.py) repeats the Frobenius
irreducibility test, recomputes those cofactor data and compares the
regenerated seed byte for byte with the published seed.

The ordinary cubic has three distinct simple roots in this same
residue field, and the Radau quadratic has two. Hensel lifts the
roots inside $\mathcal O$. The known $S_3\times C_2$ group over $K$
of the candidate clock field $L$ realizes all six ordered choices and
both orientations in its local embeddings. At each such choice the
original reconstruction runs over the residue field and all its
explicit divisions have unit input; hence the square formulas really
build entries in $\mathcal O$. The [characteristic-zero proof](../dirk11-thirteen-k3-short-flag/REAL-ORDER11.md)
therefore gives every rooted equality over $\mathcal O$ by injectivity,
and then over every $R_e$ by reduction. The local Newton lifts in
the [old finite receipt](../dirk11-thirteen-k3-unramified-9049/)
agree by simple-root uniqueness at each stage.

**Exact order in all twelve cases.** The unit second diagonal has
residue norm 4960 in $\mathbb F_p$. The twelve norm residues of the
order-twelve tall defect are
$$
 5975,\ 6109,\ 713,\ 7339,\ 1295,\ 5943,\quad
 484,\ 2251,\ 5772,\ 1213,\ 3128,\ 888 .
$$
The two orientations run inside each lexicographically ordered
permutation. [audit_local.mjs](audit_local.mjs) checks simple
splitting and runs the guarded square solves, then computes
$12!\,\mathbf b^{\mathsf T}A^{11}\mathbf1-1$ for each tuple over
the residue field. It uses **only exponent one**, and compares the
resultant norms directly with the earlier first-digit literals'
receipts. A nonzero residue norm means the defect is a unit already
in $\mathcal O$. It stays a unit after reduction and after every
unital map to a nonzero target. No amount of higher-precision
vanishing substitutes for the exact order-eleven proof.

Replay (Python with SymPy/python-flint 0.9.0, and Node.js):

    python3 -B audit_cofactor.py
    node audit_local.mjs

The [cofactor](cofactor.txt) and [twelve residue norm](residue.txt)
receipts reproduce without computing a new lift exponent.
