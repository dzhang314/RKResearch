# The full degree-twelve signed-origin Jacobi family

The original one-parameter pencil paid scalar moments through degree
thirteen, one more than needed for ordinary RK order thirteen.
Here is the entire two-parameter family with the required order
and fixed origin weight, on its **guarded real nine-site locus**.
This is scalar only, not a new DIRK tableau.

Let J_n=P_n^(1,1)(2X−1), and retain the normalized L(0)=1 from the
earlier packets. Use

    Q = J_7 + alpha J_6
            + (23/9−7 alpha/8+19 gamma/6) J_5 + gamma J_4.

The nine weighted clocks are 0,1 and the seven real, distinct
roots of Q, none at 0 or 1. The exact spell-out of the endpoint
guards and weights is

    Q(0)=−70/3+49 alpha/4−14 gamma,
    Q(1)=70/3+7 alpha/4+24 gamma,
    b_origin=1/49,
    b_terminal=(10+13 gamma)/(21 Q(1)).

To see the family is exhaustive with this normalization, the
degree-nine nodal polynomial X(1−X)Q must annihilate P_3 under
integration for the degree-twelve exactness. In the J-basis this
means the degree-seven Q belongs to span(J_4,J_5,J_6,J_7).
Normalize the J_7 coefficient to 1 and use the origin cardinal
formula ∫(1−X)Q=Q(0)/49; its linear relation gives exactly
the stated J_5 coefficient. Conversely division by the
nodal polynomial gives exactness through degree twelve.

The exact rational moments are

    ∫ X(1−X)Q X^k = 0 for k=0,1,2,3,
    ∫ X(1−X)Q X^4 = gamma/2772.

The normalized leading coefficient of Q is 11440. Divide X^13
by the monic-sign nodal polynomial X(X−1)Q. Its quotient has
leading coefficient 1/11440 in degree four; all lower quotient
moments vanish. Thus at these cardinal weights

    sum b_i c_i^13 − 1/14 = gamma/31711680.

So gamma=0 recovers the surplus degree-thirteen exactness; gamma≠0,
if a causal order-13 tableau can be completed, gives a checked
order-14 ordinary bush failure. No existence of such a completion
is claimed.

## Live-terminal restriction and the same Jacobi gate

The exact polynomial identity is

    Q−Q(0)L = X [(80/21) J_6+(13 gamma/3) J_5].

Use the normalized coefficient basis (J_6,J_5). The rows for L
and the square-bracketed polynomial are

    (4/49,−1/14),          (80/21,13 gamma/3),

whose determinant is 4(10+13 gamma)/147. For the normalized
second gate there is also the nonzero divisor Q(0). Hence the
two reverse cubic fits remain the independent J_6,J_5 fits
whenever the terminal weight is live. At gamma=−10/13 the
two rows are proportional, and indeed Q=(Q(0)+140X/3)L; this
is precisely where b_terminal=0 as long as Q(1)≠0. This value
is excluded **only** when a live terminal is required. If roots
coalesce or hit 0 or 1, the present distinct-cardinal model is
not asserted.

For a genuine real pocket use the closed rectangle
alpha in [3.999,4.001], gamma in [−0.001,0.001]. Exact corner
signs for the affine coefficient evaluations leave every one
of the seven rational root brackets of README.md intact.
Degree exhausts them, so they are simple and distinct; Q(0),
Q(1) and b_terminal are nonzero throughout. As previously,
the nonzero terminal b U and eight-site barycentric
identity make every other nonorigin b and U nonzero. This
supplies two actual scalar parameters without an unproved
all-parameter real-root claim.

Run `python3 -B jacobi_gamma.py` with SymPy.
