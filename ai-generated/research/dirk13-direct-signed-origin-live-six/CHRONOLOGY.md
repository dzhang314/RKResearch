# The tilted signed flag requires an interleaved weighted tail

This is an all-geometry exclusion **inside the direct signed flag
defined in TILT.md**, not a new unrestricted DIRK13 lower bound.
It applies whenever, in reverse physical chronology after the
terminal, at least five proper weighted stages appear before the
first ghost (with the dirty and origin rows already fixed at the
beginning of the forward bank). In particular freeing the
parameters of the ten-rows-then-seven-weights arrangement cannot
solve that arrangement. This is stronger than the frozen
[120-triple audit](TAIL.md). The positive low bank remains valid.

Assume all flag births and causal action conditions hold, with
nine live distinct weighted clocks and seven live distinct ghost
clocks, separated as in TILT.md. Use y=1−c, W_j=b y^j.
Write g for the candidate reverse cubic profile, killing the
scalar P_9, nonzero at every ghost, g_dirty=g_terminal=0.
The true reverse cubic is sigma g with sigma≠0. The two prior
adjoints are exactly AᵀW_0=W_1 and AᵀW_1=W_2/2, as in ADJOINT.md.

## Seven full reverse rows, without a scalar-power-ten guard

For j=3,4, the pure part of AᵀW_j−W_(j+1)/(j+1) initially
lies in span(b P_(j+1)(c), g P_(j−2)(c), e_origin) by the
high action requirement. Its ordinary scalar moments vanish
through degree 11−j by integration by parts and the literal
primitive births. The g P_(j−2) part already kills those powers.
The remaining weighted polynomial and origin coordinate vanish
by the real scalar x-weighted Gram test used in ADJOINT.md.
Thus these two adjoints are respectively in g P_1 and g P_2
after subtracting the leading primitive.

In the same way Aᵀg and Aᵀ(yg) lie in g P_2: the two output
rows annihilate D_8, their scalar moments on A c^k vanish
through k=7, and g P_2 kills P_7. The same Gram test removes
b P_5 and e_origin. To sharpen the first to an affine, use
the **genuine available vector** c^4 h in D_8. Its weighted
projection is zero, and its g and cg moments vanish by the
seven-site leading coefficient. The action A D_8⊂D_9 gives

    (Aᵀg) · (c^4 h) = 0.

The constant and linear g terms pair to zero, while the
quadratic term pairs with g·(c^6 h), which is the nonzero
leading coefficient of the monic degree-six polynomial on
the seven distinct ghost clocks (equal to one for the
normalization in TILT.md). Thus Aᵀg∈g P_1. In particular
this does **not** need g·c^10≠0.

For the last two rows define the full dimension-twelve cut

    E = P_6(c) + D_6.

The pure D_6 has dimension five; the degree-six scalar
space is independent modulo it by exact square quadrature
and b U⊥P_6. The four-dimensional g P_3 annihilates E
by the scalar P_9 moments and the four tilted V moments.
The weighted-only vector bU also annihilates E:
bU·P_6=0, and bU·V=b·U²=0.
It is independent of g P_3, since no nonzero cubic can
vanish at all seven distinct live g ghost sites. Consequently

    Ann(E) = g P_3 ⊕ span(bU).

Both D_5^rev=AᵀW_5−W_6/6 and Aᵀ(y²g) annihilate E.
For D_5^rev, use A D_6⊂D_7, the W_5 moment there, and W_6 on
D_6. On scalar P_6 the same degree-twelve integration by
parts applies. For Aᵀ(y²g), use the D_7 g test and, on
scalar P_6, the primitive birth and degree-nine g moments.
The terminal entries of both rows are zero: the terminal
diagonal is zero, y=0 and g=0 there, and its column has no
later entries. The terminal entry of bU is nonzero, since
b_terminal and L(1) are nonzero. Thus both rows belong to
g P_3 without any bU component.

Putting these genuine identities together yields the exact
reverse flag

    AᵀW_j = W_(j+1)/(j+1) + g P_(j−2),   j=2,3,4,5,
    Aᵀ(y^m g) = g Q_(m+1),               m=0,1,2,

where the subscripts indicate degree bounds, the first
P_0 is the nonzero scalar sigma, and j=0,1 have zero
correction.

## The first proper prefix and the old fifth-site lemma

Let h0 be the nonzero y of the first proper reverse stage.
In reverse chronology put B=Aᵀ/h0, Y=y/h0, and
g*=sigma g/h0^3. The true weighted principal prefix
up through the fifth proper site can be conjugated by
diag(b), because it contains only live weighted rows (the
terminal followed by five proper rows). The resulting
lower-triangular map has exactly the normalized data of
the independent [fifth-proper-site reverse lemma](../dirk13-eight-plus-nine-ordered-obstruction/README.md).
In particular the first proper value of g*/b is 1/6 by
its actual diagonal reads.

The first four proper g values cannot vanish. If the first
zero is proper position r≤4, the nested g rows with m=0
through r−2 force all taps to the r−1 earlier nonzero-g
proper stages to vanish by Vandermonde. The terminal also
has g=0. The two scalar Y and Y² reads at the new site,
with its own g=0, would then force its single diagonal
to be both Y/(2) and Y/(3), impossible. This covers r=1
with no prior proper taps.

For this application the separate fifth-site assumption
g(X)≠0 in the old lemma's statement is unneeded. Its code
and elimination use only the nonzero proper entries in
the **previous four rows**: they interpolate the already
determined error and nested polynomials from those rows.
At its fifth step, dp(y,g) is called on the preceding
prefix ending at x4, and the necessary eliminant
C_1 U_2−C_2 U_1 is evaluated at the new clock X. The new
value enters only via beta=(g(X)−p(X))/S(X), with the
nonzero clock gap S(X), and is never divided out.
The earlier d=0, F=0 and P=0 branches already initialize
the monomial before this step. Hence existence of the
fifth proper row forces g*/b=Y^j/6 at its first three
proper sites for one j∈{1,2,3}, even if no g-value guard
was initially imposed at the fifth site.

## Unnormalized propagation through zero-weight rows

The normalized identities can be written on **all** physical
coordinates, with no division by b:

    B(b Y^k) = b Y^(k+1)/(k+1) + g* T_k(Y)    (0≤k≤5),
    B(Y^m g*) = g* Q_m(Y)                      (0≤m≤2),

with T_0=T_1=0, T_2=1, deg T_k≤k−2 for k≥2, and
deg Q_m≤m+1. Define the actual vector delta=g*−b Y^j/6.
At the terminal and first three proper sites delta=0.
Causality gives B delta=B(Y delta)=0 there. Dividing only
at the known first proper sites, where bY^j≠0, gives

    Q_0−T_j/6 = Y/(j+1)       at two distinct proper sites,
    Q_1−T_(j+1)/6 = Y²/(j+2) at three distinct proper sites.

The degree bounds make them identities of polynomials.
Substitute in the full unnormalized vector reads to obtain

    B delta = Y delta/(j+1),
    B(Y delta) = Y² delta/(j+2).

Now at any first reverse-chronological site with delta≠0
the two reads force conflicting diagonals, since its clock
Y is nonzero (only the actual terminal clock is 1).
Such a nonzero delta must exist: every ghost has b=0
but true g*≠0. This is the contradiction.

At the opposite end, a ghost cannot arrive in reverse before
two proper weighted stages have arrived. At the first reverse
ghost the true bY read is zero, whereas the bY² read is the
nonzero g* entry. With at most one accessible proper weighted
source and terminal Y=0, the first read kills the sole
proper contribution and the second cannot be nonzero.
Thus a regular successful chronology in this specific flag
would need its first reverse ghost after **two, three, or
four** proper weighted stages. This is a necessary condition,
not evidence that an interleaved continuation exists.
