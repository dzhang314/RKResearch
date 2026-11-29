# Frozen tilted bank: all 720 weighted tails fail a genuine linear read

The exact [ten-row tilted bank](TILTED10.md) pays the scalar and low
parts of the direct flag. **At its frozen geometry** there is no
completion by the six remaining proper weighted rows and terminal
row in any chronology of those six. This is not a no-go for a
movable geometry, a different high flag, or general order 13.

## Why the actual reverse g-read is affine

Set y=1−c, W_k=b y^k. Use the unique g from [TILT](TILT.md),
which kills the numerical scalar powers through degree nine.
The proposed high flag and literal births force

    AᵀW_1 = W_2/2,
    AᵀW_2 = W_3/3 + sigma g,
    AᵀW_3 = W_4/4 + g P_1(y),

with P_1 affine. The first two and the actual scale sigma were
proved in those packets. For the last, A D_8⊂D_9 implies the
reverse row belongs, after subtracting W_4/4, to
span(b P_4(c), g P_1(c), e_origin). Its true scalar moments
through degree eight vanish by ordinary scalar integration
by parts and the paid primitive births. The g terms already
kill those scalar powers, so the b-polynomial and origin
terms vanish by testing with c times that polynomial and
using exact positive scalar integration, then a constant.

Since A D_7⊂D_8, Aᵀg initially lies in
span(b P_5(c), g P_2(c), e_origin). The actual scalar moments
g·A c^j vanish through j=8: the leading primitive
c^(j+1)/(j+1) is killed by g's P_9 annihilation, and the
error lies in D_(j+1) where this same g test is paid.
The b-polynomial and origin terms vanish by the same
Gram test through degree seven. The j=8 moment then
kills the quadratic coefficient of g P_2 provided

    mu10 = g·c^10 ≠ 0.

This is a checked property of the **frozen** bank. Divide
the scalar X^10 by XQ, the hull of the eight nonterminal
weighted sites. The quotient has quadratic leading
coefficient 1/11440. The lower terms are refunded by the
two paid XQ and X²Q scalar conditions, so exactly

    mu10 = (1/11440) sum_ghost g_i c_i³ Q(c_i).

The replay gives a strict rational sign enclosure.
It follows that Aᵀg = g R_1(y), with R_1 affine.

## A necessary third-column solve

In reverse chronology let i,j,k be the first three proper
weighted sites after terminal. There are no late ghost
rows after the frozen ten-row bank. At each proper column
the terminal output does not enter any equations involving
W_1,W_2,W_3 or g, since terminal y=0 and g=0. Normalize the
remaining column taps by n_l=b_l A_(l,column)/b_column and
write delta_l=g_l/b_l. The six proper sites have
distinct nonzero y_l and live b_l and g_l, all checked
in the replay.

At the first proper site the true W_1 read forces
n_i=y_i/2. Thus

    sigma=y_i³/(6 delta_i),
    P_1(y_i)=y_i^4/(4 delta_i),
    R_1(y_i)=y_i/2.

At the second site, solve for the two available n_l by

    sum n_l y_l   = y_j²/2,
    sum n_l y_l²  = y_j³/3 + sigma delta_j.

Their y³ and delta reads give P_1(y_j) and R_1(y_j)
uniquely, finishing both affine polynomials. At the
third proper site solve with the three available taps
and the three y, y², y³ moments, the last right side
being y_k^4/4+delta_k P_1(y_k). This is a guarded
Vandermonde inversion, now with **no** remaining
choice in those three taps. Its further required
affine g read is

    sum n_l delta_l − delta_k R_1(y_k) = 0.

This is a necessary exact linear-compatibility residual
of the true high actions. It is not least-squares
evidence about an approximately reconstructed row.

## Exact check on every ordering

For each remaining proper root w, use the signed
quadrature identity b U proportional to the eight-site
barycentric cardinal to evaluate

    b_w=(10+13 gamma)/[147 L(w)(w−1)Q'(w)].

For g_w, the two paid scalar sums cancel the constant
and linear terms of 1/(c_i−w) in the XQ cardinal:

    g_w=−sum_ghost g_i c_i³ Q(c_i)/(c_i−w) / [w³ Q'(w)].

The code refines the frozen weighted root boxes, checks
their denominators, and uses exact outward rational
arithmetic throughout the third-column test. Every one
of 6·5·4=120 ordered triples has a strict residual
of magnitude greater than 10^−13 in this normalization.
Each triple covers the 3! orders of the remaining
proper sites. Thus none of the 6!=720 weighted
chronologies extends the frozen ten rows and parameters.

This leaves the independently proved positive low bank
intact. Variation of the geometry or a different
allocation remains open.

Run `python3 -B tilt_tail.py` with SymPy after tilt_ten.py.
