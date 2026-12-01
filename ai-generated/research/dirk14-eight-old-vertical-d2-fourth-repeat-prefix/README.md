# A fourth proper clock admits an actual nonflat D2 repeat

This is a **positive partial** six-physical-row fixture
with full six scalar and three marked reads, not an
ordinary order-fourteen tableau. It starts from the
polar member of the
[moving diffuse third/fourth prefix](../dirk14-eight-old-diffuse-d2-moving-fourth/README.md)
but then makes a genuinely repeated proper clock with
unequal true height. No scalar quadrature attachment
or later restore is claimed.

Use normalized weighted reverse rows, true $h=H/w$,
$H=D_2$. The actual physical clocks and heights are

$$
         (0,1,2,3/2,3,3),\qquad
         (0,1/6,1/3,9/16,-9/22,9/22).
$$

The first three nonzero rows have the actual true
mark and scalar coefficients of the pinned polar
member. The first three proper heights interpolate
the cubic
$H_3=-5t(t^2-3t+9/5)/6$ at the origin and those
proper labels. At the fourth proper $w=3$ the
regular first-mark quotient is live; its actual
height is $-9/22$ and the genuine scalar/marked
reads are verified through the required degrees.
Let $L_j$ be the degree-at-most-four interpolation
of $X^j h$ at $0,1,2,3/2,w$ for $j=0,1,2$.
Let $C_5$ be that five-label hull.

For the repeated row choose the opposite live
height. The pooled scalar taps are the actual
cardinal actions through $P_4$ at $w$ with the
new height. The previous row has true zero
defect coefficient on $C_5$ and its scalar
primitive $J C_5(w)$ also vanishes, so the
degree-five scalar read still holds. For the
three marks the exact primitive identities are

$$
                       J L_j(w)=w^j J L_0(w).
$$

Before splitting the new self tap, use the earlier
height at $w$. The actual value difference on the
new self is $w^j$ times the height difference,
and one real tap $J L_0(w)/h_w$ at the new self
pays **all three** marked equations at once.
Subtract that amount from the physical previous
$w$ tap, keeping the pooled scalar tap unchanged.
The literal new row has unequal marked height,
not two copies of the same stage profile.
Equal nonzero weights at the two $w$ rows
would give zero pooled $H$ at that group.
This is only a statement about this repeated
group, not a full signed weight assignment.

The exact replay verifies all six scalar and
three marked actions at each of the six actual
causal rows, with their true degree bounds,
using rational coefficients. The continuation
question is separate.

## Replay

Run python3 -B replay.py with SymPy, compare
expected.txt and run sha256sum -c SHA256SUMS.
