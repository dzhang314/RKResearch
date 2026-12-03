# Twelve literal forward rows, six evaluations and an independent size-seven contrast

This is a **rational forward-bank** construction, not an ordinary
Runge–Kutta order claim. It gives a genuinely new 12-forward/7-raw
stage allocation to test for order twelve. No raw rows, folds, or
fictional clock observations contribute to the twelve rows here.

## 1. The physical forward arrays

Use the pinned
[free-\(\sigma\) nine-row head](../erk12-f9-free-sigma-quadratic-projection)
at its rational point \(\Theta=5/2,\ \sigma=1/2\).
Let \(D_9\) be its degree-five decoder, true through size five,
and \(H_9\) its actual rank-two size-six source. Set
\(x=4/3,\ y=3/4\); the evaluation isomorphism on \(H_9\)
at \(x,y\) gives the cardinal basis \(p_x,p_y\).
Append the actual strict rows \(I_xD_9,I_yD_9\), padding
the latter by zero on row ten. Their size-six profiles
are truthful, since their children have size at most five.
Thus the degree-five decoder
\[
 D_{11}=D_9+p_xq_x+p_yq_y,\qquad
 q_x=e_{10}^{\mathsf T}-\operatorname{ev}_x D_9,\quad
 q_y=e_{11}^{\mathsf T}-\operatorname{ev}_y D_9
\]
is true on all original inputs through size six, and it has
five literal evaluations \(0,1,\sigma,x,y\). The actual
primitive discrepancies at the four nonzero sites lie in
the two contrast columns, with exact mean entries. Dilate
all old physical coefficients and clocks by \(2/5\), using
the corresponding polynomial argument scaling in \(D_{11}\).
The five physical evaluation sites are now
\(0,2/5,1/5,8/15,3/10\).

Write \(K_5\) for the nodal polynomial of those five
actual sites. Choose the new literal clock \(h=1/2\),
different from each of the five. Put
\[
 u=\frac{\int_0^h X K_5(X)\,dX}{\int_0^h K_5(X)\,dX},
 \qquad P(X)=K_5(X)(X-u),\qquad P_0=P/P(h).
\]
Both denominator guards are essential:
\(\int_0^h K_5=11/360000\), \(u=1/308\) and
\(P(h)=-153/3080000\). No conclusion about a singular
zero-denominator projection is intended. Append the
strict row \(A_{12}=I_hD_{11}\). Since \(D_{11}\) is
true through six, this new stage really evaluates
every original rooted profile through size seven.
Define
\[
        q_{12}=e_{12}^{\mathsf T}-\operatorname{ev}_h D_{11},
        \qquad D_{12}=D_{11}+P_0q_{12}.
\]
The old decoder and contrasts are padded by a zero
twelfth coordinate. The new decoder is true through
size six: \(q_{12}\) has zero read on each such input.
The evaluation of \(D_{12}\) is the literal coordinate
at all six sites, on arbitrary input. Its primitive
equals the literal incoming row at both \(0,h\):
\(I_hP=0\) holds by the defining ratio. The other four
rows have exactly the physical discrepancy
\[
 I_sD_{12}-A_s=
       \mu_s^1q_x+\mu_s^2q_y+(I_sP_0)q_{12}.
\]
The six pairwise minors on the two old columns are
nonzero and the full four-by-three old response array
has rank three. All twelve physical rows are distinct
and strict. There is no assumed fold at \(h\).

## 2. Exact grade-seven onset, not a decoder dimension guess

For a safe size-seven tree, meaning all immediate children
have size at most five, its nominal derivative minus the
old eleven-row decoded profile is \(g\in K_5\mathcal P_1\).
This entire two-dimensional space is obtained from the 28
original safe inputs in both replays. At the actual twelfth
read their contrast is \(q_{12}\Phi=g(h)\), and the new
decoded discrepancy is \(g-g(h)P_0\). The exact projection
has kernel \(\mathbb QP\) and image
\(K_6\mathcal P_0\), where \(K_6=(X-h)K_5\).
Thus there is a linear combination of original safe
size-seven profiles whose new discrepancy is zero and
whose actual \(q_{12}\) read is nonzero.
In particular this is a genuine third direction with
first onset **exactly size seven**, independent of the
two original size-six contrasts.

The two replays check all 37 original through-six dense
reads, all 85 through-seven profiles including every
literal new truthful read, the 20 actual size-seven
unary mismatches at the four old sites, and exact
physical cumulative ranks \(8,11,12\) through sizes
\(5,6,7\). The additional 47 actual safe size-eight
inputs give cumulative safe rank two; hence their
new sources, together with the safe size-seven ones,
span \(K_6\mathcal P_1\). This also proves each
subsequent safe span \(K_6\mathcal P_{n-7}\) through
size twelve: attach a leaf to the root of a safe tree.
The difference from multiplying its source by \(X\) is
\(XD_{12}\Phi-D_{12}C_F\Phi\), of degree at most seven
and zero at the six literal evaluation sites. This is
in the already earned safe size-eight span. Consecutive
literal leaf attachments prove the asserted later ranks.

## 3. What an actual raw attachment would have to pay

This part gives necessary implications, not a raw
construction. Let seven new strict physical rows use
old attachment \((I-BE)D_{12}+\sum_\alpha U^\alpha q_\alpha\)
and a strictly causal raw block \(B\); \(E\) evaluates on
the seven raw clocks and \(I\) uses the corresponding
from-zero primitive. Write \(\lambda\) for their raw
ordinary weights. Suppose the resulting tableau has
ordinary order twelve.

Through size six the raw profiles are exact; their small
children do not activate any of the three contrast columns.
With \(\nu(f)=\int_0^1 f-\lambda Ef\), exact physical
rank eleven through six makes the old output row
\(\nu D_{12}+\beta q_{12}\) for some real \(\beta\).
The safe size-seven combination just proved has zero new
source but a nonzero \(q_{12}\) read. Its raw profile is
nominal, so its original order-seven conditions force
\(\beta=0\). There is no independently free old output
mass on the new contrast.

The actual safe size-twelve span now kills
\(K_6\mathcal P_5\) in \(\nu\). Division by the literal
\(K_6\) and interpolation show that the old output is
supported on the six actual evaluation coordinates
and that the combined scalar rule pays all of
\(\mathcal P_{11}\). This does not assume live weights at
every site, or without further work exclude raw contacts
with any of them.

The two original size-six contrasts force the six pure
responses per mode
\[
 \lambda C^m U^\alpha
      =\sum_{s\ {\rm bad}} b_s s^m\mu_s^\alpha,\qquad
 \alpha=1,2,\quad 0\le m\le5 .
\]
Here \(C\) multiplies by the physical raw clock.
Indeed take a root with a size-six child and \(m\)
leaves. Its raw deviation is the corresponding combination
of \(C^mU^1,C^mU^2\); its true forward discrepancy at
a bad site is \(s^m\) times the same physical primitive
response. The size-six rank-two contrast lets the two
conditions be read separately.

The new mode independently forces **five** pure responses:
\[
 \lambda C^m U^3=\sum_{s\ {\rm bad}} b_s s^m\mu_s^3,
                           \qquad 0\le m\le4 .
\]
For this, use the marked unary parents of the original
safe size-seven combination with zero source and nonzero
\(q_{12}\) read. That bottom has both zero forward-decoder
source and zero raw profile deviation, so genuine raw
transport through \(B\) contributes no error. Subtract the
already-paid two lower pure modes, which are available at
all five marks, and divide only by the nonzero actual
\(q_{12}\) response of the combination. Neither the
truthful new primitive nor this lower payment makes it
a grade-six contrast. These are necessary conditions
on a future raw suffix; no claim of order ten, eleven,
or twelve is made for the forward bank alone.

## Exact replays

Use Python 3, SymPy and python-flint. Set RK_RESEARCH_DIR
for an out-of-tree replay. All physical operations and
pivot ranks here are exact rational arithmetic.

    sha256sum -c MANIFEST.sha256
    python3 -B head.py | cmp - head.log
    python3 -B profiles.py | cmp - profiles.log
