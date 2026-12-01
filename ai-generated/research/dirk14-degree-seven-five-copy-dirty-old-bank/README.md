# A literal degree-seven eleven-old bank with a real dirty stage

This is an exact rational, lower-triangular **old-only** bank with eleven physical rows, a through-six degree-seven decoder, exactly five literal scalar evaluation copies, and a genuinely dirty eleventh row. Its actual size-seven residual is a two-plane in the old quintic hull times $P_2$, with **no common sixth root**. Thus it is not the six-evaluation-copy frame. No late stages, signed output weights, full order, or upper bound are asserted.

## Actual rows, paid low features and literal evaluation

Use the [original normalized eight-row bank](../dirk14-moving-old-jacobi-ten/README.md) at $r=17/100$. Its true defect $h=A c^2-c^3/3$ is zero exactly at the old copies $c=0,1,r$ in these eight rows. Append two new quiet copies at normalized $2/5,3/5$ and an actually dirty row at $9/10$ with normalized $h=1/37$. Use physical common dilation $a=4/5$.

For the old original rows read the nine actual columns $P_5+hP_2$ directly. At both quiet copies their prescribed outputs are the six zero-origin primitives on $P_5$ and zero on the three nuisance columns. Their nine taps on the first eight and their own self are unique by the exact two separate feature square checks. Neither taps the other quiet copy or the unbuilt dirty row.

For the dirty last row, the scalar and marked outputs on the same nine feature columns are the actual graded polynomial laws of the earlier eight rows, evaluated at its chosen clock and height. The source constructs these polynomials by exact interpolation of the literal old values on their five dirty coordinates. For a true stage size $m$, the nonordinary part is $hP_{m-4}$ when $4\le m\le6$ and $hP_3+\mathbb R h^2$ at $m=7$. For example the true quadratic unary output is exactly $c^3/3+h$. The ninth available earlier coordinate makes a nine-by-nine feature pivot, so all nine dirty row values are realized by actual earlier taps, with zero self in this fixture.

The full feature square uses all eight scalar columns $P_7$ and the three nuisance columns $hP_2$. Its exact inverse gives $D$ by its first eight rows. The replay checks the **arbitrary-vector** evaluation identity at each of the five literal quiet coordinates. At the unweighted dirty coordinate the identity really fails: the actual $h$ input is killed by $D$ yet has a nonzero coordinate there. On the five quiet copies the literal $A_o$ action is the primitive of $D$ plus its two actual top coefficient corrections (the low six scalar and all three nuisance inputs already agree).

## Original rooted replay and true two-plane

The source generates all **85** true rooted stage profiles through size seven on the literal matrix. It checks their exact formal expressions in the two actual features $c,h$ at every row, including the new dirty row. In particular the old size-at-most-six deviation rank is three and equals the decoder kernel; the size-at-most-seven deviation rank is five. The original input span through size six is $P_5+hP_2=D^{-1}(P_5)$: the ordinary scalar powers are actual bushes and the three nuisance directions are actual differences of rooted profiles and these scalar powers.

In $X=1-c$, write $B$ for the monic hull of the five literal evaluation copies. The true degree-seven decoded residual plane is spanned by the two **actual** polynomial images of $c^3h$ and $h^2$, with the decoder applied coefficientwise and then reflected. Both lie in $B P_2$, with dimension two and a live top degree-seven component. The exact polynomial gcd of their quotients by $B$ is one. No sixth evaluation zero has been silently retained under the shape change.

There are also two bona fide high freedoms on the last physical old row. Add any combination of the two decoder functionals $f_6,f_7$ to that row. All old source coordinates are chronologically available there; the change vanishes on every actual child through size six and so preserves all 85 checked profiles. It shifts
\[
             K_j=D(A_o c^j)-J_c c^j,\quad j=6,7,
\]
independently along $D(e_{\rm dirty})$. That polynomial lies in $B P_2$ but outside the decoded residual plane, checked by exact rank. This is an old action control, not a claim that it solves the later old rank or scalar constraints.

## Replay

With Python and SymPy:

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -

The only upstream executable datum is the original rational-function eight-row matrix. Every row, feature pivot, rooted equality and degree/rank statement is replayed over the rationals without floats.
