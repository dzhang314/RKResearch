# Genuine non-C2 seven-row prefix with an active shared-clock donor

This is a positive real **seven-row** old prefix with a true
quadratic defect and a proper quiet copy. It has original
ranks $F_6/F_7=4/5$, appropriate to a different
twelve-old degree-seven decoder, not the excluded rank-three
old fold. It is not a full old decoder or an order-fourteen
tableau. The specific one-anchor geometry has a narrow
next-row cap, stated below.

Begin with the
[exact moving monogenic six-row prefix](../dirk14-degree-seven-moving-first-quiet/README.md),
with numerical clocks $(0,1,r,z,w,w)$, true $C(2)$,
four live heights $h=Ac^2-c^3/3$, and an actual proper
quiet sixth. In the independently checked rational
fixture $(r,w,z)=(2,41/10,13776/4465)$. All four inherited
live heights are kept. Insert a new stage at clock
$1$ immediately after the initial origin, before the
original $1$. Its literal taps to origin and self
are $2/3,1/3$. Thus its actual $g=Ac-c^2/2$ is
$g_a=-1/6$, and its $h$ is zero. Every original row
then gives $\eta h_i$ of its tap from the old physical
$1$ stage to this new earlier physical $1$, where
$\eta$ is any nonzero real. The old origin and quiet
row are unchanged. The actual shifts are causal even
at the original first proper stage.

All scalar column reads on the old rows are unchanged,
since both source clocks are literally $1$. Thus
$g$ is nonzero only at the new anchor, and old $h$
is genuinely preserved. Its new unary action is
\[
                 A g=g/3-\eta h/6,
\]
so the anchor is **not** an unused or zero-tap row.
The actual $A(c^j h)$ reads on the old rows shift by
$-\eta h_1 h$ for $j=0,1,2$ (the original $h_1=1/6$),
which only changes the constants of the true marked
polynomials. On the anchor these marked reads are
zero. The anchor scalar excesses on powers past
degree zero are multiples of $g$, with $h_a=0$.

The actual relations $cg=g$, $g^2=-g/6$, $gh=0$,
and old $h^2=hM(c)$ show that all original products
through seven are paid by the filtered spaces
\[
 F_3=\langle g\rangle,\quad F_4=\langle g,h\rangle,\quad
 F_j=\langle g\rangle+hP_{j-4}\quad(5\le j\le7).
\]
In detail, a unary or clock pad of any earlier
defect stays in the next space by the actual action
laws; a product of two $h$ terms first occurs at size
seven, where it is the inherited $hM$. Products with
$g$ are zero with $h$ or stay in the $g$ direction.
The pure scalar primitive coefficients are the rooted
tree factorial ones. Exact equality of the spaces
follows from original clock pads and the four distinct
live $h$ clocks; the $g$ axis is independent.
The original quiet copy at $w$ remains genuinely
pure through seven. The seven physical feature rows
on $P_7+F_6$ are independent since the old six were
independent and the new $g$ axis separates the new
physical column. The replay independently checks
**all 85 actual rooted profiles** at $\eta=1$.

## Scope of the narrow continuation cap

If a continuation keeps $\dim F_6=4,\dim F_7=5$
and feature row independence, the inherited graded
basis is faithful on the first seven rows. Thus the
original identities $cg=g$, $g^2=-g/6$, $gh=0$
hold globally (the expressions are themselves
combinations of true clock pads or rooted products in
$F_7$). Any new nonzero $g$ then has clock $1$,
$h=0$ and $g=-1/6$, a duplicate of the physical
anchor feature, so the eighth must have $g=0$.

Since $Ag$ is fixed by its true earlier values and
its possible $F_7$ components, this actual eighth
must tap the anchor by exactly $\eta h_8$.
Return that tap to the original physical $1$.
It restores exactly the actual calibrated monogenic
scalar/mark outputs and the original six rows from
before the insertion. The $h^2$ constraint at the
new $g=0$ row again gives $h_8=0$ or the inherited
cubic $M(c_8)$. The
[moving six seventh cap](../dirk14-degree-seven-moving-first-quiet-seventh-cap/README.md)
now applies to this projected actual next row. A
feature alias there is also an alias in the original
bank because $g=0$. So this particular shared-clock
one-anchor repair cannot extend. An independent
second live $g$ label, or placing it away from the
source clock with new true action, is not excluded.

## Replay

Uses ../dirk14-degree-seven-moving-first-quiet/replay.py
for the exact six old rows. Python and SymPy suffice.

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -
