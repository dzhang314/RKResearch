# Complete one-height timing dispatcher for the degree-seven rank-three old bank

Suppose a real literal lower triangular old block starts at clock zero
and reproduces degree-seven scalar polynomials with a degree-seven
decoder exactly through original size six. Require its actual feature
rows on $P_7+F_6$ to be independent, with actual rooted discrepancy
ranks $\dim F_5,\dim F_6,\dim F_7=2,3,4$, and true $C(2)$.
Let $h=Ac^2-c^3/3$. If $h$ is live at exactly **one numerical
label**, this old block cannot complete. This does not exclude
a different old low rank, support count, or unrestricted DIRK14.
No late weights are used.

Normalize the first proper clock to $1$; then its true trapezoid
has height $H=1/6$, so every nonzero height must be at numerical
$1$. Put $g=Ah-h/2$. A second zero stage before the first proper
would duplicate origin, since all actual prior clock-dependent
profiles vanish there. At another $1$ before any next numerical
label, $C(2)$ fixes the scalar tap pool at $1$ to $1/2$, so
$h=H,g=0$ as before. At a zero return before the next proper label,
the one possible nonzero-clock tap pool is killed by $Ac=0$.
Neither repeat creates a new actual low profile.

The third physical stage must therefore have a distinct nonzero
clock $r\ne1$, with height zero. This actual integrated $P_2$
row gives $g_r=r^3/[36(r-1)]\ne0$, so $F_5=\langle h,g\rangle$.
The genuine scalar cubic output is
$Ac^3-c^4/4=3h/2+B g$ with $B=3(r-1)(r-2)$.
At this rank and low support, the literal size-six span is
\[
 F_6=\langle h,g,cg,Ac^4-c^5/5,Ag\rangle.
\]
This comes from actual unaries, clock pads, and the scalar
degree-four bush; $ch=h$ and no product of two different
cubic defect factors occurs before size seven.
In particular the repeated $0$ or $1$ above and a fourth
repeat at $0$ or $r$ have identical original feature rows:
the same scalar pools are fixed by exact $P_2$ given $h$,
$Ah$ then fixes $g$, and $Ag$ uses the same flat marked
input values in all those respective co-site groups.

A fourth clock $1$ that is genuinely feature independent
is covered by the
[complete early-height-repeat cap](../dirk14-degree-seven-one-height-first-repeat-cap/README.md).
The only other possibility is a fourth separated $z$ with
$h=0$. The actual $P_3$ cardinal row on $0,1,r,z$ and its true
$Ah=g_z$ solve give
\[
 g_z=-z^3(z-2r)/[36(2z-r)(r-1)] .
\]
If $2z=r$, the actual affine coefficient vanishes but
its constant is nonzero (explicit in the replay), so this
polar is impossible under clock distinctness.

## A real high-only fourth: z=2r

The only $g_z=0$ case is $z=2r$.
The unique height donor $1$ is killed by $Ah=0$,
and the true $P_3$ action on $0,r,2r$ is Simpson's rule.
The actual fourth has a new low direction at size **six**:
$e=Ag-(A_{rr})g$ has nonzero value $(4r/3)g_r$ at $z$
and zero on the initial three rows. Thus
$F_6=\langle h,g,e\rangle$ with faithful restriction
to the four rows. The actual $cg-rg$ is zero there and
in $F_6$, so $g$ is globally supported only at $r$.
The size-six scalar error $D_4=Ac^4-c^5/5$ at $z$ is
$4r^5/15$, giving its $e$ coefficient $r^4/(5g_r)$.

At a separated proposed fifth $y$, both $h=g=0$, true
$Ah=0$ again kills the singleton height donor, and exact
$P_3$ fixes scalar taps on $0,r,2r,y$. The actual required
$D_4-r^4 Ag/(5g_r)$ score is
\[
                   y^3(y-2r)^3/[20(y-r)]\ne0 .
\]
At physical repeats of $0,2r$, after killing the same
height donor the same $P_3$ aggregate rule fixes $e$.
At repeat $r$, scalar $P_3$ with $Ah=g$ has exactly the
former $g_r$ as sole root (the replay checks the original
coefficient), so fixes the former feature row.
At repeat $1$ the $g$ value is zero and the true $D_4$
comparison after the $P_3$ solve gives
$-(6h-1)(2r-1)^3/[20(r-1)]=0$. As $z=2r\ne1$, this
forces $h=H$ and all previous feature values, an alias.
Thus no fifth in this high-only-fourth stratum.

## Live fourth pseudo

If $g_z\ne0$, the two distinct live pseudo labels give
$F_6=\langle h,g,cg\rangle$. The scalar $P_3$ solve on the
same four numerical sites at a fifth repeated $0,r,z$,
with $h=0$, has the same live $Ah=g$ coefficient
$(2z-r)/(2(z-1))$. It forces the same previous physical
mark, making the feature row duplicate.

All remaining fifth placements are distinct:
* First height-label repeat at $1$ after two separated
  pseudos: the [delayed curve cap](../dirk14-degree-seven-one-height-repeat-after-two-cap/README.md)
  closes the true height-only exception, regular sixth
  and all actual Lobatto repeats.
* Third separated pseudo $v$: the
  [three-separated cap](../dirk14-degree-seven-one-height-three-separated-cap/README.md)
  closes the regular and true high-only cases and the only
  remaining nonflat same-clock polar via its separate
  actual seventh proof.

These cases exhaust the numerical timings. Each one stops
by the seventh physical stage, and reproduction of $P_7$
already requires at least eight distinct numerical sites.
The exact proof does not conflate a zero height, a zero
$g$ mark, and a genuinely pure size-seven stage.

## Replay

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -

The new opening algebra is standalone Python and SymPy.
The linked immutable arithmetic proofs supply the later
first-repeat branches.
