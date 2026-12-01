# Genuine quiet sixth at the last pseudo clock, in a one-height old bank

This is an exact positive **six-row old prefix**, not a full
eleven-row old decoder or an ordinary order-fourteen method.
It is distinct from both the
[early-repeat five-row](../dirk14-degree-seven-one-height-early-repeat-five/README.md)
and the [repeat at the height label](../dirk14-nonmonogenic-one-dirty-label-polar/README.md):
the actual marked and quiet copies here have the same numerical
clock $v\ne1$, disjoint from the unique live height label $1$.
Both real orientations are checked from the original matrix
action. A relative continuous clock control remains free.

Use $c=A\mathbf 1$, $Jp(x)=\int_0^x p(t)\,dt$,
$h=Ac^2-c^3/3$, $H=1/6$, $g=Ah-h/2$, and let $F_j$
be the actual original rooted discrepancy space through size $j$.
The requested degree-seven old feature is $P_7+F_6$.
The ranks of interest are $F_5/F_6/F_7=2/3/4$, with true $C(2)$.

## Literal clock geometry and first four rows

For a sign $e\in\{1,-1\}$, choose
\[
 k=(3+e\sqrt{5})/2,\qquad
 z=kr,\qquad v=r+z.
\]
Require $r, z, v$ all nonzero and different from $1$.
The other pairwise clock distinctions follow from $k>0$,
$k\ne1$, and $r\ne0$. The physical chronology is
$(0,1,r,z,v,v)$. No condition is imposed on the numerical
increasing order of these clocks.
An open interval around $r=1/3$ works in both orientations.

The first proper row is the trapezoid and $h=H$ there.
At $r$, integrate the three scalar cardinals on $0,1,r$;
$h_r=0$ and $g_r=r^3/[36(r-1)]\ne0$.
Let $B=3(r-1)(r-2)$. The third scalar output law is then
$Ac^3-c^4/4=3h/2+B g$. With $h_z=0$, the scalar P3 law
on the four chronological sites and its actual $Ah=g_z$
give the next marked value
\[
 g_z=-\frac{z^3(z-2r)}{36(2z-r)(r-1)}\ne0.
\]
The factors $2z-r$ and $z-2r$ are nonzero since
$k^2-3k+1=0$ has no root $1/2$ or $2$.
The fourth scalar error and the actual unary $Ag$
now calibrate the affine $T_4,R_0$ at the two live
labels $r,z$:
\[
 Ac^4-c^5/5=9h/5+g T_4(c),\qquad Ag=gR_0(c).
\]
They are literal outputs on these earlier rows, not separate
fitted marks.

## Fifth: check the original mark at the pole

The first five numerical sites $0,1,r,z,v$ are distinct.
Their integrated P4 cardinal taps at $v$ are
$a_i=J\ell_i(v)$; put
$b_i=B[t^3]\ell_i+T_4(v)[t^4]\ell_i$ for these same physical
donors. At the true fifth row with $h=0$ the pooled scalar
entries would be $a_i+g_v b_i$. The polar ratio
$r^2-3rz+z^2=0$ makes the actual $Ah=g_v$ test
identically satisfied: $a_1=0$, $Hb_1=1$ at the numerical
height label $1$. Neither quantity is divided out.

The **original** $Ag=g_v R_0(v)$ gives a quadratic
in the actual self mark $g_v$. The replay verifies a
zero discriminant and a live leading coefficient, and finds
\[
 b_v=\frac{3e\sqrt5}{5}\frac{1-r}{r^2},\qquad
 g_v=\frac{5(1+e\sqrt5)}{72}\frac{r^3}{r-1}.
\]
Both are nonzero in the stated domain. The actual fifth row
is formed from this double root; a canceled scalar ratio is
not used to claim the physical mark. The three live marked
labels $r,z,v$ then calibrate the true size-seven scalar and
marked laws
\[
 Ac^5-c^6/6=2h+gT_5(c),\qquad A(cg)=gR_1(c)
\]
with quadratic $T_5,R_1$.

## Sixth: actual quiet different coordinate at v

Give the new physical $v$ row $h=g=0$. On the five
distinct numerical clocks its aggregate taps are the
same $a_i=J\ell_i(v)$, with no marked correction.
Exact checks show $a_1=0$, the genuine scalar P5 output is
$v^6/6$, and $A((c-v)g)=0$. Alternatively the scalar rule is
the four-site Lobatto rule on $0,r,z,v$: the two proper
interior ratios to $v$ have sum $1$ and product $1/5$,
and the extra numerical $1$ has zero tap.
To pay the **true** $Ag=0$, split the aggregate at $v$
between old and self. Divide only by the guarded actual
earlier mark $g_v$. The resulting old tap is $v/12$,
self is zero, and the old-v and new-v rows have different
physical marks. The centered mark together with this
split pays actual $A(cg)=0$; $Ah=0$ was already paid.
These are not pooled substitutions for the unsplit actions.

The actual scalar and marked laws, including $h^2=Hh$
since the unique live height is at the original first
proper row, give the genuine original stage flags
\[
 F_5=\langle h,g\rangle,\qquad
 F_6=\langle h,g,cg\rangle,\qquad
 F_7=\langle h,g,cg,c^2g\rangle.
\]
Indeed all scalar deficits of the required sizes use
the paid tables; adding a unary or a clock to any earlier
mode stays inside the indicated higher space. A product of
two defect terms first appears at size seven from two
size-three children, where it is $h^2$. The three nonzero
$g$ values are at distinct numerical labels, and the true
$h$ lives separately, giving the displayed independent ranks.
The sixth original coordinate is therefore genuinely
pure through size seven, not just nominally height-zero.

For $r=1/3$, the exact two literal clocks are
$z=1/2+e\sqrt5/6$, $v=5/6+e\sqrt5/6$.
The replay independently enumerates all 85 original
rooted profiles in $\mathbb Q(\sqrt5)$ for both signs at
this point. It checks ranks $0,1,2,3,4$ through sizes
three to seven, literal purity at both zero and the new
$v$, and row rank six of $P_7+F_6$. In particular the
same-clock change is independent on the true low feature,
not merely an extra direction that appears after size seven.
The seventh physical row, the full feature inverse,
and the late ordinary order conditions are all outside
this positive result.

## Replay

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -

No runtime repository prerequisites. Python and SymPy suffice.
