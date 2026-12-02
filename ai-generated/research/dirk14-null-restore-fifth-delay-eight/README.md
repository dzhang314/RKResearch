# Five true separated proper contacts before the physical eighth repeat

This is an exact **late causal ingress**, independent of any
scalar-attachment choice or old decoder. It defers the second
occurrence of the normalized label $1$ from physical reverse
row seven to row eight, inserts a genuinely new seventh clock,
and gives two actual real eighth rows. All 72 original nine
scalar/marked reads pass in each embedding. No scalar rule,
full order-14 tableau, or stage-width claim is made.

## A true extra proper row, not an inserted scalar root only

Retain the first six physical rows of the
[exact four-proper late delay](../dirk14-null-restore-fourth-delay/README.md),
with distinct chronology $0,1,r,u,z,v$. The four proper heights
at $r,u,z,v$ are nonzero; $h(0)=h(1)=0$, and before the repeat
the only nonzero $g$ is $g_1=1/6$ at the first $1$.
Let $p$ be the degree-four interpolant of the actual height
at zero and those four proper labels, with hull $M$ of those
five labels, so $M$ does not yet include $1$. Define
$\kappa=6p(1)$. Then $p$ and $Yp$ represent
$h+\kappa g$ and $Yh+\kappa g$ on all six physical donors.
Let $Q,R$ be the original marked ratios and $\mathcal T$
the original scalar coefficient map on $P_5$. Put
\[
 V=Q+\kappa-\mathcal T p,\qquad
 W=R+\kappa-\mathcal T(Yp),\qquad f=YV-W .
\]
The three exact primitive divisions on the actual proper
labels and origin are
\[
 Jp-pV=a_0 M,\quad
 J(Yp)-pW=M(B+Ya_0),\quad
 JM+p\widetilde T M=M c_2,
 \qquad \widetilde T M=\mathcal T M-6M(1).
\]
The last uses the actual pre-repeat contrast $M-6M(1)g$,
which is zero at all six earlier physical rows, including
the first $1$. These are not equations after deleting it.

At a separated fifth proper $w$ with proposed height
$h_w=p(w)+eM(w)$ the difference of the two true marked
equations gives $e=-B(w)/f(w)$. The actual scalar contrast
gives its self $d=c_2(w)+e\,\widetilde T M(w)$. The regular
short-division identities of the
[moving fifth contact](../dirk13-14-moving-fifth-square/README.md)
apply with this very $\widetilde T M$; the two identities
are also checked coefficientwise here:
\[
 a_0\widetilde T M=V^2-(1+[Y]V)f,\qquad
 a_0(c_2-V)=-2a_0V-(1+[Y]V)B .
\]
The unsquared polynomial $a_0 f+BV$ is exactly cubic with
known factors $Y(Y-1)$, the earlier $1$ being the original
repeat contact of the chosen six-row head. Select its other
real root $w\in(.601,.602)$; this is distinct from all six
earlier clocks, with $f(w),V(w),M(w)$ and $h_w$ live.
At this root $e=a_0/V(w)$, so the two displayed identities
give the **exact zero self** $d=0$ before any rounding.
Solving the literal $P_5,g$ square on the seven coordinates
recovers this actual row and its two marked equations.
The executable checks all 63 original reads up through
this fifth proper history, and $h_w\in(.0202,.0203)$.

## Actual repeat at eighth, two real height choices

Now return to normalized label $1$ at physical row eight
with $g_2=-1/6$ and unknown actual height $H$. Scalar
$P_6$ evaluation has rank seven on the seven numerical
labels, and $g$ separates the two physical copies of $1$;
thus $P_6+g$ is an actual eight-column square. Let $P_5^h$
interpolate the actual height at origin and the five
separated proper labels. The degree-six polynomial
$C_6=(Y-1)P_5^h$ has a live leading coefficient and its
samples agree with the actual $(Y-1)h$ inputs at all
eight coordinates, including both physical copies of $1$.

For each proposed height $H$, use the six ordinary scalar
primitive rows through power five and $Ag=g/2+h$. Choose
the actual sixth-power output by requiring
$A C_6=H(R-Q)(1)$; its lower coefficients have the
already known true scalar targets. This determines the
entire literal eighth row, affine in the physical $H$.
Then the two still-open marks $Ah-HQ(1)$ and
$A(Yh)-HR(1)$ are the **same** height quadratic by the
$(Y-1)h$ identity. Its discriminant is strictly between
$.264$ and $.266$. Both roots are already in the same
exact quartic field: the height at which the calculated
eighth self vanishes is an exact root, and the other
follows from the sum-of-roots relation.

The two signed live heights lie in $(-.123,-.121)$ and
$(-.009,-.008)$. The first gives a live positive eighth
self in $(.514,.516)$; the second gives exact zero
eighth self. They are not scalar duplicates: the original
physical co-site $g$ inputs are opposite and the two
height values at $1$ are actually unequal. For each
choice separately the source rebuilds all causal rows
and directly replays all 72 scalar and marked comparisons
in the exact quartic field. The normalized pooled-height
representative for a later equal-share scalar lift has
genuine degree six in either choice, as neither root is
$2P_5^h(1)$. The cubic fifth primitive correction and the
lower $\lambda$ are also live. None of these algebraic
guards pays any signed scalar masses, later reverse rows,
or the global ordinary RK order conditions.

## Replay

Requires SymPy and python-flint. The earlier exact late
prefix is manifest-pinned.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
