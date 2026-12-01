# A second, double-repeat polar first-quiet six

This is an exact **six-row** old precursor, not a completed
degree-seven decoder or order-fourteen tableau.
It has **two** genuine chronological same-clock pairs,
before and at the first proper quiet row. This differs from
the [one-repeat delayed-polar prefix](../dirk14-degree-seven-one-height-polar-quiet-six/README.md).
It extends the [one-height early-repeat ingress](../dirk14-degree-seven-one-height-early-repeat-five/README.md)
at its actual polar fifth in both real orientations.

Use the original clock $c=A\mathbf1$ and $J=\int_0^c$.
Write $H=1/6$, $h=Ac^2-c^3/3$, $g=Ah-h/2$.
The only live numerical height label is $1$.
Let
\[
 r=(3\pm\sqrt5)/2,\qquad z=r+1,\qquad
 (c_1,\ldots,c_6)=(0,1,r,1,z,z).
\]
The two scalar proper labels $1,r$ are the nonendpoint
Lobatto nodes in $[0,z]$, since $r/z^2=1/5$.
They are distinct and nonzero in both orientations (physical
chronology need not be increasing in numerical value).
Keep a nonzero actual height difference $\delta$ at
the first repeat: the two physical $1$ heights are
$H$ and $H+\delta$.

The first four real rows are as in the earlier ingress:
trapezoid at the first $1$, true integrated $P_2$ at $r$,
and the actual early-repeat scalar/mark solve at the second
$1$. There $g_{\rm rep}=\eta\delta$,
$\eta=(r-1/2)/[3(r-1)(r-2)]\ne0$. Then the original
polar fifth has actual $g_z=5/36-5r/12\ne0$.
The earlier exact undivided quadratic verifies this
value; here the replay independently constructs this
fifth row and checks all its original scalar and marked
actions, before using it for the new sixth.

## The new literal sixth

Give the new $z$ coordinate $h=g=0$. Begin with the signed
scalar aggregates $(W_0,W_1,W_r,W_z)$, which are the
actual four-node Lobatto weights, integrating $P_5$
exactly on $[0,z]$. Split $W_1$ between the two physically
different $1$ rows: the second receives $-H W_1/\delta$.
This is exactly the original $Ah=0$ condition, not a
replacement by pooled heights.

The centered original input $(c-z)g$ kills both $z$ donors.
Its output is
\[
  (r-z)W_r g_r-(1-z)\eta H W_1 = 0
\]
by exact computation in $\mathbb Q(\sqrt5)$.
Finally split $W_z$ between the old marked $z$ and the
new quiet self so the true $Ag=0$ holds. This only divides
by the already live $g_z$. It gives old $z$ tap $z/12$
and literal self zero. The centered test then supplies
the complete $A(cg)=0$ action. All six scalar and three
marked reads are therefore paid on the **unsplit actual**
first quiet row.

For general guarded $\delta$, the original root
products satisfy $h^2\in\langle h,g,cg,c^2g\rangle$:
after subtracting $Hh$, only the earlier repeat at $1$
can be nonzero, and it is represented by $g$ times a
constant multiple of $(c-r)(c-z)$. The exact action
tables show true sizes five, six, and seven belong,
respectively, to $\langle h,g\rangle$,
$\langle h,g,cg\rangle$, and $\langle h,g,cg,c^2g\rangle$;
clock pads and live distinct $g$ labels show the
corresponding ranks. In particular the sixth is a
genuine pure original stage through seven, not merely
an $h=0$ pseudo.

The replay uses $\delta=-H$ for its independent original
85-tree census in both real embeddings. Both physical
pairs remain independent in features $P_7+F_6$.
At this fixture the literal sixth row is
$(z/12,0,5z/12,5z/12,z/12,0)$ in original chronological
order. The earlier $1$ and $z$ copies are not aliases
of the respective later coordinates.

## Replay

The independent tree census is the one reused from
../dirk14-degree-seven-one-height-polar-quiet-six/replay.py.

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -

Python and SymPy suffice. Seventh-row compatibility
and all late conditions are outside this positive statement.
