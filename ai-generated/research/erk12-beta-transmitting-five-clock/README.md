# An exact transmitting five-clock head and a through-ten early null

There is a strict 19-stage real algebraic array with an **actual**
row \(\Theta\) annihilating all **1,205 rooted profiles through
ten**, including nonflats, and a first-Beta row \(p\) paying
all **572 flat conditions through eleven** (all shapes through
size six). \(\Theta\) is supported entirely on early rows and
is deliberately **not terminal live**. Its literal adjoint
is a nonzero earlier null, not a copy with zero incoming
difference. The separately stated
[structural obstruction](CLOSURE.md) rules out completing
\(p_{11}\) in the specified twelve-simple-site common-quadratic
mode family, even with dead final \(p\) masses.
This is not an ordinary order-twelve tableau or a new upper bound.

## A transmitting, rather than identical, family

Use normalized actual rooted derivatives
\(F_{[t_1,\dots,t_s]}=\prod_j(|t_j| A F_{t_j})\).
Let \(D=(0,0,1,0)\) be the fourth internal incoming
row of classical RK4, padded to four donors, and
\(B=(1/6,1/3,1/3,1/6)\) its order-four output.
Both have clock one and agree on the actual primitive
reads through child size two. Use the first three classical
rows at physical positions \(1,2,3\), then, for positions
\(4,5,6,7,8\), use the family \(D+t(B-D)\) for parameters
\[
                           (0,-1,2,3,1).
\]
Row 4 at parameter zero is strict. Rows 5 through 7 use
only the first four donors. All these rows have the same
clock after a common nonzero scale \(e\).

Let \(\Omega_0\) be the barycentric weights on the first
four of these parameter sites, supported on physical
positions 4 through 7. On the first four family rows the
primitive for any child is affine in \(t\); for child size
at most two its slope vanishes. For a rooted derivative of
size at most nine the total parameter degree is therefore
at most two. Hence \(\Omega_0\) kills all actual profiles
through nine. A root with three size-three bushes has a
nonzero cubic coefficient and is not killed at size ten.

On the physical row 8 add \((e/5)\Omega_0\) after scaling.
It still has the same clock and on each child through size
nine its primitive is unchanged. The five family rows therefore
give parameter degree at most three for **every** actual
rooted profile through size ten. Take \(\Theta\) to be the
five-site barycentric weights, supported on positions 4 through 8.
Then literally
\[
         \Theta F_t=0\quad (|t|\le10),\qquad
         \Theta A=\Theta_8(e/5)\Omega_0\ne0.
\]
The row-8, column-7 tap is \(1/210\) for \(e=2/7\), and
the actual size-eleven unary over the above size-ten triple
child is not killed. For flats through eleven the child
sizes are at most five, so the same polynomial argument
shows \(\Theta\) kills those flats too.

The rough helper at physical row 9 is the degree-two true
primitive extension of the first four classical rows to
clock \(4e/5\). Equivalently at the unscaled variable
\(s=4/5\), its first four coefficients are
\[
 \big(2s^3/3-3s^2/2+s,\,-2s^3/3+s^2,\,
       -2s^3/3+s^2,\,2s^3/3-s^2/2\big),
\]
and all other entries are zero. This lifts the actual
degree-four primitive read without disturbing the earlier
protected nulls.

## Exact two-mode entrance and flat extension

The actual prefix grade-five donor rank on the first nine
rows is six. Adjoining the five nominal coefficients
raises it to nine. Thus the nominal polynomials of the
old-zero actual rooted relations are exactly
\(X(X-e)\mathbb R[X]_{\le2}\).
Use the exact early gates from the
[protected-twin packet](../erk12-twenty-beta-protected-twin/README.md);
they depend on this nominal deficit, not on the old donor
matrix. With \((e,x,y)=(2,3,4)/7\) they give the same
quadratic denominator \(F\) and the same middle cubic root
\(z\in(719/1000,720/1000)\).
The new checker separately solves the **literal** chronological
systems with the transmitting rows, not with any physical
prefix array from the sibling packet. It checks the actual
primitive for each of the 17 shapes through five and the
donor rank nine on the first twelve physical rows.
There are again two independent physical error states of the
form \(R/F\) times an affine polynomial, with \(R\) the monic
six-site \(\ell_1\) left-Radau nodal.

The first five active sites are \(0,e,x,y,z\). Add four
nearby partners \(s+1/1000\), \(s=e,x,y,z\). Let \(B_9\)
be their combined nodal. Use the finite reference functional
\(\psi(f)=\mu(f/F^2)\), where \(\mu\) is the exact positive
left-Radau measure through degree ten. At all five nonzero
reference sites \(B_9\) is positive. The three remaining
active sites are the roots of the monic cubic \(J\)
orthogonal through degree two under \(\psi(B_9\,\cdot)\).
The checker certifies three disjoint real signs, every
physical pole and distinctness guard, and degree-fourteen
exactness of the cardinal \(\psi\) row on \(N=B_9J\).
Multiply each mass by \(F(c_i)^2\) to obtain \(p_i\) on
the active sites, with zero on the seven rough sites.
All twelve active \(p_i\) are live in this fixture.

All tail rows use only the first twelve physical donors.
The three last rows are represented in the same formal
cubic quotient; each of its three real roots evaluates it
to one strict row. Exact trace from this quotient sums their
flat contributions. [check.py](check.py) uses literal child
primitives, unordered leaf graft, and exact quotient arithmetic
to check all 572 flat \(p\) payouts. Its separate check of
all 1,205 actual \(\Theta\) annihilations is rational on
the early head and thus does not rely on any flat implication.

~~~sh
python3 -B check.py
sha256sum -c MANIFEST.sha256
~~~

The checked sibling packet **erk12-twenty-beta-protected-twin**
must be in the same parent directory for its generic tree,
polynomial, root and quotient routines. No sibling literal
array or output weights enter this construction.
