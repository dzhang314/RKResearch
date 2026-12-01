# Real twelve-old bank paying the shared-endpoint degree-eight Jacobi contact

This is an exact continuation of the
[three-density twelve-old rank-loss bank](../dirk14-degree-seven-c2-two-anchor-twelve-old-rank-loss/README.md).
It retains its first ten original physical rows, including both
distinct rows at clock $1$, the actual ninth dirty return, and
the first post-ninth quiet row at $p=(9-\sqrt{11})/14$.
Only the last two original old rows are replaced. There is no
new reverse block or assigned weight vector. This is a necessary
**old-side contact** for a possible shared-endpoint completion,
not an order-fourteen result or an upper bound.

The two actual low defects remain $h=Ac^2-c^3/3$ and the
parent packet's normalization $q$ of $Ah$ after removing
its two anchor components. Let $\rho_6=Ac^6-c^7/7$ and
$\alpha=A(c^2q)$. Write $\Lambda(t)=t(t-1)P_6^{(1,1)}(2t-1)$
using the classical Jacobi normalization. The replay checks
its symmetry $\Lambda(1-t)=\Lambda(t)$, its two endpoint zeros,
and its six moments against $1,t,\ldots,t^5$ exactly.

The new row 11 is pure through rooted size seven at a
unique real clock $y$ in

$$
\frac{6382}{100000}<y<\frac{6384}{100000}.
$$

Row 12 is pure at $7/8$. There are still twelve actual
lower-triangular rows, eleven distinct numerical labels,
five distinct literal pure copy sites, and a square feature
decoder $P_7+F_6$ of rank 12. At every pure copy, writing
$X_i=1-c_i$, the literal corrected primitive obeys

$$
X_i\,\rho_{6,i}=\lambda\Lambda(X_i),\qquad
\lambda=\frac{642863+193973\sqrt{11}}{744544416}\ne0.
$$

The original vector rank loss
$\alpha+56\rho_6/65\in hP_1+qP_3$ is retained. This
packet does not claim that any new eight-row fold realizes
the proposed lifted correction.

## Original 3-by-3 contact, without fitting a row

Use $Jf(x)=\int_0^x f(t)\,dt$ and retain the first-ten
data $C=t(t-1)(7t-4)(11t^2-12t+2)/77$,
$P=t(t^3-12t^2/7+6t/7-4/35)$,
and the ninth mark $m=825/401408$ at $d=15/16$.
The existing proper marked donors have $q=P(c)$
except the separate endpoint zero copy and the ninth.
At a prospective pure clock $y$, the new self
has mark zero and the existing pure donor at $p$ also
has mark zero. The centered $(c-1)q$ read kills the
old physical endpoint difference, leaving only
three exceptions to the scalar probe $(t-1)P$.
Set $\delta_d=m-P(d)$, $\delta_p=-P(p)$,
$\delta_y=-P(y)$.

For each donor $u$ among $d,p,y$, let $s_u$ be the
actual row's tap there. The three true tests $C$,
$(c-1)q$, and $65\alpha+56\rho_6$ give respectively
the coefficient columns

$$
\begin{pmatrix}
 C(u)\\
 (u-1)\delta_u\\
 u\{121C(u)+65(u-1)\delta_u\}
\end{pmatrix}.
$$

Their right-hand sides are
$JC(y)$, $JP(y)-J(tP)(y)$,
and $121J(tC)(y)-65J(t(t-1)P)(y)$.
For the last equation use
$\rho_6=\sum s_u\,u C(u)-J(tC)(y)$ and
$\alpha=J(t(t-1)P)(y)+\rho_6+\sum s_u u(u-1)\delta_u$.
These equalities follow from paid scalar degree five
and the actual $A(cq)=0$; they are not imposed high
identities at unknown earlier rows.

Cramer's rule transfers the Jacobi contact
$(1-y)\rho_6(y)=\lambda\Lambda(y)$ to a polynomial
numerator. The replay derives it exactly over
$\mathbb Q(\sqrt{11})$: after removing squares at
$0,1,p$, its monic quotient has degree eight.
It checks opposite signs and strict derivative on
the stated rational bracket, then refines 96 times
with rigorous outward arithmetic. The original
three-by-three determinant is strictly nonzero
at the resulting enclosure. The mass of the
tap to $p$ is also individually nonzero.

The literal row 11 is the solution of the full
nine-equation system on its eight actual off-anchor
predecessors plus self: six scalar moments, two
true marked zero reads, and the actual high rate.
The proven Cramer contact is a consequence of
these original equations and the isolated root,
not a tenth fitted identity. Row 12 has the extra
available pure donor, row 11. Its ten-equation
system imposes these same nine reads plus the
prescribed sixth scalar defect
$\lambda\Lambda(c_{12})/(1-c_{12})$, with the
denominator nonzero by the actual clock. Both
hard inverses and the tap from row 12 to row 11
are certified live by strict interval pivots.

The two appended rows kill the old $F_6$ basis and
integrate scalar children of size at most six.
A rooted induction therefore makes each of their
actual through-seven profiles pure. Explicitly,
a child's earlier stage vector is its scalar
monomial plus a defect in $F_6$ by the exact
first-ten census; at the current row it is pure
by smaller-size induction. Applying the new
physical row, which kills $F_6$ and integrates
that monomial, gives the exact primitive before
taking the root product. Thus all 85 conditions
on the two new coordinates follow exactly, with
no interval equality test. The first-ten profile
vectors themselves are replayed exactly. The
new square feature rank is certified on actual
clock and defect coordinates. Since the three
changed/suffix pure rows have the same exact
$\alpha/\rho_6$ rate as the dirty quotient, the
full-vector rank-loss identity transfers unchanged
from the original first-ten data.

## Replay

Use the canonical rank-loss packet from commit
`0dd33627`; the script also verifies its original replay digest.
Python 3, SymPy, and python-flint are required. All root and
pivot inequalities use Arb's rigorous outward enclosures;
algebraic identities and the first-ten rooted values are
exact rather than tested with a tolerance.

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py | diff -u expected.txt -
```
