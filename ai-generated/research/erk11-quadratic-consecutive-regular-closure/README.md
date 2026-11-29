# The regular consecutive-clean quadratic collision is impossible

**Real result.** In the maximal all-live rank-two nonhalf \(N=10\)
genuinely quadratic chart with seven distinct active clean clocks,
there is no placement with \(u,v\) at physical rows \(10,11\).
By the [eleventh-row law](../erk11-nonhalf-eleventh-endpoint-law/README.md),
\(v=c_{12}\). The [zero-slope and earliest-width proof](../erk11-quadratic-consecutive-clean-slope/README.md)
and [zero-adjoint proof](../erk11-quadratic-consecutive-zero-adjoint/README.md)
already exclude \(a_0=0\), \(E=0\), and \(t=3/4\); this packet excludes
the whole remaining regular branch. Earlier clean indices are
not assumed monotone as scalar clocks. Other distinct quadratic
chronologies and the overall real ERK11 interval **17–18** remain
open.

## 1. The actual null line supplies a smaller mixed equation

Use the nine effective coordinates, six-dimensional uniform
scalar polynomial subspace \(P_5\), and three-dimensional
nondegenerate complement \(\mathcal V=P_5^\perp\) from the
[carrier quotient](../erk11-nonhalf-five-clean-carrier-quotient/README.md).
The concrete \(f=A(C^2U)-\mathcal I(X^2Q)(C)\) is a grade-five
pure vector of zero weighted square; its known values at the
first three clean clocks are \(0,-I_2(r),r I_1(s)-I_2(s)\),
with \(I_j=\mathcal I(X^j Q)\). The backward residual \(g\)
annihilates \(E_5\), lies in \(\mathcal V\), and satisfies
\(\langle f,g\rangle_b=0\) by the original paid grades \(6+4\).
No ordinary order of the reverse tableau is assumed.

Put \(K=(X-\theta)(X-1)\). For original unnormalized \(Q\),
\(J_*=\mathcal J(QK)=(4t-3)J_1/2+(X-v)W_1/2\), by the two
exact primitive weights and \(v=c_{12}\). At \(v\) and
\(\theta\), \(g=-J_*\), because \(UK\) kills the two late
clean inputs (and the lower adjoint pure bridge is zero at
clean sites). At 1 the actual residual vanishes.
Consequently on \(t\ne3/4\) we can normalize \(g(\theta)=1\),
and then
\[
                   g(v)=t^3(6t^2-15t+10),\qquad g(1)=0 .
\]
This only divides by the live \(g(\theta)\), not by \(g(0)\)
or \(1-36b_0\).

Let \(p_0\) be the projection of the literal origin unit \(e_0\)
onto \(\mathcal V\). It equals
\(e_0-b_0\mathcal K_5(0,C)\) with the uniform degree-five
reproducing kernel \(\mathcal K_5\). In particular
\(p_0(1)=6b_0\ne0\).
If \(f\ne0\), the orthogonal plane of \(f\) in \(\mathcal V\)
contains both \(p_0,g\), which are independent since \(g(1)=0\)
and \(g(\theta)=1\). It also contains \(f\), since \(f\) is
null. Thus the determinant of their evaluations at \(0,r,s\)
vanishes. If \(f=0\), the same determinant is zero trivially.
No use of a possibly singular origin-norm pivot occurs.

Write \(\mathcal L\) for the Lagrange weight numerator of
the full monic-up-to-scale finite hull \(F_9\), and \(R_g\)
for the degree-two barycentric numerator calibrated by the
three known \(g\) values. Thus \(g(x)=R_g(x)/\mathcal L(x)\).
As in the earlier three-coordinate square packet,
\(b_x=\mathcal L(x)/F_9'(x)\) for any effective finite site.
With \(U_0=F_9'(0)-36\mathcal L(0)\), the cleared determinant
equation is
\[
\begin{split}
 0={}&f(r)\mathcal L(r)
       [U_0R_g(s)+R_g(0)\mathcal L(s)\mathcal K_5(0,s)]\\
    &-f(s)\mathcal L(s)
       [U_0R_g(r)+R_g(0)\mathcal L(r)\mathcal K_5(0,r)] .
\end{split}
\]
Replacing the evaluation triple by another separated triple
does not supply an independent determinant; all describe the
same three-dimensional dependence. The exact replay instead
combines this equation with the original **paid square** and
the independent actual row-ten chronology.

## 2. The two exact axes and the coefficient proof

Keep \(a_1-sa_0=0\) from the literal first-ten cut and the live
ordinary determinant \(D\). Reducing both square and determinant
in the actual quadratic relation
\(s^2-(S/D)s+T/D=0\) gives affine remainders.
Substitute the chronological \(s=a_1/a_0\) by multiplying their
respective constant/linear coefficients by \(a_0,a_1\), without
a division by a remainder slope. There are three bivariate
necessary numerators:
\[
 \begin{aligned}
 F_0&=Da_1^2-Sa_1a_0+Ta_0^2 &&\text{degree }(20,22),\\
 F_S&=\text{three-coordinate square numerator} &&\text{degree }(123,115),\\
 F_R&=\text{null-line ratio numerator} &&\text{degree }(65,62).
 \end{aligned}
\]
The square uses the \(3\)-by-\(3\) Gram from the previous packet,
so no inverse in the full nine-node hull is constructed.
The actual guards are the live earliest \(E\), slope \(a_0\),
ordinary two-charge determinant \(D\), active distinct clean
and virtual sites, and their live finite Lagrange weights.
Their invertibility justifies the rational specialization.

The degree-3902 and degree-2070 exact pair projections from
\(F_0\) versus \(F_S,F_R\) in either direction are computed
from primitive integer bivariate input polynomials by
bounded CRT. For polynomials \(A,B\) with eliminated-variable
degrees \(m,n\), every coefficient of their padded Sylvester
determinant is bounded in absolute value by
\[
                 \|A\|_1^{\,n}\|B\|_1^{\,m}.
\]
Indeed the polynomial coefficient \(\ell_1\) norm is
submultiplicative, and the permutation sum of products of
entry norms is bounded by the product of row sums; each
row has entries from one shift of \(A\) or \(B\).
In the retained variable the determinant degree is at most
\(n\deg_X A+m\deg_X B\). Here this explicit bound is
5006 for \(F_S\), 2670 for \(F_R\), on **each** axis.
The replay uses only primes preserving the input eliminated
degrees, so each modular determinant is the reduction of
the same padded integer determinant. The CRT product exceeds
**twice** the proven coefficient bound, fixing every integer
coefficient uniquely by its centered residue. This is not a
modular or numerical root inference.

The resulting monic common projection gcds both have degree
1092. After removing the following factors, each has the five
nontrivial irreducible families \(40,70,89,92,99\) of respective
multiplicities \(2,1,4,1,1\):
- \(r\)-axis: \(r^{22}(r-1)^5(r-3/4)^{200}
  (r^2-8r/3+2)^{84}\).
- \(y\)-axis: \(y^{168}(y-1)^5(y-3/4)^{200}\), and one
  **additional distinct degree-22 factor of multiplicity one**.

The \(r\) quadratic is strictly positive; \(r=0,1\) and
\(y=0,1\) violate the distinct/active width hypotheses.
Direct specialization \(r=3/4\) of all three equations has
common gcd \((y-3/4)^8\), contradicting \(E\ne0\).
There is no assumption that the remaining \(y\) factors form a
mere copy of the guard family.

## 3. Finite joint guard existence and full real matching

The independent, much smaller guard systems are as follows:
| exact \(r\) factor degree | two guard polynomials | excluded physical necessity |
|---:|---|---|
| 40 | \(a_0,\ a_1\) | live slope |
| 70 | \(a_1,\ T\) | \(s=a_1/a_0\ne0\) |
| 92 | \(a_1-r a_0,\ Dr^2-Sr+T\) | \(s\ne r\) |
| 89, 99 | \(D,\ a_0T-a_1S\) | live ordinary pivot \(D\) |

For each row of this table, the assigned \(r\) factor **divides**
the exact eliminated \(y\)-resultant of the indicated pair,
and the leading coefficient in \(y\) of its first equation is
coprime to that factor. Hence for each such real \(r\) there
exists an actual **common finite complex \(y\)** of the two
guard polynomials. This excludes a purely projective root.

The opposite guard projections give exact candidate \(y\)
roots in their own degree-40, 70, 92, 89, 99 factors (the
same as the corresponding exact physical projection factors)
and some among \(0,1,3/4\). The replay forms their union with the
**full** exact \(y\)-gcd inventory, including its separate
degree-22 factor, and isolates each complex root to a disjoint
box at 512 bits. There are 415 complex \(y\) boxes, of which 57
are allowable real candidate boxes (excluding exact \(0,1\)).
The first added degree-22 factor is not discarded by projection
comparison; every one of its possible real pairs is explicitly
included in the same filter.

The five real \(r\) factor counts are \(4,8,17,10,11\),
respectively in orders \(40,70,89,92,99\).
For every one of these 50 real \(r\) roots, the directed
evaluation over **all** complex boxes of its own guard projection
leaves exactly one possible guard \(y\), which is real.
This, with exact finite existence, proves a jointly feasible
guard pair. Independently the filter of **all** real \(y\)
candidate boxes by \(F_0,F_S,F_R\) leaves precisely this very
box, and rejects the other 2800 real pairs by strict interval
tests. Since the boxes isolate each root of the common union,
these are exact guard matches, not approximate equality of
two roots from distinct projections. The forbidden conditions
above exclude all 50 remaining widths, proving the claimed
regular closure.

## Replay and exact archives

Run `python replay.py` (Python FLINT 0.9.0 and SymPy 1.14.0,
with assertions enabled) for full bounded CRT and directed
matching. The number of workers defaults to three. The run
prints elapsed time and separate maximum single-process
parent/child RSS. It writes no large coefficients into the
packet by default; `--write-axes PATH` is available for an
external exact archive.

An independent archive path, `--verify-axes PATH`, checks the
supplied complete integer projections against exact integer
Sylvester resultant evaluations at **5007** distinct retained
points for each square-axis polynomial and **2671** for each
ratio-axis polynomial. At every point the specialized eliminated
degrees are checked; points with a leading drop do not count.
With the explicit degree bounds above, equality at this many
distinct points is an exact polynomial identity proof, not a
probabilistic or sampled certificate. Archive availability
saves regeneration of coefficients; the full exact check can
still take minutes. Merely reading or hashing an archive
would not independently verify its arithmetic. Exact
projection files are not committed here because of their size.

The Lean scalar file checks the cleared coordinate determinant,
real quadratic positivity, and integer uniqueness core; the
full rooted and computational proof is given separately.
