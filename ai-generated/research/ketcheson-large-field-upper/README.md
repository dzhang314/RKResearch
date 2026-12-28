# Large finite-field extension of the Ketcheson upper bound

**Status:** written proof adaptation with independent exact rooted-tree
verification of 44 generated tableaux over prime fields and 44 over
prime-square residue rings. Not a
Lean certificate. The original construction and stage count are
[Ketcheson's nonlinear proof](https://github.com/ketch/high-order-RK-AI/blob/f399ff8e83a7cedc0bdcd4ced1b50e5b10e698c3/realization/nonlinear/PROOF.md)
at revision f399ff8e83a7cedc0bdcd4ced1b50e5b10e698c3, steps 1–7,
using the [generic spanning lemma](https://github.com/ketch/high-order-RK-AI/blob/f399ff8e83a7cedc0bdcd4ced1b50e5b10e698c3/realization/quadratic/lower/NOTES.md).
We use the construction without altering its stage count.

## Statement

Let \(p\ge3\), \(n=\lfloor(p-1)/2\rfloor\) and
\(N=\lfloor(2/3)p^{3/2}+3p\rfloor\). Every field \(K\) of
characteristic zero or greater than \(p\), with cardinality
\[
 |K|>2N+n+1,
\]
admits an explicit tableau of ordinary order at least \(p\) with
at most \(N\) stages. The sufficient field size is \(O(p^{3/2})\).
The same upper bound applies to DIRK, with zero diagonal.
For admissible finite fields in this range this improves the
previous universal leading upper coefficient from \(4/3\) to
\(2/3\); it does not assert the sharp real coefficient
\(\sqrt2/3\) over every such field.

## Changes from the original proof

We check the two uses of characteristic zero: the nonzero generic
determinants and the existence of a point outside finitely many
exceptional loci. The algebraic row recursions themselves need only
the integers through \(p\) to be invertible.

### Generic moment functionals

In any dense generation or the endpoint's auxiliary linear system,
the maximum front \(K'\) is at most \(n\), and the maximum polynomial
degree \(h'=K'+r_{K'}-1\) satisfies \(h'\le 2K'-1<p\).
Here \(r_i\) is the smallest \(r\) with \(r(r+1)/2\ge i\).
In the cited spanning lemma, the determinant of size \(f\) at a
front \(f\) is computed on monomials of degrees \(1,\ldots,f\).
Its entries are linear functions of the moment coordinates
\(\nu_d=\nu(t^d)\). The unique lowest term after
\(\nu_d=z^{d^2}\) has coefficient equal, up to sign, to a product
of Vandermonde differences divided by products of positive
integers not exceeding \(h'\). Every factor is nonzero in \(K\).
The rearrangement argument for the unique lowest term is an integer
argument, independent of characteristic. Thus the determinant is a
nonzero polynomial over \(K\), of total degree \(f\).

Choose a single \(\nu\) for the entire generation by multiplying
one such determinant at each needed front, together with the
nonzero linear form \(\psi_1(t)\) for the \(q=0\) initial layer.
At the first occurrence of front \(f\), the layer index is
\(f+r_f-1\), so the rows of the determinant can be grouped by
\(s=0,\ldots,r_f-1\). For a common integral shift \(L\), the entry
in column \(d\) of such a row is a scalar multiple of
\(\nu_{d+s+L}\). A fixed variable \(\nu_x\) occurs in at most
\(r_f\) columns (namely \(d=x-s-L\) in range). Each monomial of
the determinant therefore has degree at most \(r_f\) in that
variable, regardless of cancellations. The product of the front
determinants and the possible initial factor has separate degree
at most \(1+\sum_{f=1}^{n}r_f\). By step 4 of the source,
this is at most \(1+(2\sqrt2/3)(n+1/6)^{3/2}\), hence at most
\(1+p^{3/2}/3<2N+n+1\).
The elementary polynomial nonvanishing lemma in separate
degrees (proved by induction on the number of variables using
the univariate root bound) assures a choice over \(K\).
This improves the earlier quadratic total-degree estimate.
No separate generic moment restriction is required for changing
the polynomials in a layer to their monic bases.

### Layer stages and free stages

In each layer, the nonzero null row of the previous front gives
a nonzero partial fraction function
\[
 \phi(x)=\sum_{s}\frac{\varepsilon_s}{c_s-x}.
\]
Its numerator is a nonzero polynomial, because the existing
clocks are distinct and at least one residue is nonzero; its
degree is at most the number of those clocks minus one.
When choosing a new clock, the exclusions are the previously
chosen clocks, the roots of that numerator, and the fixed forbidden
clock \(1\) in the auxiliary linear system. There are fewer than
\(2N+1\) exclusions. After the clocks of a layer are chosen,
each new normalization \(z_s\) is affine in the same parameter
\(\theta\) with nonzero slope (step 3 of the source).
At most \(N\) values of \(\theta\) are excluded.

The free-stage row of step 3 can be chosen nonzero on every
coordinate on which the old row space is not identically zero:
each coordinate removes one proper linear hyperplane, and there
are at most \(N\) of these. Its normalization removes one value
of the free scalar \(\beta\). The surplus-kernel construction at
nontriangular fronts in step 3' is pure dimension counting.
The dense predictor's initial evaluation nodes also require
only distinctness and avoidance of zero. These choices all
exist under the stated cardinality assumption.

### Endpoint without real positivity

In step 5 let \(e=p-n-2\le n\). The pairing
\[
 (a,g)\longmapsto\int_0^1 t\,a(t)\,g(1-t)\,dt
\]
on polynomials of degrees at most \(n,e\) is a formal integral
of monomials. On the subspace of degree at most \(e\) on each side,
change the second basis by reflection. The matrix is
\(1/(i+j+2)\), \(0\le i,j\le e\). Its Cauchy determinant is a
quotient of nonzero products: all denominators are at most
\(2e+2\le p\) and all differences are nonzero. Thus real positivity
is unnecessary.

For a coordinate of the auxiliary row \(\rho\) that is determined
by its functional, the requirement \(\rho_s\ne0\) is the
nonvanishing of a polynomial in the \(n\) interpolation clocks.
It is multiaffine because \(\pi(t)=t\prod_{i=1}^n(t-x_i)\).
It is nonzero: the coefficients of this product as a polynomial
in the \(x_i\) include, up to sign, every monomial \(t,\ldots,t^{n+1}\);
vanishing identically would therefore contradict the pairing's
nondegeneracy for the fixed nonzero functional representative.
Multiply the required polynomials (at most \(N\)) by the
noncollision factors between interpolation clocks, their zero
clock, and at most \(N\) reflected auxiliary clocks. The degree
in each variable is at most \(2N+n+1\), so the same nonvanishing
lemma, in its separate-degree form, gives a valid choice.
All remaining adjustable coordinates of \(\rho\) can be made
nonzero by avoiding at most \(N\) proper affine hyperplanes in
its row-space fibre.

The formal Taylor argument and degree bounds now work over \(K\)
through grade \(p\). In particular the finite tree-coordinate
polynomial field, with a component for each rooted tree and the
product of its root-child coordinates as RHS, gives the rooted
order identities directly over the field. Its exact trajectory
has the tree-factorial monomials as coordinates, with the same
integers through \(p\) inverted. There is no appeal to analytic
smooth functions or to polynomial identities deduced from a
possibly small field's set of points. The stage count is unchanged.

## Extension to semilocal rings

The same stage bound holds for a nonzero commutative unital ring
\(R\) with finitely many maximal ideals, provided \(p!\) is
invertible and each maximal residue field has cardinality
greater than \(2N+n+1\). In particular this includes the
localization \(\mathbf Z_{(\ell)}\), the \(\ell\)-adic integers,
and every \(\mathbf Z/\ell^k\) for every eligible prime \(\ell\).
It also covers composite moduli all of whose prime factors are
eligible. The argument does not require completeness or
Hensel lifting of a finished tableau.

At each construction step, make the needed parameter choices
in each maximal residue field. The Chinese remainder theorem
lifts these choices simultaneously to \(R\). An element nonzero
in every maximal residue field is a unit. Therefore all the
interpolating clock differences, selected normalizations,
and paid integers are invertible. The generic moment determinant
can be selected by the same symbolic minor in every residue
field, hence its lifted value is a unit in \(R\).

More generally, every matrix \(F\) that maps available row
parameters to the required moments and is surjective in each
residue field admits a right inverse. Lift the residue right
inverses simultaneously to a matrix \(S_0\) over \(R\).
The determinant of \(FS_0\) is a unit because its image is one
in every residue field. Thus \(S=S_0(FS_0)^{-1}\) gives \(FS=I\).
In particular, the row equations are solved exactly over \(R\).

The surplus-kernel argument at a nontriangular front must not
use dimension over \(R\). Instead, work in the free parameter
module on the selected rows and the origin row. The operator
\(I-SF\) is a projector onto the exact kernel. In each residue
field choose a nonzero kernel vector, lift these parameters by
the Chinese remainder theorem, and project with \(I-SF\).
The exact null row then has nonzero image in every residue
field, since the triangular stage rows have unit pivots and
remain independent there. Its partial-fraction numerator is
nonzero in every residue field, allowing the next layer's
clock selection. At free stages, the row coefficients
satisfying the support constraints and the allowable
normalization parameter are likewise chosen and lifted from
the residues, using only the already permitted row parameters.

For the endpoint, lift the interpolation clocks chosen in
the residues first. The basis row with the required moment
functional is then obtained over \(R\) by the right inverse.
The difference between its residue and the desired full-support
row is a residue kernel vector; lift these differences and
apply the same kernel projector. Thus the row has the exact
prescribed moment functional and every required coordinate is
a unit. The remaining interpolation and probe operations are
identical ring identities. The Taylor calculation on the
universal tree-coordinate field uses only the paid integer
units and the specified interpolation and normalization units,
so the resulting cleared tree equations hold in \(R\).

This extension is a written proof. The prime-square replay
below independently tests unit-pivot construction and full
rooted order on local residue rings, not the general semilocal
lifting theorem.

## Exact replay

The included replay imports only the original constructor, not its
tree checker. It independently enumerates child multisets of
rooted trees, checks the counts, strictly lower triangularity,
actual nodes \(A\mathbf 1\), and every cleared order equation
through \(p\). For each \(p=3,\ldots,13\), use the smallest prime
above the stated cardinality bound and four seed groups.
Random generic choices of the original constructor may fail;
retry the construction, with at most 20 attempts per seed group.
All 44 successful tableaux satisfy every order condition.
The log includes the actual number of attempts. The replay
does not prove the all-order bound; the preceding degree
argument supplies that part.

To reproduce, obtain the pinned revision of the original repository,
then run:

    python replay.py /path/to/high-order-RK-AI/realization/checks/cgpt_count_bound_a/code

For the local-ring check, use the same command with the extra
argument `--prime-power`. It replaces the field inverse-array
and elimination routines by unit inverses and unit-pivot
elimination, verifies the actual left inverses and kernel rows,
and constructs all coefficients afresh modulo the prime squared.
The 44 successful local-ring tableaux passed the independent
full-tree test; see [replay-prime-power.txt](replay-prime-power.txt)
for the seed-group retry counts. The cap is 1,000 attempts per
seed group for this check.

Requires NumPy and SymPy. No external implementation is vendored.
