# Large finite-field extension of the Ketcheson upper bound

**Status:** written proof adaptation with independent exact rooted-tree
verification of 44 generated tableaux at small prime fields. Not a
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
 |K|>\max\{n(n+1)/2+1,\;2N+n+1\},
\]
admits an explicit tableau of ordinary order at least \(p\) with
at most \(N\) stages. In particular, \(|K|>4p^2\) suffices.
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
The product has total degree at most \(n(n+1)/2+1\).
The elementary polynomial nonvanishing lemma (proved by
induction on the number of variables using the univariate root
bound) assures a choice over \(K\).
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

Requires NumPy and SymPy. No external implementation is vendored.
