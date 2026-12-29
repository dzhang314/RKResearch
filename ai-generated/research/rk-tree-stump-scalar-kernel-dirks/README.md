# Scalar-kernel quotient towers and linear DIRK width

The quotient-feedback result extends from explicit upstream tableaux to
arbitrary lower-triangular upstream tableaux. The key point is that the
new sampler layers occupy later stage indices, so the triangularity
proof requires no new assumption on the old diagonal. Both forms are
now proved using the same relational lemma, retaining the original
theorem names and signatures.

Let $q:B\to S$ be a surjective algebra map over an infinite perfect
field $K$, with $B$ finite-dimensional and nonzero. Suppose the
linear extension $D$ on $B$ induces the extension $E$ on $S$ and
restricts to multiplication by a scalar $a$ on $\ker q$.
If the tree weights for $E$ through order $p$ are realized by an
$s$-stage DIRK tableau, uniformly for all linear output maps, then
those for $D$ have an $s+O_B(p)$-stage DIRK realization. The new
diagonal may differ from the original upstream diagonal.

**Proof.** $D-aI$ annihilates $\ker q$, and hence factors as $Gq$
for a linear map $G:S\to B$. Shift the upstream tableau by $-aI$;
the same output vectors reconstruct the weights for $E-aI$.
The graph quotient-feedback theorem, with zero feedback, appends
$O_B(p)$ sampling stages to realize $D-aI$. Shift back by $aI$.
The old diagonal is restored and the new stages have diagonal $a$.

Consequently any finite tower of surjective algebra maps

$$
B=B_m\longrightarrow B_{m-1}\longrightarrow\cdots
\longrightarrow B_0\simeq K^d
$$

with compatible induced extension operators and scalar action on
each successive kernel has linear DIRK width. The scalars need not
agree. The split base has linear width by ordinary chronological
unrolling. Equivalently, a finite invariant flag of ideals with
split quotient at the base and scalar action on every quotient
layer is sufficient. This gives a useful criterion, not a
classification: a nonsplit recurrent extension which does not
preserve any such ideal flag remains outside the theorem.

For a local algebra with residue field $K$, this criterion applies
whenever $D$ preserves the powers of the maximal ideal and has a
split characteristic polynomial on each successive graded piece.
Indeed, every subspace of $\mathfrak m^j/\mathfrak m^{j+1}$ is an
ideal in the corresponding quotient: multiplication acts there by
the scalar residue. Refine the filtration by a triangularizing flag
for the induced linear operator on each graded piece. Thus over an
algebraically closed field, preservation of the maximal-ideal
filtration suffices; over the reals, one additionally needs the
graded operators to have real spectrum for this flag argument.
This last consequence is a written application of the certified
one-step closure theorem.

## Concrete construction on truncated polynomial algebras

For $B=K[x]/(x^m)$, suppose $D$ preserves each ideal $(x^j)$.
Its matrix in the monomial basis is lower triangular. Each
successive quotient is $K[x]/(x^j)$ and each kernel is
one-dimensional, so the criterion applies without any restriction
on the diagonal coefficients $\lambda_j$.

Here a direct sampler avoids even the initial empty feedback layer.
Start with the one-stage DIRK tableau whose diagonal is $\lambda_0$.
At the $j$-dimensional level, shift by $\lambda_{j-1}$, express the
shifted operator as $Gq$, and append $(j-1)(p-1)+1$ stages. These
stages evaluate the linear polynomial representatives of $G$ at
distinct field elements. They read only the old stages. Interpolate
at the end and retain the coefficients through degree $j-1$.
Each tree of order at most $p$ gives a polynomial at the root of
degree at most $(j-1)(p-1)$. This realizes the entire shifted
prefix exactly. Restoring the diagonal yields the desired
$j$-dimensional extension.

Total stage count:

$$
1+\sum_{j=2}^{m}\left((j-1)(p-1)+1\right)
=m+\frac{m(m-1)}2(p-1).
$$

For $p=1$, one stage suffices anyway. This explicit bound is a
written specialization. The Lean theorem above establishes the
general scalar-kernel closure of linear DIRK width. The exact replay
checks the explicit construction over the rationals for multiple
dimensions, orders and mixed diagonal coefficients against all
target rooted-tree coordinates. These are prescribed finite-algebra
series, not classical RK order conditions.
