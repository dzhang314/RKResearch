# Full-support L1 saturation for all rooted trees

Let \(\mathcal E_n\) denote the
[Euclidean principal-error minimax norm](../erk-accuracy-euclidean-minimax)
on the conventional coefficients \(\mathbf e\) of trees of order
\(n\). Every pointwise derivative through order \(n-1\), including
the vector-field value, has induced Euclidean norm at most one.
The dimension is unrestricted. By the triangle inequality
\(\mathcal E_n(\mathbf e)\le\|\mathbf e\|_1\).

**Theorem.** For \(n\ge5\), among the full-support coefficient
vectors of grade \(n\), exactly \(2^{2n-3}\) sign patterns attain
this upper bound, regardless of the nonzero coefficient magnitudes.
Each such pattern is realized by a polynomial field on the real
plane. The first derivative is a quarter-turn or a reflection,
and the higher derivatives are orthogonal maps composed with
complex multiplication of their arguments.

This extends the
[grade-five classification](../erk-accuracy-stump-gram-relaxation/grade5-saturation.md)
to all grades, including nonlinear trees. It does not compute the
minimax value when it is strictly below L1. For sparse profiles
the two planar families are sufficient witnesses, not a necessary
classification. For profiles supported only on the inclusive
caterpillar class the [separate sign criterion](caterpillar-exact.md)
is exact.

## Proof

### 1. Every lower tree lies on its tall-tree line

Write \(J=Df(0)\), and let \(\mathbf u_j\) be the elementary
differential of the tall tree of order \(j\):

\[
       \mathbf u_j\coloneqq J^{j-1}f(0). \tag{1}
\]

Attainment follows from the finite-dimensional reduction in the
minimax theorem. If L1 equality holds, every grade-\(n\) elementary
differential is a unit vector, collinear with \(\mathbf u_n\).
Normalize its sign by the sign of the tall-tree coefficient.
For any tree \(t\) of order \(j<n\), its unary extension to
order \(n\) gives

\[
       J^{n-j}F_t(0)=s_t\mathbf u_n,\quad s_t\in\{-1,1\}. \tag{2}
\]

The same contraction maps \(\mathbf u_j\) to \(\mathbf u_n\).
Both inputs must have norm one. A linear contraction preserving
the norms of two vectors preserves their inner product, since
\(I-K^TK\succeq0\) kills each vector on which equality holds.
Consequently

\[
                 F_t(0)=s_t\mathbf u_j. \tag{3}
\]

The statement includes the tall trees with sign \(+1\), so all
\(\mathbf u_j\) are unit. The signs in (3) are determined by the
given normalized grade-\(n\) profile through (2).

### 2. Either a constant sign table or an invariant plane

Put \(T_k=D^kf(0)\). For a tuple of positive integers
\((i_1,\ldots,i_k)\) with \(1+\sum i_j\le n\), define
\(\beta_k(i_1,\ldots,i_k)\) by evaluating the tree whose children
are the tall trees of those orders:

\[
       T_k(\mathbf u_{i_1},\ldots,\mathbf u_{i_k})
       =\beta_k(i_1,\ldots,i_k)\mathbf u_{1+\sum i_j}. \tag{4}
\]

Each \(\beta_k\) is a sign, and by multilinearity all other tree
signs follow by multiplying the child signs and this sign.

If each \(\beta_k\) is constant on its domain, the configuration
can already be realized in the complex plane: take \(f(0)=1\),
\(Jz=iz\) and \(T_k(z_1,\ldots,z_k)=\beta_k i^k z_1\cdots z_k\)
for \(k\ge2\). The latter output equals
\(\beta_k\mathbf u_{1+\sum i_j}\) on the indicated tall inputs.
In the next step these are included in the quarter-turn family.

Otherwise some sign table changes between two tuples differing
by one consecutive grade in a single input. Indeed its domain
is connected by decreasing coordinates one at a time to
\((1,\ldots,1)\). With the other inputs fixed, \(T_k\) is a
linear contraction preserving the norms of these two inputs.
Every consecutive pair \(\mathbf u_i,\mathbf u_{i+1}\) has the
same inner product \(\rho=\langle\mathbf u_1,\mathbf u_2\rangle\),
since the shift by \(J\) preserves norms on these pairs.
Thus (4) gives \(\rho=-\rho\) at the change of sign, or
\(\rho=0\).

The following simple consequence of bilinear contractivity
will be used twice. If \(\mathbf x,\mathbf y\) are orthonormal
and \(B\) is a symmetric bilinear contraction with
\(B(\mathbf x,\mathbf x),B(\mathbf x,\mathbf y),B(\mathbf y,\mathbf y)\)
all unit, then

\[
       B(\mathbf y,\mathbf y)=-B(\mathbf x,\mathbf x). \tag{5}
\]

To prove this, apply the norm bound to
\((\mathbf x+\mathbf y)/\sqrt2\) and
\((\mathbf x-\mathbf y)/\sqrt2\) in both slots.
Adding their squared norm inequalities yields
\(\|B(\mathbf x,\mathbf x)+B(\mathbf y,\mathbf y)\|^2
 +4\|B(\mathbf x,\mathbf y)\|^2\le4\).

Now use \(B=T_2\) with the orthonormal pair
\(\mathbf u_1,\mathbf u_2\). Since \(n\ge5\), all three
bilinear outputs are unit by (4), and for some signs \(a,d\),

\[
       a\mathbf u_3=T_2(\mathbf u_1,\mathbf u_1),
       \qquad d\mathbf u_5=T_2(\mathbf u_2,\mathbf u_2). \tag{6}
\]

Equation (5) implies \(\mathbf u_5=-ad\mathbf u_3\).
The contraction \(J^2\) preserves norms on the span of
\(\mathbf u_1,\mathbf u_3\), and maps them to
\(\mathbf u_3,\mathbf u_5\); hence

\[
       \mathbf u_3=\eta\mathbf u_1,\qquad
       \eta\coloneqq-ad\in\{-1,1\}. \tag{7}
\]

The plane with orthonormal basis \(\mathbf u_1,\mathbf u_2\)
is therefore \(J\)-invariant. Identifying these vectors with
\(1,i\), respectively, gives \(Jz=iz\) for \(\eta=-1\)
and \(Jz=i\overline z\) for \(\eta=+1\).
Every tall differential lies in the plane and equals one of
\(1,i,-1,-i\).

### 3. Complex multiplication determines the other signs

Fix \(2\le k\le n-1\). For the binary tuples that can occur
within order \(n\), set

\[
       \mathbf w_j\coloneqq T_k(
          \underbrace{1,\ldots,1}_{k-j},
          \underbrace{i,\ldots,i}_{j}),
       \qquad 0\le j\le\min(k,n-1-k). \tag{8}
\]

These vectors have norm one and lie in the same plane by (4).
In particular \(\mathbf w_0\) is a signed
\(\mathbf u_{k+1}\), and \(\mathbf w_1\), when defined, is a
signed \(\mathbf u_{k+2}\). They are perpendicular.
Fixing \(k-2\) of the inputs, apply (5) whenever both
\(\mathbf w_j,\mathbf w_{j+2}\) are defined. It gives

\[
                          \mathbf w_{j+2}=-\mathbf w_j. \tag{9}
\]

Every tuple in (4) consists of signed \(1\)'s and \(i\)'s;
each \(i\) costs at least one excess order beyond a leaf.
It therefore reduces, up to sign, to one of the binary tuples
in (8). Consequently \(T_k\) on all the inputs needed for
computing the tree signs agrees with the map

\[
                        Q_k(z_1\cdots z_k), \tag{10}
\]

where \(Q_k\) is the real orthogonal map taking \(1\) to
\(\mathbf w_0\) and \(i\) to \(\mathbf w_1\), choosing either
perpendicular image when the latter is undefined.
Conversely any such map is a symmetric multilinear contraction:
the magnitude of the complex product is the product of the
input magnitudes. The choices for different \(k\)'s can be
realized simultaneously by a Taylor polynomial, with constant
value 1 and first derivative \(J\).

### 4. Counting the distinct patterns

For either fixed mode in (7), the signs of \(\mathbf w_0\)
and \(\mathbf w_1\) may be selected independently for
\(k=2,\ldots,n-2\); at \(k=n-1\) only the sign of
\(\mathbf w_0\) is visible. They give \(2^{2n-5}\) distinct
relative sign patterns: each sign is recoverable from (2)
applied to the corresponding tree of (8). The two modes
are disjoint, since (6) and (7) recover the mode from those
relative signs. For the constant-table family from step 2,
the quarter-turn realization also obeys (7), (8) and (10).
Thus no third family or additional sign pattern is needed.

Finally, multiplying every coefficient sign by \(-1\) does
not change L1 saturation. The two overall signs, two modes,
and \(2^{2n-5}\) relative patterns per mode give
\(2^{2n-3}\) full-support patterns. \(\square\)

## Exact diagnostic

For a full-support sign vector, normalize by the tall-tree
sign, read the lower tree signs from unary prolongations (2),
and recover \(\eta\) from (6). Read the signs of the zero- and
one-\(i\) input tuples in (8) from the same prolongations,
and evaluate the resulting planar derivative tensors once
by recursion. Comparing with the input profile is a necessary
and sufficient test, with work proportional to all lower
tree data. No optimization over continuous variables is needed.

The accompanying checker independently enumerates all planar
sign families and checks the direct test. Counts for grades
5–9 are respectively 128, 512, 2048, 8192 and 32768. Each
is out of all \(2^{T_n}\) patterns, where the tree counts
are 9, 20, 48, 115 and 286. Only enumeration of the realizing
families is needed at the higher grades; the necessity proof
above excludes other full-support patterns. No Lean
formalization is claimed.

The checker also compares every one of the 512 grade-five
sign patterns against the older two independent sign-equality
conditions, not just the total counts. All agree. On the
existing exact-rational, ten-method order-five panel, all
seven full-support profiles have strictly smaller minimax
than L1. The Dormand–Prince 5 profile (11 nonzero entries
out of 20) has a planar saturating witness, so its minimax
equals L1. The Butcher RK65 and DVERK 65 order-five outputs
have partial support and no witness within the two planar
families; their full saturation status remains unresolved.
This is a support-specific mathematical audit of existing
tableaux, not a new error-prediction experiment.
