# A refined finite lower bound for triangular Runge–Kutta methods

**Status.** Written mathematical proof, not yet formalized in Lean. This
refines the reflected defect-space argument in Marlon Moenius, *Explicit
Runge–Kutta methods of order p need Θ(p³⁄²) stages*, December 2026,
Section 5.1. Moenius's Section 3 already records possible DIRK and
nonautonomous-linear extensions as reviewer remarks; the proof below
establishes these extensions for the sharper bound as well. The coefficient
domain and finite-rank refinements do not change his leading asymptotic
constant.

## Statement

Let `R` be a nonzero commutative unital ring. Consider an ordinary
order-p RK tableau with s stages, with A lower triangular (zero diagonal
is permitted). Order conditions are interpreted in denominator-cleared
form. Then, with

```text
N_j = min(j+1,p-j)
G(N) = min {g in the nonnegative integers : (2g+3)(2g+1) >= N},
```

we have

```text
s >= 1 + sum_{j=0}^{p-2} G(N_j).
```

In particular the liminf of s/p^(3/2) is at least sqrt(2)/6.
The estimate applies to ERK, DIRK and SDIRK. In fact it only needs the
caterpillar order conditions, i.e. those expressible by words in A and C
applied to the all-ones vector (including the quadrature, tall and palm
trees). No ordering of the coefficient field is required.

## Proof

**1. Reduce the coefficient domain to a field.** The tall tree of order p
gives p! times its elementary weight equal to 1, so p! is a unit. Pass to
any maximal-ideal quotient of R. This preserves triangularity and all
denominator-cleared equations. Its characteristic is zero or greater
than p. It suffices to prove the result in this quotient field F.

**2. Separate polynomials from defect vectors using moment pairings.**
Let c=A1 and C=diag(c). In F^s × F[z], generate profiles from (1,1)
by the operations (v,f) ↦ (Av,Jf) and (v,f) ↦ (Cv,zf), where J is
integration from zero, and assign degree one to each operation. Let
Prof_j be the span of profiles of degree at most j, and let D_j consist
of the vectors v for which (v,0) is in Prof_j. Up to the needed order,
the divisions in J are legitimate. The caterpillar order conditions
are precisely the statement that b^T v = integral_0^1 f for these
profiles through grade p−1.

Every polynomial f of degree at most j gives the profile (f(c),f).
If m≤j and j+m≤p−1, then f(c) in D_j for f of degree ≤m implies
(0,f) in Prof_j. Applying the second operation k times gives
(0,z^k f) in Prof_{j+k}, so the first m+1 polynomial moments of f
vanish. The matrix of these moments in the monomial basis is the
Hilbert matrix (1/(a+b+1))_{0≤a,b≤m}. Its Cauchy determinant is nonzero
over F: the numerator contains only nonzero integer differences of
absolute value at most m, and the denominator contains integers from
1 through 2m+1≤p. Therefore f=0. This replaces the real positivity
argument and needs only A,C-word order conditions.

The latter conditions can also be obtained directly from homogeneous
time-dependent linear ODEs: for a word
C^{a0} A C^{a1} ... A C^{ak} 1, consider an acyclic chain
y_i'=t^{a_i}y_{i+1} for 0≤i≤k, y_{k+1}'=0, and initial vector
e_{k+1}. The coefficient of h^{k+1+Σa_i} in the first RK output is
the indicated elementary weight, and the exact coefficient is the
corresponding iterated moment.

**3. Bound each dimension increase by a chronological rank inequality.**
Write g_j=dim D_{j+1}−dim D_j and
u_j=dim(D_j+CD_j)−dim D_j≤g_j. Set m=min(j,p−1−j). As in Moenius's
chronological-coordinate argument, quotient by D_j using first-nonzero
pivots; keep independent evaluation rows in chronological order. This
gives an isomorphism E on polynomials of degree ≤m to F^{m+1}, a
diagonal matrix X of retained nodes, a lower triangular matrix B, and
spaces Γ_C and Γ_A of dimensions at most u_j and g_j, respectively.
For deg f≤m−1,
E(zf)−XE(f) belongs to Γ_C and E(Jf)−BE(f) belongs to Γ_A.

These assertions use only that the original A is lower triangular:
the conjugation by the unit lower triangular pivot change preserves
lower triangularity, and a retained row uses only preceding or equal
retained rows. Strict triangularity is unnecessary.

Set T=E∂E^{-1}. The residual I−BT has rank at most g_j+1 because
f=f(0)+Jf'. For every cut k, the first k unit rows lie in the span of
the first k rows of T plus the row space of I−BT, since B is lower
triangular. It follows that rank T[1..k,k+1..m+1]≤g_j+1.

The refinement is to avoid paying separately for the top monomial in
the multiplication matrix. On polynomials of degree at most m−1 let
d(f)=E(zf)−XE(f). Since (zf)'=f+zf', we have

    (I+XT−TX)E(f) = T d(f) − d(f').

Indeed T E(zf)=E(f+zf'), whereas d(f')=E(zf')−X E(f').
The image on this codimension-one subspace therefore lies in
Γ_C+TΓ_C. Hence rank(I+XT−TX)≤2u_j+1, two less than Moenius's bound.

Apply the paired-block inequality of Moenius, Lemma 5.2:
if X is diagonal, every strict upper cut of T has rank at most q, and
rank(I+XT−TX)=ρ, then N≤(2q+1)ρ. Its proof works over any field:
factor I+XT−TX, choose vectors annihilating the future and past
cut blocks, and pair the corresponding rational functions. The
double-pole coefficients detect a nonzero scalar pairing in each
diagonal block; off-diagonal pairings vanish. The resulting
triangular matrix over F(t) forces the stated rank inequality.
Consequently

    m+1 ≤ (2g_j+3)(2u_j+1) ≤ (2g_j+3)(2g_j+1),

and g_j≥G(m+1).

**4. Sum.** The functional b^T annihilates D_{p−1} and is nonzero
by b^T 1=1. Since D_0=0, s≥1+dim D_{p−1}
=1+Σ_{j=0}^{p−2} g_j. This proves the claim. G(N) is equivalently
max(0,ceil(sqrt(N+1)/2−1)). Summation of its leading square-root
term gives sqrt(2)/6 as the asymptotic coefficient.

## Exact counts

The script in this directory uses integer inequalities only. It
compares the refined lower bound to the rounded original reflected
jump estimate and to the earlier linear lower bound where applicable.
The new summed bound alone is weak at low p; use the maximum with the
other established stage-count results.

### A further finite refinement

For 0≤j≤p−1 choose

    m_j = min(j+1, p−1−j)  if j+1≤floor((p−1)/2),
          min(j, p−1−j)    otherwise.

At an early level one may use m=j+1: if f(c)∈D_j, then (0,f) is
in Prof_{j+1}; its moments through degree m are available since
2m≤p−1. The integration estimate still holds for f' of degree ≤j
because its defect belongs to D_{j+1}. All other rank arguments are
unchanged. Thus g_j≥G(m_j+1). Separation also gives
s≥dim D_J+m_J+1 for every J. Combining these gives the marginally
stronger finite bound

    s ≥ max_{0≤J≤p−1} [m_J+1 + Σ_{0≤j<J} G(m_j+1)].

For p=256 this gives 858 stages. The leading constant is unchanged.

The integer jump also has the simpler expression G(N)=floor(sqrt(N)/2).
For M=floor(sqrt((p+1)/8)), the reflected sum telescopes by layers:

    S(p) = sum_j G(N_j)
         = sum_{k=1}^M (p+2−8k²)
         = M(p+2)−(4/3)M(M+1)(2M+1).

In particular S(p)=(sqrt(2)/6)p^(3/2)−p/2+O(sqrt(p)); the
linear-scale loss is only p/2, in contrast to the −3p/2 in the
paper's unrounded finite corollary. For p≥5, stop at J=p−3 in the
further finite refinement, for a simple closed lower bound

    s ≥ 3+S(p)+G(floor((p−1)/2)+1).

This gives exactly 858 at p=256. The asymptotic coefficient is unchanged.

### A convenient finite constant

The simpler bound L(p)=3+S(p), valid for p≥5, gives s≥p^(3/2)/5
for every p≥141. To verify the infinite tail, let
x=sqrt((p+2)/8) and delta=M+1/2−x, so |delta|≤1/2. Expanding
the closed form gives

    S=16x³/3−4x²+2x/3−8x delta²+(2/3)delta(1−4delta²).

Thus S≥16x³/3−4x²−4x/3−1/3, and for p≥5,

    3+S ≥ (sqrt(2)/6)p^(3/2) − p/2 − sqrt(p)/2.

For p≥256, the coefficient after division by p^(3/2) is at least
sqrt(2)/6−1/32−1/512>1/5. The finite range 141≤p≤255
is checked by 25L(p)²≥p³. This replaces the paper's original
finite coefficient 1/24 by 1/5, at an earlier threshold.

### Explicit methods: use the first stage

When A is strictly lower triangular, the first entry of every profile
(v,f) equals f(0). This holds for the generator and is preserved by
both operations. Therefore (0,f) in a profile space implies f(0)=0.
Write f=z h. Instead of the ordinary Hilbert matrix, test h against
monomials of degrees 0 through m−1 using moments of z h. Their
matrix is (1/(a+b+2))_{0≤a,b<m}, nonsingular by the same Cauchy
determinant argument when 2m≤p. The earlier reflected separation
now holds whenever m≤j and j+m≤p. At early levels m=j+1 is still
allowed if 2m≤p, by the same grade argument.

Take m_j=min(j+1,p−j), except that if m_j>j and 2m_j>p take m_j=j.
The chronological rank argument pays g_j≥G(m_j+1). Maximizing the
separation bound at any J as above gives 863 at p=256. This extra
finite refinement is explicit-only and leaves the universal
asymptotic coefficient unchanged.

### Few repeated abscissae (conditional leading improvement)

Let r=s−number_of_distinct_abscissae. The sparse causal argument of
Moenius's Proposition 5.5(a) extends to lower triangular B, with
one extra allowable support index. A retained index j is good if the
unit row restricted to columns ≥j is in the span of rows T_i with
i≤j on those columns. At most rank(I−BT)=η indices are bad, by
the latest-row independence argument. For good indices the unit row
can use a support of at most q+1 indices i≤j because the relevant
rectangle differs from a strict upper cut by one column.

Use only good indices j that are first occurrences of their
abscissa. With K=ab and L the squarefree polynomial of the support
nodes, take the row polynomial Σ_i α_i a_i L(t)/(t−x_i).
As in the sparse causal argument, its future tests vanish: if the
future node equals a support node, the equal-node relation
a_i b_k=0 for i≠k handles it. At its own node, the test is nonzero:
if j is not in the support, it is −L(x_j); if j is in the support,
only the diagonal term survives, and it is α_j L'(x_j), with α_j≠0
by choice of support. Chronological independence then gives

    number_of_distinct_retained_nodes ≤ ρ(q+1)+η.

For strictly lower triangular B the original stricter support bound
q is available. In either case the leading estimate, using the
refined ranks and at most r repeated retained nodes, is
m+1−r≤2g_j²+O(g_j+1). Combining with the unconditional estimate
m+1≤4g_j²+O(g_j+1), a sequence of tableaux with r≤αp+o(p) has
asymptotic lower constant at least

    (2sqrt(2)/3)[(1/2−α)^(3/2)+α^(3/2)],  0≤α≤1/4.

This follows by integrating twice over 0≤t≤1/2 the maximum of
sqrt(t)/2 and sqrt(max(0,t−α)/2); they cross at t=2α.
For α≥1/4 the unconditional constant sqrt(2)/6 remains.
In particular o(p) repeated stages suffice for the stronger
constant 1/3. This is a conditional improvement, not an
unconditional change to the leading constant.

For continuous methods of uniform order p, separation is available
at m=j through every level j≤p−1 because a zero-stage profile has
zero primitive at every output time. For pairwise distinct nodes
the same sparse rank estimate therefore gives the stronger
conditional coefficient sqrt(2)/3, for both ERK and DIRK.
