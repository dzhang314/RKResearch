# A nonzero grade-six live bridge cannot rescue the regular 8+9 Hermite release

This is **not** the [pure-band zero-bridge proof](../dirk13-eight-plus-nine-ordered-obstruction/README.md)
or the [nine-old/eight-new nonzero-bridge theorem](../dirk13-nine-plus-eight-bridge-obstruction/README.md).
There are now nine new coordinates, and the seven scalar moments leave a
genuine *two*-dimensional annihilator. Its square can actually be paid.
The additional **true cubic adjoint**, not the scalar isotropy alone,
rules the construction out at order 13 over every ordered field.

Use the [actual eight-input two-copy Hermite bank](../dirk13-two-free-copy-eight-bank/README.md)
at any nonsingular copy ratio. Write B=X(X−a)(X−b), F=B², sigma=F'.
The old weighted stages, if any, are restricted to the origin and the two
genuine integrated copies. Take nine mutually distinct new ordinary
lower-triangular rows, all of nonzero weight, at clocks disjoint from
the three copies and ending at the true clock 1. The physical extension
is EJ D z_old + N(z_new−E D z_old). **Do not impose N sigma=F.**
Instead let v=N sigma−F evaluated at the nine new clocks.

For a true size-six tree the pure size-six new input has monomial
eta X⁵ whereas the eight-input decoder yields eta X⁵−alpha sigma.
Its actual integration error on the new live rows is alpha v. It
vanishes on the old copies because both sigma and its primitive vanish
there. Some alpha is nonzero on the full domain of the old bank. By
subtracting eta times the pure star c⁵ one gets a rooted difference
whose primitive is alpha v on new rows and zero on every old output.
At order 13 the scalar products with c^k and its own square imply

    sum w_i v_i x_i^k=0 (0≤k≤6),     sum w_i v_i²=0.

Let D9 be the nodal hull of all nine new clocks. The first equations
are **equivalent** to w_i v_i=(u+v x_i)/D9'(x_i), for arbitrary
scalars u,v (here v in the affine numerator is a scalar, not the
bridge vector). The self-product is the quadratic in (u,v) with
entries M_j=sum x_i^j/[w_i D9'(x_i)^2], j=0,1,2.

### A paid scalar-only example

`scalar.py` finds a rational twelve-site rule exact through degree
12, with old sites 0,1/3,2/3. The nine new sites, terminal last,
are 1/12,1/6,1/4,5/12,1/2,7/12,3/4,1211257/1302210,1. All
weights are nonzero. The last proper node is the ratio of moments
of the eleven-node hull, so adjoining it makes the full degree-12
nodal integral zero; the cardinal weights independently verify all
13 necessary scalar moments. The exact output `scalar.txt` has
M₀≠0 and M₁²−M₀M₂>0. Taking v=1 and
u=(−M₁±sqrt(M₁²−M₀M₂))/M₀ produces two genuine nonzero real
bridge directions paying the seven moments **and** the square.
There is no order-13 physical tableau attached to this scalar example.

### Actual size-seven image and signed cubic contradiction

For size-seven trees the new stage vector is the exact scalar
monomial except for alpha v in the single-child cases above. It equals
the exact monomial at every old copy. Thus its physical decoder
residual Z is B times a polynomial of degree ≤3, plus alpha v.
`mix.py` enumerates the true old stages, recording those polynomials'
coefficients and the unary alpha separately. The old inputs with
alpha=0 alone span **all** B P3 on the entire nonsingular ratio
domain. Generically the four nonunary catalog rows 0,2,7,25
suffice. At r=−5/3 and the roots of 170r²−165r+36 their nonunary-only
rank does drop to three; ordinary row 28 has alpha=0 and restores
rank four there. A nonzero unary alpha separately supplies the
bridge. In particular a positive assertion was not obtained by
discarding the exceptional roots of the first minor.

By the physical integration-by-parts identity in the zero-bridge
packet, D_j=NᵀW_j−W_(j+1)/(j+1) vanishes on the true residual Z
at size m when m+j+1≤13. The preceding alpha-zero band and the
monic pure star residuals force D₀=D₁=0 and G=D₂ to annihilate
B P6. G vanishes at the terminal and is nonzero on the last proper
site by the first two adjoints. With D8 the hull of the eight proper
new sites, this gives G_i B_i D8'(x_i)=kappa≠0 at every proper
site. Furthermore G kills x^k v for k≤3: take a size-seven input
with nonzero alpha and multiply it by c^k. The new residual is
alpha x^k v plus a polynomial of degree ≤6+k vanishing at the
three old copies (their size-seven value is pure). The latter is
in B P6, already killed. These four identities are actual grades
10 through 13, not an assumed top-moment flag.

Eight-point barycentric duality now gives
G_i v_i D8'(x_i)=Q₃(x_i) at the proper sites. Divide this by the
preceding relation: **v_i=B_i R₃(x_i)** there for a polynomial R₃
of degree ≤3. No assumption on the terminal value v_t is made.
Use the already necessary scalar test with the degree-≤6 polynomial
(1−X)(B/X)R₃. Its factor (1−X) kills the terminal for arbitrary v_t.
The three old-copy outputs vanish in the corresponding scalar integrand,
so exact quadrature gives

    integral_0^1 X(1−X) [(B/X) R₃(X)]² dX = 0.

The degree is at most 12 and the rational Jacobi Gram form is positive
over every ordered field. Thus R₃=0 and the bridge vanishes at every
proper site. The original k=0 scalar moment reduces to w_t v_t=0;
the terminal weight is nonzero, hence v_t=0 as well. This excludes
a nonzero v, regardless of its two-dimensional scalar representation.

This proof is confined to the specified physical missing-mode release.
Additional direct forward perturbations require their own purity/band
check. No general 17-stage order-13 lower bound is claimed.
Use Python 3 with SymPy for `mix.py`; `scalar.py` is standard-library only.
