# The actual prefix atom closes the five-carrier nonhalf chart

**Result.** There is no real \(N=5\) nonhalf carrier-clock tableau
under the maximal all-live rank-two endpoint hypotheses.
This closes that carrier-count branch, not the overall stage gap:
the unrestricted real ERK11 interval remains 17–18.

This packet handles the last live placement only: the genuinely
quadratic, all-active chart with the last early clean at physical
row 10 and the second copy of the internal carrier pair in
physical row 11. The [linear](../erk11-low-carrier-linear-closure/README.md)
and [quadratic contact](../erk11-low-carrier-quadratic-contact/README.md)
profiles were rejected separately. The [two-ended](../erk11-nonhalf-low-carrier-two-ended/README.md)
and [third-clean](../erk11-low-carrier-third-clean-closure/README.md)
particular chronologies are eliminated, and
[last-clean row 11](../erk11-low-carrier-last-clean-eleven/README.md)
was ruled out by its individual prefix moments.

## 1. The degree-five atom is a literal prefix lift, not a global assumption

Continue the seven distinct clean labels with early physical order
\(0,r,s,u,v\) and later clean labels \(\theta,1\).
Let \(f=A(C^2U)-I_2(C)\), pure grade five.
It has nonzero difference on every carrier pair, so
\(F_5=\delta K[X]_{\le3}\oplus Kf\).
For the internal pair let \(\Delta f\) be the value at row 11
minus the value at its first (earlier) physical copy;
it is nonzero.

The inherited full degree-five numerical rank on the literal
first eleven asserts \(E_5^{\rm pre}=K^{11}\).
Take an **actual** \(E_5\) vector whose restriction to the
prefix is its usual eleventh coordinate vector.
No full-tableau coordinate vector is assumed to lie in \(E_5\).
Its decomposition into a scalar model, a \(\delta\) direction,
and a multiple of \(f\) has \(f\)-coefficient \(1/\Delta f\):
at that paired clock the scalar and \(\delta\) parts have
equal values at the two physical copies.
After multiplying by \(\Delta f\) write the resulting actual lift
as
\[
                   V=P(C)+\delta S(C)+f .
\]
Here \(P\) is its scalar model of degree at most five, and
\(\deg S\le3\). On each of the five early physical clean rows,
\(P(c_i)=-f(c_i)\) because \(V_i=0\) there.
The actual primitive \(AV\) vanishes on all first-eleven rows
by strictness: its leading possible input there is row 11 itself.

## 2. Two paid primitive moments eliminate the last placement

Let \(\rho_1,\rho_2\) be the exact grade-six prefix rows with
cleared weights \(W_1,W_2\) from the
[two-generator tail](../ERK11-TWO-GENERATOR-ENDPOINT-TAIL.md).
With \(Y=1-X\), \(y=1-\theta\), and \(t=n/d\) from the live earliest
formula, they are
\[
 W_1=Y^2(Y-y)^2,\qquad W_2=Y(Y-y)[ny-(2n-d)Y].
\]
These differ from the original normalized weights by nonzero
scalars. Define \(J_i(X)=\int_X^1 W_i(Z)\,dZ\); both vanish at 1.

The actual prefix read of \(AV\) is zero for each \(\rho_i\),
so its scalar grade-six primitive gives
\(\int_0^1 W_i(X) (\int_0^X P)\,dX=\int_0^1 P(X)J_i(X)dX=0\).
The second identity is polynomial Fubini, not a reverse-order
claim. The integrand \(PJ_i\) has degree at most ten. The ordinary
scalar quadrature on the clean labels alone is exact through
degree ten, since every carrier pair has exact zero pooled
ordinary mass. Use \(P=-f\) on the early clean labels and
\(J_i(1)=0\). The pure pairing
\(\langle f,J_i(C)\rangle_b=0\) is paid with grades at most
five plus five. Thus the resulting two equations are
\[
 \mathcal L_f(J_i)+b_\theta\bigl(P(\theta)+f(\theta)\bigr)J_i(\theta)=0,
 \qquad i=1,2,
\]
where \(\mathcal L_f\) is the actual carrier part of that scalar
pairing, on its common affine-remainder direction modulo \(Q\).
In particular
\[
       \mathcal L_f(J_1)J_2(\theta)
          -\mathcal L_f(J_2)J_1(\theta)=0 . \tag{*}
\]
Nothing is divided by either \(J_i(\theta)\), a scale of \(AV\),
or a possible zero functional value. Zero backward base values
still give the stated necessary cross.

For this all-active chart the forward two-by-two residue matrix
has live Cauchy determinant; its adjugate column recovers the
nonzero \(\mathcal L_f\) direction up to a common nonzero scale.
The prior exact projection and its 672-real-order audit leave
only the exact irreducible degree-768 factor for \(r\).
Compute the norm of (*) in the same guarded ordered-root
algebra. Modulo 23, the primitive degree-768 factor retains
its full leading degree and is coprime to \(R_4(r)\).
The norm has degree 1104 in that reduction and remainder
of degree 767, hence nonzero. If the exact figure were divisible
by that primitive factor after clearing the live Jacobi leading
term, Gauss's lemma and reduction at this paying prime would
give divisibility. Every coefficient denominator other than
powers of the live leading term is paid at 23.
The contradiction excludes the final placement.

## 3. Retained independent structural checks

The atom also gives a direct inner clock formula.
The actual \((C-\xi)V\) vanishes on the prefix, where
\(\xi=c_{11}\). The exact weighted reads and scalar quadrature,
this time using \(W_i(\theta)=W_i(1)=0\), give
\[
        \mathcal L_f((X-\xi)W_i)=0,\qquad
        \xi=\mathcal L_f(XW_1)/\mathcal L_f(W_1).
\]
The denominator is **live**: otherwise also
\(\mathcal L_f(XW_1)=0\), which would kill both virtual residues
of \(W_1\) by their two-site Vandermonde. The two actual residues
are nonzero, and \(W_1\) is nonzero at each virtual root,
since neither root is \(\theta\) or 1.
This also says directly that \(\xi\) cannot equal either virtual
root. The optional replay independently tests the algebraic
collision norms: on the degree-768 factor the forced clock
cannot equal any clean label, the known row-12 carrier clock,
or a virtual root. These tests are checks, **not** the
contradiction used for the final closure.

There is also a stronger model-span test using the late space,
not needed for the exclusion. Both \(AV\) and \((C-\xi)V\)
lie in the actual grade-six late span \(\langle u,w,e_{17}\rangle\),
whose carrier restriction has dimension one. The latter's
carrier value on physical row 12 is live: \(V\) at its early
partner is zero, and their difference is \(f\)'s live pair
difference; \(c_{12}\ne\xi\). Multiply \(AV\) by that nonzero
row-12 value and subtract \((C-\xi)V\) times the row-12 value
of \(AV\); this clears every carrier coordinate. This holds
also when \(AV\) has **zero** carrier coefficient.

The result is supported only at the two late physical clean
coordinates, which have literal degree-six Lagrange lifts
(subtract the degree-at-most-four \(\delta\)-interpolant on
the five carrier labels). The full grade-six numerical-zero
model space has the single anchored polynomial ambiguity
\(H=X(R_5-(5/7)R_4)\). Hence the combined model is a linear
combination of those two clean Lagrange models and \(H\).
At the four nonorigin early clean labels, both Lagrange models
vanish. Writing \(P=\bar P+\sigma H_5\) with \(H_5\) the
early clean hull and \(\bar P\) the degree-at-most-four
interpolant to \(-f\), there is the necessary determinant
\[
     \det_{x=r,s,u,v}[\,\mathcal I\bar P(x),\
          \mathcal I H_5(x),\ (x-\xi)f(x),\ H(x)\,]=0 .
\]
The coefficient of \(\mathcal I\bar P\) in the underlying
relation is the live row-12 value of \((C-\xi)V\); no division
by the potentially zero carrier coefficient of \(AV\) occurs.

Run `python replay.py` with `python-flint==0.9.0` and assertions
active, with the third-clean packet as a sibling. The
`--collisions` switch includes the independent clock guards.
The two stock Lean cores verify the cleared endpoint and
carrier-combination steps, not the exact norm construction.
