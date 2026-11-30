# Real DIRK14 invariant high gamma: the active fifth and the complete disjoint cubic-divisor exit

**Scope.** Retain the original real ordinary order-14 DIRK width
19, full E11, true M5 double gain, (k,z)=(2,2), saturated f5=4,
true F4=Uf, nonzero numerical q pools, gamma!=0, and
gcd(G,S) of degree three. Require the actual forward head w
to be pointwise disjoint from Uf. Then no such tableau exists.
This packet finishes only that disjoint cubic-divisor
slice. Actual mask overlap, lower gcd degrees, unsaturated
f5, other original rank cells, and the unrestricted stage
interval remain outside the theorem.

The
[first cubic-divisor packet](../dirk14-m5-nonzero-pool-invariant-cubic-divisor-repeated-fourth/README.md)
gives exactly eleven head clocks, the fixed S roots 0,a,b
with distinct proper a,b, and the genuine mask-cleared
forward linear bank T. It excludes the unequal fourth repeat.
The
[dormant fifth packet](../dirk14-m5-nonzero-pool-invariant-cubic-active-zero-dormant-fifth/README.md)
then refunds the fifth diagonal after the active zero fourth
and excludes a dormant fifth. We treat the remaining actual
active fifth, retaining original nonterminal clock 1 if it
occurs. Neither result claims a nonlinear replacement tableau.

## 1. True six-step moments from the first five retained rows

Let the first five compressed states have distinct clocks
x1,x2,x3,0,t, all five w-active, where the first three and t
are nonzero. The fifth T diagonal is zero by the genuine
commutator on p=x times the first three proper hull (see
dormant fifth §1; the refund does not use the fifth head).
Let D_m be the highest divided-difference row on the first
m clocks, and normalize the leading 5-by-5 matrix of T
by the actual head amplitudes, N=diag(w)^(-1)T diag(w).
Its genuine N(1),N(x),N(x²) outputs have head factored out
and are polynomials of degrees at most 2,2,3. Therefore
D_5 N kills 1,x,x². It has support on the first four columns
by the true fifth diagonal and lower triangularity, hence
D_5 N=k D_4, for a real k, possibly zero.

The actual scalar input x^(j+1) corresponds to x^j rho
in this normalization, rho=x/w (zero at the active origin).
Its independent exact primitive plus head error has degree
at most three in the error for j=0,...,5, since the input
degree is at most six. Thus the degree-four D_5 kills every
error here, including the sixth input, and the actual row
identity reads

    ((j+2) k - 1) M_(j+1) = (j+2) k t M_j ,
    M_j = D_5(x^j rho),       j=0,...,5.                 (1)

This follows from D_4(x^j rho)=D_5((x-t)x^j rho).
If k=0 then M1,...,M4 vanish, and the four distinct
nonzero clocks give Vandermonde invertibility after
multiplying their nonzero coefficients by x. The origin
coefficient is identically zero; this would contradict the
four actual nonzero rho entries. Hence k!=0. Put sigma=1/k.
Also M6!=0 by (1) backwards and the same invertibility.

Normalize at t: z_i=x_i/t and z_5=1, with the active origin
not among these four proper nodes. Then the dimensionless
moments m_j=(M_j/t^j)/(M6/t^6) satisfy

    m_j = product_(l=j+2,...,7) (l-sigma)/l, j=0,...,6.

They come from four nonzero signed residues at the real
nodes z1,z2,z3,1, not from an assumed positive rule.
Let Q(z)=prod_(i=1,2,3)(z-z_i). For k=0,1,2, use
(z-1)Q(z) z^k with these degree-six moments; all four
values are zero. Consequently Q is orthogonal to degrees
0,1,2 for the signed moment sequence n_j=m_(j+1)-m_j.

The possible singular sigma values are disposed of in the
actual real chart, before any arithmetic reduction:

* sigma=0 cannot be the reciprocal of nonzero k.
* At sigma=1 the n_j are a fixed nonzero constant;
  taking k=0 forces Q(1)=0, impossible.
* At sigma=2 the n_j are proportional to j+1;
  comparing k=0 and 1 again forces Q(1)=0.
* Each of sigma=5,6,7 would make m0,...,m3 all zero.
  The four nonzero residues on distinct nodes cannot do
  that. This does not require a sign on those residues.

The exact 3-by-3 Hankel determinant for the scaled sequence
5040 n_j is

    -24 sigma³ (sigma-7)³ (sigma-6)² (sigma-5)
         (sigma-2) (sigma-1)² .

It is now nonzero. Three independent moment tests on
the unique monic cubic give

    Q(z)=z³+12 z²/(sigma-7)
           +36 z/[(sigma-7)(sigma-6)]
           +24/[(sigma-7)(sigma-6)(sigma-5)].             (2)

At sigma=3 this is (z-1)^3, contrary to distinct nodes;
at sigma=4 it is (z-2)(z²-2z+2), which does not have
three real roots. Thus all eight integers 0,...,7 are
genuinely forbidden. The signed moment, determinant, and
root tests use only the original complement bank.

## 2. The same nonzero amplitude scale at all four proper nodes

The actual primitive T(p) is zero through all first five:
p is zero through the first four, and the fifth diagonal
was refunded. Its true cap is head times affine. At the
active zero its constant term is zero. Let
d=(sigma-7)(sigma-6)(sigma-5) and write the numerator
Qbar=d Q. The exact polynomial

    U(z)=60 d J[z Q(z)]/z

is read by a polynomial extension at zero (the numerator
is divisible by z). Set F(z)=6+6(sigma-4)z+
(sigma-4)(sigma-5)z² and E=-sigma(sigma-7)(sigma-2)(sigma-1).
The elementary exact identities are

    (sigma-7)U+144 F = 12((sigma-7)z+3) Qbar,
    (sigma-7)U(1) = -12 E.

On the three distinct proper Q roots U cannot vanish at
all three, since F has nonzero constant 6 and degree at
most two. The true affine error slope is therefore
nonzero. The same equality T(p)=0 now gives the actual
amplitudes proportional to F(z_i) at the three earlier
proper nodes, and to E/12 at the fifth proper node, with
a single **nonzero** scale. Equivalently in the original
X-clock the three earlier values are proportional to
F_t(X)=t² F(X/t); the fifth value uses t² E/12 with the
same scale.

Let P0(X)=D(X)/[(X-a)(X-b)], exact polynomial division,
where a,b are the other two roots of S after zero. For
every one of the four nonzero clocks outside a,b the
actual \(w=P\), and \(P\) is a nonzero scalar multiple of
P0, by the literal terminal relation on the mask complement.
This includes preterminal numeric 1. Hence the following
conditions are necessary for one common scale u:

    P0(x)=u F_t(x)    at every earlier proper regular node,
    P0(t)=u t² E/12   if the fifth is regular.             (3)

Here "regular" means outside the two fixed a,b; no rate
or relation is imposed on the actual amplitude at either
exceptional label.

## 3. Five exhaustive elimination templates, all exact before specialization

Use t and sigma as indeterminates, with d!=0 and t!=0.
Set Q_t(X)=t³ Q(X/t), Qbar_t=d Q_t, and let R=d²
times the coefficient vector of P0 modulo Q_t (indices
j=0,1,2). Write F_j for the coefficients of F_t. For a
clock r equal to a or b, let L_r be the monic quadratic
synthetic quotient of Q_t by X-r even before imposing
Q_t(r)=0. Use R^r=d³ times the coefficient vector of
P0 mod L_r and F^r=d times that of F_t mod L_r. All
these are integer polynomials in sigma,t,a,b after
introducing P0 by formal twice-synthetic division of D.
On genuine a,b roots this is exactly P0.

Define the following cleared conditions:

    G_j = (t² E R_j - 12 d² P0(t) F_j) / [d t^(2-j)]
    G^r_j = (t² E R^r_j - 12 d² P0(t) F^r_j) / d.

The displayed divisions are exact over the integer polynomial
ring, independently replayed. Their factors are nonzero
in the chart. In the both-internal case put
cnum= -[X²]Qbar_t - (a+b)d, so the remaining root is
cnum/d. Clear (3) at that root and at the fifth by

    G_ab = (t² E d^4 P0(cnum/d)
                    -12 P0(t) d^4 F_t(cnum/d)) / d .

Again every division displayed is exact polynomial arithmetic
after weighting each coefficient by the relevant power.

The exhaustive cases, using **ordered** a,b to cover
both choices of an exceptional knot, are:

| Location of exceptional clocks | Necessary zero polynomials |
| --- | --- |
| neither a nor b occurs in the four proper nodes | G_0,G_1,G_2; take all three pairwise resultants in t |
| only a occurs, internal | Qbar_t(a),G^a_0,G^a_1; take the two resultants against Qbar_t(a) |
| both occur, internal | Qbar_t(a),Qbar_t(b),G_ab; take the two resultants against Qbar_t(a) |
| only a occurs and t=a | two minors R_0 F_1-R_1 F_0 and R_0 F_2-R_2 F_0, evaluated at t=a |
| t=a and b occurs internally | Qbar_t(b) and R^b_0 F^b_1-R^b_1 F^b_0, evaluated at t=a |

For example, the first branch uses all three distinct
internal roots of Q_t in (3), so its quadratic remainders
agree up to the common scale fixed at t. The second
uses the two regular internal roots of L_a instead. In
the third case the only regular internal root equals
cnum/d by Vieta, and (3) gives the stated direct read.
If the endpoint is exceptional, it supplies no amplitude
condition: both remaining remainders merely have to be
proportional on their three or two regular inside nodes,
respectively. This gives exactly the displayed minors.
There are no other patterns since the four proper
clocks are distinct. All resultants are necessary
whenever the given polynomials have a common finite t.
We use the formal Sylvester degrees before specializing
a,b, so degree loss in t cannot invalidate necessity.

## 4. Finite proof and exact removed factor ledger

The replay constructs each Sylvester polynomial over
the full integer ring Z[sigma,a,b], by a sparse signed
subset determinant. For each resulting univariate
expression, its exact removed factor exponents are
listed in ascending order for (sigma-0),...,(sigma-7).
The raw and reduced degrees in sigma are checked
*before* specializing any clock pair:

| Template | Raw degrees | Exact removed exponent lists | Reduced degrees |
| --- | --- | --- | --- |
| regular | 44,48,48 | (4,4,4,0,1,3,3,8); (4,4,4,0,1,6,3,8) twice | 17,18,18 |
| one inside | 36,36 | (0,0,1,0,0,8,5,5); (0,0,1,0,0,7,5,4) | 17,19 |
| both inside | 9,45 | (0,0,0,0,0,3,2,1); (0,0,0,0,0,10,9,3) | 3,23 |
| one at end | 7,8 | (0,0,0,0,0,1,1,1); (0,0,0,0,0,2,1,1) | 4,4 |
| end and inside | 3,14 | (0,0,0,0,0,0,0,0); (0,0,0,0,0,4,2,1) | 3,7 |

Only the eight already truly forbidden real values
were removed, at exact characteristic-zero orders;
nothing has been discarded because it was a modular
common factor. All grades used to forbid 0,...,7
were just proved in §1.

At the four fully split primes 1237,1361,202751,202987
the replay verifies all 30 ordered proper fixed pairs
in each of the five templates. Each reduced coefficient
vector retains its full degree and has nonzero leading
coefficient. The reduced gcd is identically 1 in
every case. Thus any prospective real sigma would be
algebraic and integral over the localization at one such
prime in the fixed root field (take any unit-leading
reduced polynomial from its template). Simplicity and
complete splitting of D/429 ensure its two distinct
fixed roots specialize to a distinct pair. The common
algebraic sigma would specialize at a prime over that
localization and still be a common root of the exact
reduced polynomials, contradiction. The arbitrary
real t, taps, and amplitude do **not** need to be reduced.

Thus the active fifth is excluded. Along with the
fourth-repeat and dormant-fifth packets this finishes
the stated disjoint invariant cubic-divisor chart, not
the actual-overlap chart or any smaller common divisor.

## 5. Reproduce

~~~sh
RK_M5_INPUT_ROOTS=PUBLIC:PRIVATE bash replay.sh
lean -j1 M5InvariantActiveFifth.lean
sha256sum -c SHA256SUMS
~~~

The default standard-library exact replay computes the
universal sparse integer determinants and finite Euclidean
certificates, with no dependencies beyond Python.
When FLINT is available it independently checks each
universal determinant and each fixed gcd. The module-first
Lean source verifies the exact scalar primitive
identities, the Hankel determinant, the three cubic
null equations and the singular cubic factors on four
stock toolchains. The rooted-grade/physical realization
and number-field reduction arguments above are mathematical.
