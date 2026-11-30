# Real DIRK14 M5 saturated nonzero high gamma: exact support and forced interlacing for every common divisor

**Scope.** Retain the original real ordinary order-14
DIRK width-19 full-E11 M5 gain, (k,z)=(2,2),
saturated f5=4, nonzero numerical q-pools and
gamma!=0 of the
[support and residue reduction](../dirk14-m5-two-two-nonzero-pool-support-and-residues/README.md).
The exact support count below does not require
F4=Uf; its new application is to the invariant
F4=Uf slice with smaller gcd. This packet is a
necessary structure theorem, not a new unrestricted
stage bound, and it does not close either smaller
gcd degree in general.

Let F be the monic gcd of the actual terminal
multiplier S and G=xD, d0=deg F, g=G/F, s=S/F.
The roots of G are simple. Then:

* The gcd includes the literal origin clock zero.
  There are exactly 14-d0 actual head labels,
  precisely the nonzero V-pool labels (defined below).
  The only independent local scalar axes are the
  d0 shared fixed roots and the literal terminal.
* Every complementary fixed G-knot ordinary mass
  is zero. A monic squarefree polynomial K of degree
  14-d0 with the actual head labels as roots gives

      C_V=eta g/K,     C_Q=-eta s/K,
      C_B-C_L=gamma eta s²/(gK),     eta!=0.

  In particular n_Q=14-d0-deg gcd(s,K), with no
  assumption beforehand that n_Q is minimal.
* At every complementary fixed proper root r,
  K(r)=56 gamma eta F(r)(1-r)L7(r) s(r)^2.
  Hence K changes sign between every two consecutive
  complementary fixed proper knots, forcing at least
  6-d0 distinct actual heads strictly in those disjoint
  open intervals. For d0=1 or 2 this means respectively
  13 or 12 heads with at least five or four there.
* If F4=Uf, every actual head at a non-G root of S
  forces the true M4=Ur. At most one such distinct
  head label can exist, even beyond the minimal n_Q
  case. Numerical 1 can be such a label only on its
  preterminal rows.

## 1. Each shared root pays its own scalar axis even with repeated S

Use the genuine notation of the parent packet:
B_r, Q_r and V_r are the actual pooled reads of b,
q and q*w respectively at numerical clock r;
L is the fixed eight-node positive Lobatto rule.
The weighted physical relation bw=gamma q mod Ur
holds, as does b Uf⊂Ur. All localizations of w and
Uf are in D∞=Ann Ur, which is clock invariant.
The exact Cauchy identities give

    C_V=-(g/s) C_Q,
    C_B-C_L=-gamma (s/g) C_Q.

Each nonzero pool gives exactly one simple pole.
At a root r of g, S(r) is nonzero, so the original
terminal stage relation e_s=G+u_s+wS forces
w=0 there by orthogonality to the numerical core.
Thus Q_r=0 by bw=gamma q modulo Ur, reading the
unit at that block. Since C_Q is analytic there,
C_V has a zero. The decay O(X^-7) of C_V and the
7-d0 distinct such zeros give n_V>=14-d0.

Now fix a shared root r of F. If s(r) is nonzero,
P_r=-g(r)/s(r) is a well-defined nonzero scalar.
Take residues of the rational identities, so
V_r=P_r Q_r and B_r=L_r+gamma Q_r/P_r,
including when Q_r=0. Localize the actual bw
relation and pair with the local w, giving
(bw²)_r=gamma V_r=P_r (bw)_r.
Hence the physical local covector

    lambda_r=b|_r*(P_r 1-w)

annihilates w and Uf, and sees the unit as
P_r L_r!=0. This is a measured weighted pairing;
it never requires a grade-eight square or a uniform
sign of individual b_i.

If instead s(r)=0 (an actual repeated S root),
g(r) is still nonzero. A nonzero Q_r would give a
pole of order at least two in -(g/s) C_Q, impossible.
Thus Q_r=0, and -(gamma s/g) C_Q is analytic there,
so B_r=L_r and (bw)_r=0. In this case b restricted
to the block itself gives the independent scalar
axis. This analysis does not assume s is squarefree
or that a repeated root can be treated by an
uncanceled pointwise ratio.

The literal terminal is a separate scalar axis at 1,
since G(1)=1, the literal e_s is in D∞, and all pure
values at that physical row are zero. The local
orthogonal head/core trace and clock decomposition
now give

    17=2+n_w+a_sc,    n_w>=n_V>=14-d0,    a_sc>=d0+1.

Therefore all bounds are equalities. The first literal
stage at zero has an independent scalar unit by its
pure values; as it differs from the terminal, zero
must be one of the d0 shared roots. Different no-head
blocks of g cannot have an extra scalar axis, so the
unit at each present such block is in Uf and its
ordinary b pool is zero. This holds even for physical
signed copies at that grid label.

## 2. Exact reduced factors and real ordering on the fixed complement

C_V has exactly n_V=14-d0 actual simple poles, its
numerator degree is at most n_V-7=7-d0, and it
vanishes on every root of g. Thus its reduced
numerator is eta g, eta!=0, and its denominator K
has the stated distinct actual head roots with
gcd(g,K)=1. Substituting into the Cauchy identities
gives the exact three rational functions in the
statement. Their denominator reductions are literal:
for Q, the only cancellation at an actual K pole
is at a common root with s; a multiple s root
there can remove that one simple pole only.
At any K root no extra poles are introduced.

At a complementary g-root r, C_B-C_L has residue
-L_r. Therefore K(r)=-gamma eta s(r)^2/(g'(r)L_r).
The fixed Lobatto weight is L_r=1/[56 L7(r)^2].
For self-contained verification let H=(x-1)G.
It has derivative L7. The Lobatto cardinal is
H(x)/[(x-r)H'(r)], and the synthetic quotient
integral I(r)=integral_0^1 H(x)/(x-r) dx at H(r)=0
is a fixed polynomial in r. The rational and
stock-Lean companions verify exactly that
56*840*I(r)*L7(r)-840 is divisible by D(r).
This proves the stated weight formula on every
proper fixed knot (L7(r) is nonzero by strict
Legendre interlacing). At the g-root,
g'(r)=G'(r)/F(r)=-L7(r)/[(1-r)F(r)].
The formula for K(r) follows.

At each consecutive pair of complementary proper
knots, L7 alternates sign across every consecutive
full proper D knot (its seven distinct real zeros
interlace the six derivative roots). If the pair
skips k shared proper knots, the sign ratio of L7
is (-1)^(k+1), while F changes sign k times.
Consequently F(r)L7(r) has opposite signs at the
two complementary knots. All other nonconstant
factors in K(r)'s formula, 1-r and s(r)^2, are
strictly positive on these nodes; gamma eta is
one fixed nonzero scalar. The intermediate value
theorem applied to K gives a distinct real root
inside each of the (7-d0)-1 successive intervals.
It is an actual nonzero V-pool and head, since
K is precisely that support hull.

## 3. Actual invariant non-grid head roots

Suppose F4=Uf and a non-G-root r of S belongs
to the true head support K. The local nonterminal
indicator H_r is in Uf from the literal terminal
identity where S(r)=0 and G(r)!=0. At r=1 use
the preterminal indicator 1_{c=1}-e_s, since the
literal terminal head is zero. Its product H_r w
is genuine grade nine, because the indicator is
actual F4 and w is F5. It is a numerical vector
in D∞. Its actual q-read is V_r!=0 by the equality
of supports proved above. Thus M4 (the actual
annihilator of E9) cannot contain a q component in
its low cap Ur+q, and M4=Ur. This uses no advance
or repayment at non-true grade nine.

If two distinct such labels existed, their two
indicator masks would span the whole dimension-two
Uf. The actual h∈F3 is a nonzero combination.
Its product h*w is true terminal-zero grade eight,
supported on those two labels; the scalar H8 line
vanishes by the terminal and the quartic head band
vanishes by the other >=9 head labels. Hence h*w
is in Uf. Multiplication by h preserves the mask
span, so h*w is also Euclidean orthogonal to Uf.
It vanishes. But both masks are genuinely active,
so both amplitudes of h would vanish, contradiction.
This proves the last assertion for all supported
non-G roots of S, not a claim that unused real or
nonreal roots of s must be stages.

## Replay

~~~sh
RK_M5_INPUT_ROOTS=PUBLIC:PRIVATE bash replay.sh
lean -j1 M5InvariantExactSupport.lean
sha256sum -c SHA256SUMS
~~~

Python checks the exact rational Lobatto polynomial
identity independently of numeric root locations.
Stock Lean kernel checks the finite coefficient
identities, elementary real-ring centered read and
rank arithmetic. Actual grade, localization,
real positivity and interlacing are mathematical.
