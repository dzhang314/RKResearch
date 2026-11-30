# Original real DIRK14 M4 (2,2): complete active affine off-grid exclusion

**Theorem.** Consider the actual real ordinary lower triangular order-14
width-19, C(2), full-E11 M4 cell with fifth pure rank three,
nonzero pooled reverse head q, and two invariant directions on each
side. Suppose the extra forward-core clock tau is an active head,
and G(tau) is nonzero, where G=xD and D=L7'/56 in shifted normalization.
The case of a genuinely affine remainder with nonzero value at tau,
`G+SP = omega (x-sigma) K0` with `omega != 0` and `sigma != tau`,
is impossible. Here K0 is the monic degree-six hull of the other
head clocks. This includes a numerical terminal clock tau=1, an
affine zero sigma at 0 or a proper Lobatto knot, and all possible
extra multiplicities of P at that zero. The constant remainder
and the affine root sigma=tau are separate previous results.
No result here assumes or proves a replacement of E10 by the
17-dimensional clock-invariant trace. Proper grid clock tau
is outside this theorem.

Below variables in formulas denote real scalars or polynomials,
as appropriate. C is coordinate multiplication by the actual
abscissa, J is primitive with zero constant, and e_s is the literal
last-stage indicator.

## 1. Actual grades, two exceptional classes, and the Cauchy row

Use the [low-head chart](../dirk14-m4-rank-three-two-core-low-head-residual/README.md)
and the local argument in §1 of the
[constant remainder proof](../dirk14-m4-two-two-active-constant-exclusion/README.md).
Before using constancy, that argument required only
`G(tau)(G+SP)(tau) != 0`, six off-tau head labels,
the literal terminal relation, and the local square. All hold here.
The seven head labels have hull `K=(x-tau)K0`.
The true polynomial degrees are `deg P <= 4`, `deg S <= 3).
The actual terminal, square and grade-six band are
[
 e_s=G(c)+u_s+wS(c),\quad v=w+u_v,\quad
 v^2=wP(c)+u_8,\quad F_6=U_f+w\mathcal P_2.
]
The three u's are genuine forward invariant-core vectors.
There are eight clean classes with positive ordinary Lobatto pools,
six off-tau signed-only head classes with `w=P(c) != 0`, two
distinct signed-only exceptional amplitude classes at tau, and a
separate silent mask h. The latter is one actual class even if
it shares a numeric clock. The class space is
`D_infty=Ann U_r`, of dimension 17, and contains E9.
Physical repeated rows remain literal rows and are grouped only
for the paired linear reads through E9. At tau the two unmasked
exceptional classes have a localized pure direction u_tau whose
two values are nonzero. The vectors u_tau and
`P(tau)1 - w` are independent on these two classes, since the
latter has w-coefficient `-(G+SP)(tau)/G(tau)` modulo u_tau.
The literal terminal at tau=1 is a different class. The mask
is before the first proper clean: at the first raw nonzero clock
the actual C(2) equations give the diagonal c/2 and the nonzero
cubic `3Ac²-c³=c³/2`; a clean has cubic zero.

Here is the local realization rule used below. For polynomials f,B
of degrees at most 6,2, respectively, the expression
`f(c)+wB(c)` is in E6. On an off-tau head it has value `f+PB`.
If `G(tau) B(tau)=S(tau) f(tau)`, then adding
`[f(tau)/G(tau)]u_{s,tau}` clears the entire exceptional complement.
In the unequal case its restriction is nonzero modulo u_tau, so
adding a suitable multiple of u_tau can clear **either** one of
the two exceptional classes and leaves the other nonzero.
The separate mask can always be cleared by a multiple of h.
No operation changes the literal clean model f, including at
the terminal. All these corrections are genuine F6 vectors.
Set `P_*=(x-tau)P`. As before there is a true E5 clean-only
vector Theta_* with model P_*, by multiplying the grade-four
contrast `P(c)-v` with its mask cleared by C-tau.

Use earliest physical representatives of the literal classes.
The two reverse invariant axes are removed by class sum and
earliest representative insertion, so the retained reflected
advance N' is causal. As in the
[paid degree caps](../dirk14-m4-two-two-offgrid-no-head-exclusion/README.md),
the actual dual spaces pay the following multipliers, with
`y=1-c`, ordinary row beta, and signed row W:
[
\begin{array}{c|ccc}
\text{input}&W&yW&y^2W\\\hline
N'\text{ output in}&W\mathcal P_1&W\mathcal P_2&W\mathcal P_3
\end{array}
\qquad
\begin{array}{c|ccc}
\deg p\le&4&5&6\\\hline
N'(\beta p)-\beta J_y p\text{ in}&
 W\mathcal P_1&W\mathcal P_2&W\mathcal P_3.
\end{array}
]
These use `M4=U_r+R q`, `M5=U_r+q P1`,
`M6=U_r+q P2`, and the literal terminal-zero `M7^0=U_r+q P3`.
Insertion discrepancy advances into the affine slot. In particular
only q and cq are used to pair a genuine grade-eight error, and
only q for grade nine. Every signed-only head is W-live, and
the literal terminal and the mask are W-silent.

The exact sharp numeric pools of qw are eta/K' on K, with
eta nonzero. The Cauchy transform of the numeric q pools times
GK has degree at most three, by the true moments through degree
nine. At every head its numerator is -eta S: off G this is the
literal local terminal identity paired by q, and on a common G
root both sides vanish (the transform has simple poles, and w=P
is nonzero there). Seven distinct values identify the numerator.
Thus, writing `Z=omega(x-sigma)`, the transform is
[
 -\frac{\eta S}{GK}=\frac{\eta}{PK}
                          -\frac{\eta\,\omega(x-\sigma)}{P_*G}.
\tag{1}
]
At any proper G-root r different from sigma, P(r) is nonzero:
otherwise the remainder forces K0(r)=0, contradicting the
required off-tau nonzero w=P(r). The first term of (1) is exactly
the head-class residue if there is one at r. Hence the literal
clean W at such r is
`W_r=-eta omega (r-sigma)/[P_*(r)G'(r)]`, nonzero.
The same nonvanishing of P holds at the origin if sigma!=0.
No formula requiring division by P(sigma) is made at sigma.
The literal terminal has W=0 also when tau=1.

## 2. The grade-six banks and all matching one-class shadows

Let a be the first proper clean and b2 the second in the true
forward order. The desired shadow at clock xi is a genuine
E6 vector supported only on its one selected signed-only class
and the cleans, nonzero on that class, with scalar model
`F=x(x-a)Q`, `deg Q<=4`. We exhibit it whenever the selected
representative is after a. Each case also gives a grade-six
clean-only source zero at 0 and a and nonzero at b2, and a
real signed ratio model T, defined at least at the proper cleans
other than a, with
[
 W_r=\frac{\kappa}{T(r)G'(r)},\qquad
 (r-\xi)Q(r)=\kappa_1 T(r)\quad(r\ne a\text{ proper}),
\tag{2}
]
for nonzero scales kappa and kappa_1. Thus every r-xi and evaluated
Q(r) used in a cut is nonzero. The unknown sigma and all stage
parameters are treated over the reals, not reduced modulo a prime.

### 2a. S(sigma) is nonzero

Write `s=S(sigma)`, `S=(x-sigma)S2+s`, and
`d=s/(tau-sigma)`. For this case assume sigma!=0. If sigma=0 and s!=0,
G(0)=0 forces P(0)=0; this is handled separately in §2d. Set `lambda=d/sigma` and use the calibration rule
with
[
 B=S_2+d,\quad U=\omega K_0-PB,\quad H=U-\lambda P_*.
]
This notation means actual clean-only E6 sources with the
displayed models. The calibration holds because
`(x-sigma)U=G-dP_*`; at tau its pair U,B is exactly
G,S divided by tau-sigma. In particular the literal identities are
[
 (x-\sigma)H=G-\lambda xP_*,
 \qquad
 CH-e_s=\sigma H-\lambda C\Theta_*\in E_6.            \tag{3}
]
In the vector identity H denotes its actual clean source. It is
zero at 0, its model is xT with degree T at most five, and
`(C-a)H-e_s` is our second-pivot source. **This is a paid
terminal subtraction, not a claim that CH itself is E6.**
The true e_s is in E7 and `Ae_s=0, Ce_s=e_s`. Its own
commutator vanishes. Since xP_* has degree at most six,
the leading term in (3) gives `[x^5]T=429`.

For any proper r different from sigma, `T(r)=-lambda P_*(r)/(r-sigma)`
and (1) gives `W_r T(r)G'(r)=eta omega lambda`.
If sigma is itself proper, necessarily `P(sigma)=0`, so it
is not a head. Factoring P and G by x-sigma gives
`H(sigma)=omega K0(sigma) != 0`, including when P has
higher multiplicity there. The direct residue
`W_sigma=-eta s/[G'(sigma)K(sigma)]` then has the very same
product `W_sigma T(sigma)G'(sigma)=eta omega lambda`.
Consequently H is nonzero at every proper clean.

For an off-tau selected xi, put `Omega=K0/(x-xi)`.
First suppose `a != sigma`. Choose an affine polynomial m
and a quadratic-or-less B with
[
 F=\omega m\Omega-PB,\quad F(0)=F(a)=0,\quad
 B(\tau)=\frac{m(\tau)S(\tau)}{(\tau-\sigma)(\tau-\xi)},\quad
 B_2=m_1 S_3 .
\]
The three values prescribed for B are at distinct points: the
first two use P(0),P(a) nonzero. They give B for each m.
The last equation is one homogeneous linear constraint on the
two coefficients of m, so take a nonzero solution. The degree
bound and the actual tau calibration are exactly those of §1.
The scalar comparison now gives
[
 (x-\sigma)(x-\xi)F=mG+\gamma x(x-a)P_* .             \tag{4}
]
Indeed the leading cancellation makes
`m S-(x-sigma)(x-xi)B` degree at most three, and it vanishes
at 0,a,tau by the paid contacts. The selected amplitude is
`omega m(xi) Omega(xi)` and is nonzero. Otherwise
`m=j(x-xi)`, and the degree-at-most-two
`j S-(x-sigma)B` has zeros at 0,a,tau by the same calibrated
values and F=0 at the first two. It would be zero at sigma,
contrary to `j s != 0`. This also handles xi=0 or xi=a
without dividing by either difference. If gamma were zero,
evaluation at sigma in the comparison coefficient forces
`m(sigma)s=0`, so cancellation gives `(x-xi)F=jG`,
j nonzero. By anchoring and the simple roots of G, xi must be
a proper root different from a. The actual input is zero
through a, but the grade-seven clean primitive there is
`j J[G/(x-xi)](a) != 0` by the pinned unequal-center test.
Thus gamma is nonzero. At ordinary r other than a,sigma,
(4) gives the second equation of (2) with scale
`-gamma/lambda`. If r=sigma is used, evaluating the comparison
coefficient at sigma gives `m(sigma)=-gamma(sigma-a)/lambda`;
since P(sigma)=0 and K0(sigma)!=0, this gives exactly the same
ratio at that point, without taking a derivative of any parameter.

If a=sigma is proper, P(a)=0 and xi cannot equal a. Instead
take `F=omega(x-a)Omega-PB`, with the quadratic coefficient
of B equal to S3, `B(tau)=S(tau)/(tau-xi)`, and B(0)
chosen so F(0)=0. F(a)=0 automatically. The degree-at-most-two
coefficient `(x-xi)B-S` has roots 0,tau, giving
`G=(x-xi)F+gamma xP_*`. Its gamma is nonzero by the same
unequal-center test, the selected amplitude is nonzero, and
(2) follows at all r!=a.

For either selected exceptional class (xi=tau), if a!=sigma
put `delta=s/[sigma(sigma-a)] != 0` and use
[
 B=\frac{S-\delta x(x-a)}{x-\sigma},\qquad
 F=\omega K_0-PB=\frac{G+\delta x(x-a)P}{x-\sigma}.
]
Both divisions are polynomial. The off-tau heads vanish. At
tau the calibration difference is
`(G+SP)(tau)B(tau)-S(tau)omega K0(tau)
 = -omega K0(tau) delta tau(tau-a) != 0`;
so §1 clears the other exceptional class only. This F is
anchored, and (2) has scale `-delta/lambda), at regular
r by polynomial comparison and at r=sigma by
`F(sigma)=omega K0(sigma)` and
`-delta/lambda=(sigma-tau)/(sigma-a)`. If a=sigma, take
F=xP and B=-x, clear the other exceptional class, and use
`T(r)=-lambda P_*(r)/(r-a)` at the other proper r.
This completes the sigma!=0, s!=0 case.

### 2b. S(sigma)=0 and sigma is a proper knot

Here sigma is a G-root because the remainder vanishes there.
Write `g=G/(x-sigma)`, `S2=S/(x-sigma)`. We have
`g+S2 P=omega K0`. Realize g with B=S2 by §1:
it is a genuine clean-only E6 source U with support only on
the clean sigma class and the literal terminal. Its nonzero
clean sigma value is G'(sigma), regardless of whether the
same clock also has a signed-only head. Every proper clean
before sigma would have zero actual AU and nonzero primitive
`Jg(r)` by the unequal-center test. Hence `a=sigma`.
The additional six self-centered tests show
`AU(a)=Jg(a)!=0`, so the literal first clean diagonal is
nonzero. If there is an off-tau head at sigma, P(sigma)!=0
and `g(sigma)+S2(sigma)P(sigma)=0); its residue accounts
for the entire Cauchy pole after the S cancellation in (1).
If there is no such head there is no pole. Thus the clean
`W_a=0`, and all five other proper W are nonzero.

For the second-pivot source take
`C Theta_* - [aP_*(a)/g(a)]U`. Its values at 0 and a
are zero and at b2 it is `b2 P_*(b2)!=0).
For fitting only at the other proper knots take
`T(r)=P_*(r)/(r-a)`. To shadow an off-tau selected xi,
put `F0=Omega-PB` and choose an affine B with
`B(tau)=S2(tau)/[omega(tau-xi)]` and
`B(0)=Omega(0)/P(0)`. The initial actual source is
calibrated and anchored at 0. Subtract
`[F0(a)/g(a)]U` to anchor its model F also at a.
Its selected value remains Omega(xi)!=0.
The degree-at-most-two coefficient
`omega(x-xi)B-S2` has roots 0,tau, so
`g=omega(x-xi)F0+gamma xP_*`.
At the other proper r the subtraction does not change F0.
If gamma=0, xi must be a root of g different from 0, hence
a proper root different from a; the anchored F is then a
nonzero multiple of G/(x-xi). Its primitive at a contradicts
the actual zero prefix. Thus gamma is nonzero and the ratio
(2) follows. The exceptional selected-class shadow starts
with F0=xP and B=-x; clear the other exceptional class and
subtract the same corresponding multiple of U. The other
proper values give (2) directly. This argument never divides
by P(a), which may vanish.

### 2c. S(0)=0 and sigma=0

Use the same reduced identity with `g=D`. The genuine
clean-only E6 source U of model D now has support only on
the clean origin and literal terminal. D(0)=1 and CU=e_s
literally. Take `H=Theta_*-P_*(0)U` with model
`xT=P_*-P_*(0)D`. Here H is anchored and nonzero on all
proper knots, and
[
 CH-\rho e_s=C\Theta_*\in E_6,
 \qquad \rho=-P_*(0)=[x^5]T/429 .
]
This pays the second-pivot source `(C-a)H-rho e_s`.
On all proper knots `T(r)=P_*(r)/r`; (1) pays the first
equation of (2). This includes P(0)=0 without using a
division by P at the origin.

For an off-tau selected xi, start with `F0=Omega-PB`
and B affine fixed by `B(tau)=S2(tau)/[omega(tau-xi)]`
and `B(a)=Omega(a)/P(a)`. Subtract F0(0)U to anchor at
0 without changing the proper samples. The comparison
coefficient `omega(x-xi)B-S2` has roots a,tau, giving
`D=omega(x-xi)F0+gamma(x-a)P_*`. If gamma=0,
xi is a proper root other than a and the anchored F is
G/[omega xi (x-xi)]; its primitive at a is nonzero.
Otherwise (2) follows on the other proper knots.
The selected amplitude Omega(xi) is nonzero even at
xi=0. For an exceptional selected class take F0=(x-a)P
and B=-(x-a), clear the other exceptional class, and
anchor at 0 by the same U subtraction. The resulting
proper samples give (2).

### 2d. S(0)!=0 and sigma=0

The terminal equation at zero forces P(0)=0, so put
`P=xP0`, `P_d=(x-tau)P0`. This case is already the
[published origin-factor theorem](../dirk14-m4-two-two-active-origin-factor-exclusion/README.md):
`Theta_* , C Theta_*` are the genuine grade-six pair,
their clean models xP_d and x²P_d, and the W ratio uses
P_d. For a self-contained shadow comparison, if xi is
off tau set `F=x Omega-PB`, with quadratic coefficient
B2=S3/omega and values
`B(tau)=S(tau)/[omega(tau-xi)]`,
`B(a)=a Omega(a)/P(a)`. Then
`G=omega(x-xi)F+gamma x(x-a)P_d`.
The selected amplitude is nonzero because xi cannot be 0
(P(0)=0 kills any such off-tau head). Gamma is nonzero by
the unequal-center test. The exceptional shadow uses
F=(x-a)P and B=-(x-a), selecting one of the actual
exceptional amplitudes. The old unlowered stage bank
gives the conclusion; equivalently apply the argument below
with H=Theta_* and rho=0.

## 3. The grade-eight second pivot and the actual head chronology

For each case, the specified E6 second-pivot source is zero
on all earlier raw rows before b2 and nonzero at b2. Its
genuine commutator `K_A=CA-AC-A²` is in F8 and zero at a.
The anchored clean sample space of F8 is the single
Lobatto line `H8=L6+L7`, nonzero at every proper clean.
Therefore the actual first pivot gives zero raw diagonal at b2.
For the two late cuts the same actual F9 clean line
pair `H8,H9=L5-L7` gives the fixed grade-nine refund,
since their samples at two different proper cleans are
independent. These clean lines already follow using E8,E9
in the class space, so there is no E10 assertion.

The shadows and (2) give exactly the hypotheses of the
[two-axis scalar cuts](../dirk14-m4-two-two-offgrid-no-head-exclusion/README.md),
§3, and of the fixed late-head determinant there. For a head
after b2 the four genuine forward contacts are
`JF(a)=JF(b2)=0` and
`J[xF](r)+l H8(r)=0` at r=a,b2. After the third clean the
grade-nine commutator gives the fifth fixed contact.
The three-clean reflected degree-four read and the first-head
four-clean input match have the true quadratic caps (the
degree-four scalar cap is even affine). Dividing its root
at the selected signed-only head gives the required affine
fits, so their exact fixed determinants exclude all such
placements.

If a head remains between a and b2 choose the latest first
representative among the eight signed-only classes. Its
shadow's F8 commutator has zero clean line by the earlier a,
and its head polynomial of degree at most four has at least
five earlier **distinct off-tau** head zeros. At least one
other earlier exceptional coordinate, nonzero on u_tau, and
the already earlier mask kill the remaining genuine core.
The commutator is therefore zero everywhere, its selected
first pivot has diagonal zero, and A of the shadow is zero on
all nonclean classes. It is zero at a; the actual second
diagonal is zero as paid above. Hence its second advance is
zero at b2. The commutator at b2 now kills the actual tap-sum
from the selected class, because b2-xi and the selected
input value are both nonzero. Later physical copies have
the same genuine grade-seven advance value, not assumed
equal raw coefficients. We obtain the same four forward
contacts. The last five proper forward cleans are the first
five reverse cleans before the first reverse signed head.
They exclude a even when a=sigma is W-silent in §2b.
There the degree-five anchored scalar input and (y-zeta)W
match throughout the literal retained prefix, with
`zeta=1-xi`; both errors are in the true quadratic cap.
The root at zeta gives the five-value affine fit. The fixed
binary quintic Sylvester checks exclude it. Thus **all**
signed-only class representatives are before the first
proper clean, with the literal terminal and raw copies
handled as in the actual causal bank.

## 4. Finish with the literal first pivot

If using §2a, §2c or §2d, keep the real E6 clean input H
with model xT and the true terminal refund
`CH-rho e_s in E6`, `rho=[x^5]T/429`.
The first proper input H(a)!=0. If using §2b, keep U:
U(a)=G'(a)!=0 and its first diagonal is nonzero.
Each retained input is zero through all earlier heads.
If the first diagonal is nonzero, its commutator is
clean-only and has nonzero H8 line. Pairing with **q,cq only**
in M5 gives two zero moments of W_r H8(r) on the six
proper roots; the origin value and terminal W are zero.
The Vandermonde kernel is a cubic numerator over D'(r).
The fixed Lobatto identities
`D'(r) H8(r) beta_r = -1/[28(1-r)]`
show that `W_r/beta_r = p(1-r)` with
`p(0)=0, deg p<=4`. On the first five proper reverse
cleans, which are headless, match W with beta p.
The genuine affine error gives `J_y p = R1 p`: the
difference has degree at most five and six distinct zeros
including 0. Since p is nonzero, its lowest coefficient gives
`R1(0)=0`, and comparing all coefficients makes p a
nonzero monomial `k y^j, 1<=j<=4`.
In §2b this already contradicts W_a=0 at a proper knot.
In the other cases, the actual caps for y^i W and beta y^i p,
i=0,1,2, force
`N'(y^i Z0)=y^(i+1) Z0/(j+i+1)` with
`Z0=W-beta p`, by the same five comparisons, using
the literal M7^0 cap at the largest input. The first
reverse head of nonzero inverse clock has nonzero W,
and the i=1,2 equations require different diagonals.
Any earlier head at numerical reverse zero has zero input
in both tests; neither it nor a duplicate is fused with the
literal terminal.

If the first diagonal is zero, only the cases with H remain.
The grade-eight clean line of K_A H is zero at a and its
nonclean values are zero by chronology and the genuine class
trace. Thus A H vanishes through a and on all heads and mask.
The paid second diagonal makes A²H zero at b2, and the
actual K_A H at b2 forces the tap-sum from a to vanish,
since a!=b2 and H(a)!=0. The A-reads at a,b2 of H and
`CH-rho e_s` both vanish. The input
`C((C-a)H-rho e_s)` is genuine grade seven; its advance
also vanishes there by the actual zero-prefix and zero
second diagonal. Its grade-eight pure error has the one
H8 line. Their scalar models give the exact three paired
contacts
[
 J[xT](r)=0,\quad J[x^2T-\rho G](r)=0,\quad
 J[x^2(x-a)T-\rho xG](r)+lH8(r)=0
 \quad(r=a,b2).
]
These are the **lowered** 6-by-7 contacts of the published
constant-remainder proof, not its unlowered analogue.
They force a projectively unique nonzero quintic T at each
ordered pair. All four other proper reverse cleans precede
the first forward cleans in question and have no heads.
With `V_i=beta_i G'(1-y_i)T(1-y_i)` the true signed
ratios are proportional to 1/V_i. Match the degree-four
anchored input with values 1/V_i to a constant multiple of
W through those four rows. Both genuine errors are affine.
The resulting highest cubic divided difference on
`V_i J p(y_i)` is nonzero by that same exact replay.
This excludes the zero-first-diagonal case as well.

## Verification and publication boundary

```sh
# Within a checkout with the pinned support directories:
python3 -B verify_inputs.py
bash replay.sh
lean -j1 AffineRemainder.lean
sha256sum -c SHA256SUMS
# For a separate private work copy, set RK_RESEARCH_INPUTS to the
# read-only public ai-generated/research directory for the first two commands.
```

The new fixed self-centered primitive values are nonzero at
all six roots at each of four split places. The six distinct
root samples exhaust the fixed rational hull; the leading
coefficient and primitive denominators are units. Integral
Horner and optional independent FLINT cross-check them. The
public lowered and chronology determinant receipts are
byte-pinned and replayed. No unknown clock or tableau
coefficient is reduced. The module-style Lean file checks
the scalar terminal-refund and shadow identities; not the
rooted flags, class chronology, or finite arithmetic.
