# No five-label head in the real all-live rank-two ERK12 chart

**Theorem.** A strict real eighteen-stage tableau of ordinary rooted
order at least twelve with all ordinary weights nonzero cannot be in
the rank-two head chart with five effective head labels and quartic
pure rank four. In the notation of the
[fibre-packing packet](../erk12-eighteen-rank-two-fibre-packing/README.md),
this excludes **$r=2,\ f_4=4,\ N=5$** entirely, including the one-clock
latent core. It leaves that packet's $N=9,10$ cases, the separate
all-live rank-three two-pair case, and zero-weight tableaux.
The unrestricted numerical bound is not improved.

## 1. True numerical selectors and the clean head geometry

Use grade = rooted size minus one, $B=\operatorname{diag}(b)$ and
$C=\operatorname{diag}(c)$. Write $E_j$ for the genuine numerical
bank and $F_j$ for its zero-model part. The true input from the
fibre-packing packet is
\[
 \begin{gathered}
 \dim F_3=2,\quad F_3\subset U,\quad\dim U=3,\qquad
 F_4=U+\mathbb Rw,\quad F_5=U+wP_1(c),\quad F_6=U+wP_2(c),\\
 \operatorname{Ann}(E_6)=BF_5,\qquad
 F_7\cap\{z:z_{18}=0\}=U+wP_3(c).
 \end{gathered}
\]
Here $P_j$ means degree at most $j$ and $U$ is the maximal
clock-invariant core. The actual reverse advance in old indexing is
$A^\dagger=B^{-1}A^TB$; after reversing coordinates and clocks,
it is ordinary order twelve by the earlier rank-four reverse
proof. The latter puts the reverse pure flags through five
inside the corresponding forward ones; $F_3,F_5$ coincide
by their forced ranks and $F_6$ by their clock advance.
Containment at grade four suffices for our error estimates.

Write $D=L_6'/42=132X^5-330X^4+300X^3-120X^2+20X-1$,
$Z=Z(D)$, and $H=D/132$ (monic). The seven scored labels
$\{0,1\}\cup Z$ carry their genuine positive Lobatto pools
$\omega_\xi$; all other label pools vanish. The actual endpoint
fit is $D(c)=e_{18}-e_1+u_f$ with $u_f\in U$. Literal origin
and terminal are at 0 and 1 and have zero pure reads through $F_6$.
On every off-grid label its whole indicator belongs to $U$ by
localizing the endpoint fit. On each endpoint label the indicator
of all peers **except the literal endpoint** belongs to $U$ by
the same fit. These claims do not erase any physical clock peers.

All first head pools vanish locally. The square at each of the
five effective labels is nonzero and has the barycentric form
$\sum_{c_i=\xi}b_i w_i^2=\rho/H_{\rm eff}'(\xi)$,
where $H_{\rm eff}$ is their monic hull and $\rho\ne0$.
We identify this hull later rather than assuming it is $H$.

From the same measured seventh-grade flags, $U$ is stable under
the diagonal multipliers from $F_3$. Indeed for a localized core
$u$, its true product with $v\in F_3$ is grade seven and
terminal-zero; a degree-three head cannot concentrate on one
of five effective labels. Choose a joint diagonal complement to
$U$ for $C$ and two basis multipliers of $F_3$, and choose $w$
there by subtracting a true core vector. This does not change
any local first or square pool: localized core reads, their
squares, and their products with a head are genuine paid
pures on that fibre. Now for any $v\in F_3$,
the true terminal-zero grade-seven product gives the **literal**
identity
\[
                           v\odot w=wQ_v(c),\qquad \deg Q_v\le3:
\]
the product and all head marks lie in the complement.
Consequently all nonzero head reads at one clock lie in a
single joint $(c,F_3\text{ reads})$ block. A block is
**active** when its $F_3$ profile is nonzero, **clean** otherwise.
Every active block's indicator belongs to $U$ by projecting
a nonzero constant $F_3$ read. At least two active blocks
are required by the rank of $F_3$. Therefore the clean part
of $U$ has dimension at most one and, if nonzero, is localized
at one numerical label. We call that direction the latent core.

For $\xi\in Z$ let $I_\xi$ indicate its actual clean physical
slots. The ordinary pool on that block is $\omega_\xi$:
the active indicators have zero pools. For any $f\in P_5$
with $f(0)=0$, the genuine $f(c)$ can be corrected by $U$
to the **actual** vector
\[
                     \sum_{\xi\in Z}f(\xi) I_\xi+f(1)e_{18}.
\]
At off-grid labels use their whole indicators; at interior
labels use the active block indicators; at clock 1 use the
peer indicator. Input at clock 0 is already zero. Since
$Ae_{18}=0$, advancing this true grade-five input produces
the genuine model $\int_0^X f$ on the actual advance of
the clean interior selector. In reverse use $f(1)=0$,
the clock-0 peer correction and the literal $e_1$ with
$A^\dagger e_1=0$, giving $\int_X^1 f$.
These are local numerical selectors, not deleted tableaux.

In any genuine $E_6$ pair, its normalized weighted mean on
a clean interior block is its scalar model at that clock.
The local core sums vanish by joint localization of $U$.
Its head first sum also vanishes: the head on that label
is in a single joint block and has full first pool zero.
Let $\mathcal J_0,\mathcal J_1$ be the matrices at the five
nodes $Z$ of the above integrations, with degree-five
interpolation anchored respectively at 0 or 1. They are
adjoints for the positive diagonal $\omega$ by ordinary
integration by parts and the degree-eleven Lobatto rule
against the two differently anchored interpolants. The
forward cardinal for source $\zeta$ is
\[
          f_\zeta(X)=\frac{X(H(X)/(X-\zeta))}{\zeta H'(\zeta)} .
\]
The split-prime scalar test below verifies that all 25
entries of $\mathcal J_0$ (hence also $\mathcal J_1$)
are nonzero.

At an interior label whose clean block contains neither
latent core nor head, its clean $E_6$ restriction is just
the constant, and its localized annihilator is zero.
This is the exact $\operatorname{Ann}(E_6)=BF_5$:
a genuine degree-one head coefficient cannot isolate one
of five labels, and no local core is present by assumption.
Thus the clean block has one physical slot. Its own
clean cardinal has numerical inputs only on that slot
and the literal terminal, so its advance at the sole
slot is zero by strictness, contradicting the fixed
nonzero diagonal mean. Every interior label except
possibly the latent clock thus contains a **clean head**.

This gives at least four clean effective labels. For any
$v\in F_3$ the cubic $Q_v$ above vanishes on those four,
hence $w$ is zero on all active blocks. If there is no
interior latent core, all five effective labels are
already interior clean. If the latent core is at an
interior label, no effective head remains possible
outside the interior: any off-grid clean slot would
project its whole fibre indicator to a second latent
direction, and the same holds for any clean endpoint
peer by its peer indicator. The literal endpoint reads
of $w$ are zero. This still forces **all five heads**
at the five interior clean labels; in particular
$H_{\rm eff}=H$. No dormant physical row has been
removed by identifying it with its clock.

Every clean interior block without latent core has
exactly two physical slots: its numerical rank is two
($1,w$) and its localized annihilator is zero. Both
head reads are nonzero by the zero first pool and
individual nonzero weights, and they are distinct
by rank. Call these **regular pairs**. If the latent
core is at $\eta\in Z$, its clean block has rank
three ($1,w$ and the core), with one localized
annihilator, so it has four physical slots.
The constant is independent on this block by its
positive ordinary pool and zero pure and head pools.
The other four interior labels are regular pairs.

In the latent interior case the two active blocks each
have core dimension one and exactly two physical slots
(their constants are in $U$, $w$ is zero there, and
their local annihilator dimension is one). Their two
indicators actually span $F_3$ because its profiles
are constant on each and zero elsewhere. The twelve
clean interior slots, four active slots and two literal
endpoints exhaust the width. Thus in this case the
same clean selectors are available for anchored scalar
$f$ of degree **three** at true grade three:
the only extra slots to correct are the two $F_3$
indicators. The identical assertion is true in the
actual reverse. There is no unpaid grade-four correction.


## 2. True prefix cuts and reciprocal head reads

For regular label $\xi$ let $w_\xi^+$ be its first clean
head read in the physical forward order and $w_\xi^-$
its other read (first in the actual reverse order).
The two local weights have pool $\omega_\xi$, first
head pool zero, and square pool $\rho/H'(\xi)$.
Expanding the zero quadratic
$(w-w_\xi^+)(w-w_\xi^-)$ on those literal two stages gives
\[
 w_\xi^+w_\xi^-=-\rho/(\omega_\xi H'(\xi)),\qquad
 s_\xi t_\xi=\gamma_\xi/\rho,\quad
 s_\xi=1/w_\xi^+,\quad t_\xi=1/w_\xi^-,\quad
 \gamma_\xi=-\omega_\xi H'(\xi).
\]
Neither individual weight's sign is constrained.
Both reciprocal vectors are nonzero in every
regular coordinate.

In either orientation list the **first clean occurrences**
of the five distinct interior labels, an actual chronological
order $O$. At the cut at its $k$-th first occurrence, let
$S$ be the regular labels in the prefix up to and including
position $k$, and let $L$ be the labels still unused before
position $k$, including the label at $k$. Any corrected
clean selector supported on $L$ has zero advance at every
first regular slot of $S$. A slot at the first occurrence
of its own label cannot use itself, and all earlier active
masks, even same-clock masks, are literally cleared. The
literal terminal contribution is ineffective. The timing
of second or later occurrences is unrestricted by this
argument.

Let $z$ be model-node values supported on $L$ of one
genuine anchored grade-$g$ selector. Its advance on a
regular target has numerical form
\[
           (\mathcal J_\sigma z)_i+w_i Q(\xi_i),\qquad
                                          \deg Q\le g-3
\]
for $g=3,4,5$, by the exact $F_{g+1}$ flags and the
absence of $U$ there. Thus
$s_i(\mathcal J_0 z)_i$ on $S$ must fit degree at
most $g-3$ (and $t_i(\mathcal J_1 z)_i$ in reverse).
The coefficient tests for degree at most $j$ on distinct
nodes $S$ are the linear barycentric rows
$\xi_i^m/H_S'(\xi_i)$ for $0\le m\le |S|-j-2$.
This follows by the coefficient of the unique highest
power in Lagrange interpolation and by dimension.

Grade-five values on $L$ are arbitrary. Put $a_0=X$ and
$a_1=1-X$. For grade four or three the allowed source
values additionally satisfy
\[
 \sum_{i\in L} z_i\,\frac{\xi_i^m}{a_\sigma(\xi_i)H'(\xi_i)}
                    =0\quad(0\le m\le4-g),
\]
by the same interpolation applied to the degree
$g-1$ polynomial after division by the anchor.
For grade four choose a basis by compensating each
unit source at the last label of $L$; for grade three
compensate at its last two distinct labels.
The rows in the calculations are exactly these
substituted into the target barycentric tests.
Under the plain five-pair chronology, only grade
five is used. In the latent chart the two true
$F_3$ mask indicators from §1 pay also for grades
three and four.

## 3. Complete degree-preserving split-prime check

The degree of $D$ is preserved at prime 181, where its
five roots split simply as $52,81,91,101,130$.
Every anchor, distinct-node derivative, positive
Lobatto grid weight, and scalar primitive denominator
used in the tests is a unit there. The fixed diagonal
weights are computed by the degree-six cardinal
integrals. The 25 entries of $\mathcal J_0$ have product
149 modulo 181. The reverse matrix is its exact
weighted transpose. None of these checks samples
or rounds a real numerical clock.

**Five regular pairs.** Only the last two of the
five first-occurrence labels matter: the final source
has a five-node grade-five prefix (two barycentric
rows), and the penultimate has a four-node prefix
(one row). These three forward rows have rank
three at every split-prime order. Use a
two-dimensional solution basis $s_i=u_i\alpha+v_i\beta$.
By the reciprocal equality, the reverse rows also
annihilate the vector with entries
$\gamma_i\prod_{j\ne i}s_j$. These are homogeneous
quartic tests. All $20^2=400$ ordered cases have gcd
one after affine dehomogenization and at least one
nonzero leading quartic, excluding infinity.
This includes possible residue points with zero
coordinates after clearing denominators.

**One four-slot clean latent fibre.** For every
special $\eta$, enumerate all 120 orders of the five
labels on each side, with all three paid grades.
Identical reduced residue row spaces can be grouped.
Every system on the four regular reciprocals has
rank three or four. Rank four is impossible
immediately. If rank three, substitute its one
free basis vector into
$\gamma_i\prod_{j\ne i}s_j$ and the reverse rows.
At least one test is nonzero in every case.
The total reduced counts for the five special
labels are $23\cdot25,25\cdot25,25\cdot25,25\cdot25,
25\cdot23$ (3025 row-space pairs, of which 2902
explicitly test a rank-three reciprocal direction).
No intermediate $u$ profile in the four-slot
special fibre was assumed or sampled.

**Reduction argument.** In the algebraic splitting
field of $D$ choose a prime over 181. Leading degree
and simple splitting allow the five true roots to
reduce bijectively to the listed five, in whatever
order. All exact orders and special labels map to
enumerated ones. Row reduction uses nonzero
residue pivots only, so the chosen independent
original rows lift with unit pivots. Additional
unused exact rows can be discarded: a true
solution satisfies the retained ones. The
resulting exact forward basis has integral
coefficients at the chosen prime and reduces
to the computed basis. Grouping identical
residue row spaces does not identify exact
tableau orders; every exact order lifts its
own retained rows in this way.

If the forward rank is three with four unknowns,
the reciprocal tests are homogeneous cubics
nonzero on its basis direction already in the
residue. With five unknowns a true solution would
give a common point of the exact quartics on the
forward projective line. Its ratio is algebraic
if finite, since the checked polynomials are
not all zero, and infinity is handled by the
leading tests. At an extension of the same prime,
normalize those projective coordinates so at
least one is a unit and both are integral.
Reduction would give a common residue point,
excluded even if an amplitude denominator
vanishes in that residue. Thus no generic
nonvanishing premise was introduced.

Run python3 replay.py (standard library only) for
the complete exact finite gate. Certificate.lean
checks the fixed primitive and scalar matrix by
kernel reduction and the two larger enumerations
by portable executable assertions. The tableau
argument is written, not a native width theorem.

