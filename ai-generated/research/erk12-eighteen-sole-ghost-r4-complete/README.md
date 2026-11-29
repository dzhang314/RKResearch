# Complete one-dimensional-core exclusion for a sole internal ERK12 zero weight

**Theorem.** A strict real order-twelve tableau at width eighteen cannot
have exactly one internal zero ordinary weight, $f_6=6$, and a
one-dimensional maximal clock-invariant subspace of the genuine
$F_5$. This is the **complete** sole-internal-ghost $r=4$ chart,
including both nonaligned backward alternatives.
It does not address larger invariant cores, $f_6=7$, multiple
zeros, or the all-live tableaux. The unrestricted width floor
remains eighteen.

We use ordinary rooted grade (tree size minus one),
$C=\operatorname{diag}(c)$, $Y=I-C$, $B=\operatorname{diag}(b)$,
the genuine numerical bank $E_j$, its pure part $F_j$, and
the genuine backward rows $L_j$. A product of total grade at most
eleven has its paid elementary integral; a backward row of grade
$j$ annihilates $E_{11-j}$.
Let $P_k$ denote polynomials of degree at most $k$ and
$Jp(X)=\int_0^X p$.

The [first sole-ghost packet](../erk12-eighteen-sole-internal-ghost-r4/README.md)
supplies exactly the following genuine input:
\[
 \begin{gathered}
 U=\mathbb R e_2,\quad d=Ac-c^2/2=d_2e_2\ne0,\quad
 v=Ae_2\ne0,\quad v=wR(c),\quad \deg R\le1,\\
 F_5=U+wP_3(c),\quad F_6=U+wP_4(c),\quad
 E_6=P_6(c)+U+wP_4(c),\quad \dim E_6=13 .
 \end{gathered}
\]
Here $w_2=0$, $w_1=0$ by the physical origin, the number $N$ of distinct
actual head labels ($w_i\ne0$) is at least nine, and every such physical
row is live. The genuine cubic has $v_2=0$ and $v_3\ne0$. Its square gives
\[
                     v^2=w K_4(c),\qquad \deg K_4\le4 .
\]
The ghost term is zero by the literal read at row 2. Define rows
\[
 V=\operatorname{Ann}(E_6),\quad
 \lambda=(Bw)^T,\quad W=\lambda P_3(c)=BF_5,\quad
 \ell_1=b^T A-b^T Y,\quad h=2b^T YA-b^T Y^2.
\]
Thus $\dim V=5$, $\dim W=4$, $W\subset V$, and both $V,W$
vanish at the actual ghost since $e_2\in E_6$.
The first and second genuine head moments are
\[
           b^T C^k w=0\ (0\le k\le9),\qquad
           b^T C^k w^2=0\ (0\le k\le7).
\]
No nonsingular diagonal weight is assumed at the ghost.
Where a live same-clock contrast is used, it is an actual
row of the full numerical annihilator.

**Terminal shortcut.** The first packet's terminal factor proof
requires only that $c_{18}=1$ and the literal $e_{18}$ is in $E_6$;
the rank-five backward hypothesis there is merely how those were
obtained. Indeed the paid live product then makes $F_5$ terminal
zero and so does its true clock advance $F_6$. The actual terminal
model is $XD$ with $D=L_6'/42$, its read forces $N\ge11$,
and the true $v^2$ yields the fixed terminal omitted-factor exit.
We reuse that exact proof whenever this shortcut is earned.
In particular the previously covered $\ell_1=0,\dim L_5=5$ case is
already excluded.

## 1. A numerical first relation is enough, even without the origin axis

For $j=7,8,9$ consider the progressively clock-generated comparison
rooms
\[
        P_j(c)+U+wP_{j-2}(c)
            = E_6+C E_6+\cdots+C^{j-6}E_6 .
\]
Suppose their actual ranks are $14,15,16$ respectively.
Their formal evaluation kernels have dimensions $1,2,3$.
Choose the degree-seven room's nonzero relation in the form
\[
                          F(c)=u+w Q(c),\qquad \deg Q\le5 .
\]
Its scalar part $F$ is nonzero, since $U+wP_5$ is independent
on the $N\ge9$ actual head labels. All pure terms on the right
are genuinely through grade seven, so $F(0)=0$ by the literal
origin, and $\int_0^1 F(X)X^k=0$ for $0\le k\le4$.
Write $F=XP_*$: the fixed $X\,dX$ orthogonal basis gives
\[
 P_*\sim J_5\quad\text{or}\quad P_*\sim J_6+\tau J_5 .
\]
Here the $J_j$ are monic for that weight. These conclusions do
**not** require $e_1\in E_6$ or any normalization of $P_*(0)$.
If $\deg F=6$, then $\deg Q=5$, since otherwise this same
relation would already occur in the separated $E_6$ bank.
The shifts of the full relation, with $U$ shifted numerically,
are independent by their different scalar leading degrees
and exhaust the measured kernels at eight and nine.

Suppose additionally that the grade-eight numerical room $E_8$
is exactly the indicated clock-generated one. The true pure
products $v w C^k$ for $0\le k\le3$ are grade at most eight,
using a genuine $w C^k$ of grade five.
Decompose each in this measured $E_8$ room, with scalar
component $Xg_k$ by its literal origin read.
The scalar component has four paid $X\,dX$ moments
($\int X^{j+1}g_k=0$ for $0\le j\le3$).
Consecutive actual shifts give
$g_{k+1}\equiv Xg_k\bmod P_*$ in the next measured comparison
room. This does not use any extra part of a possibly wider $E_9$.
Here is the precise leakage calculation:

* For $\deg P_*=6$, subtract the two allowed relations
  in $E_8$ to remove scalar degrees eight and seven,
  leaving $g_k\in\langle J_4,J_5\rangle$.
  Multiplication by $X$ takes $J_4$ out of that plane by its
  nonzero $J_3$ coefficient, and takes $J_5$ modulo $P_*$
  to that plane with nonzero $J_4$ coefficient. The two
  successive stay-in-plane tests force all residues zero.
* For $\deg P_*=5$, removing scalar degrees seven and six
  leaves $g_k=\alpha_k X^7+p_4$ with $\deg p_4\le4$.
  Reducing modulo $J_5$ leaves the first three moments
  unchanged (quotient degree at most two), so the remainder
  lies in $\langle J_3,J_4\rangle$. The same two nonzero
  Jacobi subdiagonals force zero residue. The fourth moment
  then kills the quadratic term of the quotient by $J_5$,
  because $\int X^6 J_5\ne0$ is its fixed monic norm.
  The allowed scalar gauge now has degree at most four, so
  this remainder-zero $g_k$ is zero itself.

These are the same monic Jacobi recurrences as in the
[origin-pencil leakage proof](../erk12-eighteen-tight-reverse-all-live/README.md#unique-physical-origin-marker-and-the-leakage-comparison);
the numerical relation just proved replaces that proof's literal
origin marker. In either case the actual scalar components vanish.
The ghost coefficient also vanishes at row 2. Thus
$v w C^k=w Q_k(c)$ with $\deg Q_k\le6$.
Consecutive comparisons on the $N\ge9$ effective labels give
$Q_{k+1}=XQ_k$ as polynomials, whence
\[
                         v_i=G(c_i)\quad (w_i\ne0),\qquad
                         0\ne G\in P_3 .
\]

Whenever this fitted $G$ is available on the whole head,
we can use the first relation alone. It gives
$F R=GQ$ on the $N\ge9$ labels, hence as an identity of degree
at most eight. There is a nonzero factor $P\mid F$,
$\deg P\le3$, fitted by an actual read $v$ or $w$:
if $R$ is constant, or $R\nmid G$, or $R\mid Q$, use
$G$ with the true $v$. Otherwise $G/R$ fits $w$ off the
root of $R$, and at its root use the actual $F=wQ$ with
$Q\ne0$ there. Both first and second clock shifts of this
selected read really belong to $F_5$.

Clear the literal ghost coordinate of each true contrast
using $e_2$. If $P(0)\ne0$, use $X(P-\text{read})$ and
$X^2(P-\text{read})$; otherwise use $P-\text{read}$ and
$X(P-\text{read})$. Both have grade at most five.
The first has nonzero model, hence a first actual nonzero
numerical read. That row has clock $x\ne0$, is off ghost
and head, and by the true relation is an omitted root of
$P_*$. All $F_6$ vanish there and both advances vanish
by strictness. Thus $J[X\widetilde P](x)=J[X^2\widetilde P](x)=0$
for $\widetilde P=P$ in the first case, $P/X$ otherwise;
in both cases $\widetilde P\mid P_*$.
The [exact two-primitive pencil gate](../erk12-eighteen-tight-reverse-all-live/README.md#two-paid-primitives-of-an-actual-factor-of-the-origin-model)
excludes this. Its check applies to any $J_5$ or
$J_6+\tau J_5$ and any omitted nonzero root; the normalization
of a literal marker at zero is not a scalar hypothesis.

### Nonzero first backward residual

If $\ell_1\ne0$, strict backward growth and $L_5\subset V$
give $\dim L_j=j$ through five.
The $E_6,E_7,E_8,E_9$ ranks are then exactly $13,14,15,16$.
Here there is no numerical plateau: an $A,Y$-invariant
plateau annihilator would already contain
$2b^T YA-b^T Y^2$. On its invariant row quotient, multiplying
this relation by the diagonal partial inverse $Y^+$ would
make $b^T Y$ an eigenrow of the nilpotent $A Y^+$, contrary
to $b^T Y1=1/2$. The same argument proves strict backward
growth if successive backward rooms plateau. Exact backward
caps supply the matching upper ranks.

The full annihilators at $E_6,E_7,E_8$ are $L_5,L_4,L_3$.
None is clock invariant by the paid outgoing Hermite gain:
at degree five the gain is three into $\operatorname{Ann}(E_5)$
with only two directions available; at degrees four and three
it is two with only one available. Thus the actual $C$-advance
fills each following numerical room. The preceding leakage and
pencil exit applies, closing $\ell_1\ne0$.

## 2. Minimal backward rank, with distinct visible and backward orbits

Now $\ell_1=0$, $\dim L_5=4$ and the exact low ranks are
$j-1$. The actual last clock is 1 and every $L_5$ row
vanishes there by strictness. The
[paid reverse rank-one chronology](../../lower-bounds/proof-dependencies/pass0045_q6_odd.md)
makes $h$ multiclock. Its hypotheses are the exact paid
minimal backward ranks and the original scalar moments,
not nonzero weights at all rows. The outgoing Hermite
gain two prevents invariance of $L_3,L_4$, which gives
$L_3=hP_1$, $L_4=hP_2$, and $H:=L_5=hP_3$.
In particular the degree-three polynomial map on $h$ is
injective. These steps do not require invariance or
noninvariance of $L_5$ itself.

If $H\ne W$ then $V=H+W$ and their intersection has
dimension three. For two intersection coefficient pairs
$\lambda p=hq$, $\lambda p'=hq'$ with $p,q,p',q'\in P_3$,
the polynomial $pq'-p'q$ vanishes at all $N\ge9$
head labels (evaluate at a nonzero $\lambda_i$), so
is identically zero. Thus all polynomial pairs are
$(p,q)=(a s,b_0 s)$ with $(a,b_0)$ coprime.
The three independent $s$'s force
$\max(\deg a,\deg b_0)\le1$. If the maximum is one, the three $s$'s exhaust $P_2$, so the
actual equality $\lambda a= h b_0$ holds (take $s=1$).
By pointwise Bézout there is a row $z$ with
$\lambda=z b_0,\ h=z a$, and $V=zP_4$.
If both degrees are zero, the actual rows are
proportional except on the common zero set of the
three $s$'s, at most one clock. It cannot be empty.
After scaling $h$ write $h=\lambda+\mu$, with the
nonzero $\mu$ localized at that clock, so
$V=\lambda P_3+\mathbb R\mu$.

Both forms give the $14,15,16$ ranks of the
clock-generated comparison rooms of §1:
their annihilators are respectively $zP_3,zP_2,zP_1$
or $\lambda P_2+\mathbb R\mu,\lambda P_1+\mathbb R\mu,
\lambda P_0+\mathbb R\mu$. Compare consecutive
polynomial degrees on at least $N-1$ active labels;
the only concentration possible in the second form
is the displayed $\mu$. Thus the first true
relation $F=XP_*$ is always available here.

If $w_{18}=0$ then both $W,H$ vanish at physical
18 and the terminal shortcut applies. Otherwise
$a(1)=0$ in the first case, or the localization
clock of $\mu$ is 1 in the second. In the first case,
if $v_{18}\ne0$, the true row $Bv\in
\operatorname{Ann}(E_8)$ is independent of the true
$L_3$ and $L_4$, because those vanish at physical
18. It caps the ranks of $E_7,E_8$ by $14,15$.
Their clock-generated lower ranks match, so the
leakage and pencil exit of §1 applies.

In the first case with $v_{18}=0$, $R$ is affine
with root 1, and $K_4(1)=0$ by the genuine square
at the live terminal with $w_{18}\ne0$. Thus
$G=K_4/R\in P_3$ fits $v$ at all head clocks
other than 1. In the localized case the paid
row $h\odot v$ annihilates $E_6$ (the genuine
grade-three $v$ multiplied by an $E_6$ input is
through nine). Hence $h\odot v\in V$ gives a cubic
$G$ fitting $v$ on the head off 1, since $h=\lambda$
there. The true square then gives $K_4=R G$ by
polynomial comparison on the $N-1$ other labels.
If $R(1)\ne0$, this already fits at 1 as well.
In either subcase $G$ is nonzero by $N\ge9$ and
the nonzero affine-or-constant $R$.

If $G$ fits on the whole head, use §1.
If not, $R(1)=0$, $v=0$ there, and $G(1)\ne0$.
The actual head moment of $\lambda G$ and the paid
ordinary product $b^T(w\odot v)$ are both zero,
so $\sum_{c_i=1}\lambda_i=0$. This requires at least
two head-active live rows at clock 1, including the
actual terminal. We have $FR=GQ$ at the other
$N-1$ labels. If $N\ge10$ it already gives an identity.
If $N=9$, the equality at 1 follows as follows:
in the first form for $V$ there is no localized
nonzero eigenrow, so two head peers must have
different $w$ or their identical $E_6$ reads would
supply such a contrast. In the second form, at
$N=9$ the first head pools vanish on all labels
and the squared pools are all nonzero: their
one-dimensional Vandermonde kernel cannot have
a zero entry unless they all vanish, which would
give nine disjoint annihilators in the rank-five
$V$ (the first sole-ghost packet's localized
square test). Thus at 1 two unequal $w$ reads
are required there too, since uniform nonzero
reads with first pool zero have square pool zero.
The actual $F=wQ$ at the two unequal reads forces
$F(1)=Q(1)=0$, establishing the missing comparison.
In all cases the degree-eight identity gives
$Q(1)=0$ by $G(1)\ne0$, and hence $F(1)=0$ by
the actual terminal head read.

Now $F\sim X(X-1)D$. Indeed $P_*$ has root 1
and five $X$-weighted moments, so $P_* /(X-1)$
is the fixed degree-five orthogonal line for
$X(1-X)\,dX$; lower degree would vanish by its
positive Gram. The identity and $R\nmid G$
give $G\mid F$, hence $G\mid XD$ as $G(1)\ne0$.
The actual grade-five input $C(1-C)(G(c)-v)$
and its literal ghost correction have nonzero
model. Its first numerical mismatch cannot be
at 0 or 1, is off head, and is at an omitted
root $x$ of $D$. All previous **actual** reads
of this single input are zero (any number of
earlier clock-1 peers are suppressed by $1-C$).
Strictness and the zero $F_6$ reads there require
\[
                        \int_0^x X(1-X)G(X)\,dX=0 .
\]
The fixed omitted-root gate in the replay excludes
this for every degree-at-most-three factor of $XD$.
The degree buckets 0,1,2,3 have respectively
5,25,50,50 tests; prime 181 works in degrees
0 through 2, and prime 43 in degree 3.
Both preserve degree and split the five $D$
roots simply; higher integrand denominators
are units. This completes the distinct-orbit case.

## 3. Equal orbits: a real dormant density and its second causal read

If $H=W$, the three actual shifts of $h$ into
$\lambda P_3$ give $h\parallel\lambda$ by the same
clock-degree comparison at $N\ge9$.
In particular $w_{18}=0$. As above $\lambda\odot v$
is in $V$. If it is outside $W$, then it and $W$
span $V$ and all these rows vanish at the actual
terminal, giving the terminal shortcut. Otherwise
$v_i=G(c_i)$ at every head row for some nonzero
$G\in P_3$.

Both endpoints are zero on $W$.
If the one extra row of $V$ vanishes at physical 18,
use the terminal shortcut. If it vanishes at
physical 1, then $e_1\in E_6$. Its actual origin
model is the $J_5$ or $J_6+\tau J_5$ pencil,
and $C e_1=0$ gives the first relation $F=XP_*$,
with $Q$ of degree at most five. The already
fitted cubic uses only this relation in the
pencil exit of §1, not the higher comparison ranks.
It remains that the extra row has both endpoint
reads nonzero. Then $V$ has **no localized
eigenrow**: a row outside $W$ has nonzero physical
reads at the two different endpoint clocks, and
any row within $W$ cannot concentrate on one label.

Choose a nonzero true numerical marker
$T=\alpha e_1+\beta e_{18}\in E_6$ with
$\alpha\beta\ne0$ by exact full annihilation of
the one extra row of $V$. Its model $f\in P_6$
has $f(0)=\alpha,f(1)=\beta$ since all $F_6$
are zero at the endpoints. On the head and on
all other live dormant rows respectively its
actual pair gives $f=w Q_4$ and $f=0$, where
$\deg Q_4\le4$. In particular
$f R=G Q_4$ polynomially on the $N\ge9$ marks.
No assumption on the individual endpoint signs
or the range of the other clocks is used.

**Head count and exact restriction kernel.**
If $R$ is constant and $\deg G\le2$, the actual
read $v$ is proportional to $w$ and all three
of its first clock shifts are genuine in $F_5$.
The ghost-corrected inputs $X^k(G-v)$, $k=1,2,3$,
at the first nonzero mismatch give the nonsingular
three-moment contradiction of the first packet.
Similarly if $R\mid G$ and $w$ fits $G/R$ on the
whole head, use this degree-at-most-two fit with
the same three actual shifts of $w$.
Otherwise either:

* $R$ is constant and $\deg G=3$, or $R$ is
  affine coprime to $G$. In each the active
  head read is $w=G/R$ uniformly at each label,
  and no active label has $R=0$. It occurs at
  only one physical row per label because any
  equal pair would supply a localized row in $V$.
  The first head moments through degree nine give $N\ge11$.
  If $N=11$, the barycentric numerators of the
  first and square pools have degrees $0,2$,
  respectively, and satisfy $G R_1=R S_2$.
  This is impossible for a nonzero constant
  $R_1$: if $R$ is affine coprime to $G$,
  $R$ must divide $R_1$; if constant,
  $\deg S_2$ would be three. Thus at least twelve
  physical live head rows occur.
* $R$ is affine and divides $G$, but at its
  root $\rho$ some real head read does not fit
  $G/R$. All other active labels are singletons,
  so again $N\ge11$ from the first head moments.
  On those labels the first and squared barycentric
  numerators $R_1,S_2$ satisfy $S_2=(G/R)R_1$;
  by degree at most $N-9$ the polynomial identity
  holds and gives the same pooled equality at
  $\rho$. A singleton nonzero head there would
  therefore fit $G/R$, so two actual head rows
  are required at $\rho$ and there are at least
  twelve physical live head rows.

In every surviving case $G\mid f$:
this follows from $fR=GQ_4$ if $R$ is constant
or coprime to $G$. In the pole exception the same
relation says $f=(G/R)Q_4$; an actual read not
fitting $G/R$ at $\rho$ forces $Q_4(\rho)=0$ by
the genuine $f=w Q_4$ relation there, so again
$G\mid f$. Consequently $G$ is nonzero at both
literal endpoint clocks.

The live $E_6$ representation $P_6(c)+wP_4(c)$
is injective on its formal column bank: after a
zero live restriction the only possible numerical
axis is the already separated $e_2$.
Its formal kernel on head rows alone is exactly
\[
                       (G(c)-v) P_3(c)
\]
as evaluated vectors on the whole live chart.
For constant $R$ with $\deg G=3$, the equation
$R p+G q=0$ on the heads (polynomials of degree
at most seven) forces $q$ of degree at most
three, and gives precisely that bank.
For affine $R$ coprime to $G$, the same equation
forces $q=R s$, $\deg s\le3$, $p=-Gs$.
For the pole case, $p+(G/R)q$ is zero on all
other marks (degree at most six), and the real
nonfitting read forces $q(\rho)=0$. This gives
the same kernel. There are thus four independent
dormant-supported live numerical vectors, whose
dormant reads are $G(c)P_3(c)$. At least four
different dormant labels have $G(c_i)\ne0$.
There are at most five physical live dormant
rows in total because at least twelve are heads.
Any duplicate dormant live clock would give a
localized eigenrow in $V$, so those labels are
distinct. Two are the literal endpoints; the
number $l$ of nonendpoint dormant mismatch
labels is therefore 2 or 3. These are physical
nonendpoints with clocks different from 0 and 1
by $f(0)f(1)\ne0$; their numerical range is unrestricted.

**Paid scalar density and chronology.**
Take $S_l$ as the monic hull of these nonendpoint
mismatch clocks. Since $v$ is genuinely grade
three, its ordinary moments vanish through eight.
The exact signed rule with weights $b_i G(c_i)$
on the true dormant mismatch rows therefore
integrates the density $G$ through degree eight
(original ghost has zero output, heads match $G$).
Consequently
\[
                 \int_0^1 X(1-X)G S_l X^k=0
                                      \quad(0\le k\le6-l).
\]
Let $x$ be the first actual nonendpoint mismatch.
The true inputs $C(G(c)-v),C^2(G(c)-v)$, with
the ghost corrected by $e_2$, have grade at
most five and vanish on the literal predecessors.
At $x$ all $F_6$ vanish, so
$J[XG](x)=J[X^2G](x)=0$. If $\deg G\le1$
this is already the nonsingular two-by-two
anchored Gram. If $l=2,\deg G=2$, the density
tests through four contradict the positive
square of $G S_2$ for $X(1-X)$. If $l=2,\deg
G=3$, they give $G S_2\sim D$, and the original
omitted-factor primitive at $x$ excludes it.

Thus $l=3$ and $\deg G=2$ or 3. Write
$S_3=(X-x)S_2$ with $S_2$ monic quadratic.
Let $y$ be the second actual nonendpoint
mismatch, one of its roots, not a root of $G$.
The genuine grade-five input
$C(C-xI)(G(c)-v)$ corrected at the ghost has
zero read at physical origin, at the first
mismatch, and at all other physical predecessors
of $y$ (the physical terminal is still later).
Hence it gives the **genuine second causal equation**
\[
                           J[X(X-x)G](y)=0 .
\]
Neither this equation nor the existence of the
second actual row comes from symbolic scalar
factorization alone. They are paid by the
numerical head fit and the true four-dimensional
dormant restriction kernel.

## 4. Exact finite continuation of the density gates

Rescale $X=xT$ in the two primitives at the
nonzero first mismatch and normalize the leading
coefficient of $G$. In the original scalar
variable the degree-two form, up to nonzero
scale, is $10X^2-12xX+3x^2$; the degree-three
form is
\[
              10X^3+10a x X^2-(12a+12)x^2X+(3a+4)x^3 .
\]
Set $m_j=\int_0^1 X(1-X)(X-x)G(X)X^j\,dX$.
The four genuine density moments say the
$4\times3$ Hankel matrix $(m_{i+j})$ has the
nonzero coefficient column of the true monic
$S_2$ in its kernel.

* Degree two: its first two maximal minors,
  after rational denominators are cleared,
  have exact degrees nine. They keep these
  degrees modulo 13 and there have gcd one.
* Degree three: four maximal minors have
  $a$-degree three. The exact gcd of the three
  resultants of the first with the others,
  eliminating $a$, has degree 45 and is
  $x^9\phi_{36}(x)$ times a scalar. Only the
  known nonzero $x$ is removed. The primitive
  degree-36 polynomial keeps its leading
  degree modulo 13, where it has distinct
  irreducible degrees $2,4,8,22$. In each
  full residue field at least one cubic
  coefficient stays nonzero, all common
  first-minor solutions of $a$ lie on the
  checked single affine factor, and
  $\Delta=m_1^2-m_0m_2$ is nonzero. The first
  two scalar equations therefore reconstruct
  the monic $S_2=X^2+uX+z$ with
  \[
           u=(m_3m_0-m_2m_1)/\Delta,\qquad
           z=(m_2^2-m_1m_3)/\Delta .
  \]
  In every residue field this quadratic is
  coprime to $J[X(X-x)G]$, checked by the
  nonzero norm of its linear remainder.

For clarity the modular continuation does not
infer that a modular gcd is an exact factor.
The exact resultant gcd supplies $\phi_{36}$.
A genuine characteristic-zero solution would
have $x$ algebraic and integral at a prime above
13 by its leading unit. At the reduced $x$,
one genuine leading cubic coefficient in $a$
is a unit, so $a$ is algebraic and integral at
an extension of that prime. The reconstruction
denominator is then a unit and the actual monic
quadratic has integral coefficients there.
Its true root $y$ is likewise integral; all
primitive denominators are units through the
used range. Reducing at that prime would give
exactly one of the exhaustively checked finite
fibres and a common root of the two last
polynomials, a contradiction. No real root was
dropped on a numerical or generic-fibre premise.

The exact rational projection and the finite
checks are replayable by `python3 replay.py`
with SymPy and python-flint. The independent
portable stock certificate has kernel-checked
small coefficient and modular Bezout lemmas;
its split inventories and large field continuations
are executable assertions on the explicit witness
identities. It does not claim a native rooted proof. Together
with the earlier real scalar pencil and terminal
factor certificates, this closes all the stated
sole-internal-ghost, one-core-direction cases.

