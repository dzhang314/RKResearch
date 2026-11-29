# Exact fibre packing for the all-live rank-two ERK12 head

**Scope.** Assume a strict real width-eighteen tableau of ordinary order
at least twelve with all ordinary weights nonzero, in the remaining
$r=2,f_4=4$ all-live chart. Its maximal clock-invariant pure core
$U$ has dimension three; the head parameter $r$ is not the
dimension of the order or of the whole pure space.
This packet reduces the number $N$ of effective head labels to
**5, 9 or 10**, and gives a literal core support classification in
the two large cases. No unconditional stage lower-bound improvement
is claimed. The separate $r=3$ two-pair chart is treated in
[its own geometry packet](../erk12-eighteen-two-pair-middle-geometry/README.md).

## 1. Paid banks and localization

Use the all-live ingress of the
[rank-fifteen exit](../erk12-eighteen-rank-fifteen-exit/README.md)
and [endpoint detector](../erk12-eighteen-weighted-fibre-detector/README.md):
$F_3$ has dimension two, $B=\operatorname{diag}(b)$ is nonsingular,
and
\[
 F_3\subset U,\quad
 F_4=U+\mathbb Rw,\quad F_5=U+wP_1(c),\quad F_6=U+wP_2(c),\quad
 \operatorname{Ann}(E_6)=BF_5,\quad\operatorname{Ann}(E_7)=BF_4.
\]
Here $P_j$ is the polynomial space of degree at most $j$,
and the head is taken in a diagonal complement to $U$.
The two paid clock advances of $F_3$ give the containment in
$U$ by degree comparison at at least $N\ge5$ effective labels;
the rank-four and one-clock comparison gives the asserted $F_4$.
We use the genuine endpoint marker with $w,U$ zero at the
physical origin and terminal (clocks 0 and 1, weights $1/42$):
\[
             D(c)=e_{18}-e_1+u_f+wq(c),
        \qquad u_f\in U,\quad \deg q\le1,\quad D=L'_6/42 .
\]
A label is effective precisely when $w$ is nonzero there
modulo the corresponding local $U$; this concerns a numerical
head, not a pooled output weight. The exact head moments are
\[
 b C^k w=0 \ (0\le k\le 7),\qquad
 b C^k(w^{\odot2})=0\ (0\le k\le3).
\]
The actual weighted reverse is ordinary order twelve by the
[rank-four argument](../erk12-eighteen-unaligned-backward/README.md#6-actual-ordinary-weighted-reverse-in-this-last-rank-four-case)
and has the same pure flags through $F_6$. All assertions about
unknown pure vectors below are forward unless indicated.

The following grade-seven identification is useful. The true
$C$-advance of $F_6$ gives $U+wP_3(c)\subset F_7$ with
dimension seven. Its intersection with $P_6(c)$ is zero:
any scalar polynomial $p$ in such an intersection has both
endpoint zeros, hence $p=X(1-X)v$ with $\deg v\le4$.
The paid $F_7$ moment paired with $v(c)$ gives
$\int_0^1 X(1-X)v^2=0$, so $v=0$. Thus
\[
 E_7=P_6(c)+U+wP_3(c),\qquad
 F_7\cap\{z:z_{18}=0\}=U+wP_3(c).
\]
The first equality uses $\dim E_7=14$ from its exact
annihilator and the rank just proved. For the second, subtract
the known pure part from a terminal-zero pure. Its scalar part
has both endpoint zeros (all pure vectors vanish at the actual
origin) and the same paid square argument applies. No
terminal-purity assertion about the entire $F_7$ is made.

If $u\in U$ is localized at a clock and $v\in F_3$ is genuine,
the true product $u\odot v$ is grade at most seven, terminal
zero, and on just that label. Its head polynomial of degree
at most three would have to vanish at the other $N-1\ge4$
effective labels, so is zero. Therefore $U$ is stable under
the pointwise multipliers from $F_3$ in addition to the clock.
It splits under the associated diagonal projectors: choose a
basis $v_1,v_2$ for $F_3$ and group physical rows by the joint
tuple $(c_i,(v_1)_i,(v_2)_i)$. The restrictions to all these
blocks are in $U$, by interpolation in the commuting real
diagonal operators. Call a block active if either $F_3$ read
is nonzero. Each active block's uniform indicator belongs to
$U$ (localize a nonzero constant read). There are either two
or three active blocks, by ranks two and three of $F_3,U$.

On any one numerical fibre the full numerical $E_6$ reads
are precisely the span of the constant vector and the local
$U,w$; a $BF_5$ row supported on that fibre cannot have head
part since a degree-one head polynomial cannot miss the other
effective labels. The same applies to a row supported on a
physical subset within that fibre. In particular the fibre or
subset has exactly
\[
 \text{its numerical restriction rank}+
 \dim\{\text{genuine }U\text{ vectors supported on it}\}
\]
physical slots, by the exact full annihilator and invertible $B$.
This count does not identify physically different peers at
clock 0 or 1 with the marker axes.

## 2. Small head count forces exactly five effective labels

Suppose $N\le8$. The paid first moments and Vandermonde give
zero pooled first head moment at every label. At an effective
label its pooled square $M_2(\xi)$ is nonzero by the
[local nondegenerate square detector](../erk12-eighteen-weighted-fibre-detector/README.md#1-exact-pooled-square-detector).
The local pairing of the endpoint-fit relation with $b_iw_i$
then gives $q(\xi)M_2(\xi)=0$: endpoint markers have zero head,
clock terms pair to zero, and the local core times the head
is genuinely paid in grade eight. Thus $q=0$.

Every fibre outside the seven Lobatto grid labels is a
whole indicator in $U$, by $D(c)=e_{18}-e_1+u_f$.
Its ordinary pool vanishes. Scalar exactness on the grid
therefore gives the true seven positive ordinary Lobatto
weights there, including both endpoints. All seven labels
occur. This uses ordinary interpolation through degree six;
any off-grid clock is already represented by its paid core
indicator. At a grid label its constant vector is independent
of the local $U+w$ because its pooled ordinary read is positive
and both $U,w$ pair to zero locally. Off grid the constant
already belongs to $U$. Independently the effective head
contributes exactly one local dimension modulo $U$.

The fibre count in §1, summed over all labels, now reads
\[
          18=2\dim U+7+N=13+N .
\]
Thus **$N=5$**, and $N=6,7,8$ are excluded.
On the five effective labels the square moments have the
explicit nonzero form $M_2(\xi)=\rho/H_5'(\xi)$,
where $H_5$ is their monic hull and $\rho\ne0$, simply by
the four genuine square moments and interpolation.
Moreover the rank-fifteen bank
\[
           P_6(c)+U+wP_4(c)=\operatorname{Ann}(BU)
\]
is genuinely contained in $E_8$ and is $C$-invariant.
To see this, the seven grid indicators are obtained from
scalar degree-six interpolation after clearing off-grid reads
by the corresponding full-fibre core indicators. The five
head directions are separately localized by interpolation of
degree four, and the core is invariant. The grid indicators
are independent modulo $U+wP_4(c)$ by their ordinary local
tests; the head is independent modulo $U$ on its five labels.
The entire bank annihilates $BU$ under the elementary pairing
because the localized core and head products already pay at
grade eight. Its rank is $7+3+5=15$, proving the identity.
No invariance of the full rank-sixteen $E_8$ is assumed.

## 3. Large head count and the sole latent alternative

The upper count here is made before any assumption on $q$.

For any $v\in F_3$, $v\odot w$ is genuine grade seven and
supported on at most three numerical labels (the spectrum of
three-dimensional $U$). Its head polynomial of degree at
most three misses at least six effective labels, so it is in
$U$. At each active joint block project this product using a
nonzero constant $v$ read. This gives the restriction of
$w$ to that block in $U$. Subtract all such restrictions:
the head is now exactly clear on every active joint block.
The pure flags and the effective label count are unchanged.

If an active block has local core dimension $u$, its local
numerical $E_6$ rank is $u$ (its constant is already in $U$,
and its head is now zero). The actual support count is
therefore **$2u$ physical rows**, and the whole block has
ordinary pooled output zero. Consequently either:

* The active blocks exhaust dimension three and have exactly
  six physical rows altogether. They are three literal
  opposing pairs, or one rank-two four-row block and one
  literal opposing pair. No head remains on them.
* The active blocks have dimension two altogether. They are
  two literal opposing pairs, their indicators span $F_3$,
  and the remaining one-dimensional core is generated by a
  vector $u$ at a single numerical clock on a disjoint inactive
  block. Let $m$ be the number of nonzero physical entries
  of this actual $u$. The local $E_6$ rank is at most three
  (constant, $u$, head), and the support-annihilator dimension
  is one, hence $m\le4$. Since $bu=0$ and all weights are
  nonzero, $m\ge2$. If $m=2$, the two paid tests $bu=bu^2=0$
  give equal nonzero $u$ reads and opposite physical weights.
  The true $b(u\odot w)=0$ then makes the head reads equal
  there, and the same $u$ clears both. This is a third
  literal opposing pair.

In the fully cleared cases the physical core uses six
coordinates, neither physical endpoint belongs to it, and
only ten physical coordinates are left for effective heads.
In the latent cases $m=3,4$, the four active coordinates
and the two literal endpoints carry no head; the latent
support can contribute at most one label. Therefore
$N\le(18-4-2-m)+1\le10$. This proves
**$N\in\{5,9,10\}$**. A zero read of the latent $u$ at
another same-clock peer is counted outside its support,
so no physical peer has been silently deleted.
Also $q\ne0$ throughout this large branch: if it were zero,
then outside the cleared blocks, the literal endpoints,
and the one possible latent clock, the endpoint relation
would give $D(c_i)=0$. This allows at most six effective
labels, contrary to $N\ge9$.

There is a further exact guard for the latent cases.
On its support at clock $\eta$, the endpoint relation reads
$D(\eta)=\lambda u_i+q(\eta)w_i$ for some scalar $\lambda$.
If $q(\eta)\ne0$, the local rank is at most two, hence
$m=3$. A core gauge makes the head constant $D(\eta)/q(\eta)$
there. Its pooled ordinary weight is nonzero: the independent
local constant and $u$ are orthogonal and $u$ is isotropic,
so a zero constant square would give a two-dimensional
totally isotropic subspace of the nondegenerate real
three-dimensional diagonal form. The latter is impossible
because $2\dim W\le3$ for $W\subset W^\perp$.
If a same-clock, non-core, nonendpoint peer remained after this
gauge, the whole subgroup outside the active blocks and
endpoints would still have numerical local rank at most two
and annihilator dimension at most one, so it cannot have a
fourth coordinate. This does not authorize a tableau merge:
only the pooled scalar and head reads can be counted as one
label. No claim is made here that $q(\eta)$ is nonzero.
In particular if $m=4$, then $q(\eta)=0$ and $D(\eta)=0$.
Indeed $q(\eta)\ne0$ was just excluded, and if $D(\eta)\ne0$
then the endpoint relation makes $u$ a nonzero constant
on its support, reducing the local rank to at most two.

## 4. Exact signed exterior geometry in the fully cleared large branch

In the fully cleared $N\ge9$ cases there are ten physical
exterior rows (all rows not in the six core positions or
at the two literal endpoints). The ordinary core pools
cancel, and on the exterior we have exactly $D(c_i)=w_iq(c_i)$.
Thus $q\ne0$, since otherwise there are at most five possible
effective exterior labels. Put $g=\gcd(D,q)$ monic,
$s=\deg g\in\{0,1\}$, $D_0=D/g$, $q_0=q/g$.

At an exterior clock the numerical $E_6$ rank is at most
two (constant and head), with no localized annihilator.
Thus two rows have distinct head reads, and a clock with
$q\ne0$ has at most one exterior read. A common root
$\alpha$ of $D,q$ has **exactly two** exterior rows with
nonzero head. Indeed the genuine quartic input
\[
 E=(D/(X-\alpha))(c)-w(q/(X-\alpha))(c)-u
\]
clears the whole core by a paid $u\in U$
(the required blocks are genuine indicators).
It then has support only at the literal endpoints and
exterior $\alpha$. The full grade-four allowance is enough:
$q/(X-\alpha)$ is constant. The positive Lobatto first
moment, zero localized $Ew$ moment, and the fixed omitted-root
primitive at the earliest and latest exterior peers give
the conclusion exactly as in
[the two-pair packet](../erk12-eighteen-two-pair-middle-geometry/README.md#1-ingress-and-the-true-grade-four-localized-test).
This uses actual physical order even if a core block
shares the same clock or is interleaved with the exterior.

The hull $H$ of the exterior labels has degree $n=10-s$.
In the true first and squared head moments the barycentric
numerators $R,S$ have degrees at most $1-s,5-s$, respectively.
At every label $D_0R=q_0S$, by the scalar endpoint relation
off the common root and by the actual localized $Ew$ test
at that root. Numerical coincidence at an active core block
does not change exterior moments, since the core head is
cleared. The identity is polynomial by its degree bound
$6-2s<n$, and its coprime and degree comparisons give
$R=\kappa q_0,\ S=\kappa D_0,\ \kappa\ne0$. It follows,
as in the two-pair chart, that all ten exterior rows have
nonzero head and avoid the roots of $D_0$; a noncommon
physical weight is $\kappa q_0^2/(D_0H')$.
At a common label its **pooled** weight includes the added
true positive Lobatto mass. In particular $N=10-s$.

The ordinary scalar identity on the remaining model nodes
$\xi\in Z(D_0)$ again gives
$-\omega_\xi H(\xi) D_0'(\xi)=\kappa q_0(\xi)^2$.
Here is one extra universal consequence (it also applies
to the two-pair packet with $n=12-s$). The normalized actual
hull weights
\[
                 \nu_\lambda=\frac{\kappa}{D_0(\lambda)H'(\lambda)}
\]
are exactly the positive virtual quadrature
$\sum_{\xi\in Z(D_0)}(\omega_\xi/q_0(\xi)^2)F(\xi)$
through degree $n+\deg D_0-2$; this is $13-2s$ in the
present fully cleared quartic branch and $15-2s$ for the
two-pair middle. For polynomials of degree at most $n-1$,
interpolate on $H$ and use the partial-fraction identity
for $1/D_0$ and its residues $1/D_0'(\xi)$.
For larger degrees write $F=F_0+H K$ with $\deg F_0<n$.
The correction to the virtual quadrature is exactly
$\kappa\sum_\xi K(\xi)/D_0'(\xi)$.
It vanishes for $\deg K\le\deg D_0-2$;
at degree $\deg D_0-1$ it is exactly $\kappa$
times the leading coefficient of $K$ divided by that of $D_0$.
Thus there is no assumed higher rooted exactness.
In particular this is not a positive physical tableau;
only the virtual rule has positive masses.

## 5. The one-clock latent cases

Let $V$ be the group of physical slots outside the four active
coordinates and the two literal endpoints (so $|V|=12$).
The remaining genuine core direction $u$ is supported at
clock $\eta$ in $V$. A gauge as in §3 separates the following
exhaustive latent cases with $m\ge3$.

* If $q(\eta)\ne0$, there are exactly three physical peers
  at $\eta$ in $V$ and their nonzero scalar pool is one
  numerical node, with uniform head $D(\eta)/q(\eta)$
  after the gauge. At every slot of $V$ the scalar relation
  is now $D=wq$. For the **moment census only** count these
  three physical peers as one slot, leaving a total of ten.
  A possible common root of $D,q$ is at another label,
  where the true quartic $E$ uses only the two active
  masks as its $U$ correction in §4 and has zero reads on
  these three peers. The real physical predecessor gates
  therefore still apply without any chronology merge.
  The same barycentric proof gives the normalized geometry
  of §4 and implies $D(\eta)\ne0$.
* If $q(\eta)=0$ but $D(\eta)\ne0$, the latent $u$ is a
  constant nonzero indicator on the entire $\eta$ fibre in
  $V$. It is a three-slot fibre with an effective head and
  has both zero ordinary pool and zero first head pool,
  by the localized $bu=buw=0$. A fourth slot is impossible
  by the local rank; any other same-clock $V$ slot outside
  this support would contradict the endpoint relation.
  Here $N=10$: if $N=9$, a zero first pool at one effective
  label would make all first pools zero by the one-dimensional
  Vandermonde kernel. The local square detector and actual
  endpoint relation then force $q=0$, a contradiction.
  Thus the other nine physical $V$ rows are active and at
  nine distinct labels other than $\eta$. The first
  barycentric numerator vanishes at $\eta$, so it is
  $\kappa q$; the actual relation $D M_1=q M_2$ still
  holds at $\eta$ (both sides zero) and elsewhere by
  $D=wq$. Its degree-bound comparison gives second
  numerator $\kappa D$. The ordinary pool at the foreign
  $\eta$ is exactly the value zero of the signed weight
  formula $\kappa q^2/(D H')$. Thus the normalized
  quadrature statement still applies, with no positive
  model mass at this foreign clock.
* If $q(\eta)=D(\eta)=0$, then $q$ is linear and
  $V$ satisfies $D=wq$ including $\eta$, since the
  coefficient of $u$ in the endpoint relation must vanish.
  The actual grade-four localized vector
  $E=(D/(X-\eta))(c)-w(q/(X-\eta))(c)-u_{\rm active}$
  has a positive local square and is orthogonal to both $u$
  and the head at its $\eta$ fibre, by genuine products
  through grade ten. The local constant cannot be in
  $\operatorname{span}(u,w)$: then so is $E$ on that
  fibre, contradicting its positive square.
  Consequently that physical fibre in $V$ has exactly four
  peers if head-effective (local numerical rank three plus
  the one annihilator) and exactly three otherwise (local
  rank two plus one). If dormant, clear its head by $u$.
  In either case $N=9$ by counting the at most eight or nine
  remaining $V$ slots, with all of those remaining slots
  active and at distinct labels other than $\eta$.
  Use the hull of the nine **effective** labels for the
  first and square moments. The first numerator is constant
  and the second has degree at most four; with $D_0=D/(X-\eta)$
  and $q_0=q/(X-\eta)$ constant the same polynomial equation
  $D_0 R=q_0 S$ gives the usual formulas. At the effective
  latent fibre that equation comes from the local $Ew$
  test, not from either predecessor primitive.
  For a dormant latent fibre its ordinary pool is exactly
  $\omega_\eta$ and is subtracted before forming the
  residual normalized quadrature on the nine other labels.
  In either case the residual grid is $Z(D_0)$.

All real physical outputs are retained in the above cases;
only the calculation of scalar/head pools uses a smaller
formal set of labels. The proofs are written rank and moment
arguments. The accompanying exact scalar replay verifies
the normalization and degree threshold using split test
data, and the fixed omitted-root primitive is independently
certified in the linked two-pair packet.

## 6. Exact two-ghost transfer for the local affine charts

The following is a rooted normalization, not a stage deletion or
a solution of the remaining zero-weight charts. It applies to a
three-slot latent fibre in §5 when $q(\eta)\ne0$, or when
$q(\eta)=D(\eta)=0$ and that fibre is dormant. In each case all
genuine stage reads through grade three are constant on the three
slots (they are in one inactive joint block of $F_3$).
The actual $E_7$ representation shows that every grade at
most seven is affine in the one local amplitude $u_i$,
since $w$ is uniform there. Its three amplitudes are nonzero
and distinct: any two equal values and a different third
would force the singleton weight zero by $bu=bu^2=0$;
three equal nonzero values would contradict the nonzero
ordinary pool proved above.

In physical order write these slots as $i<j<k$.
Let $S$ be identity except at row $k$, where it becomes
the quadratic Lagrange weights at amplitude zero in the
three values $u_i,u_j,u_k$. They sum to one and the old
$k$ coefficient is nonzero, since the nodes are distinct
and all three are nonzero. Thus $S$ is lower triangular
invertible, and $S1=1$. Set $A'=SAS^{-1}$ and
$b'{}^{\!T}=b^T S^{-1}$. This is genuinely strict.
All rooted profiles through grade eleven are exactly
transported by $S$: induct on the rooted profile. After
advancing the children (conjugacy commutes with that
step), a root product of total grade at most eleven
has at most two factors of grade at least four. If none
exceeds seven, the product on the three rows is at most
quadratic in $u$, so is faithfully evaluated at zero.
If one factor has grade at least eight, all other factors
have total grade at most three and are constant on those
rows. Linearity suffices in that case. At other physical
slots $S$ is identity. The transport uses actual rooted
profiles, not arbitrary polynomial fits beyond grade
seven. Testing the transported profiles with $b'$ proves
the full ordinary order twelve of the new tableau.

The two actual equations $b'^T S u=b^T u=0$ and
$b'^T S(u^2)=b^T u^2=0$ force the two earlier weights
$b'_i,b'_j$ to vanish, since the new last amplitudes and
their squares are zero and the two surviving old
amplitudes are nonzero and different. Its new $b'_k$
equals the old ordinary pool, which is nonzero; all other
weights remain unchanged. Thus exactly two zero weights
replace the former all-live chart.

The same normalization is available on an active rank-two
four-row block of §3. The block has same clock, constant
$E_3$, and affine $E_7$ in one amplitude because its
constant is in its two-dimensional core and the head is
cleared. Its ordinary pool and its first two amplitude
moments are zero by actual grade-four core and its
grade-eight square. The possible numbers of distinct
amplitudes are two or four: if at most three, Vandermonde
on the first two moments and the pool forces every
amplitude group to have zero pool, so exactly two groups
of two remain. With four distinct amplitudes apply the same
quadratic shear to any three including the latest row,
targeting the fourth amplitude. The new latest row has
nonzero weight and shares that amplitude with an earlier
row. The two singleton amplitude groups now have zero
weights by the same paid three moments. If there are two
opposing pairs, let $k$ be the latest slot, $i$ its peer,
and $j$ any earlier slot of the other amplitude. Replace
row $k$ of $S$ by $e_j^T+(b_k/b_j)(e_k^T-e_i^T)$.
It agrees with evaluation at the other amplitude on the
low polynomials, and the high-factor proof above still
applies. Direct inversion gives $b'_i=b'_j=0$ and
$b'_k=b_j$; the untouched other peer has weight $-b_j$.
Again this is a width-eighteen transfer to exactly two
zero output weights, not an order reduction.

