# Ordinary clock counts for the living fifth space

In the real aligned, earlier-localized, ordinary order-12 width-19 case with invariant third space, raw nonunit latest pole, and a nonzero living fifth profile, the number of nonzero ordinary \(h\)-clock pools is constrained by the actual raw rank. At head length two there are at most thirteen, and thirteen requires a scored literal origin. At head length three, if the multiplier \(P\) is constant and the localized row is entirely raw, there are exactly eleven pools, even when the terminal marker is in the advancing space. These are necessary conditions, not exclusions of the surviving tableaux.

## An ordinary \(h\)-pool rank debit, with its two-head equality exit

Use the real ordinary order-12 width-19 aligned earlier-localized
raw nonunit-pole \((f_5,f_6)=(5,7)\) setting of the living-fifth
pool note, with \(BF_5\ne0\), \(F_5=U+w\mathcal P_{r-1}\),
\(U\) clock invariant of dimension \(5-r\), and the true
weighted-head fit
\[
 Bw=kP(C),\quad k=h-\rho\sigma,\quad k_p=0,\quad
 0\ne P\in\mathcal P_{4-r},\qquad BU=0 .
\]
Here \(B=\operatorname{diag}(b)\), so the equation is
componentwise. The actual terminal is living at unit and
\(k_{19}=0\). These arguments require neither a raw sixth pure
space nor a terminal marker outside \(V\).

Let \(N\) count nonzero ordinary pools \(H_a=\sum_{c_i=a}h_i\).
Then
\[
                  N\le11+r+I_0,\qquad I_0\in\{0,1\},
\]
where \(I_0=1\) only if the literal origin itself has
\(k_1\ne0\), \(P(0)=0\), \(H_0\ne0\), and its label uses no
anchored raw contribution to the rank below. For \(r=2\) the
exceptional equality \(N=14\) is impossible, so \(N\le13\)
unconditionally. This is a pool constraint, not a tableau
exclusion.

### Rank pays for each root pool

Let \(D\) be the set of roots of \(P\) with nonzero ordinary
\(h\)-pools. On the anchored raws, each clock with a nonzero
\(k\)-read is a root of \(P\), and each such clock supplies
one independent restriction of \(k\mathcal P_3(C)\) by
interpolation (there are at most three distinct roots).
This is independent of the actual raw \(\sigma\)-read
since \(k_p=0\ne\sigma_p\). If \(R\) is the set of these
raw-active root clocks, the restricted \(W\)-rank is
\(1+|R|\). Its kernel contains the \(5-r\) actual raw
core dimensions, so at least \(6-r+|R|\) anchored raws
are physically present.

Every pool outside \(D\) with \(H_a\ne0\) needs a living
\(w\ne0\) site (sum \(Bw\) on its clock; \(\sum k_i=H_a\)
by locality and the zero sum of \(\sigma\)). This gives
\(N-|D|\) distinct physical slots. In \(D\setminus R\)
each nonzero pool must use a \(k\)-active living
\(w=0\) site or the literal origin, and cannot use the
unit terminal's \(k\)-read. At most one label can use
the literal origin; set \(I_0=1\) exactly when it can
be used (\(0\in D\setminus R,\ k_1\ne0\)). Add both
literal endpoints separately: the origin has \(w_1=0\)
and the terminal has \(w_{19}=0\) by its living weight
and \(k_{19}=0\). The bound is
\[
  19\ge (6-r+|R|)+(N-|D|)+(|D\setminus R|-I_0)+2
        \ge N+8-r-I_0 .
\]
Equality makes the anchored raw kernel exactly \(U\),
so has no raw sixth spill, and every physical stage is
in one of the charged groups. It also rules out any
unused raw-active root label \(R\setminus D\).

### At \(r=2\), the only equality seed is forbidden

If \(N=14\), equality forces \(P(0)=0\), the scored
literal origin, and at most one other root label \(\zeta\)
with nonzero pool. Delete only the true raw latest pole using
the same-clock causal insertion \(S\pi=I-e_p\sigma/\sigma_p\).
All living positions and their head reads are unchanged,
and \(h_*=hS\) on the retained positions is precisely the
restriction of \(k\). Then make the true chronological
comparison along the projected invariant \(U\).
There are fifteen retained positions. Apart from literal
origin and terminal:
* if \(\zeta\) is absent, there are thirteen fitted living
  nonzero head reads at distinct nonzero clocks;
* if \(\zeta\) is present, there are twelve such fitted
  reads, and one site at nonzero \(\zeta\) (a living
  head-zero slot or one retained anchored raw).
These are precisely the equality charges. On all living
and literal-origin rows, the projected scalar seed is one
since \(U\) is raw and anchored.

If the extra row is raw, the exact anchored raw kernel
after the pole deletion is \(U\). It is the kernel of
the sole raw row \(h_*\), supported at the root \(\zeta\);
the other anchored raw axes are deleted, leaving one
retained raw at that numerical label. The \(h_*\)-read
there is nonzero (an \(h_*\)-silent axis would have been
a pivot). Its projected seed is the raw \(h_*\)-pool at
\(\zeta\) divided by that nonzero read: subtract the
vector in the local \(U\)-kernel that interpolates the
ones on all deleting pivots, then apply \(h_*\).
That raw pool is \(H_\zeta\ne0\): no charged fitted
living row is at a root of \(P\), a living extra row
does not occur in this alternative, the origin has
clock zero, and terminal and deleted \(p\) have zero
\(k\)-read. Thus every retained seed is nonzero.

Diagonal conjugation by these scalar seeds (using
\(\epsilon^{-1} B_{\rm cmp}\epsilon\)) makes the strict
comparison seeded by ones. The actual invariant two-head
rank lemma gives \(F_4=U+\mathbb R w\), so true primitive
errors through grade five, and the \(AU\) insertion
error, yield
\[
                 A_{\rm cmp}Q(c)=JQ(c)+wL_Q(c),
                   \quad \deg Q\le4,\quad\deg L_Q\le1,
             \qquad A_{\rm cmp}w=wL_w(c).
\]
All head reads here are the seed-divided ones.
The first transfer respects these genuine profiles since
\(\sigma E_8=0\); the second insertion only adds \(U\),
whose advance is in \(F_5=U+w\mathcal P_1\).
This is not an order assertion for a smaller tableau.

All nonterminal post-origin clocks are distinct and nonzero;
at most one of those head reads is zero (the optional
\(\zeta\)). The shared fourth-regular proof in
ai-generated/research/erk12-nineteen-aligned-earlier-localized-reconstruction/MISSING-PROPER-CLOCK.md
applies to the exact displayed relations. Explicitly:
* If the first four reads all have nonzero head, the
  four-regular factor (A)–(D) forbids a fourth nonzero
  label distinct from the first three.
* A head-zero row before two nonzero donors is impossible:
  its exact scalar rule through degree four fails the
  fixed-sign test \(X\) times the squared hull of its
  at most one nonzero donor label.
* At a head-zero third row \(e\ne0\), normalize it to
  one. Its rule on \(0,a,b\) is left Radau with
  \(a+b=6/5,\ ab=3/10\). The next nonzero-head row
  has a new label. The shared two-primitive test from
  the same file applies directly: the two inputs
  \(X(X-1)(X-a)(X-b)\) and \(X(X-1)(X-1/2)\)
  are respectively zero and proportional to \(w\)
  on all preceding donors. Their primitives are
  \((4X-3)X^2(X-1)^2/20\) and \(X^2(X-1)^2/4\).
  Their ratios to \(w\) are affine on the first two
  and the next regular label. Therefore the factor
  \(X^2(X-1)^2/w\) is constant there, contrary to the
  Radau row killing \(w\) but integrating that factor's
  numerator to \(1/30\).
* If the fourth is the head-zero row, the two
  polynomials used in the fourth-regular factor have
  true primitives zero at it (their earlier donor
  reads were zero or proportional to \(w\)). The
  same eliminated factor (D) again forbids its
  distinct nonzero label. No division by that head
  value is needed in this step.

This exhausts the equality slots. The only imported
prefix identities are the paid affine-head relations
and the already exact four-clock polynomial calculation.
Neither an assumed earlier literal pair nor a wholly
raw pure space is imported. No repository edits.

### Without the scored origin, the two-head bound is twelve

In the same earlier-localized chart also use the original
§5 protected-prefix rank: \(E_6\) is onto in its first
thirteen physical reads, and \(p\in\{16,17\}\).
If \(r=2,\ I_0=0,\ N=13\), the debit is again equality.
The anchored raw kernel is exactly \(U\). After its
chronological comparison and the true pole deletion,
preterminal post-origin labels consist of the fitted
distinct labels and one extra read for each nonorigin
root pool, raw or living as charged. All these labels
are distinct, possibly with a single numerical-zero label.
There are at most two head-zero rows (the root pools).
All nonzero labels have nonzero scalar seeds: for a
retained raw root its total anchored raw \(k\)-pool is
the nonzero ordinary pool, by the same equality and
seed argument as before, since neither endpoint can
carry a nonzero \(k\)-read at this label. Only a retained
raw zero label can have zero seed, since its nonzero
ordinary pool can be partly at literal origin. This is
why simple diagonal scaling alone does not prove this
additional equality exit.

First handle a possible numerical-zero row among the
first four retained post-origin rows. If it has nonzero
head, use polynomials \(Q(0)=0\); both its scalar input
and its primitive at its clock are zero regardless of
seed. Normalize every nonzero seed on the other rows.
The same two affine tests as in the forced-pair note
exclude the zero row before the first two nonzero
regular labels (test \(X(X-a),X^2(X-a)\)) or just after
them (test \(X(X-a)(X-b), X^2(X-a)(X-b)\)). Explicitly,
since \(L_Q(0)=0\) when those earlier donors are roots,
the two primitive values at \(a,b\) must have a common
ratio fixed by their two \(Q\)'s; in first-clock units
the nonzero differences are
\(b^2(b-1)^2/4\) and \(-b^3(b-1)^3/120\), respectively.
Any earlier head-zero nonzero receiver needs at least
two nonzero donor labels, so cannot interrupt these
first-two tests. At fourth, if the earlier three are
regular the shared \(Q_b\)-fit has \(L_b(0)\ne0\)
in (C), impossible. If the third is head-zero Radau,
the two-primitive test still applies at the fourth
zero label (its two primitives vanish at zero even if
its seed was zero, and the two affine identities there
are unchanged). The other early prefix hypotheses are
the same as above.

If the numerical-zero row instead has zero head, its
comparison row is zero: its exact scalar primitive of
every degree-\(\le4\) input is zero at its clock, and
scalar interpolation on the at most four distinct,
nonzero-seeded predecessor labels (including origin)
makes every tap vanish. Its every genuine projected
advance of \(E_5\) then reads zero, since the \(AU\)
correction is a head multiple. In addition, a true
rooted product of total grade at most six either
contributes a scalar polynomial, a head mark in
\(w\mathcal P_2\), or an anchored raw sixth pure in
\(U\). To check this directly, decompose the genuine
factors into scalar parts and pures: those of grade
at most three are in raw \(U\), and there can be at
most one factor of grade four or five with a non-U
pure. It is in \(w\) or \(w\mathcal P_1\), respectively,
and the other scalar factors give at most the two
head marks. Products using a raw pure are anchored
raw in \(E_6\) and hence pure in \(U\), since equality
has no raw spill. A single grade-six factor is already
an advance. Therefore the projected \(E_6\) read at
this zero row equals its seed times the literal-origin
read (including zero if its seed is zero). This
contradicts the actual protected prefix: the first
four post-origin retained sites are at original
indices at most eight, and the chronological
comparison's retained read functionals are independent
on that prefix (each retains its own coordinate with
a correction in earlier pivots). Pole removal is
strictly later, and actual onto through 1–13 gives
onto these retained read functionals.

The first four post-origin labels are therefore
distinct nonzero with nonzero seeds. The earlier
four-regular factor and Radau test exclude them
regardless of whether one or two head-zero rows are
available. The only additional local case is if the
first zero-head row is third and the next also has
zero head. In the normalized Radau calculation,
the same \(Q_1=X(X-1)(X-1/2)\) input equals a
multiple of the head on all four previous donors
(including the exact third). Its advance at the
fourth zero-head site is then zero. Exactness would
give \(JQ_1(t)=t^2(t-1)^2/4=0\), contradicting its
distinct nonzero label.

Thus a possible \(N=13\) requires \(I_0=1\); in particular
the sole scored root at the literal origin has \(P(0)=0\)
and \(H_0,k_1\ne0\), with no nonzero anchored raw \(k\)-read
at that same root label. This does not close the one-spare
slot configuration when \(I_0=1,\ N=13\).

## Eleven ordinary pools at constant head multiplier

**Result.** In the real aligned width-19 ordinary order-12
earlier-localized living-fifth invariant-third chart of head length
three, assume the nonzero weighted-head multiplier \(P\) is constant
and the genuine localized nonunit-pole \(\sigma\) is entirely raw.
Then there are exactly **eleven nonzero ordinary \(h\)-clock pools**.
No assumption on whether either endpoint marker belongs to \(V\),
or on the weight of the literal origin, is made. This is a pool
bound, not a tableau exclusion.

Use the weighted fit and head ranks of
[weighted-head proof](LIVING-FIFTH-ZERO-POOLS.md), and the
no-raw-sixth-spill result in
[reverse raw-spill veto](LIVING-FIFTH-RANK-THREE-POOL-BOUND.md).
In particular \(w,Cw\in F_4,\ U=F_3,\ V=U+w\mathcal P_3\),
\(Bw=P(h-\rho\sigma)\), and \(h=\rho\sigma\) on raws.
The genuine anchored raw \(E_6\) kernel is \(U\), so there
are exactly three anchored raw positions. The ordinary \(h\)
pools are not identically zero by the rank-three zero-pool
exclusion. Their moments through degree nine give \(N\ge11\).

### Obtain the cubic fit unless both endpoint markers are contained

If the actual terminal pure \(T(c)-e_{19}/(42b_{19})\),
\(T=XD_5\), is not in \(V\), its axis supplements the
dimension-thirteen bank \(E_5+CE_5=\mathcal P_6(c)+V\).
The paid \(h\odot w\) row kills this bank and the terminal
axis, giving the exact cubic \(h\odot w=h\varphi(C)+\nu\sigma\).

With a raw literal origin, the same fit is available even
if the terminal marker is contained. If origin is off
\(\sigma\)-support, its raw axis is in \(E_6\); its scalar
model is the shifted \(L_6\) with \(L_6(0)=1\).
If origin is on the support, \(U\) has constant values on
that support by the genuine \(h\odot U\subseteq\mathbb R\sigma\)
and \(h=\rho\sigma\) on raws. Since \(U\) is anchored
and two-dimensional and there are only four raw stages
including origin, the support is the literal zero pair
origin/p. The raw sum \(e_1+e_p\) then lies in \(E_6\) with
the same model \(L_6\), and \(w_p=w_1=0\) by \(\sigma w=0\).
In either case the raw column kills \(h\odot w\), and
its pure difference from \(L_6(c)\) has nonzero terminal
read \(-1\), hence is outside \(V\). This supplies the
missing \(E_6\) direction for the cubic fit.

If origin is living, its axis is in \(E_6\) because
\(w_1=0,\ P\ne0,\ \sigma_1=0\). If it is outside the
bank \(\mathcal P_6+V\), it again gives the cubic fit,
since \(h\odot w\) kills its coordinate. Thus the
unresolved alternative is a living literal origin and both
literal endpoint axes in \(\mathcal P_6+V\).

In any of the cubic-fit cases all living \(w\)-reads are
zero or \(\varphi\). The signed clean mask
\(b(\varphi(c)-w)\) is exact for the density \(\varphi\)
through degree eight. If \(N\ge12\), at most three clean
living sites remain with a raw origin, or four with a living
origin, since \(N\) needs distinct living heads. A mask
of three effective nodes has \(\varphi\) times its hull
equal to a multiple of the shifted \(L_6\) (orthogonal
through degree five). In particular it cannot have an
effective endpoint or a root of \(\varphi\) at an endpoint.
An ineffective literal clean terminal in that case requires
at least two physical clean unit sites in addition to
the three effective labels. Fewer than three effective
nodes were already ruled out by the signed squared-hull
test. Thus the raw-origin count is impossible, and the
living-origin count gives four distinct effective clean
sites including both endpoints. Their hull times
\(\varphi\) gives \(X(1-X)D_5\) up to scalar by orthogonality
to \(\mathcal P_4\). The last supported clean nonterminal
site is exact for the reverse primitive because
\(h=\sigma=0\) there. The true reverse row from the
raw-spill veto gives
\(\int_s^1(1-X)\varphi(X)\,dX=0\), impossible by the
same mod-five leading term on the proper Lobatto clock.
Hence \(N=11\) in all these cases.

### In the contained case, two endpoint axes give one rational head

Now origin is living and both endpoint axes are in
\(\mathcal P_6+V\). Their scalar models are
\(T=XD_5\) at terminal and \(-(1-X)D_5\) at origin.
Indeed the actual endpoint model carries its own endpoint
read; its read at the opposite endpoint is zero because
all of \(V\) is zero there. The ordinary moments and
division by the opposite endpoint factor give the
\(X(1-X)\)-Jacobi quintic. In particular both endpoint
weights are \(1/42\). Comparing the two pure markers
on nonliteral living rows gives \(T=w S\) and
\((1-X)D_5=w R\) for \(S,R\in\mathcal P_3\).
There are at least eleven distinct active living labels
with \(w\ne0\), since all raw \(h\)-pools cancel.
Thus \((1-X)S=XR\) polynomially, and \(S=XL,\ R=(1-X)L\)
with \(0\ne L\in\mathcal P_2\). In particular
\[
               w_i L(c_i)=D_5(c_i)
               \qquad\text{at each nonliteral living site.}
\]
Both literal endpoint reads of \(h\) are zero.
The raw \(h\)-pools of \(1,w,w^2\) are zero separately
because \(h=\rho\sigma\) on raws and \(\sigma\) is local
and pays the three products through grade eight.

For each clock \(a\), let \(H_a,G_a,J_a\) be the pooled
\(h,h w,h w^2\) reads. Define the simple-pole rational
functions \(F(z)=\sum H_a/(z-a)\), \(G(z)=\sum G_a/(z-a)\),
and \(J(z)=\sum J_a/(z-a)\). At infinity they vanish with
orders at least \(11,8,5\), respectively: the marked
\(h\)-tests use \(w,Cw\in F_4\) and \((Cw)^2\in E_8\).
The read relations imply, by comparing residues and
noting both differences decay at infinity,
\[
                         L G=D_5 F,\qquad L^2 J=D_5^2 F.
\]
Thus, for \(d=\deg L\), the order of \(F\) at infinity is
at least \(15-2d\); its numerator in the \(N\)-pool
denominator has degree at most \(N-15+2d\).
Write \(D_5=g_0\Phi,\ L=g_0 M\), with the monic
\(g_0=\gcd(L,D_5)\). In particular
\(M G=\Phi F,\ M^2 J=\Phi^2 F\).
There are at most fourteen active living positions
(the three raws and the two literal endpoints are excluded),
so \(N\le14\) and \(d\ne0\).

### Exclude thirteen and fourteen pools

If \(N\ge13\), there is no active living read on an
ordinary pool of weight zero: such a pool needs at least
two extra physical living positions. Every clock with
nonzero ordinary pool has at most two active living
positions. At any root of \(M\), the rational identity
for \(J\) forbids a pole of \(F\); then no active living
read occurs there, \(J\) is analytic, and the numerator
of \(F\) must have at least double the root multiplicity.
Consequently \(2\deg M\le N-15+2d\).
For \(d=1\) this forces \(M\) constant; for \(d=2\) it
forces \(\deg M\le1\). Thus \(\deg\Phi\le4\).

At a nonzero \(h\)-pool label the residues give head
mean \(\Phi/M\) and second moment its square.
The deviations have zero first and second moments
against at most two nonzero weights with nonzero total.
They must both be zero (on two sites substitute the
first equation into the second).
Hence all active living slots satisfy \(M(c_i)w_i=\Phi(c_i)\).
By \(b w=P(h-\rho\sigma)\), its ordinary moments run
through degree nine. Therefore the mask
\(b(\Phi(c)-M(C)w)\) is supported at clean living sites and
is exact for \(\Phi\) through degree seven.
If \(N=14\), only the two endpoints can be clean, and
the test \(\Phi X(1-X)\) is positive in the integral and
zero at the mask. If \(N=13,\ \deg\Phi\le3\), the same
test with the square of the at-most-one other clean clock
still has degree at most seven. These cases are impossible.

It remains \(N=13,\ \deg\Phi=4\). There are exactly three
distinct effective clean labels \(0,t,1\), for otherwise
the previous endpoint test without the extra squared
factor suffices. The mask hull times \(\Phi\) is orthogonal
to \(\mathcal P_4\); division by the endpoint factors gives
\(\Phi(X)(X-t)\propto D_5(X)\). Thus \(t\) is proper Lobatto.
The clean mask is the Lobatto mask of this degree-four
divisor, and its three weights identify the actual
\(b_0,b_t,b_{19}\) as their Lobatto weights.

Let \(d_\Phi=\Phi(c)-M(C)w-u\) where \(u\in U\) erases
the raw part: that raw part is anchored, kills \(\sigma\)
by locality and the paid \(\sigma(w,Cw)\) tests, and hence
lies in the raw kernel \(U\). This is a true grade-four
profile with model \(\Phi\); its only nonzero reads can
be at \(0,t,1\), where it reads \(\Phi\). Forward exactness
at clean \(t\) (its \(F_5\)-read vanishes) gives
\[
                   A_{t,1}\Phi(0)=I(t),\qquad
                   I(t)=\int_0^t\Phi(X)\,dX .
\]
For \(v=(I-C)d_\Phi\in E_5\), the paid reverse identity is
\[
            (b\odot d_\Phi)(I-C)Av=b\Psi(C)v,\qquad
                   \Psi(x)=\int_x^1(1-X)\Phi(X)\,dX .
\]
The scalar term uses \(5+6=11\) on the left and \(6+5=11\)
on the right. The \(w\)-error uses \(M(C)(I-C)w\in F_5\)
paired with \(Av\in E_6\); the \(u\) term is raw. Since
\(v\) is supported only at \(0,t\), and the reverse terminal
is killed, substitution gives the necessary equation
\[
 b_t\Phi(t)(1-t)\,[I(t)-\Psi(t)]
                 -b_0\Phi(0)\Psi(0)=0.
\]
It fails for all five possible \(t\) by the exact split-prime
check below. Scale \(\Phi=D_5/(X-t)\) in this homogeneous
identity; all denominators are units at 113.

```python
from math import prod
p=113
D=(-1,20,-120,300,-330,132)
def ev(f,t):
    v=0
    for c in reversed(f): v=(v*t+c)%p
    return v
def mul(f,t):
    return [( (f[j-1] if j else 0)
             -t*(f[j] if j<len(f) else 0))%p
            for j in range(len(f)+1)]
def J(f,t,k=0):
    return sum(c*pow(t,j+k+1,p)*pow(j+k+1,-1,p)
               for j,c in enumerate(f))%p
roots=[t for t in range(p) if not ev(D,t)]
assert roots==[7,21,57,93,107]
nodes=[0,1]+roots
b={}
for t in nodes:
    q=[1]
    for s in nodes:
        if s!=t:q=mul(q,s)
    b[t]=J(q,1)*pow(ev(q,t),-1,p)%p
values=[]
for t in roots:
    f=[0,0,0,0,D[5]]
    for j in range(3,-1,-1): f[j]=(D[j+1]+t*f[j+1])%p
    assert (D[0]+t*f[0])%p==0
    def psi(x):
        return (J(f,1)-J(f,x)-J(f,1,1)+J(f,x,1))%p
    values.append((b[t]*ev(f,t)*(1-t)*(J(f,t)-psi(t))
                   -b[0]*ev(f,0)*psi(0))%p)
assert values==[98,75,38,75,98] and prod(values)%p==46
```

### Exclude twelve pools in the contained case

Now \(N=12\), so \(d=2\) and the numerator of \(F\) has
degree at most one. A root of \(M\) not a root of \(D_5\)
cannot carry an active living read, by \(Lw=D_5\)
(nor do the literal endpoints or raw pools contribute
to \(J\)). A double zero of \(F\) would be required,
impossible. The only other way \(M\) could be nonconstant
is a double root of \(L\) at a simple root of \(D_5\).
There \(F\) cannot have a pole and must have at least a
simple zero. Thus \(G\) has zero residue. Any active
living sites there are a hidden zero ordinary pool, with
at most two positions (the spare above twelve ordinary
pools). Their weights are opposite and zero \(G\)-residue
makes their heads equal, so \(J\) also has zero residue.
The required double zero of \(F\) again contradicts the
numerator degree. Therefore \(M\) is constant, and the
head quotient is cubic \(\varphi=D_5/L\).
The moment relations give its mean and zero deviation
square in every nonzero ordinary pool.

If there is a hidden active zero pool, it consumes both
spare living positions, its two equal nonzero heads and
opposite \(h\)-weights give zero pooled ordinary mask
weight (\(Bw=P h\) on living sites). All twelve other
pools are singleton fits. If an active nonzero pool
misfits, it must have at least three active sites by the
two-moment test, also consuming both spare positions, at
one proper root of \(L\) off the literal endpoints.
In these two cases the mask has only the endpoints, or
the endpoints and that one additional effective label.
The sign test \(\varphi X(1-X)\), times the square of the
additional label factor if needed, contradicts exactness
through degree eight. Otherwise all living heads fit or
are zero, with at most four clean slots including endpoints.
The canonical four-mask and reverse-clean argument from
the cubic-fit paragraph applies unchanged. This excludes
\(N=12\) as well.

Thus \(N=11\) throughout the stated constant multiplier,
entirely raw pole subcase. The finite computation is only
the five forced labels, not a tableau-parameter search.
No repository edits.


## Raw origin is impossible at the rank-three constant multiplier

**Scope and result.** The real strict ordinary order-12 width-19
earlier-localized aligned invariant-third living-fifth chart of
head length three, with \(P\) constant nonzero and \(\sigma\)
entirely raw at its nonunit pole. The literal origin must
be living. No assumption on whether the actual terminal
marker belongs to \(V\) is made. This is not an exclusion of
the remaining living-origin chart.

Use the paid cubic fit, the no-raw-sixth-spill result and
exact \(N=11\) pool count from
[the constant-multiplier count](#eleven-ordinary-pools-at-constant-head-multiplier).
For raw origin the cubic fit is always paid by its own
raw model axis or by the terminal, regardless of the
terminal-contained alternative. There are exactly three
anchored raws; with the raw origin, fifteen sites are
living. The constant multiplier puts at least eleven
nonzero \(w\)-reads on distinct living labels, and the
signed clean mask needs at least four physical slots.
Thus the four clean living slots are distinct effective
mask labels and include the terminal. A clean numerical-zero
label among them would supply both endpoints, force the
endpoint Lobatto cubic mask by the clean hull orthogonality,
and contradict the paid last-clean reverse primitive
by its mod-five leading term, exactly as in the cited
note. Write the three nonterminal clean clocks in physical
order as \(x,y,z\), all nonzero and distinct.

## Recover exactly the previously excluded polynomial pencil

Put \(T=XD_5\), and let \(L\) be the shifted Legendre
polynomial of degree six with \(L(0)=1\). The genuine
raw origin-read-one vector \(v_0\) is \(e_1\) if the origin
is not on \(\sigma\)-support, and \(e_1+e_p\) if it is.
In the second case \(\sigma\) is the literal zero pair:
its raw support values of \(U\) are constant, and a
two-dimensional anchored \(U\) on the four raws forces
at most this pair if the origin belongs to the support.
The scalar model of \(v_0\) is \(L\) by the origin anchor
and its six zero ordinary moments. Thus \(G=L(c)-v_0\)
is a genuine sixth pure, and \(G_{19}=1\) shows it
generates \(F_6/V\), since \(V\) is zero at the terminal.

Let \(\lambda=1-1/(42b_{19})\). The actual terminal
pure \(\tau=T(c)-e_{19}/(42b_{19})\) has
\(\tau-\lambda G\in V\) by this terminal read, hence
\[
                       T(t)=\lambda L(t)\qquad(t=x,y,z)
\]
because all \(V\)-reads vanish on these clean living rows.
The clean mask integrates \(\varphi\) through degree eight,
where \(\varphi\) is the actual cubic fit (possibly lower
degree). Testing its clean hull times \(\mathcal P_4\)
shows that
\(\varphi(X)(X-x)(X-y)(X-z)\) is orthogonal to
\(\mathcal P_4\) for \((1-X)dX\). That degree-at-most-six
room is the two-dimensional span of \(T,L\). These have
no common root (\(T=XL'/42\), \(L(0)=1\), and the roots
of \(L\) are simple). Comparing the common root \(x\)
identifies the normalized polynomial with \(T-\lambda L\).
This includes its degree-five leading drop.

## The actual two-read callback

On the raws gauge \(\Delta=\varphi(c)-w\) by \(U\) so that
only zero-clock discrepancy can remain. If the literal
origin is off \(\sigma\)-support, the anchored raw
part kills \(\sigma\), hence \(h\) (constant multiplier,
wholly raw \(\sigma\)), and lies in the genuine anchored
raw \(E_6\) kernel \(U\). If the origin is on support,
only the literal zero pair is exceptional; the other
two silent raw axes span \(U\). Thus \(C\Delta\) and
\(C^2\Delta\) have zero raw reads. They are genuine
grades at most four and five respectively, since
\(w,Cw\in F_4\), \(\deg\varphi\le3\) and \(U\) is invariant.

Let \(I_j(t)=\int_0^t X^j\varphi(X)\,dX\).
At the first nonterminal clean receiver \(x\),
strictness and \(F_5\)-rawness *at that receiver* give
\(I_1(x)=0\). At \(y\) only the earlier clean receiver
\(x\) can contribute to these two advances. In grade
five the read is exact there; in grade six the
clean error is one common multiple of \(L\), since
\(F_6=V+\mathbb RG\). Eliminating the actual \(A_{y,x}\)
tap gives
\[
      I_1(x)=0,\qquad
      L(x)\bigl[I_2(y)-xI_1(y)\bigr]
       =L(y)\bigl[I_2(x)-xI_1(x)\bigr].
\]
No wholly raw sixth space is assumed.

These are precisely the first pencil and the paid
two-read veto \((*)\) in the published earlier-localized
reconstruction README §11, subsection **The remaining
two fits and a shared two-read veto**. Its complete
degree-five and cubic characteristic-zero valuation
argument uses only this \(T-\lambda L\) pencil, these
two equations, and that \(x,y\) are distinct nonzero
roots in the clean hull. It does not use the older
noncore third-space hypotheses once those inputs are
supplied. All are obtained here from the actual
low-grade reads. Hence the raw-origin inventory is
impossible. No new arithmetic or repository edits.
