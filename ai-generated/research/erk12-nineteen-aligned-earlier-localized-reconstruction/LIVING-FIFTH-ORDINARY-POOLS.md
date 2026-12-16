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
living-origin count gives four physical clean sites,
the two literal endpoints and two distinct proper sites.
In this constant-\(P\), wholly raw localizer branch,
the raw restriction \(u\) of \(\varphi(c)-w\) kills
\(\sigma\) by its clock locality and its paid tests,
and kills \(h\mathcal P_3\) since \(h=\rho\sigma\) on raws.
Thus \(u\in E_6\) and is anchored raw, since literal origin
lives. Its zero ordinary moments leave only a possible
\(L_6\) scalar model, excluded by the zero origin read.
The true raw kernel therefore gives \(u\in U\).

Now \(d=\varphi(c)-w-u\) is supported on the four literal
mask sites, and \(d,Cd\in E_4\) by \(\deg\varphi\le3\),
\(w,Cw\in F_4\) and invariant \(U\). Their scalar models
\(\varphi,X\varphi\) are independent. The actual
[Green rank test](../../PROOF-CORE.md#a-positive-green-pairing-measures-actual-support)
requires rank two. Its inputs exclude the literal origin,
its outputs exclude the literal terminal, and by strictness
the only possible tap is earlier proper to later proper.
The measured rank is at most one, a contradiction.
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

## The two endpoint markers cannot both be contained

**Scope.** The real strict ordinary order-12 width-19 earlier-localized
rank-three invariant-third living-fifth chart with constant
nonzero \(P\), entirely raw \(\sigma\), and literal origin living.
Use the proved \(N=11\), three anchored raws and no raw sixth spill.
Then the two actual endpoint markers cannot both lie in
\(V=U+w\mathcal P_3(C)\). This is the final step justifying the
global cubic fit and the five distinct clean sites in the harder
living-origin case. It does not assert a degree-nine clean rule.

Suppose both were contained. Use the actual scalar-model identities
and rational-transform argument in the preceding constant-multiplier count.
Then \(w_i L(c_i)=D_5(c_i)\) at every nonliteral living site,
for a nonzero polynomial \(L\) of degree at most two. If \(F,G,J\)
are the simple-pole functions of the pooled \(h,h w,h w^2\) reads,
then \(LG=D_5F,\ L^2J=D_5^2F\), and their orders at infinity
are at least \(11,8,5\). Thus \(N=11\) forces \(\deg L=2\)
and the numerator of \(F\) constant. If \(M=L/\gcd(L,D_5)\)
had a root, the reduced identity \(M^2J=(D_5/\gcd)^2F\)
would require \(F\) to vanish there (even a simple pole of
\(J\) cannot accommodate the double denominator).
But the nonzero constant numerator has no root. Consequently
\(L\mid D_5\) and \(\varphi=D_5/L\) is cubic, with simple proper
roots and with nonzero endpoint values. The pooled relations are
\(G_a=\varphi(a)H_a,\ J_a=\varphi(a)^2 H_a\).

Use the actual mask \(b(\varphi(c)-w)\), exact through degree eight
for \(\varphi(X)dX\) by \(bw\mathcal P_9=0\).
It is supported only at the literal endpoints and the two roots
\(a,b\) of \(L\): at any other nonliteral living site \(wL=D_5\)
gives \(w=\varphi\) (even if \(w=0\) there).
Its four pooled weights coincide with the nonzero canonical Lobatto
mask weights by Vandermonde, because \(\varphi\) vanishes at the
three other proper Lobatto roots.

There are at most fourteen active living \(h\)-sites (the three
raw stages and two literal endpoints excluded), leaving at most
three spare beyond the eleven nonzero ordinary pools.
A hidden \(H_a=0\) label with active living \(h\) uses two or three
spares. Its \(1,w,w^2\) moments all vanish, forcing equal head
reads there (otherwise Vandermonde or a singleton value is
impossible). As \(b_iw_i=P h_i\), its ordinary and mask pools are
zero. At other nonzero labels at most two active sites are now
possible, and the first-head mean and square test force every
such head to equal \(\varphi\). Then fewer than four physical
clean slots remain to supply the four effective mask labels,
impossible. Thus there is no hidden active pool.

At a nonzero ordinary pool, at most two active sites likewise
force \(w=\varphi\). A misfit therefore uses at least three
active sites at one of the two roots of \(L\), say \(a\).
It consumes at least two spare positions; the other proper
effective mask label \(b\) must be supplied by a clean slot
(no other misfit can occur). Hence exactly three clean
physical slots \(0,b,1\) remain, with exactly three active
sites in the anomalous pool. If there is no misfit anywhere,
all mask sites are clean and exact reverse axes (\(h=\sigma=0\)).
The last physical nonterminal mask-axis test with weight
\(1-X\) then gives the familiar impossible
\(\int_s^1(1-X)\varphi(X)\,dX=0\) at a proper Lobatto root
(mod five after multiplying by five).

It remains the single anomalous pool \(a\). Kill it in the
actual profile by putting
\[
 \Phi=(X-a)\varphi,\qquad
 d=\Phi(c)-(C-aI)w-u,\qquad u\in U .
\]
Here \(u\) erases the raw part: the raw discrepancy kills
\(\sigma\) by locality and the genuine \(w,Cw\) tests, and
hence lies in the completely accounted raw kernel \(U\).
Thus \(d\) is a genuine grade-four profile of model \(\Phi\)
and has physical support just at \(0,b,1\), where it equals
\(\Phi\). The mask \(b d\) corresponds exactly to the
three-node canonical Lobatto mask at \(0,b,1\) for the
degree-four density \(\Phi\propto D_5/(X-b)\);
ordinary degree eleven and the paid \(bw\)-moments make it
exact through degree seven. In particular the three ordinary
weights at these unique slots equal their Lobatto weights.

Forward grade-five exactness at clean \(b\) gives
\(A_{b,1}\Phi(0)=\int_0^b\Phi\), since only literal origin
can contribute. With \(v=(I-C)d\in E_5\), the true reverse
identity
\[
        (b\odot d)(I-C)Av=b\Psi(C)v,\qquad
               \Psi(x)=\int_x^1(1-X)\Phi(X)\,dX
\]
is paid through degree eleven: scalar multiplier degree five
on \(AE_5\), and \(P_5\)-head insertion error on \(AE_5\).
It gives
\[
 b_b\Phi(b)(1-b)\left[\int_0^b\Phi-\Psi(b)\right]
                     - b_0\Phi(0)\Psi(0)=0 .
\]
This is exactly the five-label contradiction already replayed
in the constant-\(P\) pool-count note: the mod-113 values
\([98,75,38,75,98]\) have product \(46\ne0\).

## Shared closure for a wholly raw localizer and a fitted third head

**Result.** Take the real strict ordinary ERK12 width-19 aligned
earlier-localized genuine one-escape \((f_5,f_6)=(5,7)\) chart,
with \(F_3=U\), head length three, living fifth and entirely
raw localized \(\sigma\) at its genuine nonunit pole. Write
\(Bw=P(h-\rho\sigma)\), \(0\ne P\in\mathcal P_1\),
\(V=U+w\mathcal P_3(C)\), \(T=XD_5\), and put
\(\tau=T(c)-e_{19}/(42b_{19})\).
There is no tableau if \(P\) is constant, or if \(P\) is
affine nonconstant and \(\tau\notin V\).
The affine case with a contained terminal marker is handled below.
Both raw and living origins are covered. This does not close
the unrestricted real ERK12 interval.

### Ingress: which step needs the terminal escape?

The weighted-head and no-raw-spill results give \(N\ge11\)
ordinary \(h\)-pools, \(F_6\cap\ker B=U\) and \(w,Cw\in F_4\).
See the [rank-three fit and pool bounds](LIVING-FIFTH-RANK-THREE-POOL-BOUND.md).
For nonconstant \(P\), \(\tau\notin V\) is used here: it pays the
no-raw-spill result and lets the literal terminal axis supplement
\(E_5+CE_5=\mathcal P_6(c)+V\), which pays the cubic fit
\(h\odot w=h\varphi(C)+\nu\sigma\), \(\deg\varphi\le3\).
With constant \(P\), no raw spill is unconditional. The cubic fit
is available unconditionally by the raw/living-origin alternative
and, if both endpoint markers are contained, the both-contained veto:
see the preceding eleven-pool calculation and contained-marker veto.
The exact \(N=11\) in the constant case is needed only in that
earlier contained-marker analysis, not by the consumer below.
After ingress the common five-site argument derives its own
terminal escape. In the four-site raw-origin argument the
origin pure supplies the grade-six trace whether or not
\(\tau\) is contained.

Let \(\eta=h-\rho\sigma\). On raws \(\eta\) is zero for constant
\(P\), otherwise supported at the single root \(\zeta\) of \(P\).
The actual annihilator \(W\) has anchored-raw rank one or two,
according as the anchored \(\eta\)-row vanishes or not:
\(\eta_p=0,\sigma_p\ne0\). The anchored raw count is therefore
three or four. Off \(\zeta\), each nonzero ordinary \(h\)-pool
supplies a distinct living nonzero \(w=\varphi\) fit. A pool
at \(\zeta\) costs either a fourth anchored raw or a separate
living \(h\)-active coordinate with \(w=\varphi=0\), unless
the literal origin is raw and \(\eta_1\ne0\). The literal terminal has \(h_{19}=0\), so it cannot supply that pool. Thus there are
at most five physical nonzero mask reads, at most four with
a raw origin except the rank-one scored origin
(\(\eta_1\ne0\) and no anchored \(\eta\)-read).
In this exception \(\zeta=0,\varphi(0)=0\). If \(\sigma_1=0\),
the fit at the \(h\)-active origin gives this directly.
Otherwise \(h\odot U\subset\mathbb R\sigma\) by true \(3+6\)
and the many living fits, and its zero origin read forces
\(U\) silent on the supported anchored raws. Two dimensions
on three anchored raws make \(\sigma\) the pair \(1,p\).
Then \(\sigma w=0\) gives \(w_p=w_1=0\); the fit on the two
reads gives \(\eta_1\varphi(0)=0\).

At a mask read \(w=h=\sigma=0\) and the literal axis is in
\(E_6\). The signed mask \(\beta=b(\varphi(c)-w)\) is exact
for \(\varphi\,dX\) through degree eight (both multiplier degrees
pay \(bw\mathcal P_8=0\)). No ninth mask moment is used.
The raw restriction of \(\varphi(c)-w\) annihilates \(\sigma\),
and its componentwise product by \(h\) is \(-\nu\sigma\) there.
Thus all its nonzero-clock raw discrepancy, and the entire raw
discrepancy with a living origin, belongs to the anchored raw
\(E_6\) kernel \(U\). Gauge it away; any residual zero-clock
raw discrepancy is killed by \(C\). Write \(d\) for this
gauged true grade-four profile.

### The common signed inventory and the raw-origin callback

The square-hull test excludes at most two effective clocks.
With three, neither endpoint may be effective (use the
one-sided endpoint factor), nor may \(\varphi\) vanish at
one (test \(H_3^2\varphi/X\) or its reflection).
The ineffective terminal would use two additional physical
mask slots to cancel, as would a living origin. A raw origin
has room for those two only in the scored rank-one case,
where \(\varphi(0)=0\) was already proved. Thus \(m=4\) or 5.

If \(m=4\), a living endpoint with nonzero \(\varphi\)-read
cannot be omitted, since cancellation takes two extra slots.
Whenever its hull times \(\varphi\) has both endpoint factors,
the degree-eight tests force proportionality to \(X(X-1)D_5\).
The paid reverse row of the mask times \(1-C\) gives
\(\int_t^1(1-X)\varphi(X)dX=0\) at its last supported
physical site, by its literal \(E_6\) axis. This is impossible:
for monic cubic \(\varphi\), five times the integral reduces
to \(t^5-1\ne0\) at zero or a proper \(D_5\) root.
Otherwise the origin is raw, the cap is four (the scored
rank-one exception has \(\varphi(0)=0\)), and the clean
clocks are \(x,y,z,1\), \(xyz\ne0\). A true axis correction
\(v_0\in E_6\) supported on raw numerical zero has origin read
one: if \(\eta_1=0\), neutralize \(\sigma_1\) with the same-clock
pole; if \(\eta_1\ne0\), anchored rank two at the required zero
fibre supplies the \(\eta\)-neutralization as well. In the latter
case \(\zeta=0\): when the pole clock is not zero only the
\(\eta\)-row is present at zero. The terminal is effective,
since it cannot waste a physical slot. The actual
\(G=L_6(c)-v_0\) spans \(F_6/V\), by its terminal read one.
The degree-eight hull then gives the first \(T-\lambda L_6\)
pencil, and \(Cd,C^2d\) supply its exact two reads as in the preceding raw-origin proof.
This is the existing published §11 scalar callback.

### Five sites: choose the callback by whether \(\varphi(0)=0\)

Five uses every possible mask slot, so \(\varphi(1)\ne0\).
If \(\varphi(0)\ne0\), the origin is living (the only raw
five inventory is the scored rank-one case). Write the
effective clocks \(0,x,y,z,1\) in physical order. The
degree-eight hull gives \(W_*=\varphi(X)(X-x)(X-y)(X-z)\)
in \(\operatorname{span}(D_4,D_5,XD_5)\). There is no need
for a separate endpoint-weight pencil. If any proper clean
clock is a \(D_5\) root, \(W_*\) has zero \(D_4\) coefficient
by coprimality. All three are \(D_5\) roots: the mask gives
\(\sum\ell_i T(i)=\sum\ell_i i T(i)=0\) on \(i=x,y,z\) with
\(\ell_i=\beta_i(1-i)\ne0\), by Jacobi orthogonality.
If one term vanishes, the other two columns are independent.
Now the first actual \(Cd\) observation gives
\(I_1(x)=\int_0^x X\varphi=0\), and the last reverse row gives
\(\int_z^1(1-X)\varphi=0\). For quadratic \(\varphi\), \(W_*=D_5\)
up to scale and \(I_1(x)\equiv3\bmod5\) after making \(\varphi\)
monic. For cubic \(\varphi=(X-q)\psi\) with monic \(\psi\)
the other two \(D_5\) factors, both \(x\) and \(1-z\) reduce to
3 and \(\psi,\psi(1-X)\equiv(X-3)^2\). The first primitive
sets \(5q\equiv1\), because \(\int_0^x X\psi\equiv3\),
\(5\int_0^x X^2\psi\equiv3\); the reflected last gives
\(5(1-q)\equiv1\). Thus \(T(x)T(y)T(z)\ne0\), and this
itself proves \(\tau\notin V\) at the consumer. An affine
\(\varphi\) gives \(W_*=D_4\); \(I_1(x)=0\) makes the fit
root \(2x/3\equiv-x\bmod5\), impossible for two \(D_4\) roots
by the §14 affine argument. A constant is ruled out by degree.

Write \(a_1=x,a_2=y,a_3=z\), ordered physically, and let the genuinely grade-four column \(d=\varphi(c)-w-u\), \(u\in U\), be supported on the five clean sites. Write \(J_0f(t)=\int_0^t f\). For \(k=1,2,3\), define
\[
 P_k(X)=X\prod_{j<k}(X-a_j),\qquad
 Q_k(X)=(1-X)\prod_{j>k}(X-a_j),\qquad
 v_k=P_k(C)d,\qquad H_k=J_0(P_k\varphi).
\]
The head marks are paid: a positive-degree-\(m\) mark of \(w\) lies in \(F_{m+3}\) for \(m=1,2,3\), because \(Cw\in F_4\), and all clock marks of \(U\) stay raw pure. Thus \(v_k\in E_{k+3}\), model \(P_k\varphi\); \(Q_k(C)w\in F_{7-k}\). The true forward scalar pairing of \(Q_k\varphi\) with \(Av_k\in E_{k+4}\) costs \((7-k)+(k+4)=11\); the head product is pure to exactly the same budget, and the \(u\)-term is weight-null. Therefore
\[
 (b\odot d)Q_k(C)Av_k=\int_0^1 Q_k(X)\varphi(X) H_k(X)\,dX .
\]
The left vanishes: strictness and the earlier factors give \((Av_k)_{a_i}=0\) for \(i\le k\), the later factors kill the other interior sites, the origin's row is zero, and the terminal factor is zero. The right is the degree-eight mask on \(Q_k H_k\), including no contribution at \(0,1\) because \(H_k(0)=0\) and \(Q_k(1)=0\). Thus
\[
 \sum_{i\le k}\ell_i \prod_{j>k}(a_i-a_j)\,H_k(a_i)=0.
\]
For \(k=1\) this is \(I_1(x)=0\). For \(k=2\) the nonzero row on \(x,y\) also annihilates \(T\), by the two degree-eight mask moments already verified above. It gives \(T(x)[I_2(y)-xI_1(y)]-T(y)[I_2(x)-xI_1(x)]=0\). For \(k=3\) the row annihilates both \(T,XT\); these are independent on the three distinct nonzero \(T\)-reads, so \(\det[T,XT,H_3]_{x,y,z}=0\). This supplies exactly the scalar hypotheses of the published reconstruction §§12–13, with no borrowed tableau hypotheses and no rank-seven argument or extra axis replay. The five-site hull already pays \(W_*\perp\mathcal P_3\) for \(X(1-X)dX\).

For quadratic \(\varphi\), \(W_*\) has nonzero \(D_5\) coefficient, so \(D_4(x)\ne0\) and §12's quadratic scalar callback excludes it. For cubic \(\varphi\), use §13's noncommon-factor scalar callback and the [corrected exact replay](rk17_cubic_elimination.py). Neither case borrows the original tableau hypotheses of those sections. The single marked pairing removes the need for a separate seventh-rank or clean-axis determinant test.

If instead \(\varphi(0)=0\), the equality census forces
\(P(X)=aX\), no anchored \(\eta\)-read and no other living
zero-clock stage. A raw origin is the scored rank-one case;
a living origin must itself be the sole \(h\)-active
\(\zeta\)-charge. (Constant \(P\) is impossible here.)
Put \(\varphi=X\psi\), \(R=b\psi(C)-a h\), \(Y=I-C\).
Outside physical origin and a multiple of \(\sigma\),
\(R\) is supported on the five mask sites: for living
nonzero \(c_i\), \(c_iR_i=b_i(\varphi(c_i)-w_i)\),
and the raw \(h\)-row is proportional to \(\sigma\) away
from the literal origin. For \(k=1,2\) the actual row
\(RY^kA\) on their \(E_6\) axes has scalar reverse model
\(J_0[X^k\psi(1-X)]\) in reflected clocks, using
\(hE_9=0\), \(\sigma A E_6=0\), and the order-twelve scalar
primitive. The extra physical origin row contributes zero
by strictness; the terminal is cleared by \(Y\).
At the first and second proper reflected reads the exact
once- and twice-marked conditions are precisely §17,
**The fit vanishes at the origin**. They force
\(q(X)=\psi(1-X)\propto X^2-6xX/5+3x^2/10\) and \(y=3x/4\)
for the first two reflected clocks. The degree-eight hull
then gives §9's scalar two-minor contradiction for
\(X(1-X)dX\), epsilon one of \(\texttt{two_weights_mod13.py}\).
The current published replay passed both epsilon cases.

## A contained terminal marker at the affine, entirely raw localizer

**Claim.** In the real strict ordinary order-12 width-19 aligned
earlier-localized genuine one-escape \((f_5,f_6)=(5,7)\) chart,
assume \(U=F_3\), head length \(3\), \(BF_5\ne0\), an entirely
raw genuine nonunit-pole \(\sigma\), nonconstant affine \(P\),
and \(\tau=T(c)-e_{19}/(42b_{19})\in V\), \(T=XD_5\).
This chart is impossible. Together with the preceding shared
closure, the entirely raw localizer at rank three is excluded.
This is not an unrestricted width-19 claim.

Use the preceding weighted head facts
\(Bw=P(C)\eta,\ \eta=h-\rho\sigma,\ \eta_p=0,\ \sigma_p\ne0\),
\(V=U+w\mathcal P_3(C)\), \(w,Cw\in F_4\),
\(W=\operatorname{Ann}E_6=h\mathcal P_3(C)+\mathbb R\sigma\),
and \(N\ge11\) ordinary \(h\)-pools. The actual bank
\(D=E_5+CE_5=\mathcal P_6(c)+V\) has codimension one in \(E_6\).
The paid \(h\odot w\) kills \(D\); \(h\odot U\subset\mathbb R\sigma\)
by its true product test and ten distinct active living labels.
On raws \(\eta\) is supported at the root \(\zeta\) of \(P\);
write \(\theta\) for the pole clock. The contained terminal
read gives \(b_{19}=1/42\) and \(\tau=u+wS(C)\), \(u\in U\),
\(0\ne S\in\mathcal P_3\).

### A local raw line and the canonical mask

A true anchored raw sixth spill would give a raw \(u_*\in F_6\)
supplementing \(V\); the anchored raw \(E_6\) kernel \(K\) would
then have an invariant line \(K/U\). The raw restriction of \(W\)
is clock-local, so take the supplement supported at the quotient
clock \(\chi\). The same argument covers a raw literal origin
if it has a raw \(v_0\in E_6\) with origin read one: its scalar
model is \(L_6\), so \(L_6(c)-v_0\) has terminal read one and
supplements \(V\). It rules out an anchored raw spill in this
case, and \(K/U\) for the **full** raw \(E_6\) kernel is the
clock-zero line. Use \(u_*=v_0\) localized to zero.

If \((h\odot w)u_*=0\), it pays the ordinary cubic fit
\(h\odot w=h\varphi+\nu\sigma\).
Otherwise \(\chi\) must be \(\theta\) or \(\zeta\). A local raw
rank-one part proportional to \(\sigma\) cannot give the
nonzero pairing: on \(k\) local raw coordinates, \(U_\chi\)
has dimension \(k-2\) and is constant on the supported raws.
If an omitted literal raw origin lies on that support the
constant is zero, giving the same bound including the origin:
\(|\operatorname{supp}\sigma|\le3\). If the origin is included
and is \(h,\sigma\)-silent, its literal axis already pairs to
zero. In the other proportional cases, the true
\(\sigma(1,w,w^2)=0\) forces \(w\) constant on the support,
which kills the pairing. Hence \(\chi=\zeta\) and the local raw
rank \(r_0\) is one if \(\zeta\ne\theta\), two otherwise.

On the local raw coordinates \(T(\zeta)=u_i+w_i S(\zeta)\).
If \(S(\zeta)\ne0\), \(h u_*=0\) and
\(h\odot u\in\mathbb R\sigma\) kill the pairing.
If \(S(\zeta)=0\) but \(T(\zeta)\ne0\), the same marked
\(u\) forces \(h\) proportional to \(\sigma\) there, also
impossible. Thus \(S(\zeta)=T(\zeta)=0\).
The divided ordinary mask with model \(T/(X-\zeta)\) and
head multiplier \(S/(X-\zeta)\) is supported at living
\(\zeta,1\) and paid through six. Canonical Lobatto weights
force a living \(\zeta\) slot. On it and the \(k\) chosen
local raws the bank reads \(1,w,U\). Since
\(\dim U_\zeta=k-r_0-1\), its local annihilator has dimension
at least \(r_0\), whereas the local part of \(W\) has
dimension \(r_0-1\) (only \(\mathbb R\sigma\) can localize
from the many ordinary labels). Thus a local
\(\lambda\notin W\) earns
\(h\odot w=h\varphi+\nu\sigma+\mu\lambda\).
In addition, if a **scored** literal origin has any other
living zero-clock stage, their contrast is such a
\(\lambda\) at \(\zeta=0\): both \(w\)-reads and \(U\)-reads
are zero, and \(W\)'s local row is raw.

In either fit, every living \(w\)-read is \(\varphi\) or
zero (at the exceptional label \(P=0\) forces zero).
Ten distinct fitted labels give \(T=\varphi S\); hence
\(\varphi\) is a cubic divisor of \(T\). The degree-eight
signed mask is the canonical four-nonzero-label Lobatto
mask, since every nonliteral clean label is a \(T\)-root.
For an ordinary fit the last nonterminal reflected read is a
literal \(E_6\) axis, and the existing mod-five reverse
veto applies. For a local exception multiply the discrepancy
by \(C-\zeta I\). The raw restriction kills \(W\): the
exception is killed and the remaining weighted product is
proportional to the local \(\sigma\). After the following
origin accounting it is anchored; its class in \(K/U\)
is zero by localization, so gauge it away by \(U\).
The gauge is genuine at grade four.

For a putative anchored raw spill the raw rank is two, hence
five anchored raws. Ten fitted living and four mask slots
force a living origin and exactly the four distinct mask
slots, with both endpoints effective. If \(\zeta\ne0\) the
marked quartic has three physical sites \(0,t,1\);
the [paired mod-113 veto](#exclude-thirteen-and-fourteen-pools)
uses these actual canonical weights and applies to
\(\Phi\propto D_5/(X-t)\). If \(\zeta=0\) (also for the
raw corrected origin/same-zero contrast), the mark
leaves no literal origin support. At the first proper
remaining mask read the genuine grade-five advance is
zero, impossible: five times the primitive of the monic
quartic reduces to \(t^5\ne0\) at a proper Lobatto root.
This proves no anchored raw spill and eliminates every raw
origin with its correcting vector, as well as any scored
origin with a nonliteral living zero. No new arithmetic
is used here.

### Contained endpoint pair and the one virtual raw head

The anchored raw count is now three or four (rank one or two
on \(\sigma,\eta\)). A raw literal origin is correctable
unless \(\eta_1\ne0\) and no anchored \(\eta\)-read exists:
at zero use the pole to neutralize a \(\sigma_1\)-read, and
when necessary the independent anchored \(\eta\)-row at
\(\zeta=0\). Thus all unscored origins left to consider are
living. If \(h_1=0\), use the literal origin \(v_0=e_1\in E_6\).
If its origin marker escapes \(V\), its axis earns the
ordinary fit. If it is contained, the two genuine endpoint
markers give \(S=XL\) and origin multiplier \((1-X)L\) for
\(L\in\mathcal P_2\), by comparing ten living fits. Their sum
gives \(D_5-wL=u'\in U\) on every nonliteral coordinate,
**including the raws**. The \(h\) and \(hw\) products cancel
over the pole, giving the same ordinary rational identities
\(LG=D_5F,\ L^2J=D_5^2F\) as in
[the former contained count](#in-the-contained-case-two-endpoint-axes-give-one-rational-head).

When there are four anchored raws, replace their pooled
\((h,hw,hw^2)\) at \(\zeta\) by one virtual weighted head with
nonzero weight; all other raw pools cancel. For different pole
and root clocks, \(U\) is constant on the at-least-two
\(\sigma\)-reads and zero at \(\eta\)-active raws, hence only
one active raw at \(\zeta\). For a common clock, an
\(h\)-silent \(\sigma\)-site forces \(U\) \(h\)-silent, and
two active raws would make \(U\) span the two silent axes,
impossible; thus only one active raw in this case. Otherwise
there are two or three \(h\)-active raws. With two, the heads
on \(\sigma\) are equal and the total nonzero by independence
of \(h,\sigma\). With three, the active projection of \(U\)
is the line with reads \(\sigma_i/h_i\), so
\(\sum\sigma_i^2/h_i=0\). A two-site \(\sigma\)-pair therefore
has opposite \(h\)-weights and equal heads and cancels;
a three-site support has constant head and \(h\)-total
nonzero (a zero total would make the sum-zero plane for
\(\operatorname{diag}(1/h_i)\) have radical \(\mathbb Rh\);
its nondegenerate line quotient would force
\(\sigma\parallel h\)). This proves the virtual assertion.

The extra fourth raw exactly pays for that virtual site; the
former count's fourteen active-site budget therefore holds,
with all masks physical. Here is its only needed adaptation.
For \(N=13,14\) no hidden group is possible and the double-zero
test, two-read mean/square fit, and signed endpoint or paired
test are unchanged. For \(N=12\), a root of the reduced
denominator outside \(D_5\) cannot carry a living head or a
lone hidden virtual; at a repeated root on \(D_5\), any hidden
pair has zero \(H,G,J\). Thus the same double-zero test applies.
For \(N=11,12\) the denominator divides \(D_5\). A hidden
group or a misfit costs at least two spares. A hidden group
off \(\zeta\) has equal nonzero heads and its ordinary pool
cancels; at \(\zeta\) it can supply only that one anomalous
mask label. Thus at twelve pools two proper mask labels
cannot be supplied; at eleven either all supports are true
clean axes, or mark away the sole anomaly and use the existing
paired veto. Raw gauges in the paired cases are paid:
\(\sigma\) kills the discrepancy and the virtual raw head is
either fitted at its nonzero pool or has been marked away.
No virtual head is used as a stage or pivot.

### Scored origin with a correcting vector

A scored living origin has \(P(X)=aX\). If the anchored
\(\eta\)-row is nonzero, correct it at raw clock zero to
\(v_0\in E_6\), keeping its sole living entry \(e_1\).
Assume no other living numerical zero, already excluded.
If \(S(0)\ne0\), the contained pure makes \(h\odot w\)
kill \(v_0\), and its origin marker has to escape
(otherwise the preceding denominator comparison gives \(S=XL\)).
So it pays the fit. If \(S(0)=0\), \(L=S/X\), the actual
model \(D_5-wL\in E_5\) gauges off all nonzero raws by
\(U\) and is supported on the literal endpoints and raw
zero. Its mean gives \(b_1=b_{19}=1/42\).
Adding \(v_0-e_{19}\) yields an anchored raw sixth pure,
so \(v_0-e_{19}\in E_5\) and \((h\odot w)v_0=0\).
Again a marker escape pays the fit.

If the corrected pair is contained, its summed identity is
\(D_5(c)-wL(C)=u'+e_{19}-v_0\). The extra \(v_0\) still has
zero pooled \(h,hw\) on its sole clock, so the rational
identities remain exact. At raw zero, \(h\odot w\) kills
\(U_0=\ker(h,\sigma)\); its \(h\)-coefficient on this raw
fibre is the virtual head and is zero by evaluation on
\(v_0\) (whose raw \(h\)-read is \(-h_1\ne0\)).
Thus \(G_0=J_0=0\) and \(H_0=0\) by \(LG=D_5F\).
This is a forced hidden pair: the literal origin and the
virtual raw atom. Off zero at most thirteen living active
sites remain. If \(N=13\), all offzero pools are single and
fitted by the reduced rational relation; the degree-seven
mask is endpoints-only, impossible by its signed test.
If \(N=11,12\), the same denominator bound gives \(L\mid D_5\).
At most \(13-N\le2\) offzero spares cannot feed a hidden
or anomalous group and still supply the two proper canonical
labels. Thus the \(C\)-marked cubic mask gauges on the raws
and gives the first proper forward quartic veto, as above.

### The last scored-origin inventory: a divided mask and no fitted cubic

Only \(\eta_1\ne0\), no anchored \(\eta\)-read, and no other
living zero remain (either literal origin status). There are
three anchored raws; \(H_0=\eta_1\ne0\) but \(G,J\) lack a
zero pole. Do not assume a cubic fit. From
\(T(c)-S(C)w=u+e_{19}\) and \(h\odot u\in\mathbb R\sigma\),
the deviations of the residues of \(S G-T F\) and
\(S J-T G\) are multiples of the local \(\sigma\) and
\(\sigma\odot w\), respectively. Both differences decay at
infinity, so
\[
                        SG=TF,\qquad SJ=TG.
\]
In particular \(S(0)\ne0\), by cancelling \(X\) in the first
if it vanished and using the nonzero \(F\)-pole at zero.
Set \(R=\gcd(T,S)\), \(m=\deg R,\ d=\deg S\), \(L=S/R\) and
\(\Phi=T/R\). The \(R\)-roots are proper simple Lobatto nodes.
The identities give \(LG=\Phi F,\ L^2J=\Phi^2F\) and
\(\deg\operatorname{num} F\le N-17+2d\).
A root of \(L\) of multiplicity \(e\) needs order at least
\(2e-1\) zero of \(F\) and no \(G\)-pole; it needs \(2e\)
unless \(J\) has a pole. Such a \(J\)-pole costs a hidden
group of at least three active stages at a root of \(R\):
its \(H,G\) vanish, and a living zero of \(S\) must be a
zero of \(T\).

The divided mask \(b(\Phi(c)-wL(C))\) is supported at
the \(R\)-roots and literal terminal, and is paid through
\(5+m\) by degree eleven and \(bw\mathcal P_8=0\).
Each \(R\)-root must be effective by canonical Lobatto.
There are at most fourteen offzero living sites outside
literal terminal and \(N-1\) nonzero offzero pools, hence
\(15-N\) spares. Each \(R\)-root costs one: with nonzero
pool and at most two actives the mean and square tests
force \(Lw=\Phi\), so any mask comes from a separate
clean slot. An active anomaly needs at least two spares,
and a hidden \(J\)-pole three. A hidden pair with zero \(H,G\)
has equal nonzero heads and cancels its ordinary mask
(\(P\ne0\) off zero).

* \(N=15,14,13\): no hidden \(J\)-pole, so
  \(2(d-m)\le N-17+2d\). Thus \(m\ge1\) at fifteen and
  \(m\ge2\) at fourteen/thirteen. Fifteen and fourteen
  exceed their budgets, and at thirteen precisely two
  labels are clean.
* \(N=12\): \(d=3\) and numerator degree at most one.
  If \(L\) has a root it is simple and needs a hidden
  triple at one of the two \(R\)-roots; the other root
  gives a fourth spare, impossible. Thus \(m=3\), all clean.
* \(N=11\): the numerator is constant, so \(L\) is constant
  and \(m=3\). Each of these three effective labels spends
  one of four spares. An effective hidden group of size
  two cancels its ordinary mask, so there is at most one
  anomalous active mask label, costing the extra spare.

Gauge the raw part of \(\Phi-wL\) off by \(U\): its literal
origin read is zero, \(\sigma\) kills the raw discrepancy by
locality and \(\sigma w=0\), and the remaining raw \(h\)-row
is proportional to \(\sigma\). For \(m=2\) this profile is
true grade four since \(\deg L\le1\). For \(m=3\) apply
\(C\), or \(C-aI\) for the sole anomaly at \(a\);
\(L\) is constant so the marked profile is again grade four.
The resulting quartic is monic after scaling, and all its
roots are integral above five: those of \(T/R\) are zero
or proper Lobatto, and the new factor is zero or a proper
Lobatto root \(a\). The first surviving proper mask read is
clean, has no previous supported donor and has zero
\(F_5\)-read. Hence the actual advance forces its quartic
primitive to vanish. Five times the primitive reduces to
\(t^5\ne0\) at that proper Lobatto clock, including when
marked by \(X-a\). This closes the final case without a cubic
fit, a degree-nine mask, or any new arithmetic.

## The only mixed clean pole is a late opposite copy

**Claim.** In the real aligned ordinary ERK12 width-19
earlier-localized genuine \((f_5,f_6)=(5,7)\), invariant-third
living-fifth chart of head length three, there is no tableau
with \(\tau\notin V\), even if the genuine localized \(\sigma\)
has living support. Keep the raw nonunit latest pole \(p\) and
\(0\ne P\in\mathcal P_1\) of the weighted-head fit. This extends
the published shared no-tableau consumer for an entirely raw
localizer, not the unrestricted ERK12 width bound.

Use the [rank-three fit and pool bound](LIVING-FIFTH-RANK-THREE-POOL-BOUND.md): in this
terminal branch the true no-raw-spill \(F_6\cap\ker B=U\),
the fit \(h\odot w=h\varphi+\nu\sigma\), global living
\(w=0\) or \(\varphi\), and \(N\ge11\) are unconditional.
Also \(U=F_3\), \(w,Cw\in F_4\), \(E_6=\mathcal P_6(c)+V+\mathbb R\tau\),
and \(\eta=h-\rho\sigma\), \(Bw=P\eta\).
For mixed support \(h\odot U=0\), since \(U\) is raw and
\(h\odot U\in\mathbb R\sigma\).
The \(\sigma\)-local row space of \(W=\operatorname{Ann}E_6\)
is its one literal line, by the many ordinary labels.
Most importantly use the **published physical pole placement**
(reconstruction README §5): \(p=16\) or 17 and every later
nonterminal row is \(h\)-active. Thus a later living row
cannot be a nonzero mask site: it is \(\sigma\)-silent and
the cubic fit would make its \(h\)-read zero. All nonterminal
mask reads precede \(p\).

### Ordinary raw gauge, or exactly one known copy

A mask site means a nonzero physical read of
\(\beta=b(\varphi(c)-w)\). If no supported living site is in
the mask, their cubic fit gives \(\nu=0\). The raw discrepancy is \(\sigma\)-neutral by locality and the paid \(\sigma w=0\). Its nonzero-clock raw restrictions lie in \(U\), and if the literal origin lives, its entire raw restriction lies in \(U\). Any raw zero-clock remainder is killed by the \(C\)-marks.

Suppose a \(\sigma\)-supported living mask site \(s\) occurs
at pole clock \(\theta\); \(\varphi(\theta)\ne0,w_s=0\).
If \(P(\theta)\ne0\), the weighted fit gives \(h_s=\rho\sigma_s\)
and hence \(\nu=-\rho\varphi(\theta)\ne0\).
Whenever \(\nu\ne0\), every supported coordinate is \(h\)-active;
on the same clock their actual \(E_6\) profiles have rank at
most two (the \(U\)-reads are zero). The local annihilator
line bounds the support by three. The true
\(\sigma(1,w,w^2)=0\) makes the head constant there, hence zero.
Now their profiles have rank one, so the support has exactly
two stages, the living \(s\) and raw \(p\), with opposite
\(\sigma\)-reads and \(h=\rho\sigma\) on the pair.

The alternative \(P(\theta)=0,\nu=0\) is impossible.
All living \(\theta\) rows have identical actual \(E_6\)
reads, so only \(s\) exists: a second contrast would not
use \(p\) and could not be proportional to \(\sigma\).
Also \(p\) is the sole \(h\)-active pole site: any other
such site has the same head \(\varphi(\theta)\) and the same
actual profile as \(p\), giving a raw contrast inconsistent
with the mixed local row. If \(\theta=0\) then \(s\) must
be the literal living origin (otherwise its profile agrees
with the origin, and the contrast cannot use \(p\)).
The remaining supported raws are therefore anchored and
\(h\)-silent. Their \(\sigma\)-neutral combinations lie in
the actual raw \(E_6\) kernel \(U\). The true
\(\sigma(u\odot w)=0\) makes \(w\) constant on these
supported raws. Group the moments of \(1,w,w^2\) by the
living \(s\), the raw \(p\), and that constant raw group;
the nonzero \(\sigma_s\) at head zero forces \(w_p=0\)
(subtract the constant times the first moment from the
second), contrary to \(w_p=\varphi(\theta)\ne0\).

In the opposite pair, the sole raw residue after the
usual gauge is \(\varphi(\theta)e_p\), since subtracting
it kills the raw \(h\)- and \(\sigma\)-tests. The correct
clean axis at \(s\) is the genuine \(e_s+e_p\in E_6\),
with the same tested scalar moments as \(e_s\), because
\(p\) is raw and later at the same clock. Every other mask
axis is literal. The untransported \(p\)-read never affects
the actual first/second/third marked forward observations:
all their nonterminal receivers precede it. For reverse
observations with a positive \(Y=I-C\) mark the raw
correction to a test axis also does not affect the actual
reverse read: all physical nonterminal mask sites precede
\(p\), and the terminal is killed by \(Y\).
The local \(\sigma A\)-term itself kills the corrected
\(E_6\) axis by the true grades. A raw literal origin never
has an additional untransported **nonzero-clock** discrepancy.

### Reuse the same four- and five-site consumers

The physical charged count in the published
LIVING-FIFTH-ORDINARY-POOLS.md shared closure remains valid.
Off the root \(\zeta\) of \(P\), \(P(a)H_a=\sum_{c_i=a}b_iw_i\)
gives a living fit per nonzero pool, even at the pole.
At \(\zeta\), if anchored-raw rank is one, anchored \(\eta=0\)
since \(\eta_p=0,\sigma_p\ne0\). A nonzero root pool then
costs a separate living \(\eta\)-active stage, or the
scored raw literal origin. A living \(\eta\)-charge is
nonmask: it has \(w=0\), and any supported mask pair has
\(\eta=0\) there; off \(\sigma\) the actual fit gives
\(\varphi=0\). Otherwise raw rank two costs a fourth
anchored raw. Thus at most five physical mask slots,
at most four with raw origin except the scored rank-one
case. In that exception \(\varphi(0)=0\):
off \(\sigma\) this follows from \(h_1\varphi(0)=0\);
on \(\sigma\), the mixed living support at that zero
root would otherwise give the prohibited three-site
clean pole (raw origin, raw \(p\), and a living mask).
All remaining sign and effective-label counts are identical.

For four effective sites with both endpoint factors the
existing canonical mod-five reverse veto uses the corrected
axis if necessary. For the four-site raw-origin \(T-\lambda L_6\)
pencil, correct the origin axis at numerical zero exactly as
in the shared proof (rank-two raw restriction or origin
\(\eta_1=0\)); the late copy does not affect either of the
two forward reads. For five effective sites with both
endpoints, the genuine marked forward profile tests and
the last reverse test are still available, so the direct
hull coprimality and exact §12/§13 callbacks are unchanged.
No origin endpoint axis is required in this branch.

For five effective sites with \(\varphi(0)=0\), saturation
again forces \(P(X)=aX\), no anchored \(\eta\) and no
nonliteral living clock zero. For the compensated
\(R=b(\varphi/X)(C)-a h\), on living nonzero clocks
\(c_i(R_i+a\rho\sigma_i)=b_i(\varphi(c_i)-w_i)\).
On raws \(h=\rho\sigma+\eta\) and the only extra
\(\eta\)-read could be the literal origin. Thus the same
compensator is supported on the five mask sites modulo
the origin row and the genuine \(\sigma\); its \(Y,Y^2\)
reverse tests hold at the corrected axis as just proved.
The same §17→§9 reflected degree-eight callback closes.
No new exact replay, transport or worktree edit is used.

## The mixed localizer when the terminal marker is contained

**Claim.** In the same real strict ordinary ERK12 width-19
aligned earlier-localized genuine \((5,7)\), invariant-third,
living-fifth rank-three chart, assume the genuine nonunit
localizer has both raw and living support. Keep
\(0\ne P\in\mathcal P_1\). The terminal-contained alternative
\(\tau=T(c)-e_{19}/(42b_{19})\in V\), \(T=XD_5\), is impossible.
The preceding section handles the terminal-escape alternative. All conclusions concern this chart, not the
unrestricted width-19 problem.

Keep \(D=E_5+CE_5=\mathcal P_6(c)+V\), a codimension-one
bank in \(E_6\); \(V=U+w\mathcal P_3(C)\), \(U=F_3\),
\(w,Cw\in F_4\), \(\eta=h-\rho\sigma\), \(Bw=P\eta\).
The true row \(h\odot w\) annihilates \(D\); mixed support
makes \(h\odot U=0\). The contained read is
\(\tau=u+wS(C)\), \(u\in U,\deg S\le3\), \(b_{19}=1/42\).
Write \(\theta\) for the pole and \(\zeta\) for the root
of \(P\), if it has one. The actual \(W=\operatorname{Ann}E_6\)
has only its literal \(\sigma\)-line local at \(\theta\)
and no local row elsewhere. A degree-three \(h\)-multiplier
cannot localize, by at least nine generic labels away from
two specified clocks. All physical nonterminal mask reads
with \(h=0\) precede \(p\): the protected later rows of
README §5 are \(h\)-active and \(\sigma\)-silent.

### Local bank contrasts and the absence of raw spill

If a local row \(\lambda\) at \(a\) annihilates \(D\) and
is outside \(W\), it pays the actual fit
\(h\odot w=h\varphi+\nu\sigma+\mu\lambda\).
There can be no second such local row at another clock:
in \(W+\mathbb R\lambda\) a localized \(h\)-polynomial
would have to vanish at all but two labels. In particular,
away from the exception clocks two living \(w=0\) reads
at the same clock would give a forbidden local contrast.
The analogous comparison uses the literal origin if a
nonliteral living numerical-zero read has \(w=0\).

Here is the marked consumer for a contrast **at the pole**.
The living heads fit away from \(\theta\), so at nine or
more distinct generic labels the terminal identity gives
\(T=\varphi S\) polynomially. For a genuine anomaly at
\(\theta\) one has \(S(\theta)=0\); when \(S(\theta)\ne0\)
all living heads there already fit. The common degree-eight
mask is the canonical four-label Lobatto mask, since
\(\varphi\) is a cubic divisor of \(T\) and every nonliteral
mask label is a \(T\)-root. If there is no pole anomaly,
the last supported nonterminal clean axis is literal,
and the former mod-five reverse veto applies. Otherwise
mark by \(C-\theta I\). This kills both local rows and
the entire pole discrepancy; the raw restriction is in
the anchored raw \(E_6\) kernel. It lies in \(U\) even if
there is a raw sixth spill: any such spill must be
localized at the contrast clock \(\theta\), since a raw
spill at another clock would be killed by \(\lambda\).
If the marked model \(\Phi=(X-\theta)\varphi\) does not have
a factor \(X\), its effective zero is the literal living
origin, by uniqueness of offpole zero reads. In the other
case its literal origin read is zero, even with raw origin.
The raw discrepancy is thus anchored and can be gauged
by \(U\). All three surviving support labels have sole
physical reads. With a factor \(X\), the first proper
read gives the impossible quartic primitive (multiply by
five; \(t^5\ne0\) at a proper Lobatto root). Otherwise
the physical support is \(0,t,1\) and \(\Phi\propto
D_5/(X-t)\); use the existing paired mod-113 test. Canonical
ordinary weights on the three sites follow from the
degree-seven marked mask. Thus a true local contrast at
the pole is impossible.

A putative anchored raw sixth spill gives a clock-local
line in the anchored raw kernel modulo \(U\); choose
\(u_*\) supported at its clock \(\chi\). If \(h\odot w\)
does not kill it, then \(\chi\in\{\theta,\zeta\}\) and
\(S(\chi)=T(\chi)=0\) by the actual \(T=u+wS\) read on
\(h\)-active raws and \(h\odot U=0\).
If \(\chi=\theta\) and the local anchored raw rank is two,
\(k\) raw coordinates there have \(\dim U_\theta=k-3\).
With the living pole site the bank dimension bound
\(2+k-3\) leaves a second local null row. If the anchored
raw rank is one there, nonzero pairing needs two
\(\sigma\)-supported anchored raw heads with different
\(w\)-values. Then \(\sigma(1,w,w^2)=0\) requires at
least four supported coordinates; all have zero \(U\)-read
(on supported raws \(h=\rho\sigma\ne0\)). The same bank
rank gives a second local null row. These are the
excluded pole contrasts.

If \(\chi=\zeta\ne\theta\), divide \(T,wS\) by \(X-\zeta\).
The paid degree-six mask for \(T/(X-\zeta)\) is supported on
\(\zeta,1\) and forces a living \(\zeta\) slot by canonical
Lobatto. Its raw and living local bank dimensions give a
contrast at \(\zeta\) exactly as in the wholly raw
terminal-contained local-line argument. Since a second
contrast is impossible, none occurs at \(\theta\). In
particular when \(P(\theta)\ne0\) the mixed \(\sigma\)
has to be a literal opposite raw \(p\)/living \(s\) pair:
all supported sites are \(U\)-silent, four would give a
contrast, and three have equal heads by the paid moments
and so have rank-one bank there and another contrast.
There is at most one other \(U\)-silent pole coordinate,
with a different head, or again a contrast. If the pair
head is \(a_0\), its fitted equations give
\((h_s-\rho\sigma_s)(a_0-\varphi(\theta))=0\);
hence \(a_0=\varphi(\theta)\) or \(a_0=0\).
Any other living pole head fits or is zero. Thus at most
one physical clean pole mask remains. If it is \(s\),
it has the genuine \(e_s+e_p\) axis and the raw discrepancy
at \(p\) is the same late copy. The three-label consumer
after marking by \(C-\zeta I\) applies exactly as above,
with that copy ignored by the true forward/paired reads:
the surviving nonterminal mask sites precede \(p\).
Off \(\zeta,\theta\) clean reads are unique by the local
contrast test; at \(\theta\) uniqueness is the pair
calculation. A surviving zero read is literal (its
contrast with the origin could not be the \(p,s\) row).

If \(h\odot w\) kills the raw spill, the ordinary cubic
fit is paid and its canonical reverse veto applies.
For \(P(\theta)\ne0\), the preceding absence-of-contrast
pair argument supplies the corrected mask axis. For
\(P(\theta)=0\), a supported pole mask with \(\nu\ne0\)
has at most three supported \(U\)-silent sites (else a
contrast), hence all heads zero, and size three would
again give a bank contrast; the corrected opposite
pair suffices. If \(\nu=0\) and a pole mask occurs, all
living pole heads are zero and \(h\)-silent, while \(p\)
has \(w_p=\varphi(\theta)\ne0\). Two living zero-head
reads there (or the literal raw origin at that clock)
give a pole contrast; two \(h\)-active raws with equal
head similarly give one. Otherwise a supported silent
raw is needed by \(\sigma w=0\), making local raw rank
two. If the spill is at \(\theta\), rank two gives
the contrast as before. If not, the silent supported
raws' \(\sigma\)-kernel is in \(U\), so
\(\sigma(u\odot w)=0\) makes their heads constant and
the first/square moments, with the single living head
zero, contradict \(w_p\ne0\).
This completes the no-raw-spill result in the contained
mixed branch as well.

### The noncommon pole and the endpoint alternatives

If \(S(\theta)\ne0\), a paid ordinary or root-local fit
has no living discrepancy at \(\theta\), by \(T=\varphi S\)
and the actual contained read there. Hence all the
wholly raw marker cases transfer. For clarity, an unscored
literal origin on \(\sigma\) at zero is corrected by \(p\);
when it is scored, an anchored \(\eta\)-read at zero
permits the rank-two correction. If the correction is at
\(\theta=0\), the actual \(T=u+wS\) makes \(h\odot w\)
kill it, and its living-origin marker escapes (both
markers contained would force \(S=XL\)). The raw origin
correction supplies its own \(L_6\) marker; any missing
fit on that line is only at \(\zeta\ne\theta\), and the
same local three-mask veto applies. A scored origin
with an additional living clock-zero supplies a local
zero contrast, as before.

For the rational both-contained proof use \(\eta\)-heads:
their pooled \(1,w,w^2\) are precisely the \(h\)-pools,
by the local \(\sigma\) tests. At most one virtual raw
\(\eta\)-head is needed. When \(\zeta\ne\theta\) there
is at most one active raw there, since \(p\) already
uses an active slot of four raws on which \(h\odot U=0\).
When \(\zeta=\theta\) and two raws are \(h\)-active,
\(U\) spans the silent axes, so \(\sigma\) is zero there
and the \(\eta\)-heads share \(T(\theta)/S(\theta)\).
If only \(p\) is active, on three silent raws \(U\)
is the \(\sigma\)-kernel, making their supported heads
constant. Local \(\sigma w=0\) makes their moments
cancel unless this is the head at the living pole.
This gives the same one virtual atom and the same
charged count. For a contained endpoint pair \(S=XL\)
implies \(\theta\ne0,\ L(\theta)\ne0\); hence all
rational divided/marked discrepancies are zero on
living pole sites and the raw \(\sigma\)-gauge is paid.
Likewise the last scored divided mask has
\(R(\theta)\ne0\); it vanishes on the living pole and
gauges before the same true first quartic read.
Thus the already established endpoint/rational
consumers close every noncommon-pole case.

### The common pole reduces to one late copy

Now \(S(\theta)=T(\theta)=0\). Assume no local pole
contrast (already excluded) and no raw sixth spill.
If \(P(\theta)\ne0\), the preceding pair argument
forces exactly the raw \(p\)/living \(s\) opposite
pair with equal \(w\). An unscored raw literal origin
is off this pair; its true correction pays the fit
or has a zero-local line already handled as above.
A scored origin has \(\zeta=0\ne\theta\). If it has
another living zero, its zero-local contrast pays the
modified fit and the \(C\)-mark (with the late pole
copy ignored as above). With anchored \(\eta\ne0\)
and a living scored origin, the corrected-origin
proof from the wholly raw appendix applies: the zero
correction and its virtual weight are off the pole,
and \(S(0)=0\) gives \(v_0-e_{19}\in E_5\) by the
actual \(D_5-w(S/X)\) model. If its corrected marker
is contained, the forced hidden pair at zero gives
the same rational count, then no offzero active
anomaly, and the first proper \(C\)-marked read.
For a scored raw literal origin with \(\eta\) nonzero on anchored raws and no other living zero, \(\zeta=0\ne\theta\). If \(S(0)=0\), the degree-six divided mask \(D_5-w(S/X)\) would require the nonzero canonical Lobatto weight at zero, where there is no living site. Hence \(S(0)\ne0\). The actual raw correction \(v_0\) at zero kills \(h\odot w\) by the contained identity \(T(0)=0\) and \(h\odot U=0\). Its \(L_6\)-model difference has terminal read one and earns the ordinary cubic fit; the same marked reverse test rules it out.

At raw uncorrected scored origin or living no-axis
score use the \(N=11,\ldots,15\) scored divided
census; only the known late copy at \(p\) survives
gauging, and does not change the marked forward read.
Thus in the remaining case with \(P(\theta)\ne0\)
the origin is living and unscored. Its raw \(\eta\)
virtual head, if present, is at \(\zeta\ne\theta\)
and unique, as above.

If \(P(\theta)=0\) (affine only), all living pole
heads are zero. More than one such living row, or
a literal raw origin there as well, gives a pole
contrast. Thus there is one living pole site \(s\).
At anchored raw rank one the raw \(\eta\)-row vanishes,
\(p\) is the sole \(h\)-active raw on three anchored
raws by \(h\odot U=0\), and \(\sigma\) is the opposite
pair. At rank two, if \(G_\theta=0\) the raw \(w\)
restriction on \(\theta\) would be \(\sigma,h\)-neutral,
hence in \(U\), lowering the bank rank on the living
site plus its \(k\) local raws to \(1+k-2\); this
would give a pole contrast. Thus \(G_\theta\ne0\).
There is one virtual raw \(\eta\)-atom: if there
are two \(h\)-active raws, \(U\) spans the silent
axes so only the other active besides \(p\) can have
nonzero \(\eta\); if only \(p\) is active, \(U\) is
the silent \(\sigma\)-kernel and those supported
heads are constant. After reduction by \(R=\gcd(T,S)\),
\(LG=\Phi F,\ L^2J=\Phi^2F\) below imply \(L(\theta)\ne0\)
(since \(G\) has a pole) and \(H_\theta\ne0\).
The virtual head and possible living \(s\) head are
at most two reads; \(H,G,J\) force both to fit
\(Lw=\Phi\). Since \(\Phi(\theta)\ne0\) and \(w_s=0\),
\(\eta_s=0\); rank one gives the same from \(G_\theta=0\).
Thus the living pole axis is corrected by
\(-(\sigma_s/\sigma_p)e_p\). There is no scored origin:
if \(\theta=0\) it is this living \(s\), and otherwise
any raw origin is off \(\sigma\) and unscored, so its
literal axis pays the ordinary fit and reversed veto.
For a living origin we reach the same charged census
below. This also explains the necessary extra step
when \(P(\theta)=0\), absent for constant \(P\).

### The common divided-mask census for the unscored pair

Use the actual \(h\odot u=0\) in the contained terminal
identity to get \(SG=TF,\ SJ=TG\) by pooling, with both
differences decaying. Put \(R=\gcd(T,S),\ m=\deg R\),
\(d=\deg S,\ L=S/R,\ \Phi=T/R\). Then
\(LG=\Phi F,\ L^2J=\Phi^2 F\), and the numerator degree
is at most \(N-17+2d\). A root of \(L\) requires a
double zero of \(F\) per multiplicity, except for
one degree at a hidden \(J\)-pole, which itself
requires at least three active head sites and is
possible only at an \(R\)-root. The mask
\(b(\Phi(c)-wL(C))\) is supported on the \(R\)-roots
plus terminal and paid through \(5+m\). Each \(R\)-root
is effective by canonical Lobatto. There are at most
fourteen charged sites outside the literal origin
and terminal: a fourth raw is exactly paid for by
its sole virtual \(\eta\)-head. There are \(14-N\)
spares. Each effective \(R\)-root costs one, except
zero can use the literal living origin slot. A
nonzero-pool mask anomaly costs two (at least three
active heads), and a hidden \(J\)-pole costs three.
A hidden pair off the \(P\)-root has equal nonzero
heads and cancels its ordinary mask; at the \(P\)-root
it can be an anomaly but still costs two.

For \(N=14\), the root-degree test needs \(m\ge2\)
while no spare beyond the origin credit exists.
At \(N=13\), \(m=2\) and the two effective roots
must be \(0,t\), with \(t\) clean. At \(N=12\), a
nonconstant \(L\) needs a hidden triple, exceeding
two spares. Hence \(m=3\) and zero is an effective
root, with both proper roots clean. At \(N=11\) the
numerator is constant, so \(m=3\). If zero is not
among the roots all three proper roots are clean;
if it is, at most one proper anomaly can spend the
extra slot. In this last case an anomaly at the
zero label would cost two slots and leave no room
for the two proper labels, so it is not possible.

The genuine discrepancy \(\Phi-wL\) gauges on raws
except for the known copy at \(p\). When \(P(\theta)\ne0\)
it equals its living-pair read there; any virtual
raw \(\zeta\) discrepancy is either fitted or is at
the marked anomaly (a hidden/root misfit costs the
same extra slots). When \(P(\theta)=0\), at \(\theta\)
the virtual \(\eta\)-discrepancy is zero and the raw
\(\sigma\)-read is minus the living \(s\)-read,
so remove the copy
\(-(\sigma_s/\sigma_p)\Phi(\theta)e_p\); the remaining
raw tests vanish. Any marked-away zero discrepancy
is harmless. This makes all raw corrections actual
members of \(U\), except that one untransported
late copy at \(p\).

For \(N=13\) the scalar model is quartic
\(D_5/(X-t)\) with actual mask \(0,t,1\), so use the
paired mod-113 test. At \(N=12\), or at \(N=11\)
without a proper anomaly, mark by \(C\) (model now
quartic). With the sole anomaly \(a\), mark by
\(C-aI\); the remaining physical mask is \(0,t,1\)
with model \(D_5/(X-t)\). The forward and paired
tests are genuine grade-four/grade-five tests
because \(Cw\in F_4\). The copy at \(p\) contributes
to none of them: surviving clean nonterminal reads
are physically before \(p\), and the paired row
is killed at the terminal. Without a zero mask
the first proper read forces a quartic primitive
which, normalized monic, has five times its value
\(t^5\ne0\bmod5\): all factors are integral, including
the mark \(X-a\) at a proper Lobatto clock. With
\(0,t,1\), the actual three canonical weights and
\(D_5/(X-t)\) meet exactly the existing mod-113
paired calculation. This excludes both values of
\(P(\theta)\) in the common-root branch, completing
the mixed localizer. No new replay, rank model or
worktree edit is needed.

## Rank two, thirteen pools and a scored origin: contained terminal exit

**Claim.** In the real ordinary ERK12 width-19 aligned
earlier-localized genuine \((f_5,f_6)=(5,7)\) chart with
invariant third, living fifth, head length two and
a genuine localized \(\sigma\) whose latest support is raw, suppose \(N=13\), the literal origin
is scored in the ordinary-pool sense, and the true terminal
pure \(\tau=T(c)-e_{19}/(42b_{19})\) is contained in \(V\).
This chart is impossible. It leaves the terminal-escape
one-spare case unresolved, and makes no global stage claim.

Use the published ordinary-pool rank debit and its
without-score equality exit above.
Thus \(U\) is invariant raw of dimension three,
\(F_4=U+\mathbb Rw\), \(F_5=U+w\mathcal P_1(C)\),
\(V=U+w\mathcal P_2(C)\), \(Bw=P(C)\eta\),
\(\eta=h-\rho\sigma\), \(P(0)=0,\deg P\le2\),
\(H_0\ne0\), and no anchored raw \(\eta\)-read at zero.
At most one other root \(\gamma\) of \(P\) exists.
There is precisely one slot in excess of the rank debit.
The original protected first thirteen reads are onto
for \(E_6\), and the latest raw pole is later.

### Divided terminal mask and physical accounting

Write \(\tau=u+wS(C)\) with \(u\in U,\ \deg S\le2\), \(T=XD_5\);
the contained terminal read gives \(b_{19}=1/42\).
For the pooled rational transforms \(F,G,J\) of \(h,hw,hw^2\),
\[
                              SG=TF,\qquad SJ=TG.
\]
Indeed \(h C^j u= h(C^ju)=0\) and
\(h C^j(u\odot w)=h((C^ju)\odot w)=0\) for every \(j\):
\(U\) is invariant in \(F_4\) and \(w\in F_4\).
These are respectively the pooled discrepancies produced
by the actual \(u\) in the contained marker; both rational
differences decay. The orders at infinity of \(F,G,J\)
are at least \(11,7,3\), by the genuine head grade four.
Pooled \(\eta\)-moments agree with pooled \(h\)-moments by
the local \(\sigma(1,w,w^2)=0\). At zero \(G\) has no pole:
all living zero heads vanish, no anchored raw \(\eta\)
read is present and the literal origin head is zero.
Since \(F\) has a zero pole, \(S(0)\ne0\).

Put \(R=\gcd(T,S)\), \(m=\deg R\), \(L=S/R,\Phi=T/R\).
Then \(LG=\Phi F,\ L^2J=\Phi^2F\), and the numerator degree
of \(F\) is at most \(13-15+2\deg S\).
A root of \(L\) needs a double \(F\)-zero per multiplicity
unless \(J\) has a hidden pole, when at most one order is
saved. Off the nonzero root \(\gamma\) a hidden \(J\)-pole
would require at least three active living heads, as the
\(H,G\) residues vanish and there is no raw \(\eta\).
Such a hidden group exceeds the one spare. Therefore
\(m\ge1\): if \(S\) has degree one the numerator is constant;
if it has degree two, a quadratic \(L\) would require at
least three zero orders even allowing the one exceptional
\(\gamma\)-pole.

The divided mask \(b(\Phi(c)-wL(C))\) is supported at the
\(R\)-roots and terminal, and is exact through \(5+m\)
by degree eleven and \(bw\mathcal P_7=0\). Canonical
Lobatto requires every proper \(R\)-root to be effective.
Each such label takes the spare unless it is a charged
living nonzero root of \(P\): away from that root the
mandatory single active head fits by \(LG=\Phi F\).
But a charged living root \(\gamma\in R\) would have
\(H_\gamma\ne0,G_\gamma=0\) (all living heads zero and
no raw \(\eta\)-read there), impossible since
\(\Phi(\gamma)\ne0\). Thus \(m=1\) and its effective
label \(c\) costs the spare physical living slot.
In particular there is no anchored raw sixth spill or
unused anchored raw root charge. This also excludes the
alternative where the charged living root and a different
head-zero site would be used for \(m=2\).

### Exact four-read comparison

Delete the true later raw pole and project past the three
invariant raw \(U\)-pivots chronologically, as in the
published ordinary-pool equality proof. The retained
comparison has actual relations
\[
 B_{\rm cmp}(\epsilon Q(c))=\epsilon J_0[Q](c)+wL_Q(c),
 \quad \deg Q\le4,\ \deg L_Q\le1,\qquad
 B_{\rm cmp}w=wL_w(c).
\]
These are true primitive/profile transports, not RK order of
the comparison. All living seeds are one. Any charged
anchored raw root has a single retained physical read and
nonzero retained \(\eta\)-weight. Its scalar seed
\(\epsilon_\gamma\) is either zero or one: cutting \(U\)
amounts to subtracting an actual \(u\in U\) from the seed
one, and both \(u,u^2\) kill the same localized raw weight
(by \(U\subset F_4,\ hE_9\), and the true \(\sigma\) tests).
Thus that weight times \(\epsilon_\gamma\) and
\(\epsilon_\gamma^2\) are both the original raw pool.
The same true product shows that gauge changes of scalar
head moments \(h(w),h(w^2)\) cancel on this raw clock.
A zero seed can occur here only if \(c=\gamma\) and the
spare living mask site shares that charged raw label;
otherwise the mandatory recorded raw pool is nonzero.

First take all seeds nonzero, hence one. If \(c\) has
no charged read at all, the first four post-origin
labels are distinct nonzero (there is no extra zero slot);
the existing four-clock/Radau exclusion, including two
consecutive head-zero rows, applies. Otherwise the sole
duplicate is \(c\): a mandatory fitted living read at
\(c\), or the charged raw read if \(c=\gamma\), plus the
spare effective living mask stage. It has nonzero head
contrast: off \(\gamma\) the mandatory fitted head is
nonzero; at \(\gamma\) the two-head pool mean/square
forces the mandatory normalized raw head to be
\(\Phi(c)/L(c)\ne0\), and a living \(P\)-root head is zero.
Here \(L(c)\ne0\) by the nonzero \(H_c\) residue, and the
raw gauge moments are exact as just noted.
The [exact paired chronology](MISSING-PROPER-CLOCK.md)
and the previous forced-pair proof then give \(a,b,c,c\)
with \(a+b=c,\ ab=c^2/5\).
A head-zero third Radau followed by an earlier repeat is
excluded by the same paired primitive; a repeat at that
Radau label makes both two-primitive affine fits vanish
there and is also impossible. Thus the first three
are regular. This uses nonzero contrast, not a literal
stage identity for the two repeated positions.

Normalize time by \(c\), so \(A=a/c,B=b/c\),
\(A+B=1,\ AB=1/5\). The actual Hermite formula (A)
in [the proper-clock proof](MISSING-PROPER-CLOCK.md) gives heads proportional to
\(p_*(A),p_*(B),1/5\) at the first three reads, where
\(p_*(X)=X^2(X-1)(2X-1)\): at golden \(r=B/A\),
\(w_c/w_a=5(r-1)\) and \(5(r-1)p_*(A)=1/5\).
Their rational \(\Phi/L\) fit requires that the affine
values of \((X D_5(cX)/(X-1))/w(X)\) at \(A,B,1\)
interpolate. At \(A,B\) this is the contained comparison
identity (also on a charged raw with unit seed); at the
first \(1\) it follows from the nonzero-pool residue.
Its explicit affine interpolation condition is
\[
   25\sum_{j=0}^5 (D_5)_j c^j(A^{j+2}+B^{j+2})=cD_5'(c).
\]
Use \(A^n+B^n=(A^{n-1}+B^{n-1})-(A^{n-2}+B^{n-2})/5\).
The difference is \(-3/5\) times
\(528c^5-220c^4-1000c^3+1000c^2-300c+25\).
At the five simple \(D_5\) roots modulo 113
\(7,21,57,93,107\) this polynomial has values
\(20,89,31,89,20\), product \(9\ne0\).
The characteristic-zero roots are integral and distinct
there, so the affine condition is impossible.

If the retained raw \(q\) at \(c=\gamma\) has seed zero,
it must occur among the first four: otherwise those are
distinct nonzero, excluded. If also \(w_q=0\), the first
five scalar test degrees imply its comparison row is zero,
by interpolation on the distinct nonzero-seeded preceding
labels. Every genuine \(E_6\) advance then reads zero,
and rooted products do too: scalar reads have seed zero,
nonraw pure marks are in \(w\mathcal P_2\), and true anchored
raw products belong to \(U\) since there is no raw spill.
This contradicts protected onto (retained read
functionals correct only earlier pivots).

If \(\epsilon_q=0,\ w_q\ne0\), a true polynomial \(Q\)
vanishing at all its previously seeded donors satisfies
\(L_Q(c_q)=0\). Before/between the first two ordinary
regular labels \(a,b\), use \(Q=X(X-a),X^2(X-a)\);
immediately after them use
\(Q=X(X-a)(X-b),X^2(X-a)(X-b)\).
In each case the two affine head errors' values at \(a,b\)
have nonzero cross product by the earlier two-primitive
test, yet they must share their root at \(q\). If \(q\)
is fourth after an exact third Radau row, use the same
two Radau inputs from the published equality exit:
the errors corrected by \(L_w\) have common root at \(q\),
but the factor \(4X-3\) makes their values at
\(a,b\) independent. Finally if \(q\) is fourth after
three regular rows, the two genuine fourth-regular
test polynomials make both affine errors vanish at
its clock (scalar seed zero), hence the common-root
determinant gives the golden third label as \(c_q\).
This is the living third regular at \(c=\gamma\),
impossible since \(P(\gamma)=0\) forces living head zero.
All cases are excluded.

**Mixed support.** Count \(\eta\)-active physical slots, not \(h\)-active slots. The two sets of clock pools agree for \(1,w,w^2\) by the actual local \(\sigma\) identities. The same-clock insertion at the latest raw support preserves the cited comparison profiles; the clock-local pairings against \(u,u^2,uw\) pass the exact raw seed and terminal model through the chronological \(U\)-projection. The residue excluding an effective mask at the charged living root uses pooled \(\eta\), not a raw-discrepancy gauge, so it does not require wholly raw support.

## Rank-two scored thirteen-pool terminal-escape closure

**Claim.** There is no real ordinary order-12 strict width-19
aligned earlier-localized tableau in the genuine
\((f_5,f_6)=(5,7)\), invariant-third, rank-two, living-fifth
one-escape chart with **thirteen ordinary \(h\)-pools**, a
scored literal origin and true \(\tau\notin V\).
Use the published rank debit, protected prefix and genuine
raw latest pole; both wholly raw and mixed localizer support
are allowed. The contained-terminal theorem is separate.
This does not exclude rank-two with twelve pools or change
the unrestricted real ERK12 stage bound.

Write \(T=XD_5,\ \tau=T(c)-e_{19}/(42b_{19})\),
\(V=U+w\mathcal P_2(C)\), \(Bw=P(C)\eta\),
\(\eta=h-\rho\sigma\), \(U\subset F_4=U+\mathbb Rw\),
\(\dim U=3\). Scoring means \(P(0)=0,\eta_1\ne0,H_0\ne0\)
and no anchored raw \(\eta\)-read at zero. There is at most
one other root \(\gamma\) of \(P\), and one physical spare
over the published rank debit. Work in the genuine strict
chronological comparison (delete the late pole; project
along \(U\)). Its scalar primitive and head-advance formulas
are exact at their grades, not an order assertion for a
smaller tableau. Use the first-four localization and affine tests from the preceding scored rank-two analysis; the exact primitive formulas needed here are given below.

### No raw sixth spill: grade-seven dependence closes the commutator

The first four post-origin reads are the golden repeat
\(a,b,c,c\), \(a+b=c,\ ab=c^2/5\), with two distinct
repeat heads. Indeed distinct labels and an early
numerical zero are excluded by the actual
four-regular/Radau affine tests. A same-head repeat gives
the same projected row by interpolation on earlier donors,
and then identical genuine \(E_6\) reads (the projected
rooted raw products are in \(U\)); protected onto excludes
it. A retained zero-seed raw earlier than the fifth read
is excluded by the same affine-root tests: head zero
would give a zero comparison row/read; nonzero head
before the fourth makes two independent affine errors
share a root, while at the fourth the common-root
determinant identifies its clock with the preceding
regular living third at the nonzero root of \(P\),
impossible. Thus when the raw seed matters it is nonzero
and the standard diagonal comparison normalizes it to one.

Now normalize clock and matrix by the physical repeated
\(c\); the repeat is at 1. In this paragraph \(T(X)=X D_5(cX)\);
all profiles are scaled compatibly. Put
\[
 K=X^2-X+1/5,\quad J=X^2(X-1)^2,\quad
 p_*=X^2(X-1)(2X-1),\quad v=(C-I)(p_*(C)-w).
\]
Use head scale \(w=p_*\) on \(a,b\), and denote the fifth,
sixth, seventh post-origin labels \(d,f,g\), respectively.
The true quartic primitive \(J(2X-1)/10\) gives
\(w_d=p_*(d)\). The three genuine grade-five inputs
\[
 D_i=(JX^i)'(C)+10(C-I)w\,\alpha_i,\qquad
 (\alpha_0,\alpha_1,\alpha_2)=(1,1/2,1/5)
\]
vanish through the repeat. Their actual grade-six errors
are \(wQ_i+\lambda_i\tau\), with \(Q_i\) quadratic.
The two unequal repeat heads give \(Q_i(1)=0\) and
\(T(1)\lambda_i=0\). If \(T(1)\ne0\), then
\(\lambda=0\), and the fifth read either has zero head at
\(1/2\), where \(J\ne0\), or supplies the fourth nonzero-head
label. In the latter case \(Q_1-XQ_0,\ Q_2-XQ_1\) have
four roots whereas the true scalar input \(D_1-D_0/2\)
forces \(Q_1-Q_0/2=(X-1)/2\); contradiction. Hence the
physical \(c\) is a proper Lobatto root, and \(T\) has
simple roots at 0 and 1 in the normalized variable.

Let \(M_i\) interpolate \(X^i/(2X-1)\) affinely at \(a,b\)
and \(M_T\) interpolate \(T/[p_*(X)(X-1)]\) there.
Write \(B_*\) for the comparison matrix and
\(\Gamma=(-20,-10,-5)\). Indeed
\(X^i-(2X-1)M_i=\Gamma_i K\).
The true sixth profiles give, off the literal terminal,
\[
 B_*D_i=\Gamma_i JK+M_i v
  -\lambda_i\big[T-p_*(X)(X-1)M_T+M_Tv\big].
\]
At \(d\) the three left sides and \(v\) vanish, and
\(J(d)K(d)\ne0\); therefore \(\lambda_i=\Gamma_i/\beta\)
for one **nonzero** \(\beta\). This is a verified nonzero
real denominator, not a generic specialization. Define
\[
 W=T-p_*(X)(X-1)M_T-\beta JK .
\]
Put \(q=D_1-D_0/2=(J(X-1/2))'\).
The two combinations eliminating \(\lambda\) are genuine
also at the terminal. They give \(B_*q=v/2\) and the
actual \(B_*(Cq+B_*q)=C B_*q\): for the latter use
\(D_2-D_0/4=(C+\frac12I)q+B_*q\) and
\(B_*(D_2-D_0/4)=(C+\frac12I)B_*q\).
At \(f\) the true commutator implies
\((f-d)q(d)(B_*)_{f,d}=0\); hence this tap is zero,
\(w_f=p_*(f)\), and all three \(D_i\)-advances still vanish.
Thus \(W\) has the six distinct roots \(0,a,b,1,d,f\).
It is nonzero by \(W'(0)=T'(0)\ne0\) and has degree at
most six.

Now use **one exact grade-seven dimension debit**.
The four independent rows \(h\mathcal P_2(C)+\mathbb R\sigma\)
kill \(E_7\) by the true \(hE_9,\sigma E_8\) tests;
they are independent by the many ordinary \(h\)-labels
and the genuine accessory. Deleting \(p\) is injective
on \(E_7\), since \(\sigma_p\ne0,\sigma E_7=0\).
Quotienting the three \(U\)-directions gives dimension
at most twelve. It contains seven-degree scalar
polynomials (eight directions), \(w\mathcal P_3(C)\)
(four), and the literal terminal axis. Hence there is a
nontrivial relation
\[
 R_7(c)=w S_3(c)+\delta e_{19}.
\]
Neither \(R_7\) nor \(S_3\) can vanish identically (many
nonzero living heads at distinct nonterminal clocks).
The origin and the unequal-head repeated read give
\(R_7(0)=0,\ R_7(c)=S_3(c)=0\) in physical units.
Test the relation with \(b(1-X)Q\), \(Q\in\mathcal P_3\),
using the physical clock: terminal killed, \(bw\mathcal P_7=0\)
from the true weighted fit, ordinary degree at most eleven.
Thus \(R_7/X\) is in \(\operatorname{span}(D_4,D_5,XD_5)\)
by the Jacobi orthogonality. As \(c\) is a \(D_5\) root
and \(D_4\) is coprime, \(R_7\) has zero \(D_4\) component.
Return to normalized units:
\(R_7=R_1 T\), \(S_3=(X-1)L\), with \(R_1\) a nonzero affine
and \(L\) of degree at most two.

At \(a,b,d,f\) the actual \(w=p_*\), so
\[
 U_7=R_1 T-p_*(X)(X-1)L
\]
has roots \(0,a,b,1,d,f\). It is of degree at most seven;
therefore \(U_7=B_1 W\) for affine \(B_1\), including the
zero possibility. **Modulo \(J=X^2(X-1)^2\)**,
\(U_7\equiv R_1T\) and \(W\equiv T\). Since \(T\) has simple
roots at 0 and 1, \(X(X-1)\mid R_1-B_1\), forcing
\(B_1=R_1\). Consequently
\[
 (2X-1)L=R_1((2X-1)M_T+\beta K).
\]
Since \(K(1/2)=-1/20\) and \(\beta\ne0\), the nonzero
\(R_1\) is a nonzero multiple of \(2X-1\).
Rescale \(L\) by the same scalar and write
\(L_*=(2X-1)M_T+\beta K\). The actual dependence thus gives
\(L_*v=-(2X-1)W\) on every nonterminal read.

Finally \(D_1-D_2=-3v\); subtract their genuine advances,
using \(\kappa=\lambda_1-\lambda_2=-5/\beta\), to obtain
\(3B_*v=\kappa W+(\kappa M_T-(2X-1))v\) off terminal.
Multiplying by \(2X-1\) and substituting the dependence gives
\[
                  3(2C-I)B_*v=C(C-I)v ,
\]
since \(5K-(2X-1)^2=X(X-1)\).
At the seventh new nonzero label \(g\ne1\), \(B_*v\)
is zero by strictness because \(v\) vanishes through the
sixth read. Hence \(v_g=0\). Thus \(B_*q_g=0\), while the
first true commutator gives the additional row equation
\[
 (g-d)q(d)(B_*)_{g,d}+(g-f)q(f)(B_*)_{g,f}=0 .
\]
These two equations force both taps zero because
\(q(d)q(f)(d-f)\ne0\); all earlier \(q\)-inputs and previous
\(B_*q\)-reads vanish. All three \(D\)-advances are then
zero at \(g\), so the displayed sixth profile gives
\(W(g)=0\), impossible after six distinct roots. This
closes the no-spill branch entirely.

### Genuine anchored raw sixth spill: the same commutator, shorter exit

The actual anchored raw kernel of \(W\) is clock invariant
(the restricted \(\sigma,\eta\) rows are localized), and
its quotient over \(U\) is a line. Choose its true raw
sixth pure \(g_*\) supported at the quotient clock \(\chi\).
The terminal pure can be written
\(\tau=u+wS(C)+g_*\), \(u\in U,\ \deg S\le2\)
(absorb the nonzero coefficient into \(g_*\)).
Its terminal read gives \(b_{19}=1/42\).
For the pooled rational \(F,G,J_h\) of \(h,hw,hw^2\),
\[
 SG=TF,\qquad SJ_h-TG=\frac{\Delta}{z-\chi}.
\]
These are actual residues: all marks of \(u,uw\) are
killed using invariant \(U\subset F_4\), and the first
\(g_*\) term vanishes by localization and \(h g_*=0\).
In the second, the \(\rho\sigma\) part of \(h g_* w\)
also vanishes: multiply the actual contained-marker
read \(g_*=\tau-u-wS\) by the local \(\sigma w\)
and use \(\sigma(w,w^2,uw)=0\). Thus a nonzero defect
needs \(\chi=\gamma\), the nonzero anchored root of
\(P\). The literal origin is anchored out of \(g_*\).

Indeed \(\Delta=0\) is impossible. The raw spill spends
the one spare in the pool debit, so any anchored raw
\(\eta\)-root is charged and all other mandatory labels
have only the charged sites. Also \(S(0)\ne0\) from the
zero score pole and absence of a zero \(G\)-residue.
With both exact rational identities, divide by
\(R_0=\gcd(T,S)\). Every proper \(R_0\)-root must be
effective for the paid divided Lobatto mask through
\(5+\deg R_0\), as in the contained-terminal proof.
A mandatory sole active fits at a nonroot label,
a charged raw root has no living read, and a charged
living root with \(H_\gamma\ne0,G_\gamma=0\) cannot be an
\(R_0\)-root. Thus \(R_0=1\). Every root of \(S\) then
has no \(J_h\)-pole: no living fit is possible there
from \(wS=T\), and a charged anchored root there
would violate \(SG=TF\) at its nonzero \(H\)-pole.
So the numerator of \(F\) needs \(2\deg S\) zeros,
exceeding its \(13-15+2\deg S\) bound.
This proves \(\Delta\ne0\).

Hence there is a charged anchored nonzero root
\(\gamma=\chi\), \(H_\gamma\ne0\), no nonliteral living
\(\gamma\) read, and eleven distinct generic living
head sites. After the actual pole cut and invariant
\(U\)-comparison the two retained anchored raw rows are both at \(\gamma\): all
at \(\gamma\): all other anchored raw fibres are
fully in \(U\). Write their seed/head pairs
\((\epsilon_i,w_i)\) and retained \(\eta\)-weights \(k_i\).
Testing actual \(1,w\) and their gauge products on
this fibre gives
\[
 \sum k_i\epsilon_i=\sum k_i\epsilon_i^2=H_\gamma,\qquad
 \sum k_i w_i=\sum k_i\epsilon_i w_i=G_\gamma,\qquad
 \sum k_i w_i^2=J_{h,\gamma}.
\]
This uses the true localized \(U,U^2,wU\) products
with \(U,w\subset E_4\), not assumed smaller-tableau
order. The projected spill is \(g_i=T(\gamma)\epsilon_i-
S(\gamma)w_i\), with \(\sum k_i g_i=0\).
Its nonzero read implies the two columns \(\epsilon,w\)
are independent, since \(k\epsilon=H_\gamma\ne0\).
If a \(k_i\) vanished, \(kg=0\) would also give
\(\sum k_i w_i g_i=0\); but this is the nonzero
defect up to sign, by \(T(\gamma)G_\gamma-
S(\gamma)J_{h,\gamma}\).
Consequently both \(k_i\ne0\), and the two neutral
equations for \(k_i(\epsilon_i-1)\) now force
\(\epsilon_i=1\) individually. The heads are distinct.

Thus the same true first-four repeat proof gives
\(a,b,\gamma,\gamma\) golden, with \(d,f\) the next
distinct living regular reads. Normalize \(\gamma\) to 1.
The \(D_i\) calculation above now has true pure error
\(wQ_i+\lambda_i g_*\) instead of \(wQ_i+\lambda_i\tau\).
At the repeat \(g_i=T(\gamma)-S(\gamma)w_i\).
If \(T(\gamma)\ne0\), \(w,g_*\) are independent there,
so \(Q_i(1)=\lambda_i=0\); the same fifth-read
contradiction as above applies. If \(T(\gamma)=0\),
\(S(\gamma)\ne0\) since \(g_*\ne0\).
At \(a,b\) write
\(Q_i=(X-1)M_i+\kappa_i K\); the repeat ties
\(\lambda_i\) to \(\kappa_i\) by one common linear
factor. At \(d\), \(w_d=p_*(d)\ne0\) and zero
advance give \(\kappa_i=\Gamma_i J(d)/p_*(d)\).
The combinations \(D_1-D_0/2\) and \(D_2-D_0/4\)
therefore eliminate both \(\kappa\) and \(\lambda\).
The exact same actual commutator follows;
at \(f\) the \(d\)-tap vanishes, \(w_f=p_*(f)\ne0\),
and the three \(D_i\)-advances are zero. Re-evaluating
the same \(\kappa_i\) at \(f\) forces
\[
                \frac{J(d)}{p_*(d)}
                  =\frac{J(f)}{p_*(f)}.
\]
This is equality of the injective Möbius ratio
\((X-1)/(2X-1)\) at distinct \(d,f\), contradiction.
This closes the true raw spill as well as the no-spill case.

## Rank-two scored twelve pools: contained terminal and two genuine masks

**Claim.** The real ordinary ERK12 width-19 aligned
earlier-localized genuine \((f_5,f_6)=(5,7)\), invariant-third
living-fifth rank-two chart with \(N=12\), a scored literal
origin, and actual \(\tau\in V\) is impossible. Mixed or wholly
raw support of the genuine localizer is allowed, latest pole
raw as before. The escaping-terminal case and unscored \(N=12\)
are not covered. No global bound follows here.

Use the established weighted fit \(Bw=P(C)\eta\),
\(\eta=h-\rho\sigma\), \(V=U+w\mathcal P_2(C)\),
\(U\subset F_4=U+\mathbb Rw\), \(\tau=T(c)-e_{19}/(42b_{19})\).
Scoring gives \(H_0\ne0,\ P(0)=0\), no anchored raw
\(\eta\)-read at zero; there is at most one other root \(\gamma\).
The ordinary pool debit leaves exactly two physical spare slots,
with one extra charge for a genuine anchored raw sixth spill,
and one for an unused anchored raw root. Use the actual
protected prefix and comparison from the scored-thirteen
terminal-contained proof; no part of its \(N=13\) contradiction
is used below.

### The two masks follow from the same paid rational identity

Write \(\tau=u+wS(C)\), \(u\in U,\ S\in\mathcal P_2\).
For the pooled rational \(F,G,J\) of \(h,hw,hw^2\), the
same actual \(SG=TF,\ SJ=TG\) hold: products of any
clock restriction of \(u\), and that restriction times \(w\),
kill \(h\) by \(U\)-invariance and the genuine fourth grades.
Pooled \(\eta\)-moments are identical by \(\sigma(1,w,w^2)=0\)
and locality. The orders at infinity are at least \(11,7,3\).
Moreover \(G\) has no zero pole (all living zero heads are
zero and no anchored raw \(\eta\)-read there), while \(F\)
does. Thus \(S(0)\ne0\).

Set \(R=\gcd(T,S)\), \(L=S/R,\ \Phi=T/R\).
From \(LG=\Phi F,\ L^2J=\Phi^2F\), the numerator bound is
\(12-15+2\deg S\). Hence \(\deg S=2\) and the numerator
has degree at most one. If \(L\) is nonconstant, it has a
single simple root \(\alpha\), and requires a simple pole of
\(J\) there: otherwise a double-zero of \(F\) is impossible;
a multiple root would require three zero orders even with
a simple pole. At this root \(F\) vanishes, so \(H_\alpha=0\)
and \(G_\alpha=0\).

Off the nonzero root \(\gamma\), such a \(J\)-pole needs
three actual active living heads (zero total/mean square
only possibly fails with at least three), more than the
two spare slots. At \(\gamma\) all living heads are zero.
With no raw spill only one anchored raw comparison read
can contribute. Its actual raw \(G,J\) are \(k w_q,k w_q^2\)
after the true \(U\) gauge (use the genuine \(wU,U^2\)
products localized to that fibre), so \(G_\gamma=0\) implies
\(J_\gamma=0\). With a raw spill, a hidden \(J\)-pole at
\(\gamma\) requires an independent anchored raw \(\eta\)-read
at that zero-total pool: the spill and unused raw root
consume both spares. But then \(L\) linear, \(R\) linear;
its proper root is required to be effective by the divided
mask, which is impossible without a spare. Such a root
cannot be furnished by a single generic fitted pool;
an extra charged living nonzero root of \(P\) would have
\(G=0,H\ne0\) at that root, impossible by \(LG=\Phi F\).
Thus \(L\) is constant and \(R\) has two distinct proper
Lobatto roots.

The quadratic divisor mask is now the true quartic
ordinary mask \(b(\Phi-Lw)\), paid through seven.
Canonical Lobatto requires both proper roots of \(R\)
and the terminal to be effective. Each proper root needs
one physical spare: with a nonzero ordinary pool, its
mandatory single head would fit by the two moment relations;
with a charged living root, the same \(G=0,H\ne0\) veto
applies. Thus both spares are clean living slots at the two
proper labels, and there is no raw sixth spill or unused
raw root charge. At a root off \(\gamma\), this spare has
head zero: at most two active living heads in a nonzero
pool must both fit \(Lw=\Phi\), and a zero pool with one
site cannot be active. At \(\gamma\) its head zero is
automatic. With no other spare, each proper label has
one such physical mask read; other mandatory rows
have zero ordinary mask.

### First-four lemma with two nominal head-zero positions

The true pole insertion is chronological (the deleted pole
is later than its retained predictors), transports \(E_8\),
and has \(h_*\) equal to the actual retained \(\eta\).
The subsequent chronological \(U\)-projection discards
only raw coordinates; the physical living seeds remain one.
Consequently weighted scalar quadrature/mask values on
living sites are **unchanged**, even with mixed \(\sigma\).
The grade-five output error in the comparison is \(wL(C)\)
with \(L\) affine, since \(AU\subset F_5\); its use below
does not require any masked living stage to have a literal
\(E_6\) axis.

On a first-four prefix with **distinct nonzero clocks and
unit seeds**, all surviving true degree-four primitive and
head-advance relations are exactly those in the published
four-regular count. An exact head-zero stage needs two
different preceding nonzero seeded donors, by the
signed square test on its \([0,t]\) primitive, so at most
the third and fourth reads can be head zero, even if
the width inventory allowed more. With three regular
reads the fourth-regular factor excludes a distinct
fourth, also if its head is zero (the two affine
identities are still equalities and need no division
at that site). If the third is exact head-zero Radau,
normalize its clock to 1. The two paid primitives on
the first two distinct read labels exclude a distinct
fourth regular head by the published ratio test.
If the fourth also has head zero, the same
\(Q_1=X(X-1)(X-1/2)\) is proportional to the head on
all preceding donors, so its true advance at that read
is zero; its exact primitive is \(t^2(t-1)^2/4\ne0\).
Thus four distinct nonzero seeded reads are impossible.
When applying this lemma before a zero-seeded raw \(q\),
no earlier repeated clock can consume two of the first
three slots: a differing-head repeat needs two previous
nonzero donor labels by the paid pair test, while a
same-head repeat gives identical comparison rows by
interpolation and identical \(E_6\) profiles under
no spill, violating protected onto.

### One actual forward quartic read

In the genuine chronological comparison, write its scalar
seed \(\epsilon\) and strict matrix \(B_*\). The true
grade-four input \(\delta=\epsilon\Phi(c)-Lw\) has actual
advance \(\epsilon J_0[\Phi](c)+wL_*(c)\), \(L_*\) affine.
Its only possible raw read is at the retained charged root
\(\gamma\), if present. If \(\gamma\) is not common, the
contained actual scalar equation yields \(\delta_\gamma=0\)
by \(S(\gamma)\ne0\) after comparing. If \(\gamma\) is
common and its seed is one, the actual signed two-head
mean/square test gives \(\delta_\gamma=0\): that pool has
at most the one charged raw and its one clean living
mask read. As in the scored-thirteen proof, an actual
root seed with nonzero retained weight has
\(\epsilon_\gamma^2=\epsilon_\gamma\) by the localized
products of the true gauge in \(U\).

The only extra case is a common charged raw \(q\) with
\(\epsilon_q=0\), necessarily \(w_q\ne0\) by
\(L G_\gamma=\Phi(\gamma) H_\gamma\ne0\).
It cannot be among the first four post-origin comparison
reads: the actual zero-seed common affine-root tests
before/between the first two regulars, immediately after
them, and after a third exact Radau are exactly as in the
scored-thirteen proof. After three regular reads the
fourth common-root determinant would identify its clock
with the golden third regular living label; its numerical
clock \(\gamma\) is a root of \(P\), impossible for that
living head. A repeat before the fourth is itself
impossible by the two-donor paired primitive test for an
unlike head, or by same-head comparison-row equality and
protected onto (no anchored raw spill).
Nothing in these tests assumes only one effective common
clock; the other added physical site is merely an exact
head-zero receiver, which cannot precede two regulars.

Since \(q\) follows the first four, those reads cannot
all have distinct nonzero labels (ordinary four-read/Radau
exclusion, including two exact head-zero receivers).
A repeat must therefore use one of the clean mask sites.
In particular the first proper clean mask lies before
\(q\). In every case the genuine strict advance at the
first proper clean site \(t\) has no preceding supported
input (terminal is later; any sole raw residue also later).
As \(w_t=0,\epsilon_t=1\), the true grade-five identity
there gives \(J_0[\Phi](t)=0\). After normalizing the
quartic monic, all its roots are integral above five,
being zero or proper \(D_5\)-roots. Five times this
primitive reduces to the nonzero residue \(t^5\).
This contradiction uses neither a fitted cubic nor a
separate two-spare placement catalogue. No repo edits.

## Rank-two scored twelve pools: terminal escape

The two exclusions below cover both possibilities for the actual raw
sixth-grade contribution in the scored rank-two twelve-pool chart.
Together with the [contained-terminal argument](#rank-two-scored-twelve-pools-contained-terminal-and-two-genuine-masks),
they exclude all scored rank-two twelve-pool cases under the stated
localization and alignment hypotheses. They do not exclude unscored
twelve-pool cases or close the unrestricted real ERK12 stage interval.

### Scored N12: terminal escape without a raw sixth spill

**Claim.** In the real strict ordinary ERK12 width-19 aligned
earlier-localized genuine \((f_5,f_6)=(5,7)\), rank-two
invariant-third living-fifth chart, suppose \(N=12\), the
literal origin is scored, \(\tau\notin V\), and there is no
anchored raw sixth spill. This is impossible. Mixed or
wholly raw support of the genuine latest raw pole is
allowed. The following companion argument treats the true raw sixth spill. This does not exclude unscored \(N=12\) or
change the unrestricted ERK12 stage interval.

#### The golden first four are forced, not an ingress hypothesis

Use the published ordinary-pool debit and protected original
first thirteen \(E_6\) reads. Scoring is \(P(0)=0,\ H_0\ne0,\
\eta_1\ne0\), no anchored raw \(\eta\)-read at zero. After
the genuine late pole cut and invariant \(U\)-projection
there is at most one retained anchored raw, at the sole
nonzero root \(\gamma\) of \(P\). All living scalar seeds
are one. If a retained raw scalar seed is nonzero, normalize
it to one by diagonal conjugation of the true comparison;
in fact the true localized \(U,U^2\) tests make this seed
zero or one. The actual comparison \(B\) obeys
\[
 B(\epsilon Q(c))=\epsilon J_0[Q](c)+wL_Q(C),\quad
 \deg Q\le4,\quad B w=w L_w(C),
\]
with each \(L\) affine. For \(Q\) of degree at most five the
true grade-six error is in \(w\mathcal P_2+\mathbb R\tau\)
after projection. Thus same-clock reads with equal
\((\epsilon,w)\) have equal scalar advances through degree
five and equal head advances. These are actual profile
relations, not RK order for the comparison.

An unlike repeat requires at least two earlier distinct
nonzero seeded donor labels other than the repeated one:
pair the true primitives by eliminating their head term,
then test \(X(X-t)\) times the squared hull of at most
one other label. The projected actual \(E_6\) space is
\(\epsilon\mathcal P_6+w\mathcal P_2+\mathbb R\tau'\),
where \(\tau'=\epsilon T-\kappa e_N\). Thus at one
nonterminal clock all reads are determined by
\((\epsilon,w)\): equality gives duplicate \(E_6\) reads,
and \((0,0)\) gives a zero read. Both violate protected
onto in this prefix. In particular a repeat cannot
occur within the first three post-origin positions.
A living numerical-zero read is head zero by scoring
and duplicates the literal origin. A zero-seeded raw
with zero head directly gives a zero \(E_6\) read.

It remains to rule out a zero-seeded **nonzero-head** raw
\(q\) among the first four. It is the sole retained anchored
raw, at \(\gamma\ne0\). An earlier exact head-zero nonzero
read requires two distinct seeded nonzero donor labels by
the fixed-sign hull test; \(q\) itself supplies no scalar
donor. The first two regular seeded reads \(a,b\) are
distinct, and cannot be at \(\gamma\) because living heads
there vanish. There is no early repeat or numerical-zero
alias by the preceding tests (a prior zero-seed head is
separated from the other donors by the \(Bw\)-equation).
For \(q\) before or between \(a,b\), use
\(Q=X(X-a),X^2(X-a)\); for \(q\) immediately after \(a,b\),
use \(Q=X(X-a)(X-b),X^2(X-a)(X-b)\).
They vanish on every actual seeded predecessor where
needed, forcing the two \(L_Q\) to share the root \(c_q\).
Their read values at \(a,b\) are \(-J_0[Q]/w\). In
\(a=1\) units the two scalar primitive cross products are
\(-b^2(b-1)^2/24\) and \(-b^3(b-1)^3/120\), both nonzero.

If \(q\) is fourth after an exact third head-zero Radau
read, normalize that third read to 1. The published two
Radau polynomials have primitives \((4X-3)V_0/20,V_0/4\)
with \(V_0=X^2(X-1)^2\), and inputs zero and proportional
to \(w\) on the genuine preceding reads. Their affine
errors (subtract the same multiple of \(L_w\) for the
second) would both vanish at the zero seed \(q\), but
their values on the first two regular reads are linearly
independent by the factor \(4X-3\).
If \(q\) is fourth after three regulars, the actual
fourth-regular inputs in MISSING-PROPER-CLOCK.md give
the same two common-root equations with zero scalar
seed. The common-root determinant in the published
paired calculation gives the golden third clock as
\(c_q=\gamma\). That third stage would then be a living
nonzero head at a root of \(P\), impossible.
Hence the first four are nonzero unit seeded.

Four distinct such clocks are impossible by the genuine
four-regular/Radau calculation: with three regular
reads the fourth-regular eliminated factor also applies
to a zero fourth head. With exact third Radau, the two
affine ratios exclude a distinct fourth regular; a
fourth zero head would force the nonzero primitive
\(X^2(X-1)^2/4\) to vanish. If that third Radau read is
instead followed by a repeat, a repeat of either early
donor would give a zero paired primitive of
\(X(X-a)(X-b)(X-1)\) at \(a\) or \(b\).
Its remainder modulo \(X^2-6X/5+3/10\) is
\((456X-369)/50000\), relatively prime. A repeat of the
Radau label with nonzero contrasting head forces the
two Radau affine errors to have common root 1 (both
primitives vanish there), again impossible; a same-head
repeat was excluded by profile equality. Thus the first
three are regular and the fourth actually repeats.
The published common-root calculation now gives
\(a,b,c,c\), \(a+b=c,\ ab=c^2/5\), with unlike heads.
No extra placement hypothesis has been used.

Use the [thirteen-pool terminal-escape calculation](#rank-two-scored-thirteen-pool-terminal-escape-closure)
for the exact sixth- and seventh-grade identities. Those
identities use the actual early heads and profile rows, not
\(N=13\) once this prefix is available. Normalize by
physical \(c\), so \(c\) becomes 1 and the terminal numerical
clock is \(1/c\). In these units let
\[
 K=X^2-X+1/5,\quad J=X^2(X-1)^2,\quad p_*=X^2(X-1)(2X-1),
 \quad T=XD_5(cX).
\]
All model columns at a retained raw with seed \(\epsilon\)
carry that scalar factor. Put \(v=(C-I)(\epsilon p_*(C)-w)\)
and \(q=\epsilon(J(X-1/2))'(C)\). At an earliest
same-head duplicate with nonzero equal seeds, two rows
agree on scalar advances through degree five and on
\(Bw\): the actual sixth pure errors are
\(w\mathcal P_2+\mathbb R\tau\), with the same numerical
read at the duplicate. Interpolation detects up to six
distinct donor labels, and \(Bw\) separates the one previous
unlike pair. The rows are equal, so their genuine E6
advances/products agree (raw products project to \(U\)),
contradicting protected onto. A third same-clock
nonterminal read at the unlike repeat is itself impossible
by the rank-two \((\epsilon,w)\) fibre of actual E6.
The same interpolation forbids an early zero-seed/head-zero
read with all prior seeds nonzero and at most six distinct
donor clocks: its comparison row and projected \(E_6\)
read would be zero. These counts cover positions 5–7 before
the second spare is used.

At the fifth position the true quartic primitive still
gives \(Bq=v/2\), hence \(v=0\) there by prefix support.
An old label other than 1 with unit seed would therefore
have the same head (zero at numerical origin), forbidden
above; the label 1 would be the triple. A zero seed with
nonzero head would have to be clock 1, since \(v=0\);
its only possible raw label is a root of \(P\), inconsistent
with the living first regular read of that clock (a raw
charged root elsewhere is the sole retained anchored raw).
Thus the fifth clock \(d\) is fresh nonzero and its seed
can be normalized to one, with \(w_d=p_*(d)\).
The three genuine \(D_i=(JX^i)' +10(C-I)w\alpha_i\)
profiles and fifth-read argument now give \(D_5(c)=0\)
for the physical repeat, the actual global commutator
\(B(Cq+Bq)=CBq\), and the nonterminal relation
\[
 3Bv=\kappa\epsilon W+
       (\kappa M_T-(2X-1))v,\qquad
 W=T-p_*(X)(X-1)M_T-\beta JK,\quad
 \kappa=-5/\beta,\ \beta\ne0.
\]
Here \(M_T\) is the actual affine interpolant of
\(T/[p_*(X)(X-1)]\) at \(a,b\). The signs match the
\(D_1-D_2=-3v\) difference. The same scalar formula
\(Bq=v/2\) holds on every retained row.

If the sixth read is not at \(d\), its \(d\)-tap vanishes:
the exact commutator at that row gives
\((f-d)q(d)B_{f,d}=0\). Hence \(v_f=0\).
As at the fifth, an old clock contradicts the same-head
or triple test, and a zero-seed nonzero head would force
clock 1. Thus it would be a fresh unit-seeded read \(f\).
All three \(D_i\)-advances at \(f\) are zero, so the genuine
sextic \(W\) has six distinct roots \(0,a,b,1,d,f\).

The exact grade-seven model relation then gives the same
mod-\(J\) computation as in the thirteen-pool proof, with
scalar seeds retained:
\(3(2C-I)Bv=C(C-I)v\) off terminal. The seventh read has
\(Bv=0\) by strictness. An old label gives \(v=0\) and the
same-head or triple contradiction (numerical zero has
head zero by \(P(0)=0\) on living rows); a zero-seed head
can only be zero or at clock 1 and is excluded as above.
At a fresh nonzero unit-seeded label \(g\), \(v_g=0\)
and the first commutator together force both taps from
\(d,f\) to vanish, so \(W(g)=0\), impossible. Thus the
sixth read **must** repeat \(d\), and its
\((\epsilon_f,w_f)\) is independent of \((1,p_*(d))\).

#### The second repeat is physically at unit

At the repeated sixth read \(Bv=0\) by strictness and
\(v_f\ne0\), while \(W(d)=0\). The actual displayed
relation gives \(M_T(d)=-\beta(2d-1)/5\), hence
\[
                   T(d)=\frac{\beta}{5}J(d)d(d-1)\ne0 .
\]
The unique genuine grade-seven relation is
\(\epsilon R_1 T=w S_3+\alpha e_N\) with affine
\(R_1\ne0\). Both unlike repeats force
\(S_3=(X-1)(X-d)L_1,\ R_1(d)T(d)=0\);
so \(R_1\) is a nonzero multiple of \(X-d\).
Evaluating at \(a,b\) identifies the affine \(L_1\) as
the same multiple of \(M_T\). Thus the actual pure
\[
                         z=\tau-w(C-I)M_T(C)
\]
is supported just on the second repeat and literal
terminal, and its first \(d\)-read is
\(\beta J(d)K(d)\ne0\). This statement follows by
dividing the actual relation off the repeated clocks;
it does not use a hypothetical global head fit.

If \(d\) is distinct from the terminal numerical clock,
its **whole retained fibre** consists of the indicated
two reads. Of the fifteen retained positions, thirteen
are nonendpoint. Each of the eleven nonzero pools other
than \(H_0\) must have a nonendpoint retained carrier:
the terminal \(\eta\)-read is zero, the literal origin
has clock zero, and true \(U\)-gauging preserves local
\(\eta\epsilon\)-moments. The two distinct repeated
nonendpoint labels each spend at least one additional
slot beyond those eleven carriers (a repeat with no
carrier would spend two). Thus all thirteen slots
are charged and no later \(d\)-peer exists. This count
also covers repeats containing a raw stage which
does not itself carry the pool. Now the two genuine
moments \(b z=b C z=0\) make the terminal read zero
and kill the ordinary \(d\)-pool. If both
\(d\)-reads are living, \(b(w\odot z)=0\) (grades \(4+6\))
and their unequal heads make both zero. If one is raw,
\(b z=0\) kills the sole living \(d\)-read and \(z\)
becomes an anchored raw pure in \(U\), again giving
zero projected read, impossible. Thus \(d=1/c\).

#### The numerical-unit repeat fails an exact five-label scalar calculation

The preceding moment argument excludes \(d\) distinct from
the terminal numerical unit; it does **not** require both
unit repeat stages to be living in the residual (the first
could be a charged raw at the unit). The algebra below uses
only the established unit seed of the first read \(d\).

At \(d=1/c\), the physical \(T(d)=dD_5(1)=d\).
Since \(T(d)=\beta J(d)d(d-1)/5\), we obtain
\[
   M_T(d)d^2(d-1)^3+2d-1=0 .
\]
Here \(c\) is a proper physical \(D_5\) root, so \(0<c<1\),
\(d\ne0,1\), and the divisions in forming this condition
are legitimate. At the normalized golden clocks \(a,b\),
\(J=1/25\) and \((2X-1)^2=1/5\). Thus the actual affine
interpolant \(M_T=M_0(c)+XM_1(c)\) is precisely
\[
  125\,X(2X-1)D_5(cX)\pmod{X^2-X+1/5}.
\]
Clearing \(c\) in the necessary equation gives
\[
 F(c)=(1-c)^3\,[M_1(c)+cM_0(c)]+c^5(2-c)=0.
\]
This fails at every proper Lobatto root. The exact
split-prime replay works using only the quadratic remainder:

```python
from math import prod
p = 113
D = (-1, 20, -120, 300, -330, 132)
def ev(f, x):
    v = 0
    for a in reversed(f):
        v = (x*v+a) % p
    return v
def rem_pair(c):
    # X^2 = X - 1/5; multiply D(cX) by X - 2/5.
    inv5 = pow(5, -1, p)
    u, v = 1, 0
    a, b = 0, 0
    for j, dj in enumerate(D):
        s = dj*pow(c, j, p)
        a += s*(-2*inv5*u - inv5*v)
        b += s*(u + v - 2*inv5*v)
        u, v = -inv5*v % p, (u+v) % p
    return 125*a % p, 125*b % p
roots = [x for x in range(p) if not ev(D, x)]
assert roots == [7, 21, 57, 93, 107]
values = []
for c in roots:
    m0, m1 = rem_pair(c)
    values.append(((1-c)**3*(m1+c*m0) + c**5*(2-c)) % p)
assert values == [29, 29, 86, 7, 65] and prod(values) % p == 18
```

The degree-five leading coefficient is a unit at 113 and
all five residues are simple, so a real algebraic proper
root would reduce to one of these. This closes the scored
\(N=12\) terminal-escape case **without** raw sixth spill.

### Scored twelve pools: the genuine raw-spill terminal-escape exit

**Claim.** In the real ordinary ERK12 width-19 aligned,
earlier-localized genuine \((f_5,f_6)=(5,7)\), rank-two
invariant-third living-fifth chart, assume **scored \(N=12\)**,
\(\tau\notin V\), and a genuine anchored raw sixth spill.
Then the chart is impossible, for mixed or wholly raw
support of the genuine latest raw localizer. This is the
raw-spill extension of
the preceding no-spill section,
not a claim about unscored \(N=12\), nor a global ERK12
stage bound.

Use the published rank debit, actual protected prefix and
genuine two-head comparison of
the [thirteen-pool terminal-escape calculation](#rank-two-scored-thirteen-pool-terminal-escape-closure).
In particular \(U\subset F_4\), \(\dim U=3\),
\(V=U+w\mathcal P_2(C)\), \(Bw=P(C)\eta\),
\(\eta=h-\rho\sigma,\ P(0)=0,\ H_0\ne0\),
and no anchored raw \(\eta\)-read at zero.
There is at most one nonzero root \(\gamma\) of \(P\).
Two slots remain over the rank debit. The actual anchored
raw \(E_6\)-kernel is clock-invariant since its test rows
are localized \(\sigma,\eta\). Choose the quotient line
over \(U\) as a genuine anchored raw pure \(g_*\) localized
at one clock, scaled to write
\(\tau=T(c)-e_{19}/(42b_{19})=u+wS(C)+g_*\),
\(T=XD_5,\deg S\le2,\ u\in U\).
In particular \(b_{19}=1/42\).

#### The charged fibre and the only viable prefix

Pooled rational transforms of \(h,hw,hw^2\) satisfy the
same actual raw-spill residue calculation as at \(N=13\):
\(SG=TF,\ SJ_h-TG=\Delta/(z-\gamma)\) if the defect
\(\Delta\ne0\), otherwise the second difference is zero.
Indeed \(g_*\) is localized and h-neutral; for the second
residue the \(\sigma\)-part vanishes by testing its actual
\(T-wS-u\) model times \(w\) with \(\sigma\). Thus a nonzero
defect forces \(g_*\) at the charged anchored \(\eta\)-root
\(\gamma\). This calculation is unchanged for mixed support.
Also \(S(0)\ne0\) by the scored pole \(H_0\ne0,G_0=0\).

If \(\Delta=0\), \(\deg S=2\), the numerator of \(F\) has
degree at most one, and \(R=\gcd(T,S)\) is nonconstant by
the rational zero-order count. Each proper \(R\)-root
needs an effective divided-mask site; a charged living
\(\gamma\) cannot supply one (\(H_\gamma\ne0,G_\gamma=0\)).
The raw spill uses a spare, so only \(m=\deg R=1\)
could fit. But the single root of \(S/R\) then needs a
hidden \(J_h\)-pole to save the second zero of \(F\).
Off \(\gamma\) this takes three living active stages;
at \(\gamma\) it needs a nonzero anchored \(\eta\)-row in a
zero-total pool, an unused raw root consuming the last
spare. Both contradict the effective mask.
Hence \(\Delta\ne0\) and the spill is at \(\gamma\).

If \(H_\gamma=0\) that unused raw root and the raw spill
consume both spares. In the true pole/U comparison only
two anchored raws remain, both at \(\gamma\); all other
post-origin preterminal reads are distinct nonzero
generic living heads. Denote the raw seeds, heads,
projected \(\eta\)-weights by \(\epsilon_i,w_i,k_i\).
The same true gauge products \(U,U^2,wU\) give
\(\sum k_i\epsilon_i=\sum k_i\epsilon_i^2=H_\gamma\),
\(\sum k_i w_i=\sum k_i\epsilon_i w_i=G_\gamma\),
\(\sum k_i w_i^2=J_{h,\gamma}\).
The compared spill reads
\(g_i=T(\gamma)\epsilon_i-S(\gamma)w_i\) with \(kg=0\).
Both \(k_i\) are nonzero: their \(w_i g_i\) pairing
is the nonzero defect up to sign. If \(\epsilon\ne0\)
and \(w\) is proportional to \(\epsilon\), that pairing
is proportional to \(\sum k_i\epsilon_i^2=0\), impossible.
Otherwise independence of \(\epsilon,w\) forces both
\(\epsilon_i=1\) as at thirteen pools. If \(\epsilon=0\)
instead, the nonzero defect forces \(S(\gamma)\ne0\),
\(G_\gamma=0\) and both heads nonzero. The earliest such
zero-seed row cannot be among the first four: same true
affine-root tests (both zero seeds supply no scalar
donors), and at fourth the golden common root would be a
living regular at \(\gamma\), where there is none. Thus
four distinct living regulars are impossible. With both
unit seeds the first four give the golden raw repeat at
\(\gamma\), and the next two are fresh, so the exact same
fifth/sixth raw-spill contradiction at thirteen pools
closes \(H_\gamma=0\).

Therefore \(H_\gamma\ne0\). The genuine spill has used
one spare, leaving only one other physical slot beyond
the debit; do not yet assume there is no living read
at \(\gamma\). The numerator bound from the two residue
identities is
\(\deg\operatorname{num} F\le12-\min(15-2\deg S,13-\deg S)\).
Write \(R=\gcd(T,S)\). If \(R=1\), a zero of \(S\) at
\(\gamma\) would violate \(SG=TF\) at the nonzero
\(H_\gamma\) pole since \(T(\gamma)\ne0\). Outside
\(\gamma\), each root of \(S\) has no \(G\)-pole:
\(wS=T\) at every living read except the literal
terminal, whose \(w\) is zero, and the retained raw
\(\eta\) vanishes at other such clocks. Thus each
multiplicity gives the same order of \(F\)-zero. This
exceeds the numerator bound: at degree two it is at
most one, at degree one at most zero, and degree zero
is impossible. So \(R\ne1\), and \(\gamma\notin R^{-1}(0)\)
since simultaneous \(T(\gamma)=S(\gamma)=0\) would kill
both compared raw spill reads. The actual divided mask
\(T/R-w(S/R)\) has weighted support only at the literal
endpoints and proper \(R\)-roots. Its exact moments
through \(5+\deg R\) require a living spare at each
proper root. Therefore \(R=X-c\), and the last spare
is at the proper root \(c\ne\gamma\). In particular
there is no living nonterminal read at \(\gamma\)
and the entire \(H_\gamma\) is now on its raw fibre.

There are exactly two retained anchored raws, both
at \(\gamma\). Both weights \(k_i\ne0\) by the same
nonzero \(k(wg_*)\) test. Since \(k\epsilon=H_\gamma\ne0\)
and \(kg_*=0\) with \(g_*\ne0\), \(\epsilon,w\) are
independent; from the same two localized gauge
identities both seeds are one and the raw heads unlike.

All retained seeds are now one, and the only possible
nonterminal repeats are the two raw \(\gamma\)'s and two
living reads at \(c\). A living repeat with equal head
would be an immediate forbidden \(E_6\) duplicate (the
only extra pure \(g_*\) is raw). The exact affine/Radau
prefix forces the first four into the golden pattern at
one of the two repeated labels. If that is \(\gamma\),
the same raw argument as at \(N=13\) forces \(T(\gamma)=0\)
and then a fresh sixth is impossible by the two Möbius
reads. A sixth repeating the fifth \(d\), with contrasting
head, is also impossible: in scaled variables the true
\(3Bv=5(J-\omega w)K-(2X-1)v\) there has \(Bv=0\),
\(w_d=p_*(d)\), \(\omega=J(d)/p_*(d)=(d-1)/(2d-1)\).
Its coefficient of \(v\) is
\(5\omega K(d)/(d-1)-(2d-1)=d(d-1)/(2d-1)\ne0\).
A sixth repeating any earlier different label has zero
fifth tap by the commutator, hence the same head there,
impossible. The fifth itself was fresh by the true
quartic primitive (an earlier repeat would have the same
head or a third read at \(\gamma\)). Thus the golden first
four are the two actual **living** \(c\)-reads.

#### Raw repeat in positions five and six

Normalize by \(c\), so the living repeat is at 1.
Keep \(K=X^2-X+1/5\), \(J=X^2(X-1)^2\),
\(p_*=X^2(X-1)(2X-1)\), \(q=(J(X-1/2))'\),
\(v=(C-I)(p_*(C)-w)\), and the three actual \(D_i\)
of the thirteen-pool proof, with
\(\Gamma=(-20,-10,-5)\).
For the true grade-six error \(wQ_i+\lambda_i g_*\),
\(Q_i(1)=0\) at the unlike living repeat. Let \(M_i\)
interpolate \(X^i/(2X-1)\) at \(a,b\), and \(M_g\)
interpolate \(g_*/[p_*(X)(X-1)]\) there. Off terminal,
\[
 BD_i=\Gamma_i JK+M_i v-\lambda_i[g_*-w(X-1)M_g].
\]
The fifth read \(d\) is fresh (the quartic primitive would
give the same head at any earlier label except the
already used triple). It has \(w_d=p_*(d)\). Its three
zero advances give \(\lambda_i=\Gamma_i/\beta\) with
\(\beta\ne0\), so the same two true cancellations earn
\(Bq=v/2,\ B(Cq+Bq)=CBq\).

If one raw \(\gamma\) already occurs at \(a\) or \(b\),
the fifth cannot be its unlike repeat because the same
quartic would give the same head. Thus the fifth is
living and \(g_*=0\) there. The sixth cannot be the
repeat of the earlier raw, either: the commutator gives
zero fifth tap at a fresh label different from \(d\),
hence the same head at that raw clock. Both \(d,f\)
would therefore be living fresh, with \(w=p_*\) and
three zero advances. They are roots of
\((2X-1)M_g+\beta K\), which already vanishes at the
other, living \(a\)-or-\(b\) first label. It is quadratic
and nonzero at \(1/2\), contradiction.

Hence \(a,b\) are living, \(M_g=0\). The fifth must be
raw (otherwise its zero advances with \(v_d=g_d=0\)
contradict \(\Gamma J(d)K(d)\ne0\)).
The sixth must repeat that raw: any fresh living sixth
has zero fifth tap and \(v_f=g_f=0\), the same contradiction.
Put their common normalized clock \(d=\gamma/c\).
The first spill read \(g_d\ne0\) since both raw weights
are nonzero, \(kg=0\), and the projected spill is nonzero.
Here \(\beta=g_d/[J(d)K(d)]\), \(\kappa=-5/\beta\).
The genuine \(D_1-D_2=-3v\) gives
\[
             3Bv=5JK-(2C-I)v+\kappa g_* .
\]
At the second raw \(f\), \(Bv_f=0\), \(v_f\ne0\),
and \(g_f=g_d+S(d)v_f/(d-1)\).
Thus \(\kappa S(d)=(d-1)(2d-1)\). Since \(S(d)\ne0\),
all denominators below are nonzero, and
\[
 T(d)=-\frac{dJ(d)S(d)}{2d-1}\ne0,\qquad
 g_d=-\frac{5 S(d)J(d)K(d)}{(d-1)(2d-1)} .
\]
As \(R=X-1\) in normalized units, set \(L=S/(X-1)\);
the living read has \(T=w(X-1)L\), and \(L\) is the
affine golden interpolant determined by \(a,b\).
In particular \(L(d)\ne0\).

#### One grade-seven transport calculation

In the comparison \(E_6=\mathcal P_6(c)+w\mathcal P_2(C)+
\mathbb R e_N\) has rank eleven, since \(\tau\notin V\).
Its clock-mark closure has dimension at least twelve:
otherwise the eleven-dimensional space would be
clock-invariant; its invariant hull has at least fourteen
directions (ten distinct generic living labels, origin,
two independent raw heads at \(\gamma\), literal terminal,
with the terminal axis independent even if its clock
matches a previous label). The actual \(E_7\) cap after
raw-pole and \(U\) projection is twelve, from the four
true annihilators \(h\mathcal P_2+\mathbb R\sigma\).
Thus
\[
                      E_7=\mathcal P_7+w\mathcal P_3+\mathbb R e_N
\]
in the comparison. Both the true \(Bg_*\) (the \(AU\)
correction to its transport is in \(F_5\)) and its
terminal component lie in this measured model.

Write \(Bg_*=R_7+w S_3+\alpha e_N\).
At the origin \(R_7(0)=0\); testing the true pure column
with \(b(1-X)\mathcal P_3\) in **physical units** gives
\(R_7/X\in\operatorname{span}(D_4,D_5,XD_5)\), by ordinary
degree eleven and \(bw\mathcal P_7=0\).
Both different living heads at the proper repeat have
\(Bg_*=0\), so \(R_7\) and \(S_3\) vanish there.
Coprime \(D_4,D_5\) at that root now gives in normalized units
\[
                    R_7=R_1 T,\qquad S_3=(X-1)M_2
\]
with degrees one and two for the multipliers (upper
bounds). The two earlier living zeros \(a,b\) give
\(R_1L+M_2=\mu K\).
At first raw \(d\), the read is zero. At second raw \(f\)
the read is \(B_{f,d}g_d\), where
\(B_{f,d}q(d)=v_f/2=(d-1)(w_d-w_f)/2\).
Subtracting these two same-clock model reads and then
using the first one gives
\[
 M_2(d)=-g_d/(2q(d)),\qquad
 \mu=-\frac{g_d^2}{2 q(d)K(d)T(d)}
      =\frac{5L(d)}{2(2d-1)}.
\]

Let \(t\) be the very next (living) new clock. Only the
two raw reads can contribute to \(Bq,Bv,Bg_*\) from
their nonzero prefix values. Using \(Bq=v/2\) and the
true commutator gives
\((t-d)v_t=B_{t,f}v_f=(Bv)_t\).
Hence the genuine \(3Bv\) identity yields
\[
                      (5t-3d-1)v_t=5 J(t)K(t)\ne0 .
\]
On one hand the exact grade-seven model gives
\((Bg_*)_t=\mu(t-1)w_t K(t)
=\mu[J(t)(2t-1)-v_t]K(t)\).
On the other hand the two raw taps and
\(g_f=g_d+L(d)v_f\) give
\[
 (Bg_*)_t=\frac{g_d}{2q(d)}v_t+L(d)(Bv)_t
   =-\frac{S(d)d}{2(2d-1)}v_t+
     \frac{L(d)}{3}[5J(t)K(t)-(2t-1)v_t].
\]
Equate, multiply by \(6(2d-1)/L(d)\), and substitute
\(5JK=(5t-3d-1)v_t\). Since \(v_t\ne0\), the necessary
scalar equation becomes the following hand-checkable
polynomial identity at its purported zero:
\[
\begin{aligned}
 0={}&-3d(d-1)-2(2d-1)(2t-1)+15K(t)\\
    &+[\,2(2d-1)-3(2t-1)\,](5t-3d-1)\\
 ={}&[15t^2-(8d+11)t-3d^2+7d+1]\\
    &+[-30t^2+(38d+11)t-12d^2-7d-1]
   =-15(t-d)^2 .
\end{aligned}
\]
But \(t\ne d\). This closes the raw spill while retaining
the actual two genuine extra-direction transports; no fit
to unknown tableau parameters or new large replay is used.

## Rank-two unscored twelve pools: the one-spare exit

In the same real ordinary order-12 width-19 aligned,
earlier-localized invariant-third living-fifth chart, with
genuine \((f_5,f_6)=(5,7)\), a raw latest nonunit pole,
genuine \(\sigma\in L_3\), and the protected original
first thirteen reads,
\(N=12\) is impossible also for an **unscored** origin
(\(I_0=0\)). Mixed and wholly raw localizer support are both
allowed. This does not change the unrestricted ERK12 interval.

### The one-spare census and genuine first four

Use the [ordinary-pool debit](#an-ordinary-h-pool-rank-debit-with-its-two-head-equality-exit)
and the same true chronological pole cut and invariant-\(U\)
comparison as in the scored proofs. Each of the twelve
ordinary pools needs one of the thirteen retained nonendpoint
sites at its clock. For \(H_0\ne0\), absence of such a site
would leave only the literal origin, no active anchored raw
at zero, and \(\eta_1P(0)=0,\eta_1\ne0\), i.e. a scored origin.
This is a site charge, not a nonzero individual
\(\eta\epsilon\) requirement at that zero. The actual anchored
raw kernel is clock-local and pure: its only possible nonzero
raw scalar model would be \(L_6\), nonzero at literal origin.
After cutting \(U\) there is one retained anchored raw per
active \(P\)-root and one extra for a true spill. The extra
cannot replace a mandatory carrier at a raw-inactive clock
(a nonzero pool there needs a living carrier), so it spends
the sole spare. An unused active raw root also costs a spare.

The initial comparison formulas are the actual
\(B_*(\epsilon Q)=\epsilon J_0Q+wL_Q\), \(\deg Q\le4\),
and \(B_*w=wL_w\), with affine errors. Extend the
[scored first-four gate](#the-golden-first-four-are-forced-not-an-ingress-hypothesis)
by treating a post-origin numerical zero and a zero seed
alike on inputs \(Q(0)=0\): both are scalar-silent.
A silent nonzero head before/between the first two regulars,
or immediately after them, gives the same two common affine
roots from \(X(X-a),X^2(X-a)\) or
\(X(X-a)(X-b),X^2(X-a)(X-b)\). Other silent donors do not
enter these scalar tests. The primitive determinants are
nonzero as in the scored proof. The first two nonsilent
regulars occur in the protected prefix (at least nine
nonsilent generic living labels). A head-zero nonsilent row
requires two prior distinct regular labels. An unlike repeat
before the fourth fails the paired primitive of
\(X(X-t)\) times the squared hull of at most one other donor.
After a third Radau row the same two affine primitive tests
reject a fourth silent nonzero head. After three regulars,
[MISSING-PROPER-CLOCK (B)–(D)](MISSING-PROPER-CLOCK.md#the-fourth-regular-row-is-impossible)
rejects numerical zero by \(L_b(0)\ne0\), and a nonzero-clock
zero seed would identify its \(P\)-root with the preceding
third regular clock. In each application below an earlier
unit-seeded nonzero head at that raw label would have to be
living, impossible at a \(P\)-root. With the head/read guards
below, the remaining actual four-regular/Radau tests of the
scored gate give \((a,b,c,c)\), \(a+b=c,\ ab=c^2/5\), with
unlike heads and the same golden first two head fit.

### The actual degree-six marker and the two spill cases

Write \(T=XD_5\). When the terminal is contained set
\(\tau=u+wS\), \(\deg S\le2\); when it escapes with a true
raw spill write \(\tau=u+wS+g_*\). The actual residue
calculation of the [scored raw proof](#scored-twelve-pools-the-genuine-raw-spill-terminal-escape-exit)
gives \(SG=TF\) and \(SJ_h-TG=\Delta/(z-\gamma)\) (or zero).
Here \(F,G,J_h\) are the genuine ordinary simple-pole
transforms of \(h,hw,hw^2\), with orders \(11,7,3\) at
infinity. A nonzero defect is at an active raw \(P\)-root.
The local \(\sigma\) discrepancy cancels by the actual
\(T-wS-u\) model times \(w\), with the literal terminal
contribution zero. In this degree-six calculation both
rational differences decay; no degree-seven assertion of
this kind is used.

For \(R=\gcd(T,S)\), \(\Phi=T/R,\ L=S/R\), the true
ordinary mask \(b(\Phi-wL)\) is supported at \(R\)-roots
and literal terminal. A proper \(R\)-root \(r\) is effective:
test with \((1-X)[R/(X-r)][D_5/(X-r)]\) and get the
positive integral \(\int X(1-X)[D_5/(X-r)]^2\). This is
paid by degree eleven and \(bw\mathcal P_7=0\). It spends a
spare: a sole charged living read already fits by \(LG=\Phi F\)
at that root, and a sole raw cannot provide ordinary mass.

If \(\Delta=0\), the numerator bound from \(S^2J_h=T^2F\)
is \(12-15+2\deg S\); hence \(\deg S=2\) and the numerator
has degree at most one. A hidden \(J_h\)-pole with \(H=G=0\)
would take three active living heads off \(P=0\); at a
\(P\)-root it takes two raws since living heads are zero and
one raw has \(kw=0\Rightarrow kw^2=0\). That would use both
the spill and the unused-root debit. No such pole is possible,
so a remaining \(L\)-root would require a double \(F\)-zero.
Thus \(S\mid T\) and \(S\propto X(X-c)\), with \(c\) proper.
This mask spends the spare and excludes a spill. A nonliteral
zero, if present, is the sole required zero carrier and has
nonzero head by \(LG_0=\Phi(0)H_0\ne0\). Any nonzero-clock
zero-seeded raw is the sole charged raw at \(c\) (original
\(k\epsilon=k\epsilon^2=H\) at a sole pool forces unit seed
otherwise); its head is nonzero by the same divided residue.
An equal-seed/head normal repeat at \(c\) would have identical
comparison rows: the scalar reads through degree four and
\(B_*w\) separate the preceding donor labels, including the
optional nonliteral zero donor with nonzero head. True
\(E_6\) advances then agree (\(AU\) contributes \(w\mathcal P_1\)),
as do rooted products through grade six, whose anchored raw
corrections all lie in \(U\) without spill. This verifies the
gate even without the escape-case \(E_6\) model.

The golden repeat is at \(c\); the unit-seeded first two
heads must both fit \(\Phi=D_5/(X-c)\) with the same constant
\(L\), also for a raw off the mask by the actual marker.
In repeat units they are proportional to
\(p_*=X^2(X-1)(2X-1)\). Modulo \(K=X^2-X+1/5\), the
remainders of \(D_5(cX)\) and \((X-1)p_*\) must be
proportional. The latter remainder is \((2X-1)/25\);
their determinant has numerator
\(-2(c-1)(66c^4-165c^3+135c^2-45c+5)\).
At the simple \(D_5\)-roots \(7,21,57,93,107\bmod113\)
this gives \(32,53,28,44,17\), all nonzero. Thus the
contained and zero-defect cases fail.

If the raw defect is nonzero, the one spare is the spill and
\(H_\gamma\ne0\). The numerator bound is
\(12-\min(15-2\deg S,13-\deg S)\) by
\(S^2J_h-T^2F=\Delta S/(z-\gamma)\).
No proper common root can spend another spare, and \(\gamma\)
is not common (the actual quotient read \(T\epsilon-Sw\)
would vanish). If \(R=1\), a root of \(S\) cannot be \(\gamma\)
by \(H_\gamma\ne0\); outside \(\gamma\) it has no \(G\)-pole
as there is no living fit there except the head-zero terminal,
and any active raw would give a nonzero \(H\)-pole contradicting
\(SG=TF\) (an unused one cannot be afforded). The full
multiplicities would have to be zeros of \(F\), exceeding the
one/zero numerator bounds for degrees two/one; degree zero
is impossible. Thus \(R=X,\ \gamma\ne0\).
The whole \(\gamma\)-pool is on the two retained raws.
Both weights are nonzero by \(kg_*=0,\ k(wg_*)\ne0\).
The columns \(\epsilon,w\) are independent by
\(k\epsilon=H_\gamma\ne0\) and the nonzero neutral spill;
the same original gauge equations force both seeds one and
unlike heads. Other nonzero-clock raws are sole at their roots.

For terminal escape, with or without spill, the measured
\(E_6=\epsilon\mathcal P_6+w\mathcal P_2+\mathbb R e_{19}\)
gives the duplicate, silent zero-head, and seed guards of the
gate directly (a numerical-zero head-zero read is proportional
to literal origin). The one spare is used at its golden repeat;
the fifth clock \(d\) is fresh unit seeded and nonzero from
\(B_*q=v/2\), and the actual \(D_i\) formulas at the first five reads earn
the genuine \(q\)-commutator, and the sixth \(d\)-tap is zero,
so its clock \(f\ne d\) is also fresh, nonzero and unit seeded.
The \(D_i\) calculation is the corresponding part of the
[thirteen-pool proof](#rank-two-scored-thirteen-pool-terminal-escape-closure).
Indeed \(v=0\) in both reads, which rejects numerical zero
or zero seed via the actual \(E_6\) model. With raw spill
the golden repeat is at \(\gamma\); the same fifth \(D_i\)
test forces \(T(\gamma)=0\), and the two fresh exact
advances of its raw consumer equate \(J(d)/p_*(d)=J(f)/p_*(f)\).
Here both spill reads are zero and neither \(p_*\) can be zero
since \(J\ne0\). The ratio \((X-1)/(2X-1)\) is injective,
contradiction; living status of \(d,f\) is not required,
only genuine unit seeds and zero spill reads.

### No spill: the actual seventh numerical zero

Use the restored [thirteen-pool six-root calculation](#rank-two-scored-thirteen-pool-terminal-escape-closure)
with these exact first six hypotheses. In repeat units let
\(J=X^2(X-1)^2,\ T=XD_5(cX)\),
\(q=\epsilon[J(X-1/2)]'\), and \(v=(C-I)(\epsilon p_*-w)\);
\(c\) is the physical repeat. It gives \(D_5(c)=0\),
\(W=T-JL_*\) with the six distinct roots \(0,a,b,1,d,f\),
and the actual comparison identities
\[
 (2X-1)\epsilon T=w(X-1)L_*+\alpha e_{19},\qquad
 3(2C-I)B_*v=C(C-I)v,\qquad
 L_*v=-(2X-1)\epsilon W
\]
where the latter two are nonterminal reads. For a nonzero
seventh clock the restored \(q,v\) argument applies unchanged:
\(v=0\) and \(B_*q=0\), both \(d,f\) taps vanish, and \(W\)
would have a seventh root. A seventh numerical zero instead
has \(v_t=w_t\ne0\), so \(L_*(0)=0\).

Write \(L_*=XL_1\). The known true \(E_6\) combination
\[
 z=\epsilon(2X-1)D_5(cX)-w(X-1)L_1-\alpha e_{19}/x_N,
 \qquad x_N=1/c ,
\]
is supported on numerical zero **on the comparison** and has
literal-origin read one, by dividing the true relation at
nonzero reads only. Its three terms are a degree-six scalar,
a degree-two head mark and the actual \(E_6\) terminal axis,
not a new grade-lowering assumption. The pole and \(U\) cuts
are clock-local and anchored; on a physical lift any unseen
coordinates are raw and do not affect \(b\)-moments. Thus
\(bC_{\rm phys}z=0\). With the axis model \(42b_{19}XD_5\)
and \(\int xD_5=\int x^2D_5=1/42\), this fixes
\(42b_{19}\alpha/x_N=2/c-1\). The genuine scalar model of
\(z\) is therefore \(\Theta(X)=(cX-1)D_5(cX)\) in repeat
units, and that of \(B_*z\) is \(I_\Theta=\int_0^X\Theta\).
The \(AU\) correction is in \(F_5\), hence pure.

Set \(Q_h=1+5(X-1)K\) and
\(P_0=X-\int Q_h=X-3X^2+10X^3/3-5X^4/4\).
On the first seven receivers \(B_*z\) is exactly the retained
origin tap: no preceding extra zero has appeared. After
subtracting \(w(L_0-L_h)\), the difference of the actual
affine errors for \(\epsilon,\epsilon Q_h\), call the read
\(Y\). At \(a,b,1,1,d,f\) it is \(P_0\) since \(Q_h\) is
one at all tapped nonzero donors (the fifth tap into \(f\)
is zero). At seventh zero, set \(A_y=q(y)B_{t,y}\) for
\(y=d,f\). The true \(q,v\) commutator gives
\(A_d+A_f=w_t/2,\ dA_d+fA_f=0\). Thus
\[
 Y_t=A_d/d+A_f/f=w_t(d+f)/(2df)=w_t(10c-3).
\]
The last equality compares the first two coefficients of
\(W=mX(X-1)K(X)(X-d)(X-f)\) with \(T\):
\(L_*(0)=0\) gives \(m df=5\) and
\(m(6df+d+f)/5=20c\).

The projected \(E_7\) equals
\(\epsilon\mathcal P_7+w\mathcal P_3+\mathbb R e_{19}\).
Indeed \(E_6+CE_6\) grows from eleven, or else the clock
hull with at least twelve nonzero-pool seed labels would
already lie in \(E_6\); the true \(E_7\) cap is twelve.
Write \(Y=\epsilon R_7+wS_3+\delta e_{19}\).
Pairing \(Y-I_\Theta\) with \(b(1-C_{\rm phys})\mathcal P_3\)
is paid through degree eleven, kills the terminal and head
terms, and gives
\[
 R_7=I_\Theta+A XD_4(cX)+(B_0+C_0X)T
\]
by Jacobi orthogonality and origin read zero. The unlike
repeat forces \(S_3=(X-1)M_2\) and fixes
\(A=(1/12-I_\Theta(1))/D_4(c)\).
At the six distinct \(W\)-roots the actual readings give
\[
 P_0-I_\Theta-A XD_4(cX)-(B_0+C_0X)T-J(2X-1)M_2=A_1W
\]
for an affine \(A_1\). Put \(R_a=B_0+C_0X+A_1\).
Divisibility by \(J\) after rearranging determines
\(R_a(0)=A\) and
\(R_a(1)=-A[D_4(c)+cD'_4(c)]/[cD'_5(c)]\).
The quotient at zero is \(S_3(0)\) since \(L_*(0)=0\).
Its coefficient of \(X^2\) before division must thus equal
\(10c-3\), the actual \(Y_t/w_t\). This yields
\[
 Z=\tfrac{c}{2}D_4(c)cD'_5(c)
 -(1/12-I_\Theta(1))[(6c+1)cD'_5(c)+D_4(c)+cD'_4(c)]=0 .
\]
Here \(D_4(c)\) and \(cD'_5(c)\) are nonzero. With
\(I_\Theta(1)=c^{-1}\int_0^c (x-1)D_5(x)\,dx\), the
remainder of \(Z\) modulo \(D_5\) is
\(-7(23562c^4-39604c^3+21236c^2-3994c+181)/1936\).
The primitive quartic reads \(20,71,1,10,62\) at
\(7,21,57,93,107\bmod113\), all nonzero. This excludes
the zero seventh read using genuine forward transport,
without a degree-seven rational mask or a grade-ten pairing.
The factors \(132,125,1936\) are units modulo \(113\);
in particular \(D_5\) retains its degree in both prime checks.

Both prime checks can be replayed without symbolic software:

    p = 113
    inv = lambda d: pow(d, -1, p)
    ev = lambda a,x: sum(v*x**i for i,v in enumerate(a)) % p
    diff = lambda a: [i*a[i] for i in range(1,len(a))]
    D = [-1,20,-120,300,-330,132]
    E = [1,-14,56,-84,42]
    I = [1,-21*inv(2),140*inv(3),-105,126,-77,132*inv(7)]
    roots = [c for c in range(p) if ev(D,c) == 0]
    assert roots == [7,21,57,93,107]
    assert [(-2*(c-1)*(66*c**4-165*c**3+135*c**2-45*c+5))%p
            for c in roots] == [32,53,28,44,17]
    def Z(c):
        t = c*ev(diff(D),c)
        return (c*ev(E,c)*t*inv(2)
                -(inv(12)-ev(I,c))*((6*c+1)*t+ev(E,c)+c*ev(diff(E),c)))%p
    assert [Z(c) for c in roots] == [
        -7*inv(1936)*v%p for v in [20,71,1,10,62]]

## Rank-two eleven pools: the escaping and two-proper exits

Keep the real ordinary order-12 width-19 aligned earlier-
localized invariant-third two-head living-fifth chart,
\((f_5,f_6)=(5,7)\), \(F_3\subseteq U,\ BF_5\ne0\), and
protected first thirteen physical reads. Keep the genuine
\(\sigma\in L_3\) (hence \(\sigma E_8=0\)) at its raw nonunit
latest support \(p\), \(h_p\sigma_p\ne0\), as in the original
weighted-head chart. The \(N=11\) exits below cover
both scoring flags and both terminal/spill alternatives.
The census at the end gives the precise whole-chart
consequence, not an unrestricted ERK12 stage bound.

The genuine comparison leaves thirteen nonendpoint reads.
Each nonzero pool except a scored \(H_0\) needs a distinct
one at its own clock: in particular an unscored \(H_0\ne0\)
with no retained nonendpoint zero would have no active
anchored raw zero, forcing scoring. Thus there are at
most three spares scored and two unscored. An unused
active anchored raw root spends one; a genuine raw spill
spends one in addition. This is the same actual rank
census as in the [unscored twelve-pool exit](#rank-two-unscored-twelve-pools-the-one-spare-exit).

### Terminal escape without a raw spill

The true chronological comparison has
\(E_6=\epsilon\mathcal P_6+w\mathcal P_2+\mathbb R e_{19}\).
In the no-spill case the same scalar-silent first-four gate applies (at least
eight nonsilent generic living labels, so the first two
are still protected). Same-clock proportional reads and
zero seed/head are detected by the displayed true \(E_6\).
A nonzero-clock silent raw at an active \(P\)-root is sole
there, so a preceding regular living head at its clock
is impossible. The true gate forces the golden unlike repeat.
The shared quartic primitive \(B_*q=v/2\) gives a fresh
unit-seeded fifth \(d\), and the exact \(D_i\) formulas
give \(D_5(c)=0\) at the physical repeat \(c\) and the
\(q\)-commutator. If the sixth label differs from \(d\),
it is also fresh, nonzero and unit seeded: its \(d\)-tap
vanishes and \(v=0\), rejecting old proportional reads,
numerical zero and zero seed.

**Fresh sixth.** Use the genuine six-root calculation of
the [scored no-spill proof](#rank-two-scored-thirteen-pool-terminal-escape-closure).
At seventh \(B_*v=0\) by strictness. Its actual
\(3(2C-I)B_*v=C(C-I)v\) makes \(v=0\) at any nonzero
label other than the golden repeat. An old such label
would give a proportional \(E_6\) read; the golden label
cannot have a third independent read. A fresh zero seed
would give a zero \(E_6\) read. At a fresh nonzero seeded
label, the same two \(q\) equations make both taps vanish
and yield a seventh root of \(W\). If the seventh numerical
label is zero, its head is nonzero by the literal-origin
guard, and the [actual zero-seventh consumer](#no-spill-the-actual-seventh-numerical-zero)
applies. Its measured \(E_7\) bank still grows from eleven:
an invariant clock hull would have a seed direction at
each of the eleven nonzero pool labels, and at the golden
repeat the localized seed and head are independent on its
two unlike reads. This adds one even if that label was
already counted (two if not). The true rank cap twelve
and the origin-tap proof are otherwise unchanged.

**Repeated sixth.** The same genuine \(D_i\) equation at
the repeated \(d\) read yields \(T(d)=\beta J(d)d(d-1)/5
\ne0\) in repeat units, as in the
[scored twelve-pool proof](#scored-n12-terminal-escape-without-a-raw-sixth-spill).
Its grade-seven dependence lifts to
\(M(C)\mathbf1=w S_3(C)+\alpha e_{19}+u,\ u\in U\),
with \(M=R_1T,\ S_3\) of degree at most three. The unlike
pair forces \(S_3(d)=0,\ R_1(d)T(d)=0\), so \(R_1\)
is proportional to \(X-d\); the other repeat also gives
\(S_3(1)=0\). All roots of \(M\) are simple because
\(T(d)\ne0\).

Work in physical units for the true simple-pole transforms
\(F,G,J_h\) of \(h,hw,hw^2\). The genuine localized lift
gives \(S_3G=MF\) and **only**
\(S_3J_h-MG=k_0\), an arbitrary constant: the first
difference decays, but the second is only bounded. This
uses \(U\) and its true head product, not any grade-ten
\(h\) moment. From \(S_3^2J_h-M^2F=k_0 S_3\) the order of
\(F\) is at least \(\min(17-2s,14-s)\), \(s=\deg S_3\).
Eleven poles force \(s=3\) and a nonzero constant
numerator. A distinct root of \(S_3\) not shared by \(M\)
would give an \(F\)-zero even with a simple \(J_h\)-pole.
If \(S_3\) doubles a simple \(M\)-root, \(S_3G=MF\) then
forces \(H=0,\ G\ne0\) there.

A double root can only be one of the two repeated labels.
That pair has no pool and costs **two** spare sites, while
the other pair costs at least one. Thus this is impossible
unscored and exhausts all three spares scored. If \(S_3\)
has three distinct roots, the two repeats already exhaust
the unscored budget. For a scored origin the third root
is neither zero (simple \(M\), \(H_0\ne0,G_0=0\)) nor
the affine root \(d\) already counted. It is a distinct
proper \(D_5\)-root \(x\), and costs the third spare:
\(S_3\mid M\) in this simple case, so the actual mask
\(b(M/S_3-w)\) is supported on the roots and literal
terminal. Test with \((1-X)[S_3/(X-x)][D_5/(X-x)]\);
the integral is \(R_1(x)\int X(1-X)[D_5/(X-x)]^2\ne0\),
since the affine remainder term is Jacobi-orthogonal.
A sole charged living stage would already fit by residues,
and a sole raw cannot supply the ordinary mask. This is
a different label from both nonterminal repeats.

In all remaining cases the **whole retained nonterminal
\(d\)-fibre** is exactly the two indicated reads, even
if its numerical clock is the unit. The existing
[localization and exact unit exit](#the-second-repeat-is-physically-at-unit)
now applies unchanged: the true pure localized at \(d\)
and literal terminal is excluded by the paid \(b,bC,bw\)
tests away from the unit (or by the anchored raw kernel
when one read is raw); at the unit the pinned five-label
mod-113 calculation uses only the proper \(D_5\)-root and
the first unit-seeded \(d\)-read. This closes the scoped
no-spill escape without setting \(k_0=0\).

### Unscored terminal escape with true raw spill

There are two spares, one of which the spill spends.
Use original \(\tau=u+wS+g,\ T=XD_5,\deg S\le2\),
and the exact degree-six transforms of the
[scored raw-spill proof](#scored-twelve-pools-the-genuine-raw-spill-terminal-escape-exit):
\(SG=TF,\ SJ_h-TG=\Delta/(z-\gamma)\) for nonzero
defect, zero otherwise. The actual correction lies on
one anchored raw clock \(\alpha\), the active root
\(\gamma\) when the defect is nonzero. This uses the
genuine mixed-\(\sigma\) cancellation of that proof.

**Constant numerator and remaining shapes.** From
\(S^2J_h-T^2F=\Delta S/(z-\gamma)\) the order of \(F\)
is at least \(\min(15-2s,13-s)\), \(s=\deg S\).
Its eleven poles force \(s=2\) and a constant nonzero
numerator. The effective proper root debit for the
degree-six divided mask in the
[unscored twelve-pool proof](#the-actual-degree-six-marker-and-the-two-spill-cases)
still holds. If \(\Delta=0\), a residual \(S/\gcd(T,S)\)
root would force an \(F\)-zero even at a simple \(J_h\)-pole.
So \(S\mid T\); two proper roots would cost two additional
spares, hence \(S\propto X(X-c)\) with one proper \(c\).
The spill clock is neither common root, since the actual
nonterminal read \(T\epsilon-Sw\) there is nonzero.

If \(\Delta\ne0\), an unshared \(S\)-root must be simple
at \(\gamma\) with \(H_\gamma=0\) (otherwise the displayed
equation forces an \(F\)-zero). A shared \(\gamma\) is
impossible from the same actual spill read. A double
\(S\)-root at a simple \(T\)-root requires \(H=0,G\ne0\)
by the first residue equation. If proper, it needs at
least two sites in addition to the spill: a sole living
site with \(H=0\) has \(G=0\), and a sole raw cannot give
the effective ordinary mask. The remaining shapes are
\(X(X-\gamma)\) with unused \(\gamma\), \(X^2\) with unused
active raw zero, or \(X(X-c)\) with proper \(c\), up to
nonzero factors. In the double-zero shape, \(H_0=0,G_0\ne0\)
would take two additional living zero sites off \(P=0\)
(\(\eta_1=0\)); at \(P(0)=0\) living heads vanish, so an
unused anchored raw zero spends the second spare.
Consequently \(\gamma\ne0\) in these shapes.

When \(\Delta\ne0\), both retained weights at \(\gamma\)
are nonzero by \(kg=0,k(wg)\ne0\). The \(\epsilon,w\)
columns are independent (charged: \(k\epsilon=H_\gamma\ne0\);
unused: \(S(\gamma)=0,\ g=T(\gamma)\epsilon\) and
\(k(\epsilon w)\ne0=k\epsilon^2\)). The localized gauge
tests make both seeds one. When \(\Delta=0\), there is
only **one** compared \(g\)-slot and its retained weight
is zero. Indeed at an active spill label, both nonzero
weights and independent \(\epsilon,w\) would imply both
seeds one, unlike heads, and \(kg=k(wg)=0\) would give
\(g=0\). Dependence also gives \(g=0\) since the sole
spare at \(c\) precludes an unused active spill root,
so \(H_\alpha\ne0\) there. With one weight zero, the
other \(g\)-read vanishes. At an inactive spill label
the raw rank already gives just one retained spill read.
A nonzero seed on this uncharged raw is normalized by
similarity, not by the signed gauge test.

**Which label repeats.** The actual escape-case \(E_6\)
model verifies the common scalar-silent first-four gate
(with at least eight nonsilent generic living labels).
In the zero-defect case an uncharged, zero-seeded fourth
with nonzero head need not be at a \(P\)-root. Its same
common-root determinant still forces its own clock to
be the golden third: this is an unlike seed/head repeat
at \(\alpha\), with first regular \(g=0\). Other early
zero-seeded raws satisfy the usual sole-active-root guard.
Only \(\alpha\) and a proper common \(c\), if any, can
be nonzero repeats by the census.

If the golden repeat is at \(\alpha\) and \(T(\alpha)\ne0\),
the actual repeat reads of \(w,g\) are independent
(two unit-seeded unlike raws in the nonzero-defect case,
or mandatory \(g=0,w\ne0\) and the uncharged spill in the
zero-defect case). This includes the silent-fourth
exception because its third is regular. The genuine
\(D_i\) zero reads then force all its quadratic-repeat
and spill coefficients zero, which fails at the genuine
fresh fifth just as in the scored raw proof. If
\(T(\alpha)=0\), both repeat members are nonsilent and
\(g=-S(\alpha)w\) there; the genuine raw-repeat Möbius
test fails with a fresh sixth. If sixth repeats fifth
at the only other possible label, its \(3Bv\) equation
instead has nonzero coefficient \(d(d-1)/(2d-1)\) on
\(v_f\), the same scored raw-repeat veto. The fifth
test already rejects \(p_*(d)=0\). This excludes
the two shapes without a proper common \(c\) as well.

Thus the golden repeat is \(c\) with both reads \(g=0\).
The same actual three-\(D_i\) calculation as in the
scored raw proof rules out a \(g\)-read at \(a,b\):
its affine \(M_g\) would make the nonzero-at-half
quadratic vanish at the other regular and the two
fresh fifth/sixth \(g=0\) labels. Fifth/sixth cannot
repeat that early spill label with \(v=0\), and
cannot repeat each other in that chronology. With
\(M_g=0\), fifth must be the spill raw \(d=\alpha\)
and sixth must repeat it, since any fresh \(g=v=0\)
read fails the actual \(\Gamma JK\) profile. Both
seeds are unit; the second can be a living ordinary
carrier when its \(g\)-read is zero. Only the first
is required to be raw.

**One paid transport, without dividing by a head factor.**
Use repeat units \(c=1\) and the scored \(q,v,J,K,p_*\).
The actual prefix gives \(Bq=v/2,\ B(Cq+Bq)=CBq\)
and \(3Bv=5\epsilon JK-(2C-I)v+\kappa g\),
\(\kappa=-5J(d)K(d)/g_d\). Let \(L=S/(X-1)\).
At sixth \(v_f\ne0,\ Bv_f=0\), and
\(g_f-g_d=L(d)v_f\); thus \(\kappa L(d)=2d-1\).
For \(a_0=g_d/(2q(d))\ne0\) this gives
\(T(d)=g_d d(d-1)/(5K(d))\ne0\).

The genuine \(Bg\) is pure of grade seven, in the
measured bank (clock-invariant growth by the unlike
seed/head fibre as above). As in the scored proof the
ordinary Jacobi test and the two zero reads on the
proper golden repeat give
\(Bg=\epsilon R_1T+w(X-1)M_2+\delta e_{19}\).
The two earlier \(g=0\) regulars give
\(R_1L+M_2=\mu K\). At fifth \(Bg=0\), and at sixth its
read is \(B_{fd}g_d\), \(B_{fd}q(d)=v_f/2\). Thus
\(M_2(d)=-a_0\) and \(\mu=-5a_0/[d(d-1)]\ne0\);
in particular \(L(d)=2(2d-1)\mu/5\). No division by
\(L(d)\) or \(2d-1\) has been made.

At the next read \(t\) both repeat/spare charges are
spent; it is fresh relative to the nonzero prefix
labels, but may be numerical zero. The actual \(q\)
commutator gives \(Bv=(t-d)v_t\) there, so
\(5\epsilon_tJK=(5t-3d-1)v_t\). Here \(v_t\ne0\):
if \(t,\epsilon_t\ne0\) this follows from \(JK\ne0\);
at zero the actual origin guard gives \(v_t=w_t\ne0\);
with zero seed, \(v_t=0\) would give a zero read.
The two actual taps give \(Bg=[a_0+L(d)(t-d)]v_t\).
The measured model at \(g=0\) gives instead
\(\mu[(2t-1)(5t-3d-1)/5-K(t)]v_t\).
The model minus the actual read, multiplied by
\(5/(\mu v_t)\), is \(5(t-d)^2\), impossible. This closes the unscored
true-spill chart without an assumed numerical-zero guard
outside the actual \(E_6\) model. Other scored/contained
eleven-pool branches remain separate.

### Unscored contained terminal: no spill or two proper roots

For \(\tau=u+wS\), the genuine decaying degree-six identities
are \(SG=TF,\ SJ_h=TG\). Eleven poles force degree-two
\(S\) and a constant nonzero \(F\)-numerator; a residual
\(S/\gcd(T,S)\) root would demand an \(F\)-zero even
with a simple \(J_h\)-pole. So \(S\mid T\). Two proper
roots spend both spares, thus there is no raw spill or
unused active raw root in that shape. We now use no spill;
for \(S\) with zero and one proper root this is an extra
hypothesis, not a consequence of the mask count.

Use the true affine scalar and head advances. The first
nonsilent read \(a\) is regular by \(Q=X\). Before the
second nonsilent read, two **distinct head-bearing silent
fibres** are impossible: \(Q=X(X-a)^2\) has zero input
at every prior silent donor and at \(a\); both silent
receivers require its affine error to vanish at their
clocks, although its signed primitive at \(a\ne0\) is
nonzero. So there is at most one such fibre. An unlike
repeat at the second nonsilent label fails the same paired
primitive. An equal-head repeat gives equal strict row
actions on \(\epsilon\mathcal P_4,w\), and by scalar
interpolation on the prior seeded clocks also on
\(\epsilon\mathcal P_5\). The pooled head-tap difference
can survive only at that one silent head-bearing fibre,
so agreement on \(w\) gives agreement on \(Cw\). This is
equality on the true \(E_5=\epsilon\mathcal P_5+w\mathcal P_1\),
not full comparison-row equality. The \(AU\) insertion is
in \(w\mathcal P_1\) and agrees; genuine products through
grade six agree as scalar/head marks or anchored raw pures
in \(U\). Thus actual protected \(E_6\) would duplicate.
The two initial nonsilent labels are distinct regulars.

The two usual common affine-root tests now exclude
nonzero-head silence before/between/immediately after those
first two regulars. A first head-zero silent there would
give a zero or origin-proportional \(E_6\) read by scalar
interpolation on its nonsilent predecessors and the true
\(E_5\) advance/product test just given. At an early later
same-head repeat, with silent predecessors cleared, scalar
interpolation on literal origin and the prior distinct
nonsilent donors alone fixes the comparison row; unlike
early repeats fail the paired primitive. The fourth silent
case after an exact third Radau uses the two Radau affine
errors, while after three regulars numerical zero uses
\(L_b(0)\ne0\). A nonzero-clock zero-seeded raw is sole
at its \(P\)-root and cannot have a preceding nonsilent
regular there if the common-root determinant identifies
that clock. These are the same local signed primitive
tests as in the unscored twelve-pool gate. A fourth
head-zero silent is again rejected by \(E_5\) interpolation.
This gives the golden unlike repeat at a proper mask root
(any unit-seeded pair off mask would have the same head).

For two proper roots, put \(\Phi=T/R,\ L=S/R\)
constant. The two signed pooled head moments force every
active unit-seeded head in a two-read pool to fit.
So the first regular repeat read fits and its unlike
partner is a clean living head-zero mask read. The first
two regulars also fit (a zero-seeded active raw at their
label would leave only a living head-zero there).
Literal origin has \(\Phi(0)=0\). The exact quartic
\(\epsilon\Phi-Lw\) therefore has zero earlier inputs at
that clean repeat, giving \(\int_0^c\Phi=0\), contrary
to the [paid quartic veto](#one-actual-forward-quartic-read).

For the zero-plus-proper shape \(S\propto X(X-c)\), the
golden proper repeat must be \(c\). Its first two unit-
seeded regulars are off the mask and fit the same
constant \(L\) for \(\Phi=D_5/(X-c)\), even for a
retained raw by the actual contained marker. The known
golden head ratio is the same as in the unscored
twelve-pool proof; consequently the remainders of
\(D_5(cX)\) and \((X-1)p_*(X)\) modulo \(X^2-X+1/5\)
must be proportional. The identical exact determinant
there has residues \(32,53,28,44,17\) at the split
prime 113, impossible. This last argument excludes
the no-spill subcase only; it does not assume that
a genuine contained raw spill would share its
early \(E_6\) duplicate-read guard.

### Unscored contained terminal with a true spill: a Green mask

It remains to treat the actual raw sixth spill \(g\) at a single
clock \(\alpha\), with the marker still contained. Its spare
and the proper mask spare leave no unused active raw root.
Thus \(S\propto X(X-c)\) in this last case. Use
\(\Phi=D_5/(X-c)\), \(L=S/[X(X-c)]\) constant,
\(\phi=\Phi(c)/L\ne0\), and \(Y=I-C\).

**True gauge.** Subtract actual \(u_1,u_w\in U\) to clear
the \(U\)-pivot reads of \(1,w\). Write
\(\widehat\epsilon=1-u_1,\widehat w=w-u_w\), and
\(\epsilon,w\) for their retained reads. The actual local
products \(u_1^2,u_1,u_1\widehat w\) are paid by \(hE_9=0\)
and \(\sigma E_8=0\); locality follows from invariant \(U\).
Since \(\eta_p=0\), on each fibre the original gauge gives
\(\sum k\epsilon^2=\sum k\epsilon,\ \sum k\epsilon w=\sum kw\)
in the retained \(\eta\)-weights \(k\), before any seed rescale.
In particular on a sole retained active raw,
\(k(\epsilon-1)w=0\) since living seeds are one.

The actual grade-four column
\(\widehat\delta=\Phi(C)\widehat\epsilon-L\widehat w\)
has scalar model \(\Phi\) (the invariant \(U\)-part remains pure).
It and \(C\widehat\delta\) clear the \(U\) pivots and are
reconstructed by the genuine same-clock \(\sigma\) cut.
Thus the living reads of the true \(AC\widehat\delta\) are
\(B_*C\delta\) for retained \(\delta=\epsilon\Phi-Lw\).
The contained marker gives \(\epsilon T=wS\) off literal
terminal, so \(\delta\) is supported at numerical \(0,c\)
and literal terminal.

At \(c\), the true divided moments give
\(G_c=\phi H_c,\ J_{h,c}=\phi^2H_c\). There is exactly one
living ordinary mask read \(m\) with \(w_m=0\).
If \(c\) is raw-active, \(P(c)=0\) gives living head zero;
the mandatory raw carrier and the mask spare leave one
living mask site and one retained raw, or two raws if the
spill is at \(c\). Here \(H_c\ne0\) by the unused-root debit.
If \(c\) is raw-inactive, only an uncharged spill raw can
remain there. With \(H_c=0\) the sole living read is the mask.
With \(H_c\ne0\), there are two living reads; both cannot
be active since the signed first/square moments would make
both fit \(w=\phi\), leaving no mask. One fits, the other
is inactive and has head zero. These counts allow zero raw
weights; in particular the mask is not identified by any
sign of \(b\).

At numerical zero, the ordinary mask can read only at
literal origin. Any other living zero is a sole required
carrier for \(H_0\ne0\), not an extra site (the spill is raw).
There is then no active anchored raw zero. If \(P(0)=0\),
all living heads there would vanish, contrary to
\(LG_0=\Phi(0)H_0\ne0\). Hence \(P(0)\ne0\) and
\(\eta_1=0\); that living zero carries the whole pool and
fits the divided relation. Extra raw zero reads, if any,
do not contribute ordinary weight.

**Green identity.** Ordinary order twelve pays the true
grade \(5+6\) product
\[
 b[(Y\widehat\delta)\odot A(C\widehat\delta)]
  =\int_0^1(1-x)\Phi(x)\int_0^x s\Phi(s)\,ds\,dx>0 .
\]
Indeed twice the scalar integral is \(\int_0^1\Phi W\), where
\(W(x)=\int_0^1\min(x,s)(1-\max(x,s))\Phi(s)\,ds\).
Here \(-W''=\Phi,\ W(0)=W(1)=0\), so it is
\(\int_0^1(W')^2>0\), independent of all physical weight
signs. Terminal is killed by \(Y\); at literal origin the
strict advance is zero. On input, \(C\delta\) kills the
entire zero fibre, and literal terminal is later than \(m\).
Thus the positive actual value is
\(b_m(1-c)\Phi(c)(B_*C\delta)_m\); it requires an earlier
raw \(c\)-read with nonzero \(\delta\) feeding \(m\).
If \(\alpha\ne c\), a sole active raw there has
\(w=J_{h,c}/G_c=\phi\), then \(\epsilon=1\) by the mixed
test, so fits; on a raw-inactive fibre there is no
retained raw at \(c\). Consequently \(\alpha=c\).

**First repeat.** The measured compared \(E_6\) is
\(\epsilon\mathcal P_6+w\mathcal P_2+\mathbb Rg\), with
\(g\) on the \(c\)-raws only. At any other clock a zero
seed/head gives zero read, and zero-clock head zero is
proportional to literal origin. An invisible \(c\)-raw
(\(\epsilon=w=0\)) is impossible too: if there is another
raw, it supplies all of \(G_c,J_{h,c}\) and thus has
\(w=\phi,\epsilon=1\); otherwise the invisible raw is sole.
All raw mask residuals would vanish, contradicting Green.

An early first repeated unit-seeded pair at \(c\) cannot
have equal heads. For two raws with equal normalized
head \(\omega\), \(J_{h,c}=\omega G_c\) by the signed
\(\epsilon^2=\epsilon\) equation, hence \(\omega=\phi\)
and both residuals vanish. A raw with the same head as
a fitted living read likewise fits. The two living reads
when present are unlike. Finally a raw \(r\) of head zero
paired with the clean \(m\) is the only nonzero raw
mask read: any other active raw supplies all of
\(G_c,J_{h,c}\) and fits by the mixed test. Green then
forces \(r<m\) and \(B_{*,mr}\ne0\). But the two receiver
seeds normalize to one, and equal heads give equal
actual scalar advances through degree four. Interpolate
on their preceding distinct seeded clocks; \(r\) is the
sole prior \(c\)-donor, so \(B_{*,mr}=0\). Another
\(c\)-peer would be the fitted unit-seeded read, hence
already an earlier unlike repeat. This checks the
first-two nonsilent case with interposed silent donors
as well as the first four physical reads. Nonzero raw
seeds are normalized only after these gauge tests.

Apply the same scalar-silent first-four gate as in the
unscored twelve-pool proof. An unlike nonsilent repeat
before fourth fails the paid paired primitive; equal
heads have just been checked on the only possible
nonzero repeated fibre \(c\). The two affine tests
exclude earlier head-bearing silent reads, and the
fourth Radau case uses its two true primitive errors.
After three regulars the fourth numerical-zero test
uses \(L_b(0)\ne0\). If the fourth is a nonzero-clock
zero seed with nonzero head, the actual marker forces its
clock to be \(c\); the common-root determinant then
forces the **golden first three** with third label \(c\).
Otherwise the actual ordinary four-read gate forces the
golden unlike repeat there. In either case the first
two unit-seeded regulars \(a,b\) are off the common
roots and fit the same constant \(L\) for \(\Phi\).
The golden ratio gives the identical proportional
remainders of \(D_5(cX)\) and \((X-1)p_*(X)\) modulo
\(X^2-X+1/5\) from the unscored twelve-pool argument.
Its exact residues \(32,53,28,44,17\bmod113\) exclude
this last case. No grade-seven decay or grade-ten
adjoint identity is used.

### Scored eleven pools: the last contained and escaping cases

The same three-spare census applies. Write \(T=XD_5\).
The actual marker is \(\tau=u+wS\) in the contained case,
or \(u+wS+g\) with an escaping terminal and a true raw
spill. In either case the paid residue identities are
\[
 SG=TF,\qquad S J_h-TG=\Delta/(z-\gamma),
 \qquad \deg S\le2 ,
\]
with zero on the right in the contained case, and otherwise
the tracked raw-spill defect at an active anchored root
\(\gamma\) when nonzero. These are the **degree-six**
identities of the previous cases; the mixed correction
cancels by their genuine localized marker/head tests.
The order of \(F\) from
\(S^2J_h-T^2F=\Delta S/(z-\gamma)\) is at least
\(\min(15-2s,13-s)\), \(s=\deg S\).
Eleven poles force \(s=2\) and a constant nonzero
numerator. Scored \(H_0\ne0,G_0=0\) and the simple zero
of \(T\) force \(S(0)\ne0\). Therefore:

* If \(\Delta=0\), \(S\mid T\): after dividing by the
  greatest common factor, a remaining denominator root
  would demand an \(F\)-zero even at a simple \(J_h\)-pole.
  Both roots are proper.
* If \(\Delta\ne0\), an unshared root can only be simple
  at \(\gamma\) and have \(H_\gamma=0\), else the last
  equation gives an \(F\)-zero. A common \(\gamma\) would
  make the actual \(g=T\epsilon-Sw\) read there zero.
  The alternatives are one proper common root and
  unused \(\gamma\), two distinct proper common roots,
  or a double proper common root \(c\). The latter has
  \(H_c=0,G_c\ne0\) from \(SG=TF\) and simple \(T\).

Each proper common root is an effective ordinary mask
by the earlier divided-mask test and costs a spare. In
the double case the nonzero \(G_c\) with zero \(H_c\)
needs two living reads: \(P\) has roots zero and
\(\gamma\ne c\), so there is no active raw at \(c\).
This pair costs two, and the true spill costs the third.

#### One shared fifth-adic test at a golden proper repeat

Let \(\chi\) be the physical repeated proper \(D_5\)-root
and \(a,b\) the first two golden clocks in its units.
In a number field of the proper roots and the golden
pair, take a place over five. Since \(D_5\) has reduction
\(2(X-3)^5\) with unit leader, every proper root is
integral and reduces to 3. The relations \(a+b=1\),
\(ab=1/5\) give \(v(a)=v(b)=v(a-b)=-1/2\); thus neither
physical first donor is a proper mask root.

If the two genuine heads both fit \(T/S\) and the two
physical roots \(\rho_1,\rho_2\) of \(S\) are proper
(counted with multiplicity), the golden head fit
requires equality of \((T(\chi X)/S(\chi X))/p_*(X)\)
at \(a,b\). After removing its common leading scalar,
in \(u=1/X\) this ratio has expansion
\[
 1+\lambda u+u^2 E(u),\qquad
 \lambda=-5/(2\chi)+(\rho_1+\rho_2)/\chi+3/2\equiv1\bmod5 .
\]
This uses the \(D_5\) root sum \(5/2\), the two
denominator roots and the \(p_*\) coefficient
\(-3/2\) after normalization. The denominator in
\(u\) has unit constant and integral other coefficients.
Thus the reciprocal difference has valuation \(1/2\),
and its nonzero first-order contribution cannot be
canceled by terms of valuation at least one. The
valued calculation involves only the algebraic nodes
after removal of the common real head scale.

#### Contained terminal

Both common roots are proper and use two spares. For
no raw spill, every kept raw is a sole anchored active
read at its root; the actual localized
\(\eta((\epsilon-1)w)=0\) test from the Green subsection
implies that zero seed also gives zero head. A zero
numerical clock likewise has zero head by the marker.
At a first such early silent read, with prior normal
distinct labels, the true scalar advances through four
give zero comparison action; true \(E_5\) advances and
products then give a zero or origin-proportional \(E_6\)
read (raw products in \(U\) without spill). An earlier
equal-head repeat on distinct preceding donors gives
the same true comparison rows and duplicate \(E_6\)
advances/products. The usual unlike-pair and
four-regular/Radau tests force a golden unlike repeat.
It must be at one of the proper mask roots by actual
\(T\epsilon=wS\) elsewhere. Both first regulars fit, so
the shared valued test applies, **including** a possible
three-active-head anomaly at one of the proper masks.

With a true spill, it spends the third spare. The mask
\(\delta=\epsilon\Phi-Lw\) (\(R=\gcd(T,S),\Phi=T/R,L=S/R\))
has residual only on the two proper masks and terminal;
the true contained marker has no \(g\) term. At a proper
mask different from the spill clock any sole active raw
fits by the mixed gauge and the signed head moments.
There is one clean living mask at each proper root:
the same actual \(H,G,J_h\) and site census as in the
Green proof (if active raw, all living heads zero; else
a fitted living carrier and a clean site when there is
a pool). The first clean read needs an earlier raw
mask residual: its exact grade-five primitive is
\(\int_0^c\Phi\ne0\) at any proper mask \(c\).
For monic \(\Phi\) the coefficient \(c^5/5\) has
strict valuation \(-1\), the other primitive terms
are integral. Hence the spill clock is a proper mask.

Apply at that clock the Green subsection's same mixed
gauge and raw-head cases, now using the first exact
clean primitive instead of the Green pairing:
an invisible raw makes all raw residuals zero;
equal normalized heads on two raws or on a raw and
the fitted living read do so as well. The only
remaining early head-equal pair is a raw residual
and the clean read, both headzero and unit seeded.
That raw must precede the first clean mask; as a
headzero nonsilent exact receiver it needs two
earlier distinct seeded nonzero donors (signed
primitive test). In a first-four pair it is thus
third and the clean mask fourth, with no clean mask
between. The exact primitive forces a nonzero tap
from that sole prior masked raw. But equal scalar
advances through degree four at those two receivers
and interpolation on their earlier seeded clocks
kill the tap. Another earlier same-clock donor
would already give an unlike repeat before fourth.
An equal headzero pair cannot be the first two
nonsilent reads by the two-donor necessity either.
Other invisible/equal reads are detected by the
true \(E_6\) bank \(\epsilon P_6+wP_2+\mathbb Rg\)
off its actual spill read. The usual scalar-silent
and Radau gates then apply. A fourth zero-seeded
nonzero head at a proper mask already forces the
golden third clock by the shared affine-root test;
with ordinary seeds the unlike repeat is at a mask.
In both cases the first regulars fit \(T/S\) off
the masks, so the same valued veto closes this case.

#### Escaping terminal with true raw spill

In the unshared-\(\gamma\) alternative the three extras are
spill, unused \(\gamma\) and proper mask; with two distinct
common roots they are spill and two masks; with a double
proper root they are spill and the two living heads there.
The true \(g\)-fibre at nonzero defect has two raws with
nonzero retained weights (\(kg=0,k(wg)\ne0\)) and unit seeds
by the original signed gauge equations: charged uses
\(k\epsilon=H_\gamma\ne0\), unused simple \(\gamma\) uses
\(g=T(\gamma)\epsilon,\ k\epsilon^2=0,\ k(\epsilon w)\ne0\)
to give independence. With zero defect, any active spill
fibre has \(H_\alpha\ne0\) (no unused charge can be afforded);
two nonzero raw weights would force \(g=0\) by the signed
seed tests and \(kg=k(wg)=0\). Thus it is a single
uncharged \(g\)-slot, also when the spill fibre was
raw-inactive. A nonzero seed on that uncharged read is
normalized by similarity, not assumed one by a weight.

Use the genuine escape \(E_6\) read model and common
first-four gate. A nonzero-clock silent fourth spill
with nonzero head would itself repeat the regular third
by the affine-root determinant; the other silent/Radau
guards are unchanged. Only spill label or proper mask
labels can repeat nonzero. At a golden spill repeat with
\(T(\alpha)\ne0\), \(w,g\) are independent on the pair:
two unit-seeded unlike raws for nonzero defect, or regular
\(g=0,w\ne0\) and the uncharged spill for zero defect.
The actual three \(D_i\) advances then force zero spill
coefficients and the same fifth-read contradiction
as in the scored thirteen-pool proof. If \(T(\alpha)=0\),
\(\alpha\) is a proper \(D_5\)-root. The two early regulars
have \(g=0\); both \(S\)-roots are proper (the unshared
case has \(T(\gamma)\ne0\)). The valued fit test applies.
Hence the golden repeat must be a proper common root.

With two distinct proper roots, the golden repeat
contains the sole clean living mask read, the preceding
regular fitted. Other proper masks cannot be first
regulars by valuation. At its clean read the true
grade-five and grade-six advances of
\(\delta=\epsilon\Phi-Lw\) and \(C\delta\) are both
exact, since \(U,g\) are raw and \(w=0\).
The origin \(\delta\) is zero. If neither early regular
is a spill donor the first primitive is zero by
strictness, contrary to its valuation \(-1\).
If one early regular is a spill donor at physical
\(\alpha\), it is the sole preceding nonzero input;
the ratio of the two exact primitives gives
\(\alpha=\int_0^c x\Phi/\int_0^c\Phi\).
The monic quartic has integral coefficients above five:
the numerator has valuation at least \(-1\) (only
denominator five can cost one), the denominator exactly
\(-1\). Thus \(\alpha\) would be integral, although
its actual golden valuation is \(-1/2\).

For a double common root \(c\), a golden repeat there
with neither early regular on the spill already
contradicts the shared valued fit test. If one is
on the spill, use the same exact \(M_g\)-quadratic of
the scored twelve-pool raw calculation: its fifth
\(d\) cannot take the old spill label (actual \(q\)
primitive gives \(v=0\) and the same-profile guard);
sixth cannot repeat \(d\), since both additional
nonzero repeats are the \(c,\gamma\) pairs. The
actual commutator forces its \(d\)-tap zero, hence
it also is fresh with \(g=v=0\). The quadratic
would vanish at these two fresh clocks and at the
other early \(a,b\), while nonzero at half.

Finally, for a simple unshared unused \(\gamma\) the
only repeated labels are the proper mask and the raw
pair. The same early-spill quadratic veto applies if
one first regular is at \(\gamma\). Otherwise
\(M_g=0\) and the genuine \(D_i\) equations force fifth
and sixth to be precisely the raw pair. The measured
\(E_7\) bank is exact by the extra independent
seed/head direction on the proper repeat fibre in
the eleven-pool clock hull. All inputs of the
[no-division Bg transport](#unscored-terminal-escape-with-true-raw-spill)
are then unchanged, including unit seeds and the
actual commutator and proper Jacobi test. Its
\(5(t-d)^2=0\) contradiction does not divide by
\(S(d)\) or \(2d-1\); this is essential here since
\(S(d)=0\). This closes the last scored escape case.

**Scoped census consequence.** The ten actual tests
\(hC^j\mathbf1=0\) for \(0\le j\le9\) imply that either
all ordinary \(h\)-pools vanish or \(N\ge11\); vanishing
pools does not mean \(h=0\). The
[rank-two zero-pool exit](LIVING-FIFTH-ZERO-POOLS.md#exclusion-of-the-rank-two-living-fifth-all-zero-ordinary-pool-case)
uses these same alignment, invariant-third, living-fifth,
raw nonunit pole and \((f_5,f_6)=(5,7)\) hypotheses,
without a scored or terminal-status premise, and excludes
\(N=0\). The ordinary debit gives \(N\le13\), with
\(N=13\) necessarily scored. The tracked thirteen- and
twelve-pool exits leave \(N=11\) as the only possibility.
The eleven-pool results above rule it out for both origin
scores, whether the terminal marker is contained or
escapes and with or without a genuine raw sixth spill.
Thus the real strict ordinary order-12 width-19 aligned
earlier-localized **invariant-third rank-two living-fifth
chart stated above** is empty. No unrestricted ERK12
stage interval changes.
