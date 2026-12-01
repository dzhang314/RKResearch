# Original real DIRK14 M6: saturated affine reflection cannot have one terminal common root

**Exact scope.** Real ordinary order 14, width 19, full E11,
original M6 double gain E7 to E8, k=0,z=2, nonzero numerical
q pools, actual affine reflected d=q(C−ρ), and f5=4.
In the original terminal profile e_s=G(c)+u_s+wS(c) with
G=xD, deg S<=3, this packet excludes gcd(G,S) of degree
exactly one. The [separate coprime proof](../dirk14-m6-corefree-two-forward-affine-saturated-coprime-terminal-exclusion/README.md)
gives S!=0 and treats degree zero. Degree two or three
and the truly unsaturated fifth are not addressed here.
The unrestricted real interval is unchanged.

## 1. Physical support and the exact pooled linear fit

Use the real [original M6 flags](../dirk14-m6-original-low-core-exits/README.md)
and §1 of the coprime proof. Saturation means
F5=U_f+wP1 as **actual** spaces. The true d annihilates
E10, while q annihilates E7; q is not assumed to kill
actual E8. For localized u∈U_f, d times u annihilates E5
by grade 5+5, so is zero pointwise by the E5 local trace.
The same for b times u follows from membership in qP4
and localization. All off-ρ core axes are literal
b=q=0 coordinate ghosts by the
[original axis criterion](../dirk14-m6-corefree-two-forward-constant-full-fourth-exclusion/README.md)
§1; the pole-local core of dimension s costs at least
s support losses because its q covector annihilates it.
Consequently, separating the marked terminal q_s=0
even when its clock equals ρ, at most sixteen distinct
numerical labels carry any **raw** q support. At a label
off ρ, on the q-live rows the full actual (1,U_f,w)
trace restricts to (1,w). Thus at most two such rows
occur there, and their w amplitudes differ if two.

Write ζ=x−r with r the sole common root, so
G=ζ f, S=ζ g, deg f=6, 0<=deg g<=2, gcd(f,g)=1,
and f(r)!=0 because G has simple roots. Both r=0 and
a proper fixed root are allowed. Write ℓ=x−ρ.
On each q-live row outside {r,ρ}, w=−f/g by the
literal terminal and d u_s=0. There is no q-live row
where the denominator vanishes outside these two
labels: f and g are coprime.

The true Z=f(c)+g(C)w is E6 and C Z is E7, using only
w,Cw∈F5 and C²w∈F6. Hence qZ=q(CZ)=0. Its pointwise
q mismatch is supported on {r,ρ}, so the local linear
read is zero at each, by two-point Vandermonde if
distinct. Write Q_x,W_x for the actual numerical q,qw
pools. Thus f(x)Q_x+g(x)W_x=0 on all labels.

Define a **numerical measure** λ with Q=gλ, W=−fλ.
At g(x)!=0 set λ_x=Q_x/g(x); at g(x)=0 the only
possible supported labels are r or ρ, f(x)!=0 and
Q_x=0, so set λ_x=−W_x/f(x). This includes a zero
value at an absent label. The definitions never
divide a raw q or d entry by a zero factor.
The real λ is nonzero since Q is, and supported on
at most sixteen raw-q-supported labels. The true
qP11 and qwP7 give λ(gP11)=λ(fP7)=0. Dimensions
12 and 8, intersection 6 by coprimality, imply

    λ(P13)=0.

The three true quadratic tests are exactly
d(w²)=d(w·Cw)=d((Cw)²)=0 (grade 5+5). We henceforth
use them as d(w² p)=0 for any p∈P2, not as free
grade-ten clock advances. Away from r,ρ the actual
quadratic pool is ℓ λ f²/g. At ρ it is always zero.
At r≠ρ, if g(r)!=0, the discrepancy from that model
is ℓ(r)K, where K is its actual signed centered
quadratic pool Σq_i(w_i+f(r)/g(r))². The actual
linear centered pool there is zero by qZ.

Two distinct checks will be used after clearing synthetic
coefficients:

* At any zero of g in {r,ρ}, if λ_x=0 both Q_x=W_x=0.
  The localized physical q then kills 1,w and U_f
  (the last by genuine q E6 applied to local U_f).
  Full physical trace makes the **raw** q identically
  zero there. This is a separate payment, not an
  inference from synthetic erasure alone.
* At r≠ρ with g(r)!=0, if K=0 then the true linear
  and quadratic centered equations force every
  q-live center to vanish: at one raw row use the
  linear equation; at two subtract the first center
  times the linear equation from the quadratic,
  using distinct actual w values and nonzero raw q.
  No unsigned variance argument is used.

## 2. Nonsingular denominator: degree fifteen on at most sixteen labels

If g(r)g(ρ)!=0, let ν=λ/g, defined on the entire
support. In the genuine square tests take p=ζP1.
This kills any discrepancy at r, and the modeled
term at ρ was already zero because of ℓ. Thus
ν(ℓ ζ f² P1)=0 as well as ν(gP13)=0.
The first two multipliers have leading degrees 14
and 15. For constant g these directly supplement
P13; for affine g the first supplies the complement
modulo g in P14, and the second is the leading
degree-15 read. For quadratic g they give both
classes modulo g in P15, since ℓ ζ f² is coprime
to g. This argument includes r=ρ. In all cases
ν(P15)=0, impossible on at most sixteen labels.

## 3. A denominator root at ρ, but no separate denominator root at r

Here g=ℓ^m g0 with m=1 or 2 and g0(ρ)!=0. When
r≠ρ assume g(r)!=0; when r=ρ no extra restriction
is made. Put k(x)=ζ if r≠ρ and k(x)=1 otherwise.
In either case k(ρ)!=0, and p multiples of k
erase the r discrepancy when separate. Set
μ=λ/g0. The off-pole model away from the possible
r discrepancy is μ ℓ^(1−m) f², and μ(g0 P13)=0.

For m=1 the true test p=kℓ gives μ(kℓ f²)=0
with no synthetic residue; this has degree 14
when k is linear. If g0 is affine its root
is distinct from any roots of kℓ and from the
roots of f. The test supplies the missing
class modulo g0 in P14 (also when k=1).
If g0 is constant and k=1, instead take p=ℓ²
for the missing degree-14 read. Thus μ(P14)=0.
The same true test at p=k now says

    0 = μ(k f²) − μ_ρ k(ρ) f(ρ)².

The first term vanishes; the coefficient of μ_ρ
is nonzero, since g(ρ)=0 and f,g are coprime.
Thus λ_ρ=0. By §1, **no raw q** exists at ρ.
If r≠ρ, the unshifted p=1 test now gives
ℓ(r)K=0 since μ(f²)=0. Hence the actual fit
holds on the raw r block as well.

For m=2, g0 is constant. The true test p=kℓ
gives the same last displayed equation, with
μ(k f²)=0 already by μ(P13)=0, since deg k<=1.
Again λ_ρ=0 and there is no raw q at ρ.
Define ν=μ/ℓ on support. The p=k test gives
ν(k f²)=0 and the base gives ν(ℓ P13)=0.
The complement modulo ℓ is nonzero, so ν(P14)=0.
If r≠ρ the separate p=1 test forces K=0 since
ν(f²)=0, and again the raw fit at r is paid.
The coincident case r=ρ needs no square fit
there after the raw-support check.

Consequently in this whole case there is a
nonzero divided measure killing P14, and the
actual f+gw fit at every q-live row. Extra
support loss is shown below, not assumed.

## 4. A denominator root at r distinct from ρ

First suppose g(ρ)!=0 and write g=ζ^m g0,
m=1 or 2, g0(r)!=0, μ=λ/g0. Here the physical
r quadratic could be nonzero even if Q_r=0,
so each test below vanishes at r until its
actual raw-support removal is proved.

For m=1 use p=ζ², giving μ(ℓ ζ f²)=0; this
has degree fourteen and no synthetic term.
Together with μ(g0 P13)=0 it gives μ(P14)=0:
g0 is constant or affine, coprime to ℓζf.
Now p=ζ gives

    0 = μ(ℓ f²) − μ_r ℓ(r) f(r)².

The first term is zero and ℓ(r) f(r)²!=0,
so λ_r=0 and §1 excludes all raw q at r.

For m=2, g0 is constant. The p=ζ² test
gives the same last displayed equation with
first term killed by μ(P13)=0. Thus λ_r=0
and there is no raw q there. Set ν=μ/ζ
on support. The p=ζ test gives ν(ℓ f²)=0,
a nonzero complement modulo ζ alongside
ν(ζ P13)=0. Therefore ν(P14)=0.
In both multiplicities the actual pointwise
fit holds on q-live rows off ρ, and the
reflected pole might still have real q.

Finally suppose g has roots at both distinct
r and ρ. Then g=γ ζℓ for a nonzero constant
γ; put μ=λ/γ. Its genuine base is μ(P13)=0.
The modeled actual square pool off both
labels is μ f²/ζ. Choose the two paid
multipliers p=ζ and p=ζℓ:

    0 = μ(f²) − μ_r f(r)² − μ_ρ f(ρ)²,
    0 = μ(ℓ f²) − μ_r ℓ(r) f(r)².

The total terms are already zero, of degrees
twelve and thirteen. Since ℓ(r), f(r), f(ρ)
are nonzero, both synthetic coefficients
vanish. The genuine local trace argument of
§1 eliminates raw q at both labels.
Then ν=μ/ζ is defined on support; the true
p=1 test gives ν(f²)=0, complementary to
ν(ζ P13)=0 in P14. The pointwise fit is
now true on all q-live rows.

## 5. In every singular denominator case one additional actual row is q-silent

If §3 applies, no raw q exists at ρ and the fit at r
(if separate) has been paid. The same full fit and
pole silence hold in the last branch of §4. In
these cases **all** core axes are literal b=q=0
ghosts, including at ρ: all its core support has
b=0 by §1, and now q=0 as well. Every w-head
is q-live. Indeed b w∈M5=qℓ P2 by actual
saturation, so q_i=0 at a head would imply b_i=0
and its coordinate would lie in U_f by the axis
criterion, contradicting w orthogonal to the core.
The genuinely E6 vector f(c)+g(C)w, corrected
at the literal core ghost axes by subtracting the
appropriate f values, is therefore clean-only,
pointwise q-silent, and equals f(c) on the actual
clean rows. Both marked endpoints are clean.

If instead §4 applies with g(ρ)!=0, raw q at ρ
has **not** been excluded. There is no raw q at r.
Use the actual

    (C−ρ)(f(c)+g(C)w)

in E7, subtracting its scalar values at the literal
off-ρ grade-five core ghost axes. This truly erases
the entire pole and needs no clearing on it. On
q-live off-pole rows the pointwise fit has been
paid; otherwise off-ρ a head is impossible when
q=0 by the same b w and axis criterion. Thus this
new vector is again clean-only, pointwise q-silent,
and equals ℓ f on actual clean rows (including the
zero value at the erased pole).

In the full-fit cases the scalar of the contrast
is f; in the erased case it is ℓf and r≠ρ.
In either case it is nonzero at r and vanishes on
the fixed scalar Lobatto grid except possibly r
and the literal terminal. This is because
G=xD and f=G/(x−r). Actual clean rows lie on this
grid by the terminal equation, and at numeric
1 the only clean row is the literal terminal.
If r=0, the literal origin has nonzero contrast
and hence q_1=0 (or this follows immediately
from the established raw silence at r). It is
not the same row as a core ghost or the terminal.
If r is proper, apply **just** the ordinary
degree-one multiplier (1−c) to this contrast.
Its true grade is at most eight. Exact weighted
scalar equality and fixed Lobatto quadrature
give precisely

    (1−r) f_eff(r) Σ_(actual clean at r) b_i
                  = (1−r) f_eff(r) β_r^0,

where f_eff=f or ℓf as applicable. Both factors
are nonzero, and the fixed β_r^0 is positive.
This forces at least one actual q-silent clean
row at r, distinct from any core axes or the
terminal. No degree-seven cardinal on a
grade-seven input is used.

When the pole may still carry q, this additional
row is off ρ, independently of both the pole
support losses and the off-pole core ghosts.
When the whole pole is silent, the two core
ghosts are literal rows and the extra clean row
is separate even if it shares a numerical label.
Thus every singular-denominator case has at most
fifteen raw-q-supported labels, not just at most
sixteen numerical nonzero q pools. Each nonzero
divided measure annihilating P14 is impossible
by ordinary Lagrange cardinals. This exhausts the
single common terminal root.

~~~sh
bash replay.sh
sha256sum -c SHA256SUMS
~~~

This replay binds the actual flags and the separate
coprime support proof. The new exact argument is
algebraic and chronological, with no finite
census, numerical approximation, or new Lean run.
