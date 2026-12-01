# Original real DIRK14 M6 (2,2), unsaturated zero pools: three guarded exceptional-clock exclusions

**Exact scope.** Real ordinary order 14, width 19, full E11,
original M6 double gain E7 to E8, actual k=z=2, all numerical
q pools zero, and actual f5=3. Assume at least one raw q-supported
numeric clock τ is not a root of G=xD, so its actual
nonterminal indicator is available. Let θ be the local clock of
the second reverse core direction as in the
[original unmatched-fourth proof](../dirk14-m6-two-two-zero-pool-seven-labels-unmatched/README.md).
Then exclusion is proved under any one of:

1. θ is not one of the numerical w-head labels;
2. θ=τ and the omitted G-root is a proper root of D;
3. θ=0 and the omitted G-root is a proper root of D.

The omitted root, and uniqueness of τ, are proved below.
The other actual active proper θ, and active θ=τ with only
the origin omitted, are separate. No fixed-only q support
or saturated/other-rank case is claimed. The real stage
interval is unchanged.

## 1. Two actual masks, one exceptional q clock, and no class algebra assertion

The original reduction proves true F6=U_f+wP2,
F7=U_f+wP3, exactly seven w-head labels and
coinciding raw q support, nonzero numerical qw
at each, true S=0, fixed positive ordinary
Lobatto pools, and B∞=Ann U_r of dimension
seventeen. The actual M4 and M5 are

    M4 = span(d, q+αe),
    M5 = span(d, q+αe, q(C−θ)),

with d,e the two true reverse core axes, orthogonal
real basis and e localized at θ. In particular
E8∩B∞=B8=P7(c)+U_f+wP4, not equality at original
E8. Both e,q vanish at the literal terminal.

The true f4=2 fourth cannot be invariant: a
two-debut true scalar primitive read would make
the actual F5/F4 at least two-dimensional rather
than one. This lower-rank argument and the
actual first differing nonzero-clock scalar
primitive in the
[rank-three ingress](../dirk14-m4-rank-three-fifth-ingress/README.md)
use only F4,F5,C(2). They give a genuinely local
h at σ!=0, nonzero at the first physical proper
clock, v∈F4 proportional to Ah modulo h, and

    F4=span(h,v),   v=w+u_v,   F5=R h+vP1.

Here h,Ch cannot span U_f because F4 has a
genuine nonzero head component.

Let I be the full nonterminal indicator at the
exception τ. Localizing S=0 gives I∈U_f (omit
only the literal terminal when τ=1), and
q(Iw)=(qw)_τ!=0. The true products h² and h v
have grades six and seven and are local.
Their possible wP2 and wP3 coefficients
vanish at at least six other head labels,
by actual Euclidean local orthogonality,
so both products lie in U_f. Multiplication
by h therefore preserves the actual U_f:
if h and I are independent use h² and
hI=h or 0 in their span, and if proportional
use whole-clock localization. Symmetry and
w⊥U_f give hw=hv−hu_v∈U_f∩U_f⊥=0.
This excludes h proportional to I. If σ!=τ
the square shows h is a single nonzero
amplitude on its support; if σ=τ, use
h²=λ h+μ I and a place with active w and
h=0 on I to get μ=0. Thus h=νH for a
literal indicator H, and the other core
axis is the literal indicator K=I or I−H
at τ. They are disjoint supports, even at
shared clock. The head vanishes on H
and does not vanish on K. K is only
grade six in this proof.

The physical q restricted to H kills
1,U_f,w, so belongs to U_r by the local
trace, and q⊥U_r forces raw q=0 on H.
By the literal terminal all other
non-G nonterminal rows lie on H or K.
Thus τ is the only exceptional q
support. Since there are exactly
seven head labels, the other six
are distinct G-roots, and exactly
one of seven G-roots is omitted.
There is no hypothesis that the
active K amplitudes number only
two, or that all of B∞ is a
coordinate algebra.

## 2. True grade-eight surplus and each proper-grid repayment

The actual v²∈F8 is endpoint-zero.
If θ is unheaded, w=0 everywhere at
its clock, and v² there is the square
of its literal mask combination u_v.
Because the masks are indicators with
disjoint support, the resulting local
vector lies in U_f and hence is killed
by e. It follows v²∈B∞ (d kills already
by the true grade), and
v²∈E8∩B∞=B8. In this case write
v²=p(c)+u+wP4. The true F8
scalar is anchored at both literal
endpoints, since the other terms
vanish there. The head/core terms
are genuine: wP4⊂F8 by C F7,
so weighted pairing with bP5 kills
all these pure terms. Thus p with
degree<=7 is zero by the fixed
positive x(1−x) Gram on its
endpoint-vanishing quotient.
This is the first guard.

For the other guards, if θ is
unheaded use the preceding argument.
Otherwise raw q_θ is nonzero.
There is a true grade-eight
surplus Z supported at θ:
identify the real covectors with
vectors and take

    Z=e−α ||e||² q_θ/||q_θ||².

Indeed d,e are orthogonal, q_θ
is orthogonal to both, q(C−θ)
kills the support, and the
q+αe read is zero by that
choice. Thus Z∈E8 and e Z!=0.
Its actual space is E8,
**not** assumed pure F8;
its weighted b Z is not
assumed zero. The actual
E8=B8+R Z follows by rank.
Write the particular actual
pure square as

    v²=p(c)+u+wP4+z Z,    deg p<=7.

The coefficient z and b Z
might both be nonzero.
For any scalar ell of
degree<=5, the genuine
total grade 8+5<=13 gives

    ∫_0^1 p(x) ell(x)dx
      + z (b Z) ell(θ)=0,

since the head/core terms
in B8 are genuine F8,
and Z is supported only
at θ. The ordinary
quadrature of p ell is
also exact through this
degree. This is the
whole allowed leakage
calculation.

Suppose the omitted
G-root r_* is proper
(and θ is active under
one of the two remaining
guards, so r_*!=θ).
Its w is zero on the
whole actual block.
The fixed positive
ordinary β at r_* and
zero pooled weight on
each mask imply there
exists an unmasked
physical row there.
At that row v=0,
any u∈U_f vanishes,
w=0 and Z=0. Thus
p(r_*)=0 literally.

* **θ=τ.** Both literal
  endpoints of p are
  zero, since τ is
  not numeric zero and
  Z_s=0 also if τ=1
  (raw e_s,q_s zero
  at marked terminal).
  Take for ell the
  degree-five D-root
  cardinal at r_*.
  Exact Lobatto moments
  and p(r_*)=0 give
  z(b Z) ell(τ)=0.
  The cardinal value
  ell(τ) is nonzero
  since τ is not a
  proper D root.
  Thus this particular
  scalar leakage is
  zero by the same
  positive Gram (or
  all six cardinals).
  This does not assert
  b Z=0 separately.
* **θ=0.** The original
  p(0) need not be
  zero, because Z
  at that numeric
  origin might not
  vanish there.
  Only p(1)=0 is
  known from the actual
  terminal. Use
  ell=x R, deg R<=4,
  to erase both the
  Z term and the
  origin in the
  quadrature, with
  p(1)=0 at the last
  node. This gives zero
  moments of
  {β_r^0 r p(r)}
  on the six proper
  Lobatto roots through
  degree four. One
  entry at r_* is
  already zero. The
  five-point Vandermonde
  gives p(r)=0 on
  every proper root.
  This does not infer
  p(0)=0 or remove
  any raw zero-clock
  row.

In all three guarded
cases, at every proper
grid label the Z term
is absent (or was
never needed), p there
is zero, and the actual
unmasked head values
there satisfy

    w²=w P4(r).

The local leakage was
paid for this particular
square, not every other
actual E8 vector.

## 3. Ordinary clean support and exact low fifth-debut input

At each active proper
head clock the unmasked
q pool is zero and its
qw pool nonzero. Thus
there are two actual
unmasked amplitudes
0 and P4(r)!=0, with
opposite nonzero signed
sums. The indicator of
each such group lies
in B∞ by the local unit,
w, and H (the scalar
constant after subtract
H); K is exceptional,
not a proper D-root.
This uses no separator
on the exceptional K
block, where more than
two amplitudes may occur.

For every mask
bH,bK∈U_r through
genuine M6/localization,
so their actual ordinary
sums are zero. The
true grade-four v
gives bv∈M4⊂U_r+R q,
and hence bw=u_r+B0 q
for an actual constant
B0 by subtracting
b u_v. Pair over a
zero-head unmasked
indicator at any
active proper grid
label (at least five
such labels exist).
Its q sum is nonzero
and U_r kills it by
the local B∞ trace,
so B0=0. Pairing bw
over a nonzero-head
unmasked indicator
then gives ordinary
weight sum zero on
that head group.
Hence every fixed
proper β_r^0>0
has a physical
unmasked clean row,
whether its q-head
exists or the root
is missing. These
arguments are only
local on the proper
grid and do not
require B∞ to be
a class algebra
at numeric zero
or at τ.

As in the original
[one-reverse unsaturated low
transfer §3](../dirk14-m6-one-reverse-two-forward-unsaturated-zero-pool-exclusion/README.md),
take the true local
h-axis quotient at
its earliest physical
pivot. Its true bands
are πF5=rP1 and
πF6=rP2+R·πK,
with β=π1, r the
projected genuine
head, β=r=0 on
retained H rows,
and β=1 elsewhere.
The projection is
causal, the actual
primitive corrections
and commutator
corrections cost only
grade at most five,
and N r∈πF5, exactly
as proved there using
only true h,Ah,F5.
No actual dimensions
above F7 are imported.

The first three
distinct nonzero
retained proper
labels must include
τ and two proper
D-roots by the
true third-law
determinant and
the independently
replayed 105 fixed
choices, since all
other numeric labels
have fixed scalar
proper clocks or
are on the erased
H mask. In particular
τ!=1 and now
πK=β 1_τ, not
before this check.
The same two exact
fixed guards give
nonzero third head
even when τ is first
or second, and all
three proper head
ratios are nonzero.

At the first physical
proper clean row its
scalar primitives
through input degree
six are exact because
F7 vanishes there.
Moreover A U_f∈F7
vanishes there,
so both mask tap
sums at this row
are zero. The exact
degree-six G-cardinal
read has nonzero
primitive for each
distinct proper
earlier donor label.
Thus there is an
earlier unmasked
dirty donor at each
of the five other
proper D-roots
(as no earlier
actual proper
clean has occurred).
If the omitted root
is proper this also
forces that first
proper clean at that
root, though no
further use is made.
Consequently fourth
and fifth proper
debuts are actual
distinct fixed D-roots,
dirty, and precede
the first physical
proper clean.

Before these debuts
the prior p4,p5
primitive guards
exclude any active
zero and unequal
exceptional scalar
ratios at τ,
regardless of its
number of raw
amplitudes.
The proper-grid
nonzero-head
amplitudes are
already calibrated
uniquely at each
label by §2; no
unequal unmasked
dirty fixed-grid
repeats can appear
before fifth. Thus
the consecutive
tested primitive
values agree when
and only when used
for the lower
tap sums. Since the
true πF5,πF6 and
ordinary primitive
caps are exactly
the enabled ones,
the
[fixed fourth/fifth proof §§2–4](../dirk14-m4-rank-three-zero-pool-fifth-exclusion/README.md)
applies to the
original physical
low-grade inputs.
Its characteristic-zero
600/1800 finite
norms exclude
the fourth and
fifth literal
contacts. There
is no use of an
actual E8 equality
or a hypothetical
wider high-band
class collapse.

This proves the
three separately
guarded exceptional
exits stated above.
The numerical θ
allowance at both
endpoints is explicit,
and the E8 surplus
has not been made
pure as an input
in any case.

~~~sh
bash replay.sh
sha256sum -c SHA256SUMS
~~~

The replay reruns the
exact fixed scalar
tests in their pinned
published sources;
the new E8 compensation
and low-grade landings
are mathematical. No
new width endpoint or
Lean assertion follows.
