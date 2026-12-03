# A real rational 19-stage order-ten control with two literal raw contacts

This is a **strict explicit nineteen-stage method of exact
ordinary order ten**. It has two distinct actual raw copies of
two existing old abscissae: the honest \(h=1/2\) is the penultimate
raw receiver and the bad unit clock \(1\) is the raw terminal.
Neither pair is treated as a folded physical row. The first
actual reflected row is canonical and the second deviation is
supported only at the penultimate honest raw contact.
This is an exact control for a new order-twelve search geometry;
it changes neither the ERK10 nor the ERK12 real stage bound.

## 1. Literal forward rows and scalar rule

Use the [F12 six-evaluation projection](../erk12-f12-six-eval-seventh-release)
at
\[
      \Theta=5/2,\quad \sigma=2/3,\quad x=4/3,\quad y=3/4,
      \quad \rho=1,\quad h=1/2 .
\]
The last old donor before the \(h\) extension uses zero extra
tap. The literal rows and all six arbitrary-column evaluation
identities follow from the projection source and are checked
using these exact rational parameters. Old primitive rows at
\(0,h\) are exactly truthful on arbitrary input; the other
four old rows differ from the nominal decoder primitives in
the three actual contrast coefficients of that construction.
The original two size-six contrasts have pairwise independent
physical responses, and the new third contrast first reads an
independent actual safe size-seven null. The old physical stage
ranks through sizes five, six and seven are \(8,11,12\).

Begin with the four offsite raw clocks \(1/10,1/5,3/10,4/5\).
Write \(K\) for the six-old-site nodal polynomial and \(N_4\)
for the four indicated offsite raw nodes. Choose the fifth
offsite raw clock to pay the actual extra scalar moment:
\[
      r=\frac{\int_0^1 X K N_4}{\int_0^1 K N_4}
                         =\frac{2773}{2230}.
\]
The denominator is exactly nonzero. The remaining raw rows
are then \(h,1\), in that physical chronology. On the eleven
effective scalar labels use the usual cardinal-integral rule.
The single extra degree-eleven equation holds by the defining
ratio for \(r\). Old/raw weights at \(h,1\) are separated:
take the actual raw weights there to be \(1/5,1/7\) respectively
and subtract these from the corresponding old scalar masses.
The five other weights are their literal scalar values. All
seven raw weights are nonzero, and the actual nineteen rows
are distinct and strict.

For each of the three real actuator responses use \(U^\alpha(h)=0\).
On the remaining six raw labels, use their exact degree-five
cardinals to pay the six old moments
\[
         \lambda C^m U^\alpha=\sum_s b_s s^m\mu_s^\alpha
                       \quad(0\le m\le 5).
\]
The right-hand side uses the individual old weights at both
contact sites, not their pooled scalar masses. This literal
solve gives six moments even for the delayed third mode.
In particular the honest raw \(h\) contributes no actuator
in any of the three columns, while the bad raw unit copy
may carry genuine old-mode activity.

## 2. Genuine third-cost rows

Normalize \(t_i=(1-c_i)/(1-h)\),
\(M_{ji}=\lambda_jB_{ji}/(\lambda_i(1-h))\).
Write \(v_i=M_{h,i}\) for the actual physical receiver taps.
The actual eligible source space through size seven has
columns \(E K\) and the two lower paired columns
\[
      U^\alpha+\sum_s\mu_s^\alpha E\ell_s,\quad \alpha=1,2,
      \qquad \ell_s=K/((X-s)K'(s)).
\]
This is the original safe span plus the true size-six
contrast tests; the actual third contrast cannot enter
a size-seven eligible child. Each displayed source is
zero at the literal raw \(h\). On the first three actual
offsite donors the three paid source read rows, with raw
weights incorporated, have a nonzero exact determinant.

At the latest offsite donor \(a\) set \(v_a=t_a^2/2\);
take zero \(v\) at the preceding offsite donor \(b\).
Use the fixed true three-by-three minor to choose
the other three \(v_i\)'s so that \(dB\) kills all of
these actual eligible sources. Here \(d=\lambda TB-\lambda
T^2/2\) is nonzero only at the actual raw \(h\), so \(dB\)
reads a nonzero scalar multiple of this same receiver.
Pay the \(t\)-read at \(b\) by its only other later
nonterminal donor \(a\). Determine the required \(t^2\)
reads of the first three donors by the same genuine
source minor; this pays
\(\lambda T^2B-\lambda T^3/3\) on the size-seven eligible
space. For these first three donors use \(a,b\) as the
two additional receiving features \(t,t^2\); the
ordinary two-by-two determinant is nonzero. Finally
use the actual terminal to pay each unweighted row
sum in \(M\). No tap is attached to an earlier receiver.

The exact raw rows obtained are the original chronological
attachment \((I-BE)D+\sum_\alpha U^\alpha q_\alpha\)
with these raw taps. Their actual row sums are the prescribed
clocks. They give \(\lambda B=\lambda T\), the actual pure
penultimate \(d=-\lambda_h(1-h)^2 e_h/2\), and both
original third-cost null reads just specified.
Through ordinary size ten the usual rooted telescope follows:
there can be at most one child of size at least seven; the
others give their exact nominal monomial. The scalar and
three actual pure moment equations evaluate each
nontransport bracket exactly via its old-cardinal values and
the continuous Fubini primitive. At cost two the sole
nonnominal row is supported at the truthful/raw repaired
\(h\), zero on all required eligible bottom sources and on
the necessary junction brackets. At cost three its returned
\(dB\) and the higher ordinary moment difference are tested
on the **actual** eligible size-seven sources. This explains
the reduced construction; the independent full rational
rooted evaluations certify the literal ordinary order.

## 3. Exact scope and replay

Two independent tree recursions verify all **1,205** ordinary
conditions through order ten. Both find all 959 size-eleven
weights fail, with chain error
\[
 -4010272418316771705841502995258619/
  20389453508712182310722093001984000000\ne0.
\]
In particular this is exact order ten, not a claimed order
eleven or twelve. The same original replays verify for this
specific mesh that the true cumulative eligible size-eight
sources restricted to the five offsite donors have rank
five. A nonzero \(h\)-receiver annihilating those reads,
as needed in an order-eleven continuation of this pure
second-deviation chart, is not possible on the fixed mesh.
Changing the actual geometry or its rank is necessary.

Python 3, SymPy and python-flint (for loading the pinned
old source), with RK_RESEARCH_DIR for out-of-tree replay:

    sha256sum -c MANIFEST.sha256
    python3 -B build.py | cmp - build.log
    python3 -B trees.py | cmp - trees.log
