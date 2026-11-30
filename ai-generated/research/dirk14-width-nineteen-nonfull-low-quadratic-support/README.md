# Real DIRK14 width nineteen: the non-full staircase requires at least thirteen quadratic labels

**Result.** Any original real ordinary width-19 lower triangular
order-14 tableau with \(E_{11}\) non-full has \(C(2)\), \(c_s\ne1\),
\(D_1=0\), full \(E_{12}\), and \(d=D_2\) supported on at least
**thirteen distinct actual numerical abscissae**. Its true cubic
is jointly silent. The new conclusion here is the exclusion of
the whole zero-pooled \(d\) alternative, which, in particular,
contains every \(r_d\le12\). This is not a full non-full
staircase or unrestricted width-19 exclusion.

Use the independent
[original \(C(2)\) proof](../dirk14-width-nineteen-nonc2-fifth-head-closure/README.md),
[terminal-one exclusion](../dirk14-width-nineteen-nonfull-terminal-one-exclusion/README.md),
and [nonterminal hidden-cubic ingress](../dirk14-width-nineteen-nonfull-hidden-cubic/README.md).
In original chronology they give the actual first zero stage,
\(F_6\) rank five, \(F_7=F_6+CF_6\) rank six, neither pure
space invariant, and the actual ordinary ranks
\((e_6,\ldots,e_{12})=(12,14,15,16,17,18,19)\).
The genuine signed flag \(M_j=\operatorname{Ann}E_{13-j}
=dP_{j-2}(1-c)\) holds for \(2\le j\le6\), with \(r_d\ge6\).
There is no claim \(M_7=dP_5\). The true cubic makes
\[
          K=\{u:u_1=0,\ b\odot u=d\odot u=0\}\subset F_6
\]
a nonzero invariant coordinate ideal. The exclusion of the
actual forward first coordinate in \(K\) is retained throughout.

## 1. All zero \(d\) pools give a larger true head strip

Assume all numerical \(d\) pools \(\sum_{c_i=x}d_i\) vanish.
For \(r_d\le12\) this follows from \(d\) killing scalar
degree through eleven and the true label cardinals.
Conversely each \(d\)-active clock in the zero-pooled case
needs at least two actual \(d\)-active physical rows, so
\(r_d\le9\) at width 19.

Let \(U\) be the largest clock-invariant subspace of \(F_6\).
Then \(1\le z=\dim U\le3\) by \(K\subset U\) and the actual
outgoing three-detector Hermite cut, regardless of signs
of individual weights or clock ordering. Write \(r=5-z\).
The single clock exit and the noninvariance of \(F_7\) give
the true real one-head band
\[
 F_6=U\oplus wP_{r-1}(c),\qquad
 F_7=U\oplus wP_r(c),\qquad
 Z_8:=F_7+CF_7=U\oplus wP_{r+1}(c).
\]
This is the single-exit cyclic compression of the real
symmetric diagonal clock operator, as used in the
[terminal-one proof](../dirk14-width-nineteen-nonfull-terminal-one-exclusion/README.md).
In particular \(\dim Z_8=7\). The actual \(U\) splits into
clock-local subspaces by finite spectral interpolation.

All whole-site constants are in \(E_7=\operatorname{Ann}dP_4\)
by the zero \(d\) pools. In particular \(C P_7(c)\subset E_7\).
But \(E_7\) is not clock-invariant: its annihilator \(dP_4\)
is not invariant at \(r_d\ge6\). Thus \(CF_7\) is not contained
in \(E_7\). This also proves that \(P_7(c)\cap Z_8=0\):
\(P_7(c)\cap F_7=0\) is the anchored real P6 test;
if a scalar vector were in \(Z_8\setminus F_7\), its one
extra direction would instead lie in \(E_7\). Hence the
actual \(E_8=P_7(c)\oplus Z_8\), accounting for all 15 ranks.
For \(j=8,9,10,11\) the true \(E_j\) likewise cannot be
clock-invariant, since its annihilator is a shorter \(d\)
polynomial band on the same at least six labels. Each
successive *unit* ordinary extension is therefore by
\(C E_j\), which adds just another head power because
\(C P_7(c)\subset E_7\) and \(C U\subset U\).
Consequently, at the indicated actual grades,
\[
                E_j=P_7(c)\oplus U\oplus wP_{r+j-7}(c),
                      \qquad 8\le j\le12 .
\]
Only \(E_{12}\), not \(E_{11}\), is full.

Put \(\delta_x=\sum_{c_i=x} d_i w_i\). It is nonzero at
**every** \(d\)-active label. Indeed \(d\) kills each
clock-local \(U_x\), since \(U_x\subset E_{11}\); its sum
at that label is zero. If \(\delta_x=0\) as well, \(d\)
restricted to the block kills its constant, \(U_x\), and
\(w\); but the genuine full \(E_{12}\) restricted to the
block is spanned by exactly these directions, contradiction.
On the other hand the true \(E_{11}\) chart annihilation
gives
\(\sum_x\delta_x x^k=0\) for \(0\le k\le r+4\).
Vandermonde thus requires
\[
                        r_d\ge r+6\ge8 .
\]
This argument counts actual active labels, not labels at
which a chosen scalar numerical projection survives.
It uses no \(M_7\) pure-band claim.

## 2. Zero pools force the entire fourth grade onto physical ghosts

The only remaining raw label counts in this zero-pooled
branch are 8 and 9. There are at least \(2r_d\ge16\)
physical \(d\)-active rows and at least one genuine
coordinate ghost from \(K\), so there are at most two
physical \(b\)-live, \(d\)-clean rows. Ordinary real
degree-thirteen quadrature requires at least seven
distinct pooled \(b\)-live labels by the positive
deg-\(\le12\) square of a hypothetical six-node hull.
At at least five such labels the partial sum of \(b\)
over its \(d\)-active rows is nonzero: removing the
at most two \(b\)-live clean physical rows can affect
only their at most two labels.

For every \(f\in F_4\), \(d f=dP_4(1-c)\) is genuine
because \(d\) kills \(F_4 E_7\subset E_{11}\), and
\(b f=dL_2(1-c)\) is genuine at \(4+9=13\).
Thus \(f\) equals \(P_4\) on all actual \(d\)-rows.
It vanishes on \(b\)-live, \(d\)-clean rows by the
second equality. Summing that equality at each
label gives zero, so at the indicated five labels
\(P_4\) times the partial nonzero \(b\) pool is zero.
Hence \(P_4\equiv0\), \(df=bf=0\) pointwise, and
\(F_4\subset K\). There are at least two actual
coordinate ghosts since \(f_4\ge2\). This immediately
excludes \(r_d=9\), which occupies at least eighteen
physical rows and leaves at most one.

At \(r_d=8\), the prior bound \(r_d\ge r+6\) forces
\(r=2,z=3\). The true head caps are now
\(F_6=U+wP_1\), \(F_7=U+wP_2\).
Applying \(C^2 F_4\subset F_6\) and comparing the
independent head powers (available in full \(E_{12}\))
shows \(F_4\subset U\). If \(f_4=3\), \(F_4=U\)
would be invariant and its outgoing two-detector
bound would require \(f_5\ge5\), contrary to \(f_6=5\)
and strict growth. Thus \(f_4=2\) and \(f_5=3\) or 4.
Similarly \(CF_5\subset F_6\) forces \(F_5\subset U+w\).

## 3. The actual fifth rank three is impossible

If \(f_5=3\), \(F_4\) is not invariant since that would
force two outgoing directions. If \(\dim K=2\), this
would contradict \(F_4=K\); therefore \(\dim K=3\)
and \(U=K\), all three literal coordinate ghost axes.
Then \(F_5=F_4+CF_4=U\) by the true single increase.

Take the first two physical debuts \(a,t\) of distinct
nonzero outside-mask clocks. They exist by ordinary
quadrature (all three exact ghost weights are zero).
For \(p=x(x-a)(x-t)T,\ \deg T\le1\), use the vector
equal to \(p(c)\) on these physical ghost axes and
zero off them. It is in \(U\), agrees with \(p(c)\)
through the second actual debut, and its \(A\)-image
reads \((Jp(a),Jp(t))\) at the two debuts: the true
degree-five discrepancy of \(A p(c)\) lies in \(F_5=U\)
and vanishes there. The two values have rank two
on \(\mathcal P_1\), since their simultaneous
vanishing would make \(\deg Jp\le5\) have distinct
double roots at \(0,a,t\). Yet the actual two-tap
map on \(U\) kills \(F_4\) since \(AF_4\subset F_5=U\).
It can have rank at most \(\dim U-\dim F_4=1\),
contradiction. The agreement and taps are through
the complete physical prefix, including repeats.

## 4. Actual fifth rank four yields the impossible single head

Now \(F_5=U+\mathbb R w\) by the grade-five cap and
\(f_5=4\); both \(U,w\) are actual grade five.
First \(b\odot U=0\) pointwise. For a member of this
invariant subspace localized at one site, its true
\(b u\in M_6=dP_4\) is supported there. The other
seven \(d\)-labels annihilate its multiplier, so
it is zero. This proof holds at original weights
individually, not just their sums.

We show \(U=K\). If not, choose a nonzero local vector
\(u\in U\setminus K\), subtracting all its actual \(K\)
coordinates (there are at least two genuine ghost axes).
After this subtraction it is supported on the \(d\)-rows
of a single label with \(b=0\) there, since \(bU=0\)
pointwise and every \(U\) has true first coordinate zero.
In the whole tableau there are at most seventeen dirty
rows, because \(\dim K\ge2\). Hence each of the eight
dirty labels is a double or a triple, with at most one
triple. Both \(u\) and \(u^2\) are killed by \(d\)
(genuine \(F_5,F_{10}\subset E_{11}\)). A vector supported
on one dirty coordinate would then be zero. If its
support uses exactly two dirty coordinates, the two
identities
\(\alpha u_1+\beta u_2=\alpha u_1^2+\beta u_2^2=0\)
with \(\alpha,\beta,u_1,u_2\ne0\) force \(u_1=u_2\)
and \(\alpha+\beta=0\). Thus at a dirty double the
local axis is constant on the pair; at a dirty triple
a two-coordinate support is impossible, because the
triple's total \(d\) pool is zero and its third \(d\)
entry is nonzero.

The remaining triple possibility has all three \(b=0\)
and all three \(d\ne0\), with \(u\) nonzero on all.
The indicator of just these three dirty coordinates
is genuinely in \(U\): it annihilates \(dP_4\) by the
zero \(d\) pool, has zero \(b\) tests and true origin
coordinate (the three coordinates were all nonzero
in \(u\)), so belongs to \(F_7\). Its invariant line
is then in \(F_6\) because \(CF_6\subset F_7\) and
\(C:F_7\to E_8/F_7\) has kernel \(F_6\).
It is therefore in the maximal \(U\).
In either case we obtained a grade-five indicator
of **all** \(d\)-rows at that label, with no others
needed. Its product with actual grade-five \(w\) has
grade ten and must be killed by \(d\). But this is
exactly the nonzero local \(\delta_x\) of §1.
The contradiction establishes \(U=K\).

Thus there are three true coordinate ghost masks, each
already in \(F_5\). Subtracting their actual coordinates
from \(w\) makes \(w=0\) on the masks while retaining
its grade and strips. The
[paid refunded fifth-debut obstruction](../../lower-bounds/proof-dependencies/dirk_grade_five_single_head_refunded_fifth_debut_through_seven_20261123.md)
applies exactly to these actual masks, \(w\in F_5\),
and the true outside-mask linear/quadratic \(F_6,F_7\)
head traces. It allows at most four distinct nonzero
unmasked physical clocks. Exact degree-thirteen
quadrature needs at least seven distinct nonzero
pooled weighted labels: if there were at most six,
multiply the square of their hull by \(x\), whose
degree at most thirteen is paid and integral strictly
positive. All mask weights are literally zero.
This is the final contradiction.

Hence no zero-pooled quadratic case remains. Interpolation
makes \(r_d\le12\) zero-pooled, proving the stated
unconditional \(r_d\ge13\) reduction. The open high-support
chart is not resolved by a zero-pooled argument.

## Exact replay and Lean boundary

~~~sh
python3 -B verify_inputs.py --repo /path/to/RKResearch
python3 -B replay.py
lean -j1 LowQuadraticSupport.lean
sha256sum -c SHA256SUMS
~~~

The exact replay independently enumerates dirty-block sizes,
ghost/clean physical budgets, and computes detector Hermite
ranks over rational sample clocks. Module-style Lean checks
the integer budgets and the general ring eliminant for two
dirty amplitudes. The proof above uses the Hermite root-count
argument for arbitrary real clocks, not merely the rational
samples; physical stage chronology, real rank, and inherited
paid flags are mathematical, not a native whole-tableau proof.
