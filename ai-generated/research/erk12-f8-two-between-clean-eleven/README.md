# Two receivers between genuinely cubic-clean twins yield a literal real 20-stage order-11 tableau

This is a different physical chart from
the [quadratic-rough resonance obstruction](../erk12-f8-two-between-rough-resonance-veto).
Keep the canonical guarded dense-F8 head
at \(\theta=3\), three actual signed old
pairs at \(0,a,b\), two silent scalar
endpoints, and their five literal fusions.
Use actual reverse chronology
\[
                     p_1,\ s,\ u,\ p_2,\ t,\ r,\ldots .
\]
Here both \(p\) copies are individually
**true through every length-three old word**.
They are not duplicate physical stages:
their first actual separation is a genuine
homogeneous fourth zero-decoder input.
The actual \(p_2\) uses both \(s,u\),
and \(u\) uses \(s\), nontrivially.
Both scalar endpoints and all three old
signed fusions are checked in the original
primal transpose. There are
\(8+6+11-3-2=20\) distinct strict rows.

## The exact field, clocks, and physical pure/latent separation

In physical units use
\(p=1/5,\ s=3/10,\ u=2/5,\ t=29/50\)
and two actual signed mates \(a=1/25,\ b=13/100\).
The final two scalar nodes are the real roots of
\[
 Y^2-\frac{37994219213764}{22282619964893}Y
     +\frac{1767383164760201}{2451088196138230}.
\]
They are in the rational brackets
\((.776,.777)\) and \((.928,.929)\),
with the former chosen for the literal
shared old \(r\). The code checks all ten
exact cardinal masses strictly positive
and each degree through eleven.
All signs are exact over the real
quadratic field.

In the old \(p=1\) scale, the first
\(p_1\) pays the real
\((1,1/2,1/3,0)\) moments on its
three old predecessors at \(0,a,b\),
where the actual early \(b\gets a\)
tap is \(b(b-a)/(a(2-3a))\).
Its true primitive on \(Cd\) is nonzero.
The actual \(s=3/2\) row has only
origin and \(p_1\) taps \(3/8,9/8\).
The genuine \(u=2\) row reads origin,
\(p_1,s\) with nonzero \(u\gets s=8/9\).
Both are true on the cubic frame.

The two original old dirty taps of
\(p_2\) cancel those in \(p_1\) in
the half-mass pool. Its own real
\(p_1,s,u\) taps pay the bare cubic
moments and a pure nonzero \(c^3\)
defect in the weighted fourth reader.
Its actual \(Cd\) primitive is the
opposite of \(p_1\)'s.
Consequently the true homogeneous
fourth input \(L(Cd)\) has **zero**
decoder polynomial and nonzero
twin contrast. In contrast, even
adjoining \(c^4\) leaves the old
cubic rank at six: that pure power
cannot distinguish the two equal
clocks. Adjoining the genuine
\(L(Cd)\) gives rank seven.
The actual independent annihilator
is \(\mu=e_{p_1}-e_{p_2}\).

The direct scalar difference rows
on the **full seven old columns** are
\(z_i m(D_R)_3+\Lambda_i\mu\),
where \(z\in RP_1\) pays cubic words
and \(\Lambda\in RP_2\) is the true
nonzero profile. In particular
\(\Lambda_s\) is \(9/16\) in
normalized old units, not the
nominal zero of the rough
\(C^2d\) computation.
At \(t,r\) the original low solve
uses the actual four distinct
predecessor value clocks \(0,p,s,u\).
The measured split between \(p_1,p_2\)
changes the true fourth \(\mu\)
amplitude while preserving all
those real cubic reads.
The code independently binds the
whole direct row after this split.
The genuine fourth deficit span
has rank two and adjoining the
actual latent value raises it to three.

## Literal original order check

The last three unshared rows have
nine possible earlier innovation
taps; the already paid direct latent
profile is not fitted there.
The genuine length-four H system
has exact rank six and consistent
right-hand side; all actual original
lower \(L,Y\) data and H reads are
replayed before transposing.
After the five exact row/column
fusions, \(p_2,u,s,p_1\) are
distinct primal rows \(13,14,15,16\)
(zero-based).
Both independent rooted recursions
verify all **3,047** original
conditions through **size 11**.
The true size-12 tree
~~~text
[[][][][][][[][][][][]]]
~~~
has exact nonzero normalized error
about \(7.863157009302\cdot10^{-5}\).
This is an order-eleven comparison,
not a tighter ERK12 stage bound.

## Replay

Python 3 and SymPy. Set RK_RESEARCH_DIR
to the canonical research tree if working
outside it.

~~~sh
set -o pipefail
SYMPY_GROUND_TYPES=flint python3 -B clean.py | cmp - physical.log
SYMPY_GROUND_TYPES=flint python3 -B partitions.py | cmp - partitions.log
sha256sum -c MANIFEST.sha256
~~~
