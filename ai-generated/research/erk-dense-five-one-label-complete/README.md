# All viable one-label dense-five forward heads have the same true scalar contact

This is a classification **within** the one-quadratic-defect
clock class of true full-frame eight-row dense-five forward
heads with a literal nonzero terminal primitive \(I_\theta D_F\).
It allows zero and repeated early clocks, signed internal
rows and arbitrary real nonzero scale.
The
[unequal-defect proof](../erk-dense-five-one-label-unequal/README.md)
already forces every nonzero quadratic defect at the sole
dirty clock to have the same value. Here we show:

* Any head with two physical such rough rows has **full
  actual \(B_5\)** at size six, and is ruled out in the
  specified cubic eight-site splice by the
  [full-rank gate](../erk12-twenty-f8-dense-five-full-rank/README.md).
* The same is true of distinct genuine late clean
  horizons in the one-rough-row head.
* The sole remaining case has the old **doubled** clean
  horizon \(v(\theta)\) and precisely the same actual
  size-six/prime-seven source spaces and unary endpoint
  identity as the prior finite asymmetric chart,
  even with a genuinely movable starter clock.

Thus the prescribed real F8/R6/S8 architecture is not
rescued by another one-label forward head. The
[finite asymmetric scalar search](../erk12-twenty-f8-dense-five-finite/README.md)
itself still remains, as do forward opening profiles
with four or five quadratic defect labels, and all
other stage architectures.

## Exact first-five classification from the real low kernel

Write \(L\) for the forward primitive, \(c=L\mathbf1\)
and \(C=\operatorname{diag}c\).
Use \(d=Lc-c^2/2,\ e=Lc^2-c^3/3,\ f=Ld\), and
\(G=Lc^3-c^4/4\). These are true nominal-zero words;
the kernel \(K\) of the full size-five decoder is
three-dimensional and not \(C\)-invariant by the
[general defect-label proof](../erk-dense-five-defect-label-pruning/README.md).

The first rough row at its nonzero clock \(a\)
has \(d=-a^2/2\). Any genuinely rough third row
would have to repeat the same \(a\) and the same
\(d\); its only nonorigin tap must then be zero
by its \(Lc\), so it would be a literal duplicate.
A zero clean third row also duplicates.
Thus the third row is clean at some nonzero clock,
not necessarily different from \(a\). Rescale this
clock to \(1\); then its literal tap into the
starter is \(1/(2a)\) and its actual \(f=-a/4\).
In particular \(d,f\) are independent.
If \(e\) were outside \(\langle d,f\rangle\),
the true \(Ce,Cf,Cd\) in the low kernel would
make it \(C\)-invariant. So necessarily
\[
            e=(2a/3)d+\lambda f,\qquad
                    \lambda=-2+4/(3a).
\]
An actual row with clock \(y\) and defect \(d_y\)
has its first two nonconstant low reads
\[
            Lc=y^2/2+d_y,\qquad
            L(c^2-\lambda d)=y^3/3+(2a/3)d_y .
\]
In the original rough column the two features
are \(a,2a/3\), and in the original clean clock-one
column they are \(1,1\). These independent columns
force a fourth rough row to duplicate the starter
(both right sides zero), or a fourth clean zero
or one to duplicate its earlier row. Therefore
the fourth row is clean at \(x\ne0,1\). Its actual
two nonorigin taps \(A,B\) obey
\[
           aA=x^2(3/2-x),\qquad B=x^2(x-1).
\]

If \(x\ne3/2\), the second actual clean \(f\)
is nonzero, so \(K=\langle d,f,Cf\rangle\) already
by its restrictions on the four raw rows. Put
\(\widetilde G=G+2af-(a^2/2)d\).
The exact first-row values force
\[
 Lf=\frac{C-1}{3-2x}f,\qquad
 \widetilde G=
     \left(\frac1a+\frac{(x-1)(C-1)}{a(3-2x)}\right)f .
\]
These are identities on all eight original rows:
the basis \((d,f,Cf)\) is independent on the
known prefix. On the fifth row, with the true
four nonconstant reads composed with these
compensated features, the augmented determinant
in the three actual previous nonorigin taps
is a nonzero factor at a proposed clean
\(y\) times \(y^2(y-1)(y-x)^2\).
The only clean \(y\)'s are \(0,1,x\).
For a rough candidate \(y=a,d_y=-a^2/2\)
all four compensated targets are zero.

For a nonduplicate in **either** branch, a
homogeneous difference must be nonzero.
The first two moment equations leave the single
tap difference proportional to
\((3x(x-1)/a,-x(3x-2),1)\).
Its two actual remaining \(Lf,\widetilde G\)
requirements force \(x=y=2\) (the replay
checks the exact polynomial factors).
Thus the fifth row is at two, with the
fourth already clean at two. It may be
a clean repeat (the standard branch), or a
**rough repeat**, necessarily \(a=2\).

If \(x=3/2\), \(f\) is zero there but \(Lf\)
is nonzero. On the first four rows \(d,f,Lf\)
are independent, giving instead
\(K=\langle d,f,Lf\rangle,\ Cf=f\), and
\(\widetilde G=f/a+Lf/(2a)\).
At a fifth clock \(y\ne1\), \(f_y=0\)
kills the actual starter tap. The actual
clean residual is then
\(-y^2(2y-3)^2/16\); the survivors are
old literal duplicates. A rough \(y=a\ne1\)
has two zero compensated pure targets
and also duplicates.
At \(y=1\) the two moments and
\(\widetilde G\) features on the three
actual nonorigin columns have determinant
\(3a/32\ne0\). The unique clean and
(if \(a=1\)) rough solutions are the
earlier literal rows. Thus \(x=3/2\)
allows no genuine fifth row.

## The genuinely rough extra copies force full size-six rank

In either viable first-five branch the
difference between the two allowed repeated
fifth rows can be normalized to one using
actual invertible lower-triangular mixing at
their common clock with matching \(d\).
On the two mixed rows all true incoming
factors from children through size two agree.
There can be at most one larger child in
any product through size six, so the true
rooted vectors conjugate through that size
and the entire decoded size-six span is
unchanged. In the clean branch the mixing
uses the two clean clock-two rows; in the
rough branch it uses the initial rough row
and the later rough repeat. This is actual
same-clock mixing, not a nominal substitution.

The new rough-repeat low core is literally
\[
 [];\ [2];\ [3/4,1/4];\
 [-1,-1,4];\ [6,3,-8,1] .
\]
Here \(d=-2\) on two physical rows at clock
two and zero elsewhere. The actual \(f\)
differs on the two rough copies.
A fourth raw row at clock two would have
through-five rank at most three there
(\(1,d,f\)), and is forbidden.
The released sixth row at \(u\) has unique
five-feature pivot \(12(u-2)\); \(u=0,1\)
are literal duplicates.
Take the seventh row at \(w\ne2\) and let
\(k\) be its actual tap from the sixth.
The other taps are the exact solution on
the preceding original five features.
For distinct \(u,w\notin\{0,1,2\}\),
the true terminal weight kills \(d,f,Cf\).
Its five aggregate scalar weights integrate
degree four on \(0,1,2,u,w\). The
remaining true \((C-2)f\) read at \(k=0\)
is \(\theta^3(3\theta^2-15\theta+20)/30\ne0\).
Therefore \(k\ne0\) in any actual endpoint.
If \(w=0,1\) a zero \(k\) would instead
duplicate, so it is again excluded.
The actual six-coordinate determinant on
\((d,f,Cf,C^2f,L(Cf),Lc^4-c^5/5)\) is
\[
                       -8ku^3(u-2)^3(u-1)^2(u-w)/5 .
\]
It is nonzero at every such distinct pair.
For \(w=u\), \(k=0\) would duplicate the
sixth. Replace the last determinant
column by the **actual** \(df\), which
gives the minor
\[
              2ku^4(u-2)(u-1)^2(3u^2-15u+20)\ne0 .
\]
Here \(df=(Lc)(Ld)-C^2f/2\) is a true
size-six zero-model source from a two-child
root (sizes two and three), not a nominal
degree count. It is precisely the additional
response missing in the one-rough-row head.

In the other first-five branch the two
clock-two copies are clean and the starter
is the only rough row so far.
The actual fifth low core is
\[
 [];\ [a];\ [1-1/(2a),1/(2a)];\
 [-2+2/a,-2/a,4];\
 [5-4/a,4/a,-4,1].
\]
A third **clean** row at clock two would
have only the two physical reads \(1,f\)
on three clean coordinates at that clock;
if \(a=2\), no fourth total row there is
allowed by the three local reads \(1,d,f\).
The sixth row cannot add a rough copy:
if \(a=2\) it would violate this rank,
and if \(a\ne2\) its compensated pivot
\(3a^2(a-2)\ne0\) makes the exact rough
targets the literal starter duplicate.
Thus raw row six is clean at
\(u\notin\{0,1,2\}\), where zero/one
duplicate via its actual feature solve.

If the seventh row is rough, its clock is
\(a\ne2\); solve the four zero compensated
targets plus row sum using the free
actual tap \(k\) from the sixth. The
resulting true \(f\) at that row is
\(-a k u(u-2)(u-1)/(a-2)\).
Here \(k=0\) would duplicate the starter.
The size-six determinant on
\((d,f,Cf,C^2f,L(Cf),df)\) is
\[
                -a^9ku^3(u-2)^3(u-1)^2/[64(a-2)]\ne0 .
\]
This still holds when \(a\) equals \(u\)
or \(1\). All actual frame cases with a
second physical rough row are thereby
covered. The terminal row itself is honest
through all incoming derivatives to size five
by its literal \(I_\theta D_F\), hence not rough.

In these determinant tests, every true
nominal-zero column vanishes at the origin
and the truthful terminal row.
The three new independent internal directions
modulo \(\ker D_F\) give all three degree-at-most-four
endpoint-zero discrepancies; the actual size-six
bush adds the fourth, degree-five direction.
Thus the preceding cases really do have full \(B_5\).

## The clean survivors have exactly the previous contact

For the last one-rough mechanism, raw6/7
are both clean. Changing the starter from
\(2/3\) to any nonzero \(a\) rescales its
coefficient in each later row inversely and
compensates the origin for row sum.
The unique actual low tap solves respect
this substitution for every allowed free
seventh tap. Indeed \(f\) scales by the
starter ratio, the old \(Lc^2\) and
\(Lc^3\) differences are the corresponding
multiples of \(f\), and \(Lf\) uses no
starter entry of \(f\) at all.
The terminal row's starter weight is zero
because \(d\) lives only there, so it is
unchanged as a covector, and the full decoder
annihilates the starter coordinate. With
the clean distinct \(u,w\), the
[previous release determinant](../erk12-twenty-f8-dense-five-full-rank/README.md)
and terminal contrast therefore carry over
by nonzero scalar multipliers (if \(w=0,1\)
the zero free tap is already a duplicate).
All such distinct pairs have full \(B_5\).

In the remaining case \(u=w=v\) the true
old scalar rule on \(0,1,2,v\) forces the
same \(v(\theta)\) by its degree-four
nodal integral. A nonzero seventh tap
is the same invertible clean duplicate
mixing, so normalize it to one.
At the two clean rows of either equal-clock
pair \(z=2,v\), with distinct actual
\(f_1,f_2\), the decoded value of a
general actual old vector \(w\) is
\[
          (D_F w)(z)=\frac{f_2 w_1-f_1 w_2}{f_2-f_1}.
\]
This follows from the full physical frame:
the two equal-clock stage values differ
only in their \(f,Cf\) contributions.
The differences are nonzero for a full
frame, and no possibly singular chosen
global decoder pivot is used.

In unscaled variables put
\(\omega=v^3(3v^2-15v+20)/16\).
The exact interval reads at these two
pairs are:

| True input | Decoded at \(2\) | Decoded at \(v\) |
| --- | ---: | ---: |
| \(C^2f\) | \(0\) | \(0\) |
| \(L(Cf)\) | \(a/3\) | \(\omega a/3\) |
| \(Lc^4-c^5/5\) | \(4/15\) | \(4\omega/15\) |
| \(C L(Cf)\) | \(2a/3\) | \(\omega v a/3\) |

Through actual size six, the bush defect and
the first three decoder inputs in the table
span the source space. This follows by
splitting the original root types: unary
size-five children add \(L(Cf)\) and the
pure primitive discrepancy; leaf prefixes
add \(C^2f\); a size-three/size-two mixed
root may also add \(df\), which is **zero**
in this one-starter case; other products
use powers of \(d\) localized on that
starter and already killed.
The \(C^2f\) direction is independent
modulo \(K\) because \(f\) is live at the
three distinct labels \(1,2,v\).
The nonzero equal-pair read of \(L(Cf)\)
shows it is independent of this direction
and \(K\), all of which have zero at the
two decoder readings.
The bush adds the degree-five direction.
After scaling to terminal clock one, the
exact true \(H\) is therefore
\[
 H=\{h\in B_5:h(v/\theta)=\omega h(2/\theta)\}.
\]
For the combined span, the actual \(C L(Cf)\)
is a prime size-seven source (size-five
child and a leaf); its contact is
\(a v^3(v-2)(3v^2-15v+20)/48\ne0\).
The size-seven bush supplies degree six,
giving the full \(B_6\). The true unary
size-six parent's endpoint is still
\(I_1h\) by the literal final row.
These are exactly the source inputs needed
for the earlier finite scalar chart.
No assumption on the original \(\theta\)-only
generator's Gaussian pivot list remains.

## Replay

Run **SYMPY_GROUND_TYPES=flint python3 -B replay.py**
and **sha256sum -c MANIFEST.sha256**.
The exact replays verify the original first-five
causal factorization, literal early/late rough
minors, and the two actual decoded pair reads.
The enclosed independent literal example is
a rational dense-five head in the genuinely
two-rough family, with all 17 original low
derivatives exact and size-six rank four.
It is **not** a new ordinary-order-twelve
tableau.
