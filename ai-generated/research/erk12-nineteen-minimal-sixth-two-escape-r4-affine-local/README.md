# Effective affine roots and rational affine heads in the ERK12 rank-one two-escape case

**Result.** At strict real width nineteen, ordinary rooted
order twelve, \(f_5=5,f_6=6\), forward head length \(r=4\),
\(f_4=3\), suppose \(\dim(W+WC)=8\) for
\(W=\operatorname{Ann}(E_6)\), and the actual
\(\ell=bA-b(I-C)\ne0\) has at least seven active labels.
Let \(v=Ad\) have a nonconstant affine coefficient \(R=X-\xi\)
in its canonical head modulo \(U\), and let \(P\) be its
degree-at-most-three actual fit on the \(\ell\)-active sites.
Then the following cases are impossible:
* \(P(\xi)\ne0\), including an actual quiet \(\xi\) mismatch
  with a nonzero canonical head read;
* \(P=RH\) and either an unequal active pair at \(\xi\), or
  \(\xi\) is an effective quiet label defined below.

The only remaining affine case has \(P=RH\), the head
\(w=H(c)\) on every active site, and \(\xi\) not effective
on the quiet side. No other rank or smaller support is
included. The unrestricted interval remains **19–21**.

Use actual grade equal to rooted size minus one.
The [rank-one ingress](../erk12-nineteen-minimal-sixth-rank-one-core/README.md)
gives \(U=\mathbb R d\), the true uniform quadratic
mask at one nonzero clock \(\theta\), and actual
\(v=Ad\in F_3\setminus U\) vanishing on that entire
mask. The [exact affine census](../erk12-nineteen-minimal-sixth-two-escape-structure/README.md#3-affine-first-head-in-rank-one-exact-active-multiplicities)
gives the numerical fit \(v=P(c)\) on each
\(\ell\)-active physical stage. The zero fit is already
[excluded](../erk12-nineteen-minimal-sixth-two-escape-folded-reverse/README.md#3-two-uniform-zero-fit-exits).
Write \(F_5=U+wP_3,\ F_6=U+wP_4\) in terms
of the canonical head, with no promotion of \(w\)
to lower than genuine grade five.
Throughout \(P\) without a subscript denotes the
particular scalar fit; \(P_j\) is a polynomial space.

## 1. Exact square and the quiet kernel with five genuine mismatches

We can take \(v=R(c)w\) everywhere numerically.
If \(\theta\ne\xi\), the old \(U\)-part and \(v=0\)
make \(w\) uniform on the mask; gauge \(w=0\) there
by a true \(U\)-column. If \(\theta=\xi\), the old
\(U\)-part in \(v-R(c)w\) is already zero, as seen
on the nonzero mask. In particular no uniformity
of \(w\) is imposed in the latter case.

The true \(v^2\in F_6\) has a form \(u+wQ_4(c)\).
On the active nonpole labels use \(v=P(c)\)
and \(Rw=P\). At every such label where
\(P\ne0\), this gives \(Q_4=RP\);
there are at least eight such distinct labels
(at least eleven nonpole, and \(\deg P\le3\)).
Thus \(Q_4=RP\) as polynomials.
Since \(v=Rw\) on the full tableau, the mask
read of the difference forces \(u=0\);
consequently
\[
                               v^2=vP(c)
\]
everywhere. Clear \(P(c)-v\) on the uniform
mask by actual grade-two \(d\), and call the
true grade-three corrected input \(g\).
Its model is \(P\). It is zero on all active
sites and on the entire actual mask.

In the rational case \(P(\xi)\ne0\), the
thirteen active labels are distinct and nonpole.
An \(E_7\) column \(f(c)+u+wQ_5(c)\) zero
on the active sites gives \(Rf+P Q_5=0\)
polynomially by degrees at most eight.
Coprimeness forces \(Q_5=R Q_4\), then
\(f=-P Q_4\). The corresponding \(E_6\)
comparison uses degrees one smaller.
Thus the exact quiet kernels are
\[
                \mathbb R^S=U+gP_4,\qquad
                E_6\cap\mathbb R^S=U+gP_3
\]
where \(S=\{i:\ell_i=0\}\).
The same formulas hold when \(P=RH\) and
there is an unequal active pair at \(\xi\):
on the at least eleven nonpole labels one
has \(f+H Q_5=0\) identically; comparing
the unequal pair then gives \(Q_5(\xi)=0\).
Repeat at grade six for its kernel.

In both of these cases the whole quiet plane
has dimension six and is \(U+gP_4\).
On the mask only \(U\) has nonzero reads and
it supplies a uniform read, so the mask is
a single original physical axis.
Every quiet offmask site has \(g_i\ne0\),
else the whole quiet plane would vanish there.
Thus these are five physical mismatches; their
clocks are individually distinct, since the
full quiet plane has local dimension only one
over \(U\) and the mask is already cleared.
On each mismatch \(v_i=0\) by the exact square,
and \(g_i=P(c_i)\ne0\).
At a nonpole mismatch \(R\ne0\) forces \(w_i=0\)
and hence true through-six pure silence.
When \(P(\xi)=0\), no mismatch is at \(\xi\).
In the rational case, at most one quiet mismatch
can have \(\xi\) clock and nonzero \(w\).
This last possibility is dealt with separately
in §3; no honesty is asserted there.

Still in either of these two geometric cases,
for any chosen mismatch \(i\) its literal axis
is in true \(E_7\). Its scalar model \(F_i\)
has form \(P Q_4\) by the above comparison.
On any mismatch (including the rational pole),
the full \(E_7\) correction in this representation
is \(u+vQ_4(c)\), so it vanishes there.
Consequently \(F_i\) is a nonzero multiple of
\(P\) times the hull of the **other four**
mismatch labels. This actual axis model does
not require the full \(F_6\) to be silent at
the rational pole.

## 2. The effective quiet affine root, and the honest five-mismatch exit

There remains the factored case \(P=RH\),
\(w=H(c)\) on **all** active sites, with \(\xi\)
effective on the quiet side. Define the
numerical \(k=H(c)-w\).
The true quiet \(E_7\) plane is \(U+kP_5\)
by polynomial comparison on the twelve
active sites; the grade-six kernel is \(U+kP_4\).
There are six effective quiet labels, meaning
the local \(k_t\) read is independent of \(U_t\).
By premise one is \(\xi\).
On every quiet offmask site not at \(\xi\),
the full quiet plane forces \(k_i\ne0\),
hence \(g_i=R(c_i)k_i\ne0\).
The actual square then gives \(v_i=w_i=0\),
so such mismatches are through-six honest.
There is precisely one offmask mismatch per
nonpole effective quiet label, again by the
full local plane \(U_t+\mathbb R k_t\).
If the mask has a nonpole label, its \(k\)-read
is uniform after the true gauge, so the whole
quiet plane forces a single literal mask there. Thus \(g\)
is supported on five original slots at five
distinct clocks; it vanishes on the entire
\(\xi\)-fibre. If \(\theta=\xi\), no literal-mask
claim at that skipped fibre is made.

If \(P(0)\ne0\) in this case, then \(\xi\ne0\)
and the origin is a genuine mismatch: its
\(v_1=0\) forces \(\ell_1=0\) by the fit.
For its literal \(E_7\) axis, the active
comparison gives \(p_0=H Q_5\).
On the quiet plane its representation is
\(u+kQ_5(c)\) up to sign convention for the
pure component. Its read is zero at the
effective \(\xi\)-fibre, so \(Q_5(\xi)=0\).
Thus \(p_0=P Q_4\), and at the other four
actual \(g\)-mismatches it is zero
since both \(U,w\) are zero there.
This is just the honest five-mismatch
origin model as in §1.

Here is the reusable scalar exit for all
the honest five-mismatch cases of §§1–2.
Each of their five nonzero original \(g\)-reads
is through-six silent. If \(P(0)=0\),
the genuine \(g,Cg,C^2g\) at the first original
mismatch give three zero primitives of
\(P/X\in P_2\) under \(X\,dX\), violating the
positive rescaled square. Otherwise original
origin is one mismatch. The first two actual
positive marks at the first nonzero clock \(x\)
give \(\int_0^x XP=\int_0^x X^2P=0\).
Degrees at most one are impossible by the
same square. At the second nonzero mismatch
\(z\), the true \((C^2-xC)g\) gives
\(\int_0^z X(X-x)P=0\), independently of
either early output weight.
The true \(q=b\odot g=bP(C)-b\odot v\)
has support on just living mismatches (all \(U\)-directions lie pointwise on zero \(b\)).
Here \(b\odot v=\ell B_2(c)\) with
\(B_2\in P_2\): \(v,Cv\) actually lie in
\(F_4\), so use their two real \(E_7\)
annihilator comparisons. Thus
\(qA-b(\mathscr J^-P)(C)\in L_4=\ell P_3\),
and at the last living mismatch \(y\)
one has the true upper \(\int_y^1 P=0\).
The true \(P\)-weighted quiet moment in the
following scalar transfers is just the ordinary
moment of \(g\) against scalar \(P_8\),
retaining its actual living support.

The truthful \(p_0=P\) times the four-other
mismatch hull is of degree \(\deg P+4\).
It is in the unweighted shifted Legendre
span \(\mathscr L_5,\ldots,\mathscr L_{\deg P+4}\)
if \(b_1=0\), or the weighted
\(J_4,\ldots,J_{\deg P+4}\) span otherwise,
from its grade-seven \(P_4\) moments.
For quadratic \(P\), these are exactly the
[unweighted or weighted quadratic scalar tests](../erk12-nineteen-minimal-sixth-two-escape-r3-quadratic/README.md#2-the-full-degree-two-split),
now using the true dyad of lower marks and
the upper mark as needed; the quadratic
origin-raw test uses only the first \(x\).
For cubic \(P\) the same true models and
primitives are the
[unweighted raw-origin cubic](../erk12-nineteen-minimal-sixth-two-escape-r3-cubic-raw-origin/README.md#2-exact-lower-projection-and-a-finite-integral-model)
or
[weighted second-forward cubic](../erk12-nineteen-minimal-sixth-two-escape-r3-cubic-five-live/README.md#2-exact-elimination-of-the-second-forward-scale)
scalar tests.
The positive order-eight quiet hull gives
at least four living quadratic sites and
at least three living cubic ones. If cubic
and the origin is living, three would make
\(P S_3^{\rm live}\) fixed shifted \(\mathscr L_6\)
with a root 0, impossible; hence at least four.
Thus \(y\) is distinct from \(x\) in every
upper use and from \(x,z\) in the weighted
cubic. No requirement of all-five liveness
is imported from the scalar packets.

## 3. The unique potentially rough rational pole is also excluded

Here \(P(\xi)\ne0\) and one mismatch at \(\xi\)
has \(w_\xi\ne0\). The quiet restriction of
\(W\) is exactly one row line: \(\ell P_4\)
kills the quiet plane, and the genuine \(E_6\)
quiet kernel is \(U+gP_3\), one dimension
short of the \(E_7\) quiet plane.
Its row is nonzero at every mismatch:
the five nonzero \(g\)-fibre amplitudes give
the barycentric moments in degrees 0–3,
hence every amplitude of that dual line is
nonzero. The true row \(b\odot w\in W\)
costs \(5+6=11\); its quiet restriction can
be supported only at \(\xi\), since \(w=0\)
at the other mismatches and the mask is raw.
It cannot be a nonzero multiple of the
five-fibre row. Therefore the actual
\(b_\xi=0\). The problematic mismatch is
individually raw.

Its true literal \(E_7\) model \(F_\xi\) is
\(P\) times the hull of the other four honest
mismatch labels, by §1.
Its ordinary moments through \(P_4\) are
identically zero because \(b_\xi=0\).
Both \(g\) and the ordinary \(qA\) upper
identity above remain true, with \(y\) the
last living honest mismatch.

If \(P(0)=0\), then \(\xi\ne0\).
Set \(P=XH\) here (so \(H\) is the anchored
quotient, not a factor by \(R\)).
Then \(F_\xi/X=H\) times the hull of the four
honest mismatch labels belongs to the
weighted \(J_5,J_6\) pencil by the true moments.
Its degree gives \(\deg H\ge1\).
The true \((C-\xi)g\) and its first mark cost
through five and kill the rough pole and any
origin-clock support. At the first honest
mismatch \(x\) they give
\(\int_0^x X(X-\xi)H=\int_0^x X^2(X-\xi)H=0\).
For linear \(H\) the fixed \(J_5\) ordered
determinant from the
[common affine gate](../erk12-nineteen-minimal-sixth-r4-common-pole/FOUR-MISMATCH.md#1-fixed-factors-and-the-endpoint-branch)
excludes these two lower equations.
For quadratic \(H\), use the
[zero-cubic scalar gate](../erk12-nineteen-minimal-sixth-two-escape-r3-cubic-zero/README.md#exact-scalar-reuse-with-a-different-original-upper-integrand)
with the true upper \(\int_y^1 XH\) and
marked lower root parameter \(\eta=\xi\).
The first honest \(x\) and last honest
living \(y\) are distinct by the same
positive order-eight hull.

If \(P(0)\ne0\), original origin is quiet.
The sole possibly rough \(\xi\) mismatch
has \(\xi\ne0\): if its clock were zero,
there is only one quiet offmask site of
that clock, physical origin, and \(w_1=0\).
The four other mismatches comprise origin
and three honest nonzero labels. Thus
\(F_\xi/X\) lies in weighted \(J_5,J_6\),
is \(P\) times their three-nonzero hull,
and gives \(\deg P\ge2\).
For quadratic \(P\), all four honest
mismatches must live by the order-eight
positive hull. The fixed \(J_5\) upper
gate at \(y\) excludes it.
For cubic \(P\) there are at least three
living honest sites. Exactly three gives
\(P S_3^{\rm live}\) fixed \(\mathscr L_6\),
excluded by the fixed cubic upper gate.
Both fixed scalar checks are in the
[three-head exact quadratic packet](../erk12-nineteen-minimal-sixth-two-escape-r3-quadratic/README.md).

With four living sites, all four honest
mismatches live including the original
origin, with \(\xi\) the raw-only effective
quiet clock. The true grade-five corrected
\(C(C-\xi)g\) is zero at rough \(\xi\) and
on strict predecessors of the first nonzero
living \(x\). Its true advance gives
\(\int_0^x X(X-\xi)P=0\).
The actual quiet \(E_6\) kernel remains
exactly \(U+gP_3\), and \(v,Cv\in F_4\)
pay the \(qA\) and \(qCA\bmod W\) identities
of the
[full penultimate quiet proof](../erk12-nineteen-minimal-sixth-two-escape-r3-cubic-four-live/README.md).
Its weight moments and its \(\sigma g\)
barycentric residues are the same, with
\(\eta=\xi\). Thus its scalar contradiction
applies, without requiring honesty at the
raw-only pole or placing it relative to
\(x,z,y\). This closes the last rational
subcase.

[AffineQuietCounts.lean](AffineQuietCounts.lean)
checks the true shape and grade/label arithmetic.
All scalar eliminants reused in this proof are
separately replayed in the linked packets.
