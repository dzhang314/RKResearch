# Pointwise-zero fourth output, one dirty: a localized reverse axis is impossible

**Result.** Use the characteristic-zero normalized invisible one-numerical
cubic-dirty DIRK11/13 chart, with \(b_i h_i=0\) at every physical row and
exactly one physical nonzero \(g\). If \(U_0=E_6^\perp\) contains any
nonzero covector supported on one numerical clock fibre, the chart is
impossible. This includes a repeated pure stage with one or both original
weights live, a fixed same-clock \(h\)-only row, or two distinct \(h\)-only
rows alongside the same original pure weight. It does not assume
\(L_2(\xi)=0\), and permits a numerical dirty alias.
The unrestricted real DIRK11 interval remains **13–14**.

## 1. The exact localized axis has three physical contours

Use the [actual grouped-zero flag census](../dirk11-thirteen-invisible-local-square/README.md):
\[
 E_6=\mathcal P_5(c)+K g+\mathcal P_2(c)h+K e_T,\qquad
 \dim U_0=2,\quad \dim Z_5=3,\quad
 Z_5=E_5^\perp\cap\{T=0\}.
\]
The actual monic sextic identity is
\(M(c)=A_0g+L_2(c)h+\kappa e_T\), \(\deg L_2\le2\),
\(M(1)=\kappa\ne0\).
There are six ordinary nonterminal numerical numbers, the actual origin
and five live ordinary interiors, plus actual terminal \(T\) with live
weight and zero column. The sole dirty has \(c=\xi\ne0\),
\(g=\xi^3/6\) and \(h=0\) at its first nonzero forward clock.
Its only implication for \(L_2\) is the value of \(A_0 g\) there;
a coinciding nondirty row is allowed.

In literal reverse order write \(Y=1-c\), \(N=A^{\mathsf T}\),
\(W(P)=b_{\rm wt}P(Y)\), and
\(G=NW(Y^2)-W(Y^3/3)\in E_7^\perp\).
Its first weighted nonzero reverse number \(x\) is a proper ordinary
interior (actual origin is last), with \(G_{x_1}/b_{x_1}=k=x^3/6\ne0\)
at its first such row and diagonal \(x/2\).
If \(L\ne0\) is a localized \(U_0\) axis, then \(G\propto L\).
If \(G\) uses multiple numeric labels, \(G,YG\) span \(U_0\);
a nonzero localized combination forces it to use at most two,
giving two independent localized numerical axes, which contradicts
the [actual two-axis obstruction](../dirk11-thirteen-two-localized-reverse-axes-closure/README.md).
If \(G\) is local at another number, the same obstruction applies.
If \(G,L\) are local at the same number but independent,
both \(G,NG\in U_0\) would vanish on the first different weighted
clock, contrary to the genuine reflected low moments.
Thus \(G\) is the unique local direction, lives at \(x\), and
a contrast supported only on unweighted ghosts is impossible.
The dirty entry of every \(U_0\) covector is zero because the
actual \(g\) is supported on just that one row.

All weighted rows are pure since \(b_i h_i=b_i g_i=0\).
On nondirty, nonliteral-\(T\) rows of the same clock,
the \(E_6\) signature restricts to \(\langle1,h\rangle\).
Away from \(x\) no such local contrast can occur.
At a live ordinary number there is one mandatory pure weight
and at most one \(h\)-only zero-weight row, and similarly
at actual origin including if its weight is zero.
At a foreign number \(M\ne0\) makes all its nondirty physical
\(h\)'s equal and live; two such rows would be a ghost-only
contrast. At numerical terminal the same holds on nondirty
rows other than actual \(T\). Thus outside \(x\) all extra
nondirty rows are unweighted \(h\)-only at distinct numbers.
In particular no extra pure numerical zero can precede the first
dirty in forward, and an \(h\)-only zero before that would have
\(h=(A-\xi/2)g=0\) from causality. Therefore the dirty is
literal forward stage 2 and reverse penultimate, independently
of its numerical alias.

At \(x\) the local contrast must have live first weighted entry.
There are exactly the following three possible contours:
* **A: two pure copies, no \(h\) at \(x\).** The rank is one
  and the two pure copies support the contrast \(G\).
* **B: two pure copies and one \(h\)-only row at \(x\).**
  The rank is two; \(G\) is still supported on the two pure copies.
* **C: one pure weight and two \(h\)-only rows at \(x\).**
  The two heads have distinct nonzero \(h\), because equal heads
  would give a ghost-only contrast. The rank is two.
  Both their \(G\) entries are individually live:
  with \(G_{x_1}\ne0\), their equations are
  \(G_{x_2}+G_{x_3}+G_{x_1}=0\) and
  \(G_{x_2}h_{x_2}+G_{x_3}h_{x_3}=0\).
  Thus \(G_{x_2}(h_{x_2}-h_{x_3})=G_{x_1}h_{x_3}\),
  and likewise the swapped expression.
More rows or three pure copies would give a second independent
local contrast. These are statements on nondirty rows only;
a dirty alias at \(x\) is harmless.
Counting against seven ordinary mandatory slots and the
one dirty, contour A has four \(h\)-only rows outside \(x\);
B and C have three outside \(x\) and at least one at \(x\).
There are exactly **four distinct live \(h\) numbers** in every case.

## 2. True liveness, and the corrected mass at \(x\)

Put \(D=NG-(x/2)G\). Before the first distinct weighted nonzero
clock \(y\), the actual \(NW(Y)=W(Y^2/2)\) forces
\(G_i=k b_i\) at all exposed \(x\) rows and \(G_i=0\)
at every earlier zero-weight row. In particular any row with
\(G_i-kb_i\ne0\) is after \(y\).
The same gives \(D=0\) before \(y\), and \(D_y\ne0\)
by the first-different-weighted-clock test.
Thus \(G,D\) span \(U_0\) and \(D_{\rm dirty}=D_T=0\).
The four numerical \(Dh\) sums annihilate the first
three powers. If they all vanished, each singleton
outside-\(x\) \(h\)-only \(D\) would vanish.
The six ordinary nonterminal moments would then
kill all numerical \(D\) sums, so it could only
be supported at \(x\) (where it would be a second
local axis). Hence the four \(Dh\) masses are all live.
Every outside \(h\)-only ghost is \(D\)-live; in B
the singleton \(x\) \(h\)-only entry is also \(D\)-live.
Similarly \(YD\notin U_0\), since writing \(YD=aG+bD\)
either produces a second local eigenvector or makes
both axes local at \(x\) (use \(G_{x_1}\ne0,D_{x_1}=0\)).
Thus \(Z_5=\langle G,D,YD\rangle\), and the \(G\) term in
\(ND\in Z_5\) vanishes at the first \(x\) row.

Define the algebraic mask \(b'_i=b_i-G_i/k\),
\(W'(Q)=W(Q)-Q(x)G/k\). This **does not** assert
that the reflected or forward order of a new tableau is paid.
It only changes actual test inputs by the paid \(G,NG\)
directions. All ordinary **numerical** masses are unchanged
because \(\sum_x G=0\). Also
\(\sum_x b'_i h_i=0\), since both true \(b h\) and the
local \(G h\) sum vanish. No weighted-square identity for
\(b'\) is asserted or needed.
* In A or B, \(G\) on the two pure copies is opposite,
  so the actual effective weight is zero at \(x_1\)
  and \(b'_2=b_{x_1}+b_{x_2}=\mu_x\ne0\) at the other
  pure row, **even if its original \(b_{x_2}=0\)**.
  In B the remaining \(h\)-only row has \(b'=0\).
* In C, \(x_1\) is the original pure weight,
  \(b'_{x_1}=0\); the two other entries have
  \(b'_i=-G_i/k\ne0\). Both are quotient departures,
  possibly at different times, and their corrected
  ordinary mass is \(\mu_x\). Their \(h\) values
  need not be equal. Their grouped \(b'h\) is zero.

In B/C, after the first actual changed member has paid,
the one remaining member has \(h\ne0\). The original
\(x_1\) occurs forward **later** than all proper
corrected pure weights, because it was the first
original nonzero reverse weighted row, and every
other proper pure representative was originally
weighted except the later relocated copy itself.
Thus it is never an extra donor to a pure earliest
forward \(a\) or \(b\). Its \(D=b'=0\) commute through
the actual reflected prefix and do not create a
phantom live ghost.

## 3. Actual Jacobi driver with initially unweighted departures

The
[degree-30 primitive argument](../dirk11-thirteen-invisible-one-weighted-h-z2-clock/README.md#2-paid-first-two-clock-taps-and-singular-branches)
extends literally to these contours, with an actual
departure \(G_i-kb_i\ne0\) at \(x\) allowed to
have original \(b_i=0\). We justify the only
needed transfers here.

At the first different weighted \(y\), \(G_y=0\),
\(D_y\ne0\). The genuine degree-three error is
\[
 NW(Y^3)-W(Y^4/4)=(3x/2)G+\theta D,\quad
 \theta=3(x-y)(2x-y)/x^2 ,
\]
from the two true weighted rows \(x_1,y\).
Before the next distinct weighted \(v\), on any
physical \(x\) row (not necessarily weighted),
\(Y^3=(x+y)Y^2-xyY\) on the weighted prefix
gives
\(\theta D_i=(y-x/2)(G_i-kb_i)\).
A \(D\)-live \(h\)-only ghost with \(G_i=b_i=0\)
cannot occur in that prefix: its reflected low
taps to at most two distinct donor numbers
force zero \(E_3\), hence \(\theta=0\), and
this forces matching \(G/k=b\) on every
earlier physical \(x\). Those matched taps
then kill \(NG_i\), impossible. The two
originally unweighted \(h\)-copy rows of C
with live \(G\) are instead possible
**departures**, not falsely counted as
zero-effective-weight ghosts.
When \(x\) carries \(h\), the same displayed
formula and grouped \(\sum_x(G_i-kb_i)h_i=0\)
forbid completing the whole \(x\) group before
\(v\); if \(\theta=0\), the genuine low taps
give \(D=0\) on the matched \(x\) prefix instead.

If an actual quotient departure at \(x\) occurs
before \(v\), the singular \(y=x/2\) is excluded
by the genuine degree-four primitive
\(I[Y^2(Y-x)(Y-y)](x)=-x^5/120\):
the degree-four error on the two literal \(x\)
samples would be a multiple of \(G\) since
\(D_i=D_{x_1}=0\), contrary to their live
\(G_i-kb_i\) difference. This subtraction
does not divide by \(b_i\) at the departure.
Otherwise the departure has live \(D\).
Then \(G,D,YD\) are detected on \(x_1\), the
physical departure at \(x\), and \(y\); the
true \(\mathcal C W(Y(Y-x)(Y-y))\) is zero
on that prefix, hence globally.
The actual first support at \(v\) forces
its zero diagonal.

If no \(x\) departure occurs before \(v\), the
first three original weighted numbers \(x,y,v\)
give \(D_v\ne0\): otherwise \(NG_v=0\) kills
the full matched weighted \(x\) tap, and the
degree-three/four nodal primitives on
\(Y(Y-y)(Y-v)\) and its \(Y\) multiple
cannot both be zero at \(v\).
With \(P=Y(Y-y)(Y-v)\), the true
\(V=W'(P)\) is zero through \(v\).
The actual \(\mathcal CV\) is in \(Z_5\)
(\(\mathcal C G\in Z_5\) and the original
cubic payment), and detected by \(x_1,y,v\).
So it vanishes; the first live \(V\)
is at either a changed \(x\) row or the
next new pure ordinary interior, and has
zero diagonal. Such a proper ordinary
support occurs before the actual origin.

In both cases the actual errors at \(x_1\)
remove the \(G\) terms of the degree-three
and degree-four primitive fits after masking,
giving \(NV=W'(IP)+\ell D\),
\(N^2V=W'(I^2P)+\ell\Psi D\), \(\Psi\) affine.
The older cubic double-zero and remaining
ordinary Hankel guards of the linked proof
are unchanged: all three sampled ordinary
numbers are proper interiors, with live
actual \(D\) and live sampled effective
weight (including \(\mu_x\) at a relocated
pure departure). These are three distinct
numbers, two old and a pivot, and all actual
\(NV,N^2V\) outputs vanish through pivot.
Thus the exact same ordinary degree-30
projection, normalized \(P,\Psi,\Xi\),
and genuine next-driver formulas apply.
Every original \(D\)-live ghost with
\(b'=0\) is after pivot, by the actual
\(\ell D\) output. Originally unweighted
departures in C instead have \(b'\ne0\)
and are kept as true physical inputs.

## 4. Full physical transfer of the one-dirty branch proofs

The four head labels and live \(Dh\) residues are
now exactly those in the one-dirty branch proofs,
with the following physical alternatives:
* In A all corrected proper ordinary weights are pure,
  including the relocated copy at \(x\). No head
  lives at \(x\); \(D_{x_1}=0\) means the numerical
  \(D\) sum there is its actual other pure value,
  so any unmarked pointwise shadow at \(x\)
  remains valid. There are four singleton
  \(h\)-only donors outside \(x\).
  The proof alternative called “foreign weighted
  head” in the one-dirty packets needs **only** this
  pure-row and four-head-donor geometry after
  the mask; it does not use the squared weight
  distribution at the now-erased first row.
  Here \(x_1\) is an extra pure row, but forward
  later than all corrected weights and has \(D=b'=0\).
  It cannot supply an extra early donor, change
  a ghost shadow, or create a later compensated
  repeat.
* In B/C the ordinary \(x\) is a head label,
  and the exact “ordinary weighted head” alternative
  applies. The first matching \(x_1\) has \(D=b'=0\),
  the actual departure has \(b'\ne0\) (pure in B,
  impure in C), and the last physical head has
  \(h\ne0\). The true grouped \(\sum_x b'h=0\)
  gives exactly the last-height recovery
  \(\ell\sum_x Dh=\mu_x(G_x^{\rm agg}-g_x)h_{\rm last}\),
  and the split forward tap correction
  \(b'_{\rm depart}(h_{\rm depart}-h_{\rm last})
  =-\mu_x h_{\rm last}\).
  The actual stage \(C(5),Ah=0\) is used only
  at pure rows as in the branch proofs, never
  at an impure departure. When a compensated
  first-next-event proof forbids a repeated
  physical driver, its input is live by
  \(\sum_x Eh=\ell\sum_x Dh\), and it has the
  same \(NE/E\) coefficient as in those proofs,
  including when both physical changed weights
  in C are live.

For precision, the list of transfers is:
1. **Zero multiplier \(L_2\).** All four heads are
   ordinary nonterminal, and the six numerical \(D\)
   sums vanish since dirty/terminal have \(D=0\).
   B/C give exactly the
   [census fourth/fifth proof](../dirk11-thirteen-invisible-one-weighted-h-z1-census/README.md#3-all-heads-ordinary-nonterminal-exclude-the-actual-fourthfifth).
   In A every pure weight is \(D=0\) unless
   it aliases one of the four heads. The three
   paid pure \(D\)-live roles leave at least one
   of \(b,a\) with \(D=0\); there is no physical
   repeat after the live relocated copy (only
   the earlier \(x_1\)). Consequently no
   ordinary \(D\)-live pre/post leader is
   allowed, and the same exact pure fourth or
   compensated fifth unit closes it.
2. **Nonzero \(L_2\).** Count \(k\le2\) ordinary
   nonterminal \(h\)-labels and terminal indicator
   \(e\in\{0,1\}\). The exact partial fractions of
   \(\Lambda/F\) in the census use only the
   four \(Dh\) masses, sextic head values,
   six actual degree-five pure moments, and
   unchanged ordinary numerical weights.
   Thus all the one-dirty shadows, including
   terminal pole cancellation, transfer unchanged.
   The true fourth/fifth roles and zero-effective
   head chronology above give the same
   ordinary Jacobi data. The branch-specific
   downstream checks are exactly those in the
   [six-topology completion ledger](../dirk11-thirteen-invisible-one-weighted-h-z1-completion/README.md):
   * two marks + terminal uses only the unmarked
     pure shadow, actual reverse driver and
     compensated repeat exclusion;
   * two marks + two foreign uses pure \(C(5)\),
     actual \(Ah\) and the corrected physical
     tap, or the exact first-two-head identity
     when all heads precede the first pure read;
   * one mark + terminal uses the same shadow
     drivers and pure \(C(5)\) or first-two-head
     identities, with the weighted last-height
     calibration when \(x\) is this mark;
   * one mark + three foreign uses the true
     candidate-head moment cardinals and pure
     \(Ah\), or the independently measured
     compensated foreign tap at a late impure
     fifth. In B/C its ordinary weighted mark
     is exactly \(x\); in A it is a genuine
     \(h\)-only mark with pure \(a,b\).
   * no ordinary head (with or without terminal)
     occurs only in A. The same actual three/four
     candidate heads at pure \(a\) give exactly
     the unmodified \(Ah\) contact polynomials.
     The first pure \(x_1\) is forward later and
     contributes neither a head height nor a
     nonzero weight to that row.
   Every transfer is conditional only on the
   true mask identities and clock roles just
   proved. None treats \(b'\) as a new
   order-eleven tableau or imposes
   \(\sum b' h^2=0\).

All these branch proofs are exclusions; no
new scalar search is required in this transfer.
Run **python3 shape.py** for the new exact
relocation/local-column identities, and
**bash replay.sh** in a checkout with the
listed sibling packets to repeat all
root-filter-free finite-free arithmetic.
The original \(b_i h_i=0\) and sole dirty
normalization are not relaxed. The exact
characteristic-zero obstruction does not
assert the localized hypothesis for all
tableaux, nor a new numerical lower bound.
