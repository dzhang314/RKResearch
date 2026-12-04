# The last seven physical stages and a nonsingular two-by-two block of the original matrix

**Theorem.** Every real nineteen-stage late-surplus, full-spread,
one-adjoint-escape ERK12 tableau with head lengths \((2,3)\) has the
following **literal forward physical indices**, with no condition
on shared roots, signs of weights, or the seventh-grade prefix rank.

| index | required reverse measurement |
|---|---|
| 19 | pinned terminal |
| 18 | first nonzero localized reverse defect; \(B_{18}=g_{18}=0\) |
| 17 | first measured half, forward clock \(u\), \(g_{17}=-B_{17}/4\ne0\) |
| 16 | first measured double, forward clock \(v=2u-1\), \(g_{16}=B_{16}\ne0\) |
| 15 | first exceptional score on the same double; \(B_{15}\ne g_{15}\) |
| 14 | first new score, forward clock \(a\) |
| 13 | first score at a distinct second new clock, forward clock \(b\) |

In particular \(A_{14,13}=0\); all four entries in
\(A_{\{15,17\},\{13,14\}}\) are nonzero and the determinant of this
block is nonzero. The three subdiagonal entries \(A_{18,17}\),
\(A_{17,16}\), \(A_{16,15}\) are nonzero. The clocks need not
increase in physical order. Neither measured double is presumed clean.

If there is **no active shared root**, the first twelve physical
positions contain exactly the five initial dirty representatives
and seven distinct cleans. The other four clean labels are
**exactly** \(u,v,a,b\). Thus 11 and 12 must be new distinct
nonzero cleans, and all fourteen prior pencil orientations with
a known half or known double are unnecessary whenever that
seven-root pencil is used. In the active case the replacement
census is given below. This is a structural result on this entire
chart, not a ruling out of nineteen stages in general.

## 1. Compare what the reverse prefix can measure with what the forward prefix must contain

Let \(m\) denote, provisionally, the physical index of the second
new score at \(b\). The two distinct doubled positions, half,
first new score, first defect and terminal all come strictly
after \(m\) in forward order. Hence \(m\le13\), and equality
forces the positions in the table. We prove that at least twelve
positions must lie strictly *before* \(m\).

Use normalized reflected abscissa \(Y_i=(1-c_i)/(1-u)\), so the
half and double are at \(1,2\). From the [actual reverse-prefix
identities](../erk12-nineteen-late-surplus-three-adjoint-forced-seventh/README.md#1-the-local-invariant-row-is-measured-on-the-full-required-prefix),
at every position **through and including** that first \(b\) in
reverse order one has
\[
 V_i=B_iY_i^2(Y_i-2)^2/4-(Y_i-2)g_i=0.
\]
Consequently \(g_i=Y_i^2(Y_i-2) B_i/4\) off the double, even
at an unscored physical position. By the definition of the first
two distinct new scores, \(B_i=0\) in this prefix whenever
\(Y_i\notin\{0,1,2,Y_a,Y_b\}\). If \(Y_i=0\) one still has
\(g_i=0\) even if \(B_i\ne0\). On the double itself the same
prefix theorem gives \(B_i-\lambda g_i-Z_i=0\), where \(Z\) is the
actual normalized invariant row supported at the double.
These assertions concern all positions of the reverse prefix,
not just the particular five rows with named scores.

The [clean-carrier and double argument](../erk12-late-surplus-two-layer-u-first-complete/README.md)
puts all four distinct measured labels \(u,v,a,b\) on the clean hull:
if \(B\) is not clean at the double, \(b_{\rm ord}\) is clean
there and physical 18 supplies the missing clean. Here \(b_{\rm ord}\)
is the ordinary score row, distinct from the clock named \(b\).
At each *other* clean label with a nonzero \(g\)-pool, some
**clean** representative is strictly before \(m\): the dirty
\(g\)-sum is zero separately on every dirty status, and every
\(g_i\) on this label in the reverse prefix vanishes. This includes
the possibility of a nonterminal clean at forward clock 1
(reflected zero). The terminal itself has \(g_{19}=0\).

Without an active shared root there are eleven distinct clean
labels. The \(g\)-pool from its exact Cauchy denominator is nonzero
on all those labels except possibly the inactive shared root \(\xi\).
In that exception \(\xi\notin\{u,v,a,b\}\), \(\xi\ne1\), and
the clean \(B\)-pool there is the fixed positive Lobatto mass, by
the [shared-pool theorem](../erk12-late-surplus-two-three-shared-clean-pools/README.md).
Every \(B_i\) there in the prefix is zero, so a clean still has to
precede \(m\). There must therefore be **seven distinct earlier
clean labels**. Already from the five distinct clean positions through
10 we know \(m>10\); all five original first dirty representatives
at \(2,3,4,6,8\) are hence earlier too. This needs twelve slots.
Equality leaves one of each of the seven unmarked clean labels,
none of the four measured labels as a clean, and exactly the five
first dirties before 13.

## 2. An active shared root always costs the twelfth early position

Let \(\xi\) be an active shared root. The nonterminal clean hull now
has ten labels, each with \(S_j=\sum_{c_i=j} g_i\ne0\). Thus the
six labels outside \(u,v,a,b\) require six earlier distinct cleans.
Again this gives \(m>10\) and hence all five initial dirties
before \(m\). The apparent extra free early position disappears
in all three cases.

* **\(\xi\notin\{u,v,a,b\}\).** At \(\xi\), which is not forward 1,
  **both** \(B,g\) vanish on the whole reverse prefix.
  The [nonzero clean score determinant](../erk12-late-surplus-two-three-shared-clean-pools/README.md#3-an-active-shared-root-needs-two-genuinely-different-clean-measurements)
  requires at least two earlier clean readings at \(\xi\) with
  independent score pairs (and ranks the full weighted sums).
  This adds one clean to the six counted. At equality the only
  two early clean copies of one label are those at \(\xi\);
  their two \(w\)-values differ as well, since the later rows
  there contribute zero to both weighted sums.
* **\(\xi\in\{u,a,b\}\).** Every clean at \(\xi\) in the prefix
  has the same ratio \(g=Y_\xi^2(Y_\xi-2)B/4\). The nonzero
  clean determinant requires a clean with a different score pair
  ratio strictly before \(m\) (equivalently with
  \(g-Y_\xi^2(Y_\xi-2)B/4\ne0\), without dividing by \(B\)).
  Its label was not among the six counted. Equality leaves
  precisely these seven distinct early cleans, with \(\xi\) the
  only measured clock represented by an early clean.
* **\(\xi=v\).** Restrict the actual row
  \(R=B-\lambda g-Z\) to this whole numerical fibre.
  It vanishes at *every* position in the reverse prefix.
  On each dirty status its sum is zero since the three rows
  separately have zero dirty sum. Put \(w_*=F'(\xi)/Q'(\xi)\ne0\)
  in the original normalization, and denote the fixed mass by
  \(\omega_\xi>0\). The shared weighted and unweighted identities
  give, summing over all nonterminal positions on this fibre,
  \[
                  \sum R_i(w_i-w_*)=-w_*\omega_\xi\ne0.          \tag{1}
  \]
  Indeed \(g(w-w_*)\) sums to zero there; \(Z\) is supported
  on this fibre and kills both the true \(w\) and the constant.
  The \(B\)-sums are \(T(\xi)S_\xi\) with the head and
  \(\omega_\xi+T(\xi)S_\xi/w_*\) without. The removal of dirty
  weighted contributions for \(B,g\) was already proved in the
  shared-pool theorem; **no** statuswise weighted cancellation
  for \(Z\) is assumed. If the earlier rows consisted solely
  of the six unmarked cleans and the five first dirty
  representatives, each earlier dirty at \(\xi\) would be alone
  in its status there before \(m\). Its \(R\) would vanish
  by the unweighted zero sum on that status and the absence of
  any prefix \(R\). There would be no early clean at \(\xi\),
  contradicting (1).

Thus here too \(m=13\), and the exact early alternatives at a shared
double are particularly restrictive. Either the one extra early row
is a **clean at \(v\)**, or it is a **second dirty representative on
\(v\) of the same status as an earlier dirty**. In the first case all
earlier dirty \(R\)'s vanish and the sole early clean \(i\) at \(v\)
satisfies \(R_i(w_i-w_*)=-w_*\omega_\xi\). In the second case no
clean at \(v\) is early, the exceptional early dirty pair \(i,j\)
has opposite nonzero \(R\)-values, and
\(R_i(w_i-w_j)=-w_*\omega_\xi\). A varying dirty pair in this
last case does not replace the separate genuine *clean* variation
at the active shared root.

## 3. The rigid chronology exposes an uncancellable matrix minor

On the physical row \(i=13\), the earlier reversed column
\(G=B Y(Y-1)(Y-2)\) can be nonzero only at physical 14.
Its value there is nonzero. From \((NG)_{13}=V_{13}=0\) it
follows that the reversed tap to 14 vanishes, or \(A_{14,13}=0\).
The two rows 13 and 14 may therefore be interchanged by an
actual adjacent stage permutation, not by sorting abscissae.

For \(i=13,14\), abbreviate its reflected value by \(y=Y_i\).
All earlier \(B\)-contributions to the positive scalar moments
come from the half 17 or the doubled rows 15 and 16: the only
other potentially nonzero contribution on row 13 would be from
14, whose tap is now zero. The original normalized first and second
marked primitives give the incoming \(B\)-sum at the half and
the incoming sum at the double, respectively, as
\[
 S_1=y^2(y-1)B_i/3,\qquad S_2=y^2(y-1)B_i/12 .
\]
Here we inserted \(g_i=y^2(y-2)B_i/4\) into the existing two
sum equations. Since \(N g=(1-Y)g\), the corresponding
incoming \(g\)-sum at the double is \((1-y)g_i+S_1/4\).
Subtracting this from \(S_2\), and using \(B_{16}=g_{16}\),
gives the two **individual** taps
\[
 N_{i,17}B_{17}=y^2(y-1)B_i/3,\qquad
 N_{i,15}(B_{15}-g_{15})=(y-1)g_i .
\]
In this notation \(N_{i,j}\) is the normalized reversed tap
from original \(j\) to original \(i\), a fixed nonzero multiple
of \(A_{j,i}\). Both right sides are nonzero. Their ratio yields
\[
 \frac{N_{i,15}}{N_{i,17}}
    =\frac{3B_{17}}{4(B_{15}-g_{15})}(y-2).
\]
Since \(Y_{13}\ne Y_{14}\), the claimed minor cannot vanish.
At the exceptional doubled row 15 the incoming doubled
\(B\)-sum is \((B_{15}-g_{15})/3\ne0\), from 16 alone; at the
first double 16 the positive scalar moment from 17 is
\(4B_{16}\ne0\). Finally \(g_{17}\ne0\) is the normalized true
advance of \(h\), whose only earlier possible nonzero donor is
18. These give the other three asserted nonzero taps.

The replay enumerates *all* placements of the five ordered reverse
marks under the proved early budgets; checks the active residual
identity and the matrix formulas symbolically; and verifies the
quartic orientation reduction independently of the values of the
seven forward clocks. This is a written proof, not a native Lean
result or an improvement of the unrestricted interval.
