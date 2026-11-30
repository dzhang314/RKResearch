# A support-exact reverse word fold for the ERK12 minimum fourth adjoint

**Result.** Suppose a real strict ordinary order-twelve tableau has
nonzero terminal weight, nonzero \(\ell=bA-b(I-C)\), and
\(L_j=\ell P_{j-1}\) for \(1\le j\le4\).
Assume all \(b\)-live positions are \(\ell\)-active, every active
numerical clock has nonzero pooled \(\ell\)-read, there are at least
seven such clocks, and \(b_i/\ell_i\) is constant among \(\ell\)-active
physical peers at each clock. These hypotheses are impossible.
This is a fold of **genuine reverse word states** through cost four,
not a claim of ordinary RK order on a shorter primal tableau.
In particular it excludes a zero polynomial fit of either a whole
low head or an affine first head in the
[rank-eight width-nineteen geometry](../erk12-nineteen-minimal-sixth-two-escape-structure/README.md).
The unrestricted real interval stays **19–21**.

Use true grade equal to rooted size minus one. Let \(Y=I-C\),
\(v=b^t\), and \(\ell\) also denote the corresponding column, all in
reversed original physical order. The transpose \(N\) in that order
is strict lower triangular. Write \(y\) for reflected clocks.
Let \(I\) be the \(\ell\)-active physical positions.

## 1. True word states, and why all intermediate applications still transfer

A right word of \(b\) in \(A,Y\) of cost \(d\le4\) differs from
a scalar multiple of \(bY^d\) by a genuine member of \(L_d\).
This follows inductively: appending \(Y\) multiplies the nominal
density by \(y\), appending \(A\) changes \(bY^d\) to
\(bY^{d+1}/(d+1)\) modulo the genuine next primitive residual,
and true residuals can be advanced or marked by one grade.
In particular **every prefix of every such original word** is
supported on \(I\): its nominal part is supported where \(b\)
is, and its residual belongs to \(\ell P_{d-1}\).
Also for \(j=0,1,2\) the original
\((\ell Y^j)A\) belongs to \(L_{j+2}=\ell P_{j+1}\)
and is thus supported on \(I\), as are its clock inputs.
These are genuine original statements, not grade assignments
made after a fold.

It follows that simply restricting \(N\) and the clock diagonal
to \(I\) preserves every intermediate state of every such word,
as well as the tested \(\ell\)-advances. Indeed at each application
the input is identically zero at the other original positions.
The resulting \(N_I\) is still strict in the retained actual reverse
order. This does **not** assert that all of its columns outside
the test-state room preserve a rooted order property.

Normalize the retained coordinates by \(D=\operatorname{diag}(\ell_i)\).
Each of the displayed normalized states has the form
\(\kappa (v_i/\ell_i)y_i^d+p(y_i)\), or just a polynomial in \(y_i\)
for the \(\ell\)-states. Thus it is **constant among all retained
same-clock peers**, by the assumed ratio equality.
Choose the earliest retained position in **reverse chronological
order** at each distinct clock. Let \(\pi\) restrict to these
representatives and \(S\) copy each representative's scalar read
to its entire fibre. Then \(S\pi=I\) on each of the actual
normalized input and intermediate states just proved,
\(\pi S=I\), and \(S,\pi\) exactly commute with the corresponding
clock diagonals. On the representatives put
\[
             N_*=\pi D^{-1} N_I D S.
\]
It is strictly lower triangular: the original coordinates
copied by a representative begin at that representative and
occur only later in reverse order; every tap into a receiving
representative was strict before the copy. Thus it can only come
from an earlier representative. This proof also allows interleaved,
nonadjacent, and more-than-two physical peers.
For any tested normalized input the next strict \(N_*\)-application
is exactly the restriction of its true normalized advance,
since \(S\pi\) was the identity there. The clock application
commutes exactly, so induction preserves each paid word with
its full sequence of \(A,Y\) applications, not only its final
scalar integral. The same proof pays the required \(\ell\) pivots.

For each representative set \(\ell^*_i\) to the sum of the
original \(\ell\)-reads in its fibre and
\(v^*_i=(v_i/\ell_i)\ell^*_i\), the true pooled \(b\)-read.
These \(\ell^*_i\) are nonzero by hypothesis. With
\(D_*=\operatorname{diag}(\ell^*_i)\), use
\(N'=D_*N_*D_*^{-1}\); the diagonal similarity preserves
strictness and the clock. It converts the paid normalized
state identities back to the same ordinary unnormalized form,
with \(v^*,\ell^*,N'\) substituted.
The original \(bY^j\mathbf1\) and \(\ell Y^j\mathbf1\)
moments are exactly preserved by pooling. In particular there
is no change to their constant evaluations.

The terminal of the original tableau has \(b_s\ne0\), so
its \(\ell_s=-b_sy_s\ne0\); its nonzero reflected clock \(t=y_s\)
is the first reversed original position. It is therefore also
the **first** representative, with ratio
\(v^*_1/\ell^*_1=-1/t\) nonzero even if it absorbed later
copies. All retained clocks now are distinct. Both clock
and ordinary normalized-state payments are in the original
order budget of twelve; no new \(b\)-word has been promoted.

## 2. The purely paid four-cost terminal contradiction

Apply the
[minimum-fourth terminal proof](../erk12-nineteen-minimal-sixth-cyclic-r2-quintic-minimum/README.md)
on these representatives. Here are its sufficient uses of
grades and membership, to make the transfer explicit.
With stars now suppressed and \(A=(N')^t\) in the reduced
primal order, the exact reverse identities are
\[
\begin{aligned}
 Nv&=vy+\ell,\\
 N(vy)&=vy^2/2+\ell R_1,&N(vy^2)&=vy^3/3+\ell R_2,\\
 N\ell&=\ell D_1,&N(\ell y)&=\ell D_2,&N(\ell y^2)&=\ell D_3 ,
\end{aligned}
\]
with \(\deg R_j,\deg D_j\le j\); the \(D_3\) test
only serves the strict suffix constraints.
The first three actual distinct representatives, their
true ordinary \(bY^2\mathbf1=1/3\) and \(\ell Y\mathbf1=0\),
and the exact formulas in [that proof's first section](../erk12-nineteen-minimal-sixth-cyclic-r2-quintic-minimum/README.md#1-two-exact-reverse-pivots-paid-at-grades-two-and-three)
give nonzero leading coefficients of \(D_1,D_2\).
This uses no pure rank or model membership of a tested column.

Take the last seven representatives in primal order
(there are at least seven), with distinct clocks
\(y_0,\ldots,y_6\), and their monic hull \(Q\).
Put \(z_0\) on these seven positions with values
\(1/(\ell_i Q'(y_i))\), and set
\(z_j=\prod_{i<j}(Y-y_i I)z_0\).
The exact interpolation gives
\(\ell p(Y)z_0=[X^6]p\) for every \(p\in P_6\).
For \(j=2,3,4,5\), strictness confines \(Az_j\) to
the last \(6-j\) representative positions. The \(5-j\)
independent marked \(\ell\) rows with indices \(0\le m\le4-j\)
kill \(Az_j\), because \((\ell Y^m)A\in\ell P_{m+1}\)
and multiplication by the \(j\) clock factors has degree
at most five. This gives \(Az_j=\kappa_j z_{j+1}\).
The top two coefficients \(\kappa_4,\kappa_5\) are the
nonzero leading coefficients of \(D_2,D_1\).
All needed words of total cost \(d\le 6-j\) on \(z_j\)
are exact: their residuals are in \(\ell P_{d-1}\) and
\((d-1)+j\le5\).
The exact \(bA^2 Y z_3=3bA^3 z_3\) and then
\(bA^3Y z_2=4bA^4 z_2\) give
\(\kappa_3,\kappa_2\ne0\) by the same strict terminal
chain, ending at the nonzero \(bz_6=-1/t\).
**No \(z_j\) is asserted to be a genuine grade-six
numerical vector**; this interpolation already pays
each individual tested word.

The [terminal commutator calculation](../erk12-nineteen-minimal-sixth-cyclic-r2-quintic-minimum/README.md#3-the-four-cost-terminal-tap-is-forced-to-vanish-one-position-early)
on the last five representative positions uses exactly
these word identities at the stated four-cost cap.
It makes the last three ratios \(b_i/\ell_i\) equal
to \(-1/t\). Via the genuine displayed reverse scalar
identity for \(N(\ell y)\) these three ratios give
\(N[y(\ell+t v)]=y^2(\ell+t v)/2\) identically.
Strictness forces \(y(\ell+t v)=0\): a nonzero read of
this vector cannot have clock zero and its earliest
nonzero read would contradict the right side.
But its true sum is
\(\ell Y\mathbf1+t\,bY\mathbf1=t/2\ne0\).
This uses only the retained clock-distinct suffix and
the original paid word identities copied above, so no
full cyclic \(W=\ell P_5\), six-stage primal support
assumption, genuine \(z_0\in E_6\), or primal quotient
order is imported from the cited proof.

## 3. Two uniform zero-fit exits in rank eight

For a whole low head \(h,Ch\in F_4\), the
[actual classification](../erk12-nineteen-minimal-sixth-two-escape-structure/README.md#2-whole-low-heads-true-fit-full-quiet-space-and-actual-living-nodes)
says that zero fit has twelve distinct \(\ell\)-active
sites and that all seven quiet axes are genuinely
pure through grade seven. Thus each quiet \(b_i=0\)
individually, and the folded-word hypotheses hold
even without any same-clock copies to fold.

For \(r=4,f_3=2\) with a nonconstant affine \(v=Ad\),
consider the fit \(P=0\) of the
[affine census](../erk12-nineteen-minimal-sixth-two-escape-structure/README.md#3-affine-first-head-in-rank-one-exact-active-multiplicities).
On active sites \(w=0\) except possibly at the affine
root \(\xi\). There are at least eleven distinct
nonpole active sites. For any true \(E_7\) representation
\(p(c)+u+wQ(c)\) of a quiet axis, the zero read on all
of those sites forces \(p=0\), because \(\deg p\le7\).
Thus the whole quiet plane is pure through grade seven
and all its individual weights are zero.
If the exceptional active pair at \(\xi\) is present,
its unequal nonzero \(w\)-values are killed both by
the true \(\ell w=0\) and by the true pure ordinary
\(bw=0\), since all other \(w\)-sites are quiet with
zero weights or are \(w\)-zero. The two restricted
rows are proportional on the pair, so their
\(b_i/\ell_i\) agree. Its pooled \(\ell\)-read is
nonzero by the exact twelve-label census and
the true degree-ten moments.
All fold hypotheses again follow. The nonzero-fit
and other forward charts remain separate.

[FoldedReverseBudget.lean](FoldedReverseBudget.lean)
checks the strict physical copy order and the paid
suffix arithmetic in stock Lean. The original
graded transfer and the reverse matrix proof are written.
