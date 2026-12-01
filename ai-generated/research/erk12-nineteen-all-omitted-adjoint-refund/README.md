# A strict alignment refunds the count of omitted clocks, not merely omitted units

**Result.** Let a real strict width-nineteen tableau have ordinary
rooted order twelve and first residual \(\ell=bA-b(I-C)\).
Let \(K\) be a genuine clock-invariant row space with
\(\ell\in K\subset L_2\). In the exact earliest-coordinate
reconstruction \(S\) of \(K^\perp\), suppose a real unit
\(T=S e_i\) satisfies \(AT=0,\ bT\ne0\). Let \(q\) be the number
of all omitted original coordinates, and \(d\) the number of
distinct numerical nonunit clocks among those omitted coordinates
with **individual** \(b_p\ne0\). There is a same-width genuinely
aligned order-twelve tableau with
\[
                    \dim L'_5\le \dim L_5-q+\min(4,d).
\]
In particular if old \(\dim L_5=5\), every omitted coordinate
must be living and nonunit, and no two may have the same clock.
This extends the
[omitted-unit refund](../erk12-nineteen-omitted-unit-adjoint-refund/README.md)
to all omitted coordinates, without claiming the final nonunit
columns are inert. The unrestricted real interval remains **19–21**.

Use true grade rooted size minus one, \(Y=I-C\), and the actual
backward seeds and recurrence
\[
 \ell_j=bY^{j-1}A-bY^j/j,\quad
 L_{j+1}=L_j+L_j A+L_j Y+\mathbb R\ell_{j+1}.
\]
In particular \(K E_9=0\) and \(\ell E_{10}=0\).

## 1. Simultaneous strict cutoff and genuine ordinary alignment

For each omitted physical coordinate \(p\) let
\[
               r_p=e_p^{\mathsf T}
                   -\sum_{\substack{j\ {\rm retained}\\j<p}}
                              a_{pj}e_j^{\mathsf T}
                      \ \in K
\]
be its exact equation in \(K^\perp\). Only its earlier retained
same-clock representatives occur. Hence \(r_p\mathbf1=0\) and
\(r_p e_{p'}=\delta_{pp'}\) for **all** omitted coordinates \(p'\),
independently of which are raw or unit. These genuine \(K\)-rows
are simultaneously available by the earliest rule.

Let \(\mathcal P\) be the entire omitted set and clear all of its
real columns at once:
\[
                         A_0=A-\sum_{p\in\mathcal P}(Ae_p)r_p .
\]
Every edit is actual strict because \(Ae_p\) is supported after
\(p\), while \(r_p\) is supported through \(p\). Clocks are unchanged.
The exact omitted-coordinate evaluations make \(A_0e_p=0\)
for every \(p\in\mathcal P\), and \(A_0 T=AT=0\) since
\(T\in K^\perp\). The retained representative of \(T\) is at unit,
and its reconstruction uses only omitted unit coordinates,
so \(A_0 e_i=0\) as well. Because \(bT\ne0\), among the now
inert physical unit columns of its support some \(s\) has
\(b_s\ne0\). Move that actual inert unit to the literal end;
it never served as a forward donor, so strictness is preserved.

The first residual of the intermediate matrix, in common
permuted coordinates, is
\[
                   \ell_0=bA_0-bY=\ell-\sum_{p\in\mathcal P}
                                              (bA e_p)r_p\in K.
\]
It has zero read at the inert unit \(s\).
Make the final strict edit \(A'=A_0-e_s\ell_0/b_s\).
This has the same row sums, keeps \(s\) inert, and genuinely
aligns \(bA'=bY\). All row differences \(A'-A\) are in the
actual original \(K\); they annihilate \(E_9\). Thus all
actual rooted numerical vectors through grade ten are unchanged
by induction. At a nonunary top root every advanced factor
has grade at most ten, so its output is unchanged. At a top
unary root on the original true grade-ten child the weighted
edit is exactly \(b(A'-A)=-\ell\), which has zero read there.
Ordinary order twelve is therefore preserved at the same width.
The original matrix after a simultaneous index permutation
is used only algebraically in these comparisons; it is not
asserted to remain strict in the new ordering.

## 2. Actual nonunit omitted columns and the evaluated new flag

Let \(y_p=1-c_p\). At any original omitted index \(p\),
\(A_0e_p=0\) gives \(\ell_0(p)=-b_p y_p\). Thus the exact
**final** column is
\[
                          A'e_p=(b_p y_p/b_s)e_s .
\]
If \(p\) is living and nonunit it is in general not zero:
it taps only the literal unit \(s\). This exceptional tap is
retained in every following row identity.

Form the genuine new seeds \(\ell'_j\) and flags \(L'_j\).
The new first seed is zero, and for \(j\ge2\) each seed
difference \(bY^{j-1}(A'-A)\) belongs to original \(K\subset L_j\).
Right \(A\) and \(A'\) marks differ by actual \(K\)-rows for
any row input. Therefore the true recurrence proves
\(L'_j\subset L_j\) through these grades, starting with
\(L'_2\subset L_2\). Also all actual new positive rows vanish
at the final unit \(s\), since \(A'e_s=0\), \(Y_s=0\),
and this vanishing persists under both marks.
Consequently **every** new \(A'\)-advance of such a row has
zero read at every omitted \(p\), because its only possible
column tap there is along \(s\).

For the actual new seeds,
\[
                      \ell'_j(p)=-b_p y_p^j/j \qquad(j\ge2).
\]
The \(bY^{j-1}\) part of the beta advance has zero row at
the receiving unit \(s\) for \(j-1\ge1\).
Right \(Y\) multiplies the evaluated row by the corresponding
\(y_p\), while right \(A'\) kills that evaluation.
Therefore evaluation of \(L'_5\) on the original omitted
coordinates is exactly the span of the four rows
\[
                         (b_p y_p^j)_{p\in\mathcal P},
                              \qquad j=2,3,4,5 .
\]
All four are realized by the actual seeds themselves.
At zero \(b_p\) or unit the evaluation is zero.
At equal nonunit clock columns of this evaluation matrix
are proportional via their \(b_p\), and on distinct active
nonunit clocks its rank is exactly \(\min(4,d)\) by a
degree-three Vandermonde after dividing out \(b_p y_p^2\).
No pooling of signed ordinary values is assumed.

On the other hand evaluation of the old \(L_5\) on these
\(q\) physical axes is surjective by the genuine \(r_p\).
Hence its evaluation kernel has dimension \(\dim L_5-q\).
Since \(L'_5\subset L_5\), the rank plus kernel count proves
the displayed true rank refund. For old \(\dim L_5=5\)
any loss is forbidden by the actual aligned rank floor
and the [minimum aligned theorem](../erk12-nineteen-aligned-minimum-small-labels/README.md).

## 3. Application to the genuine \((5,7)\) invariant-second chart

For \(f_5=5,f_6=7\), nonalignment and invariant
\(K=L_2\), the
[true inert unit theorem](../erk12-nineteen-five-seven-full-spread-unit-inertia/README.md)
supplies the actual \(AT=0,\ bT\ne0\) for precisely this
reconstruction. Old \(L_5\) has rank five, and \(K\) rank two,
so there are exactly two omitted indices. They must
both be living nonunits at different numerical clocks.
In particular a rank-two \(K\) supported at **a single nonunit
clock** is now excluded, in either spread and regardless of
the number of individual physical peers. More generally
\(K\) must split into two rank-one local parts at distinct
nonunit clocks, and the last original nonzero support
coordinate of each part is individually living: it is the
unique omitted coordinate of that fibre by earliest reconstruction.
The true first residual may still have just one of these
clocks. Both distinct live omitted clocks are outside this
new exclusion; no accidental rank-four conclusion is made.

[AllOmittedRefundCosts.lean](AllOmittedRefundCosts.lean)
checks the grade and rank arithmetic on the four stock
releases. The exact tableau and evaluated adjoint proof
are written.
