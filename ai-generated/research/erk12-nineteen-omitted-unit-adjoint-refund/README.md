# Clearing omitted unit columns gives an actual aligned adjoint rank refund

**Result.** Let a strict real width-nineteen tableau have ordinary
rooted order twelve and first residual \(\ell=bA-b(I-C)\).
Let \(K\) be a genuine clock-invariant row subspace with
\(\ell\in K\subset L_2\). Let \(S\) reconstruct \(K^\perp\) from
earliest same-clock physical representatives. Suppose \(T=S e_i\)
is supported at unit, \(AT=0\), and \(bT\ne0\).
If \(q\) **actual unit coordinates** are omitted by this
reconstruction, one can align the original tableau at the same
width, maintaining ordinary order twelve, with true
\[
                 \dim L'_5\ \le\ \dim L_5-q .
\]
For \(q\ge1\) and old \(\dim L_5=5\) this is impossible by the
published genuine minimum aligned theorem (or the rank floor
if \(q\ge2\)). The hypothesis does not require \(T\) to be
nonliteral. No assertion about a residual case with \(q=0\),
or an unproved inert lift in the \((5,7)\) chart, is made.
Real **19–21** is unchanged.

Use true grade rooted size minus one, \(Y=I-C\), and
\[
 \ell_j=bY^{j-1}A-bY^j/j,\qquad
 L_{j+1}=L_j+L_j A+L_jY+\mathbb R\ell_{j+1}.
\]
Then genuine \(K E_9=0\) and \(\ell E_{10}=0\).
These are rooted-order identities of the original method,
not membership in a comparison model.

## 1. Delete the unit columns by strict actual rank-one edits

Let \(I\) be the set of actual indices kept by earliest
reconstruction in \(K^\perp\). On each clock, an omitted
value at physical index \(p\) is a linear combination of
**earlier retained indices at that same clock**. Define its
row equation
\[
              r_p=e_p^{\mathsf T}-\sum_{\substack{i\in I\\ i<p}}
                                     a_{pi}e_i^{\mathsf T}\in K .
\]
The sum uses only the proper clock fibre and earlier physical
reads; it exists by earliest retention. The row is in \(K\)
because it kills \(K^\perp\), not because it is promoted from a
later numerical annihilator. In particular it kills the
constant, and for any two omitted coordinates \(p,p'\),
\(r_p e_{p'}=\delta_{pp'}\). This holds also with three or
more physical members at a clock: all reconstructed equations
use retained indices, never each other.

Let \(\mathcal P\) be the omitted **unit** indices.
Set
\[
                          A_0=A-\sum_{p\in\mathcal P}(Ae_p)r_p .
\]
Each summand is strict: \(Ae_p\) is supported strictly after
\(p\), while \(r_p\) is supported through \(p\).
Hence \(A_0\) is strict and has the same row sums.
It clears every \(p\in\mathcal P\) at once, by the coordinate
identities for the \(r_p\). It also satisfies \(A_0T=AT=0\)
because \(T\in K^\perp\). If the actual retained marker
index is \(i\), the whole reconstruction is
\(T=e_i+\sum_{p\in\mathcal P}\gamma_p e_p\), since it is at
unit. Thus its **literal** \(i\)-column also becomes zero.
At least one of these actual inert unit columns, say \(s\),
has nonzero ordinary weight because \(bT\ne0\).

The first residual after this edit is
\[
                 \ell_0=bA_0-bY=\ell-\sum_{p\in\mathcal P}\ell_p r_p
                              \ \in K .
\]
Here \(bAe_p=\ell_p\) at the original unit \(p\).
The row \(\ell_0\) vanishes at **every** inert unit column
of \(A_0\) because both terms \(bA_0\) and \(bY\) do.
Move the living inert stage \(s\) to the end of the actual
intermediate tableau and use the simultaneous permutation for
all rows, vectors, and clocks. The intermediate method stays
strict: an inert column is never a donor, and its own donors
remain earlier. At that terminal add the row \(-\ell_0/b_s\):
\[
                         A'=A_0-e_s\ell_0/b_s .
\]
Because \(\ell_0 e_s=0\) this is strict and fixes row sums.
It also keeps the actual columns \(i\) and all \(p\in\mathcal P\)
inert, by the just-established zero reads of \(\ell_0\).
No physical weight or clock was removed at this step.

## 2. Full rooted order at the original width

In common permuted coordinates all differences \(A'-A\)
have row span in original genuine \(K\), so kill the original
\(E_9\). By induction every rooted vector through grade ten
is unchanged. For each top nonunary root of total grade eleven,
its advanced factors each have grade at most ten, so all its
actual values are still unchanged. At a top unary root, its
original grade-ten child is unchanged and the weighted row
change is exactly
\[
               b(A'-A)=-\sum_{p\in\mathcal P}\ell_p r_p-\ell_0=-\ell .
\]
This kills the true \(E_{10}\) by its original grade-one
identity. Thus the final tableau is genuinely ordinary order
twelve and \(bA'-bY=0\). This proof uses the original
pre-edit matrix only algebraically after the permutation;
the original permuted matrix is not asserted strict in the
new physical order.

## 3. True flag comparison and exact number of lost axes

Let the true new seeds and spaces be \(\ell'_j,L'_j\).
The new first seed is zero. For \(j\ge2\),
\[
                    \ell'_j-\ell_j=bY^{j-1}(A'-A)\in K\subset L_j .
\]
For any row \(R\), \(R(A'-A)\) also lies in original \(K\).
Consequently the genuine recurrence proves \(L'_j\subset L_j\)
for every \(j\ge2\): it holds at \(j=2\) because only the
new second seed can generate there, and the old row's next
\(A,Y\) marks plus actual \(K\) and the new seed are all in
the next true original room. No special rank condition at
\(L_3\) or numerical choice of a generator is needed.

Every genuine new seed has zero coordinate at all omitted
unit \(p\in\mathcal P\); its \(Y_p\) and its new matrix column
are zero. Both right marks preserve these zeros.
Thus \(L'_5\) is contained in the kernel of evaluation of
\(L_5\) on these \(q\) original axes. Evaluation on \(L_5\)
is surjective to the \(q\) coordinates because the original
genuine \(r_p\in K\) give its separate unit rows by the
omitted-coordinate identities. This proves the refund.

For instance in the blocked \((f_5,f_6)=(5,6)\) minimum
invariant-second case, the
[actual blocked-marker lemma](../erk12-nineteen-minimal-sixth-backward-surplus/README.md#3-blocked-rank-five-accessory-a-true-early-dense-decoder)
supplies exactly such \(AT=0,bT\ne0\) for \(K=L_2\).
If \(K\) has a nonzero localized part at unit, then some
unit coordinate is omitted, so the argument applies whether
\(T\) was literal or not and regardless of the number of
first-residual labels. The deduction of an inert unit lift
for another \((5,7)\) chart is **not** implied by this lemma.
The forbidden aligned rank-four endpoint is the
[published aligned-minimum exit](../erk12-nineteen-aligned-minimum-small-labels/README.md).

[OmittedUnitRefundCosts.lean](OmittedUnitRefundCosts.lean)
checks the real proof's relevant ordinal and grade budget
on four stock releases. The exact tableau edits, order
verification and row-space comparison are written.

## A compensated unit pivot in the aligned two-escape chart

In the [aligned full-spread two-escape \((5,7)\) chart](../erk12-nineteen-aligned-five-seven-two-escape-structure/README.md),
at most one of the five right-to-left \(L_5\) pivots can have clock
one. Here a pivot \(p\) means some genuine \(r\in L_5\) is zero after
\(p\) but has \(r_p\ne0\). This chart has \(E_7=\operatorname{Ann}(L_4)\)
and local \(L_4\) rank at most one on clock one: \(hP_2(Y)\) there only
reads the constant mark of \(h\); in the single-clock form
\(\langle h,g,gY\rangle\), only \(g\) can read that clock.

At a unit pivot \(p\), if \(L_4e_p=0\), the literal \(e_p\) is
already an actual \(E_7\) column. The
[paid context refund](../../PROOF-CORE.md#refund-a-strict-unit-column-by-paid-contexts)
at grade five would contradict the original rank-five \(L_5\).
Otherwise if two pivots \(p<q\) are at unit, the two nonzero \(L_4\)
reads are proportional. Choose \(v=e_p-\kappa e_q\) killing \(L_4\),
so \(v\in E_7\) on the actual unit fibre. Strictness makes \(Av\)
zero through \(p\), while the earlier pivot row has \(rv=r_p\ne0\).
The same paid refund applies to this compensated vector, without
requiring \(bv\ne0\) or assuming it is inert before the edit.

In particular physical 15–18 are four of these pivots. To earn that
placement, the two-escape ledger gives \(T=e_{19}\in E_6\) with scalar
model of exact degree six, and \(F_5=\{z\in F_6:Cz\in F_6\}\).
A proper suffix with \(L_5\)-kernel \(\langle T,v\rangle\), where \(v\)
is clock-local and \(bv=0\), would have \(v\in E_6\) by \(L_5=\operatorname{Ann}(E_6)\).
Its anchored model is zero by its neutral ordinary moments, so \(v\) is
pure and then lies in \(F_5\) by the clock preimage identity. The
suffix-supported \(E_5\) kernel is exactly \(\mathbb Rv\); the preceding
prefix would determine all grade-five models with pure rank four,
contrary to the [dense size-six decoder bound](../erk-dense-width/README.md).

The [two-dimensional suffix no-stall argument](../erk12-nineteen-minimal-sixth-invariant-adjoint/README.md#no-backward-rank-stall-on-a-physical-suffix-in-the-aligned-rank-five-chart)
therefore applies: equality of successive restricted adjoints gives an
\(A,Y\)-invariant primal kernel, whose shortest subsuffix of dimension
two has \(A^2=0\). Alignment and the second primitive give \(bY^2=0\)
there, so localization gives the forbidden ordinary-neutral second
direction (subtract a multiple of \(T\) on the unit fibre). All higher
seeds and marks kill this invariant kernel, and containment of the lower
adjoint in \(L_5\) makes it exactly the \(L_5\)-kernel. The protected
second primitive has nonzero 18th read. Successively no-stall gives ranks
\(1,2,3,4\) on the last \(2,3,4,5\) physical rows for \(L_2,L_3,L_4,L_5\),
respectively; the same ranks hold upon using \(L_5\) on each suffix
because its terminal read is zero. Thus at most one of physical 15–18
is unit. This is a placement restriction, not a width-nineteen exclusion.
