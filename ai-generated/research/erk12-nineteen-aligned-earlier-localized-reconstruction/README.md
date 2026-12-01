# Localized earlier aligned ERK12 surplus: a true one-coordinate reconstruction

**Result.** Let a strict real ordinary rooted order-twelve
tableau be aligned, \(bA=b(I-C)\), and have actual earlier
surplus
\[
 L_4=hP_2+\mathbb R\sigma,\qquad
 L_5=hP_3+\mathbb R\sigma,
 \qquad h=2\beta A-\beta Y,\quad \beta=bA=bY,\quad Y=I-C .
\]
Assume the localized nonzero \(\sigma\) has distinct
fifth-room direction, and \(h\) has at least five actual
active numerical labels. Let \(j\) be the **latest physical
nonzero \(\sigma\)-support position** at its one clock.
Each of the following conditions is impossible:
1. \(\beta_j=h_j=0\);
2. \(\beta_j=0\) and \(\sigma A\in hP_1+\mathbb R\sigma\);
3. \(\sigma A\in\mathbb R h+\mathbb R\sigma\).

In particular stationary \(\sigma\) is excluded without
regard to the pole clock or its coincidence with active
\(h\). This handles the silent-h unit pole in this earlier
localized case, not all unit or nonunit poles. It also
bounds the position of the last actual \(\sigma\)-support
in the remaining higher-advance cases. The unrestricted
real interval remains **19–21**.

Use actual grade equal to rooted size minus one.
The [earlier-surplus normal form](../erk12-nineteen-aligned-earlier-surplus/README.md)
pays \(\sigma\) genuinely at grade four, with
\(L_3=hP_1\) or \(hP_1+\mathbb R\sigma\)
according to the actual earlier rank.
No higher numerical grade is assigned to a row
merely from an annihilator fit.

## 1. Keep the true insertion error, not a copied deleted coefficient

Delete only coordinate \(j\) and reconstruct its value by
\(\sigma z=0\), using only earlier positions of its own
numerical clock. With restriction \(\pi\) and reconstruction
\(S\), one has
\[
        \pi S=I,\qquad \operatorname{im}S=\ker\sigma,\qquad
        S\pi=I-e_j\sigma/\sigma_j .
\]
The strict comparison \(A_*=\pi AS\) is causal: each
reconstructed donor uses earlier physical representatives
than itself, and the donor was originally strictly before
its retained receiving row. The maps commute with \(Y\)
since the reconstruction is at one clock. Also
\(S\mathbf1=\mathbf1\) since \(\sigma\mathbf1=0\)
by its true grade.

For any original row \(r\), the exact comparison advance
is
\[
            (rS)A_* = rAS-\frac{r_j}{\sigma_j}\sigma AS .
                                                                  \tag{1}
\]
In particular the missing column is not reinstated
by assuming the fourth states copy; its exact correction
is visibly the one displayed in (1).

Put \(\beta_*=\beta S\), \(h_0=hS\) and use \(Y_*\) for
the comparison's reflected clock diagonal.
The first residual is
\[
             h_*:=2\beta_* A_*-\beta_*Y_*
                   = h_0-\frac{2\beta_j}{\sigma_j}\sigma AS .
\]
In cases 1 and 2 it equals \(h_0\).
In case 3 it is a scalar multiple of \(h_0\).
This multiple cannot vanish: \(\beta_*\) has zero read on
every unit clock (same-clock reconstruction preserves
this original condition), but has a true nonzero scalar
constant read. If \(2\beta_* A_*=\beta_*Y_*\), strictness
makes the last nonzero \(\beta_*\)-coefficient be at unit,
a contradiction. In all cases \(h_*\) and \(h_0\) therefore
generate the same nonzero row line.

The scalar moments \(\beta_*Y_*^j\mathbf1\) agree with
the original first Beta density for every tested mark
here; the genuine \(h_*Y_*\mathbf1=0\) follows from
the same statement on \(h_0\).
At each offpole clock all original \(h\)-reads
are unchanged: the only changed coordinate of the
reconstruction is at the pole, and depends only on
its own fibre. Hence \(h_*\) has at least four distinct
active labels, even if the entire original pole
\(h\)-read disappears. These are individually active
labels, not pooled moments.

## 2. Exact minimum weighted band through four after reconstruction

Use an induction on the weighted length \(d\le4\).
For an actual comparison state of length \(d\le3\)
whose density is \(\kappa Y^d\) times the original
first Beta density, choose as representative the
canonical **original** row
\[
                   r=\kappa\beta Y^d+hP(Y),
                          \qquad \deg P\le d-1
\]
(\(P=0\) if \(d=0\)).
The induction assertion is that its \(S\)-read is the
comparison state. A \(Y\)-mark transfers exactly.
For an \(A\)-advance the original primitive error
is in \(L_{d+2}\subset hP_d+\mathbb R\sigma\),
because the original \(\beta\) uses our first paid
grade before these weighted words. The genuine
room inclusions are \(L_2\subset\mathbb Rh\),
\(L_3\subset hP_1+\mathbb R\sigma\), and the
given \(L_4,L_5\). Aggregating kills \(\sigma\).
The only remaining correction is the actual (1).

At \(d=0\) the residual was just computed, with
degree zero on \(h_0\) in all cases.
At \(d\ge1\) case 1 has \(r_j=0\) for **every**
canonical lift, since both initial coordinates
are zero. In case 2 the correction in (1) has
degree at most one on \(h_0\), already paid
by \(d\ge1\). In case 3 its degree is zero.
Thus all comparison corrections at weighted
positive cost \(d+1\le4\) stay in
\(h_0P_d=h_*P_d\).
The argument does not assume alignment or full
ordinary rooted order after deleting \(j\).
It only asserts these actual linear word states
and the separately transported moments.

This is exactly the
[four-cost weighted minimum-band veto](../erk12-nineteen-aligned-minimum-many-labels/README.md#1-a-reusable-four-cost-weighted-comparison-with-no-score-at-unit):
a strict first Beta bank with no unit score and at
least four active \(h_*\)-labels. It is impossible.
The three hypotheses above are therefore genuine
exclusions, not merely numerical gauges.

## 3. Further physical restrictions on a remaining localized accessory

Write \(\sigma A=hQ+\lambda\sigma\).
If \(\sigma\) is genuine already at grade three,
then \(Q\in P_2\) from the true \(L_4\);
otherwise \(Q\in P_3\) from the true \(L_5\).
These are exact original row fits. At every original
position strictly later than \(j\), \(\sigma A\) is
zero by strictness and the last support of \(\sigma\).
In particular at every distinct \(h\)-active nonpole
label represented there, \(Q\) has a root.
A nonzero \(h\)-polynomial on the active labels is
unambiguous at these degrees, since there are at
least five \(h\)-labels.
If \(\sigma\) enters by grade \(k=3\) or \(4\), and
there are at least \(k\) such distinct later offpole
labels, then \(Q=0\), which is case 3 proved impossible.
Thus there are at most \(k-1\) such labels later than
\(j\), regardless of repeated or raw physical sites.

Also a surviving \(\beta_j=0\) case has \(h_j\ne0\)
and \(\deg Q\ge2\). If the accessory was actually
grade three, this means \(Q\) is exactly quadratic;
the two-distinct-late-label boundary pins both
its roots. A surviving \(\beta_j\ne0\) case has at
least a nonconstant \(Q\). These are necessary
conditions; a genuinely higher advance and other
early surplus geometries remain open.

[LocalizedReconstructionBudget.lean](LocalizedReconstructionBudget.lean)
checks the genuine cut, degree and surviving-label
counts on stock Lean. All actual tableau and
state-transfer deductions are written.
