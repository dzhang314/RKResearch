# A stage-eight moving first clean cannot have its second clean at stage nine

**Scope.** Use the exact moving weighted-literal-origin live-triple
late-pole chart of the [original stage-window theorem](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-active-live-pool-triple-weighted-origin-moving-stage-window/README.md):
a real ordinary width-twenty DIRK14 of
\((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\),
\(\dim U=0,\ f_5=3\), strict cyclic support \(R=\operatorname{supp}\xi\),
hidden cubic, and an actual affine zero of \(M_2\) at a live
signed pole triple of clock \(\rho\). The three ordinarily weighted
exterior cleans are the literal origin \(O\) and proper
cleans \(a,t\), with physical \(a<t<\omega\), where \(\omega\)
is the unique ordinarily weighted pole. Both unweighted pole
peers \(i,j\) precede \(t\) by the
[allocation's dispatch](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-active-live-pool-triple-three-clean-weighted-origin-partial/README.md#4-disjoint-dispatch).
Take \(\Lambda\ne0\) and none of \(a,t,\rho\) numerical one.
If \(a\) is actual stage eight, \(t\) cannot be actual stage
nine. This is an exact physical adjacency exclusion, not a
restriction from numerical clustering. Physical \(t\ge10\),
numerical-one roles, and other charts remain open here.

## 1. Both original clean rows have zero commutator

Set \(K=CA-AC-A^2\) on the original tableau.
The stage-window theorem, §3 proved that if \(a=8\),
the actual \(A_{aa}=0\) and the entire original row \(a\) of
\(K\) is zero. Its moving grade-eight decomposition gives,
for every original genuine \(f\in E_6\),
\[
       Kf\in F_8\subset Z+v\mathcal P_4(C)+\mathbb R(CL_7(c)).
\]
The remaining scalar line is nonzero at actual \(a\) and
the other parts vanish there, so the already zero row \(a\)
removes that scalar coefficient. In particular \(Kf\) vanishes
at actual \(t\), since \(Z\) is supported on \(s,i,j\) and
\(v_t=0\) by the true clean band. Here the weighted-origin
scalar line is used, not an unweighted-ghost calculation.

Suppose \(t=9\). The actual crop through \(t\), after
separating the true \(s\) axis \(e_s\in F_3\), has eight raws:
\(O,a,t,i,j\) and exactly three off-pole \(R\) singletons.
The pole pair is already in the prefix through \(a\):
both peers are strictly before \(t\), there is no
intervening stage, and the actual exterior \(a\) is not a
pole raw. The numerical pole repeat is therefore compulsory.
The only additional possible repeats in this separated crop
are a singleton off-pole \(R\) peer of \(O,a,\) or \(t\).
By the stage-window proof, both the \(O\)- and the \(a\)-peer
cannot coexist in the prefix through actual stage eight:
with the mandatory pole pair that would give three repeats
and at most four quadrature labels after omitting the zero-row-\(a\)
tap of \(s\), excluded by the positive degree-six square test.
Since the only new physical raw is the exterior clean \(t\),
the two earlier endpoint peer possibilities do not change.
Consequently there are at most three repeated classes and
at most seven distinct labels after separating \(s\).

On these labels the genuine scalar fields through degree six
fill the class-constant crop. The \(v\) difference is nonzero
in every repeated class, by the signed first and square moments
of the pole pair for \(\rho\), and by \(P(0),P(a),P(t)\ne0\)
at a repeated exterior label (the exterior raw has \(v=0\)
and the off-pole raw \(v=P(c)\)). Thus the actual
\(v,Cv,C^2v\in F_6\) fill all repeat differences: at a class
of clock \(d\) their contrast row is \(\Delta v_d(1,d,d^2)\),
and these rows have full rank for at most three distinct \(d\).
Restoring \(e_s\) makes the **original \(E_6\) restriction
through \(t\) full** in all nine physical coordinates;
coincidences with \(s\) do not affect the calculation.
Since the original row \(t\) of \(K\) vanishes on true \(E_6\)
and by triangularity has no later entry, it is the zero row
in every column. At its diagonal it gives \(A_{tt}=0\).

## 2. A single bank cannot realize these two clean outputs

The original column \(a\) in row \(t\) now satisfies
\[
         0=K_{t,a}=(t-a)A_{ta}.
\]
The clock term has that coefficient; the only two terms in
\((A^2)_{t,a}\) have the two zero diagonals, because \(a,t\)
are physically adjacent. Thus \(A_{ta}=0\), since their
numerical clean clocks differ.

By the same rooted argument as the stage-window order-seven
prefix, the true \(F_j\), \(j\le7\), vanish at both actual
clean rows and their \(A\) advances of all elementary columns
through size seven are exact. At \(a\) the only possible
donors are actual rows \(1,\ldots,7\) since its diagonal is
zero. At \(t\) the only possible donors are also those same
seven rows, since \(A_{tt}=A_{ta}=0\). Lower triangularity
makes the first seven elementary columns agree with the
original ones on the first-seven principal bank \(A_0\).
For \(d=a,t\), divide this bank by \(d\ne0\) and take
ordinary weights \(A_{d,k}/d\), \(1\le k\le7\).
By rooted homogeneity, both are actual real DIRK tableaux
of order seven. These are genuinely the original tap rows
(the only normalization is their separately permitted time
scale), not new chosen outputs or a change of the physical
axes. In each, the final original tap \(A_{d,7}\ne0\):
otherwise deleting its last donor would give a real width-six
order-seven tableau, contrary to the native
[ordinary floor](../../lean/RKCert/UniformDIRK.lean)
\(\mathrm{RKCert.dirkRingFloor\_le\_stages}\) at order seven.

Use column \(7\) of the two actual zero \(K\) rows. In each
\((A^2)_{d,7}=A_{d,7}A_{77}\): the only other possible
terms use the explicit clean diagonals or \(A_{ta}=0\).
Consequently
\[
           0=K_{d,7}=(d-c_7-A_{77}) A_{d,7},\qquad d=a,t .
\]
Both nonzero original taps now force \(a=c_7+A_{77}=t\),
contrary to the distinct proper clean clocks.
This completes the adjacency exclusion without any assumption
on the numerical ordering of the seven donor clocks, an
extra \(D'_2\), or an arithmetic replay.
