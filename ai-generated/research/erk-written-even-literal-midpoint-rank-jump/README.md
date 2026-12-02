# A last-living literal even midpoint forces a double pure rank jump

## Statements

Over a characteristic-zero field, let an original strictly explicit
Runge–Kutta tableau satisfy ordinary rooted order \(2q\), for
\(q=6,\ldots,10\). Write \(E_j,F_j\) for its true numerical rooted
space and pure defect space at grade \(j\) (rooted size minus one).
Let \(t\) be the last original stage with \(b_t\ne0\), and let
\(e_t\) be its literal coordinate in the original tableau.

**Width-free claim.** If \(e_t\in E_q\), then
\[
                   \dim F_q\ \ge\ \dim F_{q-1}+2 .            \tag{1}
\]
No width, backward rank, invariant-core data, nonzero weight count,
physical lastness, or hypothesis about the omitted raw part of
\(F_q\) is needed.

**At exactly \(3q\) physical stages.** The original pure ranks
satisfy \(q\le f_q\le q+1\), \(f_{q-1}\ge q-1\). In this window,
the actual last-living midpoint is literal if and only if
\(f_q=q+1\). In that case \(f_{q-1}=q-1\) and the first actual
adjoint residual vanishes. In the other case \(f_q=q\),
the midpoint is not literal: a nonzero first residual requires
\(c_t\ne1\), while a zero first residual gives exact paid pair
and monomial backward rank \(q-2\) at the even midpoint cut.

This is a written consequence of the independently published
physical-last forward exclusion and reviewed native ingress
lemmas. It is not an unconditional stage-count theorem and
does not assert native formalization of that forward exclusion.

## 1. Rank step and literal axis survive the true crop

Let \(R\) be restriction to the full original prefix through \(t\),
retaining all stages \(i\le t\), including zero weights within it.
All omitted weights are zero, and strictness means no omitted
donor enters a retained row. Thus the cropped tableau is strict
of the same ordinary order, the cropped \(t\) is physical last
and living, and its actual spaces satisfy
\[
                   E_j'=R E_j,\qquad F_j'=R F_j .
\]
The equalities follow on generators: a rooted vector restricts
to the same rooted vector for the leading submatrix, and likewise
for a difference of normalized equal-size rooted vectors. These
are precisely the reviewed prefix and suffix-order lemmas in
the pinned sources. In particular \(Re_t\) is the literal final
coordinate in \(E_q'\).

Assume the contrary rank cap \(\dim F_q\le\dim F_{q-1}+1\).
The quotient map
\[
          F_q/F_{q-1}\ \longrightarrow\ RF_q/RF_{q-1}
\]
is well defined and onto, so
\(\dim F_q'\le\dim F_{q-1}'+1\).
Nothing is said about survival of any *preselected* original head.
In particular loss of head independence in this restriction
causes no logical problem.

On the genuine cropped tableau, the available ordinary \(2q\)
order and the original first retained row pay degree-\(q\)
polynomial separation from \(F_q'\) by the reviewed
\(\texttt{explicit\_coeff\_separated}\). The reviewed
\(\texttt{flat\_clock\_head}\) theorem, with its grade \(j=q-1\)
and interval \(d=1\), now applies directly to the cropped cap.
Here \(j\ge3,\ d>0\). It earns a *new* \(C'\)-invariant core,
positive head length \(r\), and genuine consecutive flags
\[
 F_{q-1}'=U'+w'P_{r-1}(c'),\qquad
 F_q'=U'+w'P_r(c').
\]
The marked heads are independent modulo \(U'\). One can read this
directly from the native output: the first flag has rank
\(\dim U'+r\) and the next has one more, equal to the rank of
the core plus the \(r+1\) stated marks. In particular the native
argument also excludes a stationary cropped midpoint under the
same paid separation.

Apply the published
[arbitrary-length physical-last literal exclusion](../erk-written-even-literal-arbitrary-head-forward-exit/README.md)
to this actual cropped tableau. It has all of its hypotheses:
the original ordinary order persists, the newly earned genuine
one-head flags have invariant core and independent marks, and the
cropped live last axis is literal at grade \(q\).
That proof itself earns its unit clock and exact scalar marker.
This contradiction proves (1).

## 2. Exact width-\(3q\) consequences for true midpoint ranks

The native grade-five surplus and strict paid pure-rank growth
through grade \(q\) give \(f_{q-1}\ge q-1,\ f_q\ge q\).
These are measured in the original tableau, not the cropped one.
The exact midpoint scalar separation and the even midpoint
backward budget give
\[
 \dim E_q=q+1+f_q,\qquad
                    2q-1+f_q+\dim L_1\le3q ,
\]
where \(L_1\) is the actual span of the first adjoint seed.
Thus \(f_q\le q+1\). If \(e_t\in E_q\), (1) and the lower
bound on \(f_{q-1}\) force \(f_q=q+1,\ f_{q-1}=q-1\).
The budget now makes the first actual adjoint seed zero.

Conversely, for \(f_q=q+1\), the exact original rank is
\(\dim E_q=2q+2\), so the codimension of \(E_q\) is \(q-2\).
The reviewed \(\texttt{reverse\_capacity\_terminal}\) at forward
grade \(q\) and backward index \(q-2\) has exactly its full order
payment \(q+(q-2)+2=2q\). Its measured room
\(3q\le\dim E_q+q-2\) holds with equality. It therefore earns
\(c_t=1\), actual alignment, and \(e_t\in E_q\) for the specified
original last-living stage (there is no trailing-weight hypothesis
beyond what last living means). It also identifies both
adjoint flags there with the genuine annihilator.

If \(f_q=q\), the same original annihilator has dimension
\(q-1\), but (1) implies \(e_t\notin E_q\).
Let \(B\) and \(B_{\rm prim}\) be the actual indexed pair
and monomial flags at index \(q-2\). They satisfy
\[
     B\subseteq B_{\rm prim}\subseteq\operatorname{Ann}(E_q).
\]
If the first adjoint residual is nonzero, true strict backward
growth makes \(\dim B\ge q-1\), so both flags equal that
annihilator. If \(c_t=1\), all these exact paid rows vanish at
\(t\) by the reviewed last-living reflected-zero transport,
and duality would put \(e_t\) in \(E_q\). Thus \(c_t\ne1\).

If the first adjoint residual is zero, the literal last live
clock is \(1\) by the native last-active endpoint identity.
The same reflected-zero transport shows that a fully saturated
monomial flag at that index would make \(e_t\) literal. Hence
the monomial flag has rank at most \(q-2\); true strict growth
already gives the pair flag rank at least \(q-2\). The pair and
monomial flags are therefore equal of rank exactly \(q-2\).
This last result is a single-rank deficit in the actual
annihilator, not an assertion of further clock invariance.
