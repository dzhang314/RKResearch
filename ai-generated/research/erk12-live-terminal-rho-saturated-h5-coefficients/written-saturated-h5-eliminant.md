# A division-free degree-eleven eliminant for the regular live-\(\rho\) shape

**Result and scope.** In the pinned 20→13 fold use the normalized live terminal pair \((c_{18},c_{19})=(\rho,1)\), \(\rho=1/2\), the eleven distinct labels including the two weighted forward contact positions \(0,a=1/4\), fixed original nine-row prefix, fixed \(c_{10},c_{11},\gamma=c_{16}=c_{17}\), truthful actual suffix profiles through size five and original physical chronology. In addition use only the cases where the previous physical hypotheses pay the extra \(h_5\) moment, and take the genuine regular \(d\ne0\) locus. Every such order-twelve candidate has \(p=c_{12}\) at a root of a specific nonzero polynomial of degree at most eleven. The eliminant is derived below without a coefficient or clock division. Its subsequent exact coefficient and real filtering gates are held separately. Neither a root nor a compatible real scalar pair is a tableau. The \(d=0\) cases and physical \(\sigma=0,\tau_{16}\ne0,\eta=0\) channel are **not** assumed away by an unconditional exclusion.

## Formal elimination and removal of the zero-divisor artifacts

Retain the previous \(F_i,G_i,H,M_i\), affine in \(p\), and \(d,S,W,L_i\), affine in \(u=c_{15}\) with affine \(p\) coefficients. Write \(A=F_0,A_1=F_1,A_2=F_2,B_0=G_0,B_1=G_1\), reserving the actual suffix block notation in the physical proofs. Put
\[
 \Lambda=S+W,\quad V=dH-\Lambda B_0,\quad J_2=dL_2-\Lambda L_1,\quad
 U=A J_2-L_0 V,\quad f=A A_2-A_1^2,\quad g=A B_1-A_1 B_0.
\]
In particular \(P=d J_2+SWL_0\), \(Q=dV+A SW\), where \(P,Q\) are the exact cleared cubic/quadratic from the preceding sealed moments. One has the exact identity
\[
 A P-L_0 Q=d U.
\]
This is also an identity in homogeneous binary forms \((u,v)\) by homogenizing \(d,S,W,L_i,V\) to degree one and \(J_2,U,Q\) to degree two. In particular \(d=A_1v-Au\) exactly; the artifact at \(d=0\) is visible in this pencil, not detected by numerical subtraction.

Use the padded Sylvester determinant with descending coefficient rows, first the shifts of the first argument, then of the second. Write \(R_{\rm old}=\mathrm{Res}_{3,2}(P,Q)\) and \(R_2=\mathrm{Res}_{2,2}(U,Q)\). The row operation replacing the degree-three form \(A P\) by \(A P-L_0 Q\) preserves the determinant, with \(A^2\) accounting for the two \(P\) rows. Multiplicativity on \(dU\) gives
\[
 A^2R_{\rm old}=\mathrm{Res}_{1,2}(d,Q)R_2=AfgR_2;
\]
the degree-two resultant with \(d\) is exactly \(Q(A_1,A)=Afg\), including the \((-A)^2\) leading factor. These are polynomial identities (the ordinary product formulas first prove them in the generic coefficient field, then the identities retain their padded meaning at every degree drop). Consequently \(A R_{\rm old}=fgR_2\), cancelling a formal factor, not dividing at an evaluated root. \(A\) is nonzero as a polynomial in \(p\): the preceding point receipt separated \([u^2]Q(0)=A(0)(A(0)H(0)-B_0(0)^2)\) from zero. Alternatively the generic identity can be read in the coefficient indeterminates before specialization.

For two padded quadratics \(F,G\), write \(\mathcal B(F,G)\) for the symmetric \(2\times2\) coefficient matrix of \((F(x)G(y)-F(y)G(x))/(x-y)\) in the basis \(1,x\) and \(1,y\). Its entries are \(F_1G_0-F_0G_1,\ F_2G_0-F_0G_2,\ F_2G_1-F_1G_2\), in order \(00,01,11\); here these subscripts denote the quadratic slots, not the earlier moments. With that sign convention \(\det\mathcal B(F,G)=-\mathrm{Res}_{2,2}(F,G)\), as follows from the usual two-quadratic formula, or polynomial extension of the distinct-root product. Swapping two degree-two resultant arguments preserves its sign.

Put \(z=(V_0,V_1)^\top\) for the affine \(u\) coefficient vector of \(V\), and \(\lambda=A M_1-A_1 M_0\). By bilinearity, \(\mathcal B(Q,U)=\mathcal B_0+A\mathcal B_1\), where
\[
 \mathcal B_0=\mathcal B(dV,-L_0V)=\lambda zz^\top,\qquad
 \mathcal B_1=\mathcal B(dV,J_2)+\mathcal B(SW,-L_0V)+A\mathcal B(SW,J_2).
\]
The equality for \(\mathcal B_0\) follows because the two common \(V\) factors remain outside the divided difference \(\mathcal B(d,-L_0)=\lambda\). Thus the rank-one part has determinant identically zero. Expanding a two-by-two determinant now extracts the factor **exactly**:
\[
 R_2=A Z,\qquad
 Z=-\lambda\bigl(V_1^2(\mathcal B_1)_{00}
          -2V_0V_1(\mathcal B_1)_{01}+V_0^2(\mathcal B_1)_{11}\bigr)
       -A\det\mathcal B_1 .
\]
The definition of \(Z\) uses only additions and multiplications. The \(p\)-degrees of \(V,J_2,\lambda\) are at most two, of \(dV,L_0V\) at most three, and of all entries of \(\mathcal B_1\) at most five. Hence \(\deg_p Z\le11\). This proves \(R_{\rm old}=fg Z\) as a polynomial identity. The exact old positive \(R_{\rm old}(0)\) pays nonidentity of \(Z\) without running any new specialization, along with nonzero \(f(0),g(0),Z(0)\); it does not identify the leading degree. The old \(p=0\) remains a formal nonidentity probe, not a physical stage coordinate.

## All actual regular roots are retained

At a candidate with \(A\ne0,\ d\ne0\), the old moment conditions \(P=Q=0\) give \(U=Q=0\). A finite common root makes the padded two-quadratic determinant vanish, even when a leading coefficient vanishes, so \(A Z=0\) and hence \(Z=0\). We do **not** discard a candidate on \(f g=0\) merely because that factor was removed. At \(A=0\) we have \(d=A_1\ne0,\ f=-A_1^2\ne0\). If \(B_0\ne0\), then \(g=-A_1B_0\ne0\) as well and \(R_{\rm old}=0\) implies \(Z=0\). If \(A=B_0=0\), then \(Q=A_1^2H\) is constant in \(u\). Either it has no root or it vanishes identically, and the latter is impossible by the already certified nonzero padded fiber determinant \(\mathrm{Res}_p([u^0]Q,[u^2]Q)\). This uses its proved finite-common-root property, not an assumption about a candidate's own quadratic leading coefficient. Thus \(Z\) is necessary across the full specified regular branch. Only the guards of this paragraph and the earlier paid host use are licensed.

## Bounded coefficient certificate

The two old archived positive signs and the six underlying source pins are authenticated. The coefficient checker calls only the pinned moment **ingress** and its fixed affine coefficient reads; it does not call the earlier point or fiber arithmetic. There is no new old moment: exactly \(\mu_0,\ldots,\mu_6\) suffice. With the preceding \(b=3600\) moment scale, \(Q,U\) scale by \(b^3\), \(\lambda,V_i\) by \(b^2\), \(\mathcal B_1\) by \(b^5\), and \(Z\) by \(b^{11}\). It builds coefficients by the division-free rank formula, independently checks overlap of the padded product \(A Z\) and the two-quadratic resultant formula in all thirteen degree-\(\le12\) slots, and matches \(f(0)g(0)Z(0)\) against the old archived \(b^{15}\) positive point enclosure. Overlap checks audit arithmetic consistency; the exact identities above, not interval cancellation, prove equality. Only twelve degree-\(\le11\) slots are emitted; an unseparated leading interval is not proof of exact zero. Data for the small \(u\) and denominator filter come from the same already-read arrays. No old resultants or full tree banks are recomputed.

## Held real-root and candidate cover

The follow-on consumes only the separately authenticated new coefficient receipt and the fixed old scalar labels. For each sign separately compactify the half-line by \(p=\pm t/(1-t)\), \(0<t<1\). The degree-eleven *padded* homogeneous transform is \(\sum_{k=0}^{11}Z_k(\pm t)^k(1-t)^{11-k}\). Its Bernstein coefficients are \(Z_k(\pm1)^k/\binom{11}{k}\), all multiplied by the same positive integer LCM for integral scaling. This remains valid without exact degree eleven. Infinity is an open, nonphysical boundary, and no zero at infinity is counted as a finite candidate. Degree padding does not change any finite roots. Exact \(p=0\) is already not a root. Bound each cell's real root multiplicity by the maximum sign variations over its outward Bernstein intervals; when both endpoints have separated signs, impose the correct parity and use the intermediate value theorem. A strictly opposite-sign cell with bound one is an exact unique simple root bracket, not just a sampled sign change. Split with directed de Casteljau, intersecting the shared midpoint with direct homogeneous evaluation, and never discard a midpoint with unseparated sign. Independently record positive and negative covers, accepted finite brackets and all unresolved cells (including any unresolved unbounded tail). Verify contiguous coverage of each half-line projectively. Refinement after a unique simple bracket uses only direct midpoint sign and limited bisection.

On an isolated finite \(p\) bracket one may reject all real \(u\) if the exact quadratic \(Q(p,u)\) has strictly negative discriminant and separated quadratic coefficient. Otherwise define
\[
 I=Q_2 U_0-U_2 Q_0,\qquad J'=Q_2 U_1-U_2 Q_1.
\]
If \(J'\) is separated, any common finite root has \(u=-I/J'\). Conversely at an exact \(Z\)-root, \(\mathrm{Res}_{2,2}(U,Q)=0\); since \(J'\ne0\), at least one of the quadratic leaders is nonzero. The identity \(Q_2 I^2-Q_1 I J'+Q_0(J')^2=Q_2 R_2\), or its swapped version if \(Q_2=0\), shows this is an actual finite common root. When \(A,d\) are both separated, it recovers \(P=Q=0\) and \(s=S/d,\ w=W/d\). Unlike the formal necessity theorem, the held back-substitution need not resolve \(A=0\). Overlap at any exceptional denominator is unresolved, not rejection. Retain distinctness of all eleven labels, and test the two terminal cardinal numerators \(\int N/(X-\rho),\int N/(X-1)\) if there is a safely bounded real pair. These need one shared nine-site product \(W_9=N/[(X-\rho)(X-1)]\) and two exact low scalar integrals \(\int W_9,\int XW_9\) on the candidate enclosures, not old quadrature replay; liveness is proved only when both signs separate. A coefficient magnitude or subdivision cap is a computational gate, not a restriction on actual clocks.

Any pair surviving these scalar tests realizes the four stated necessary scalar equations and the guarded degree-eleven quadrature support, not the actual adjoint premise or any tableau. Other branches stay untouched. Nothing in this note asserts that the held coefficient or cover run has taken place.
