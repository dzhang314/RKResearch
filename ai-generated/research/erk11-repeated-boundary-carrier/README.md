# Three live carriers cannot have exactly one repeated seventh boundary

**Result (reals first).** An ordinary seventeen-stage ERK11 in the maximal all-live half-clock sole-late-carrier chart cannot have three quadratic carriers and **exactly one repeated** seventh boundary. This excludes that physical chart over the reals, and the same proof works over any ordered field. It covers either orientation, without assuming that the weighted transpose has ordinary order eleven. Together with the existing [both-new exclusion](../ERK11-SOLE-LATE-CARRIER-CENTER-EXCLUSION.md), any surviving three-carrier case in this chart must repeat **both** boundaries. The unrestricted real ERK11 interval remains 17–18.

**Where this sits.** The [actual two-front reduction](../ERK11-SOLE-LATE-CARRIER-TWO-FRONT.md) fixes the three carriers at physical 2, 9 and 16. The old central exclusion only applies when physical 7 and 11 are genuinely new within their own fronts. The four-carrier sibling has its separate [terminal-mask exit](../ERK11-FOUR-CARRIER-TERMINAL-MASK.md). Two carriers, other quadratic/output-support patterns, and both-repeated boundaries are not treated here. In particular this is not a refinement of the dormant-eight topology, whose center is not a carrier.

## 1. Actual mixed flags, keeping the repeated boundary

Orient the repeated side to the left for notation. Original physical 6 and 7 share the live clock \(z\), with distinct actual response values. The left plateau is \(a\), the right plateau \(d=1-b\), and the actual calibrated half-clocks are \(h=a/2\), \(e=1-b/2\). Use \(x=c_8\), \(y=c_{10}\). The inherited new-sixth-clock guards give \(z\notin\{0,h,a\}\). Each plateau width is live.

Let \(W=X^2(X-a)^2\), \(V=(1-X)^2(X-d)^2\), \(P=JW\), \(Q=\bar JV\) denote scalar models and their anchored primitives. Write \(v_L,v_R\) for the actual grade-four vectors of the two-front flag with those square models. At the repeated left boundary use the **other** actual grade-four vector \(m_L\) with model
\[
 M(X)=(X-z)W'(X),\qquad P_M=JM=(X-z)W-P.
\]
This is the two-front vector \((C-z)(W'(C)-W'(\theta)S)\), where \(S\) is the carrier indicator and \(\theta\) its common physical clock, with a common physical scaling of both quartics. Thus \(m_L\) vanishes through physical 7 and at all carriers and is the literal scalar \(M(c_i)\) at every noncarrier. In contrast \(v_L\) need not vanish at physical 7. The paid actual two-front equation, after scaling to physical clocks, is
\[
                      A(v_L+m_L)=(C-z)v_L .
\]
The right boundary is new, so \(v_R\) vanishes from physical 11 onward and at the carriers. The two support primitives are \(p_M=A m_L\) and \(r=A^\star v_R\), with models \(P_M,Q\). They meet only at the actual carrier row 9, where both primitive values are nonzero.

For a left anchored degree-five polynomial let \(\ell_u\) be evaluation at physical clock \(u\); for a right anchored one let \(r_v^{\rm ev}\) be the corresponding evaluation. Write \([L,R]\) for the inverse mixed Gram. On the bases \(X^{i+1},(1-X)X^j\), it is the inverse of \(\int X^{i+j+1}(1-X)\), \(0\le i,j<5\). In particular
\[
       [\ell_u,r_v^{\rm ev}]=u(1-v)\mathcal K(u,v)
\]
where \(\mathcal K(u,v)=(1,u,\ldots,u^4)(210N)(1,v,\ldots,v^4)^T\) and \(N\) is the integer inverse-Gram table in the replay. The true middle rows satisfy \([L_i,R_j]=\delta_{ij}/b_i\). At carrier 9, \(L_9\sim\ell_a\) and \(R_9\sim r_d^{\rm ev}\) with both multipliers live.

Thus \(\mathcal K(a,d)\ne0\). The mixed grade-five plus five identity \(\int P_MQ=b_9(p_M)_9r_9\) and the actual carrier Gram diagonal give
\[
       \mathcal K(a,d)\int P_MQ=-a^4 b^4/900,
\]
using \(P_M(a)=-a^5/30\), \(Q(d)=b^5/30\), and dividing only by \(ab\). Set \(H_0=\int WQ=\int PV\), \(J_0=\int PQ\), \(C_2=\int XWQ\). Here \(H_0>0\) on the reals, since it is the integral of the nonzero polynomial square \([u(u-a)(1-v)(v-d)]^2\) over \(0<u<v<1\). The finite rational Gram of that simplex is positive definite with positive rational elimination pivots, so the same strict sign holds over every ordered field. This is the one place where the general field argument specifically needs an ordered guard. We obtain
\[
         \boxed{z=N_z/D_z,\quad
         D_z=\mathcal K(a,d)H_0,\qquad
         N_z=\mathcal K(a,d)(C_2-J_0)+a^4b^4/900 .}
\]
Do not replace this live square-model \(H_0\) by the signed mixed mass \(H\) below.

## 2. Three necessary width polynomials, including the zero signed mass

### Actual repeated-row off-diagonals

The general left anchored stage functional at a noncarrier with clock \(t\) has the form
\[
       \ell_t-P(t)\ell_a/P(a)+F_i S_t+(Av_L)_i\ell_a/P(a),
\]
where \(S_t\) is a vector-valued quadratic in \(t\). This follows from the true grade-five pure basis \(S,F,CF,C^2F,Av_L-P(C)\). The last pure vector is independent of the first four by its common nonzero defect at the two distinct physical left plateau responses. Subtracting the literal zero left plateau reads (rows 4 and 5) gives \(S_a=0\) and the stated coefficient of the last pure vector. At the left half-clock and at physical 6 the primitive is zero and the responses are
\[
 f_h=a^2/8,\qquad f_z=z^2(a-z)/a.
\]
Consequently \(S_h=-(\ell_h-P(h)\ell_a/P(a))/f_h\) and \(S_z=-(\ell_z-P(z)\ell_a/P(a))/f_z\). At physical 7 the primitive is still zero, but its response at \(z\) differs from \(f_z\), so the **actual** direction is
\[
                  L_7\sim\ell_z-P(z)\ell_a/P(a).
\]
In particular \([L_7,R_9]=0\) forces
\[
 A(z)=a^4\mathcal K(z,d)-z^2(6z^2-15az+10a^2)\mathcal K(a,d)=0.
\]
It is legitimate to remove the universal factor \(z-a\), which is live.

Let \(E_0,E_d\) be the right model derivative functionals at own origin and plateau. Since the right boundary is new, \(R_{11}\) kills the models \(V,XV,Q\): both the square and its clock multiple are zero there, as is the strict reverse primitive. The annihilator of \(V,XV\) is the span of right plateau evaluation and its two derivative functionals. On \(Q\) the derivatives are zero and the plateau evaluation is live. Thus **actual nonzero** \(R_{11}\) belongs to \(\operatorname{span}\{E_0,E_d\}\). Both \(\ell_a\) and \(\ell_z\) pair to zero with it, by the row 9 and row 7 mixed off-diagonals. Therefore
\[
 [\ell_z,E_0][\ell_a,E_d]-[\ell_z,E_d][\ell_a,E_0]=0.
\]
Its universal factor \(z(z-a)\) is live. These two tests make no choice of right derivative pivot or of a scalar clock at physical 10.

### The two-site clock product

Let
\[
 H=\int P_M V=\int M Q,\quad
 C_1=\int XMQ,\quad B_1=\int XP_MV,\quad
 I_j=\int X^j M V\ (j=0,1,2).
\]
The paid products \(m_L r\) and \(p_M v_R\) are supported only at physical 8 and 10, respectively: the actual quartics are zero at the central carrier, and the primitives vanish on the appropriate strict side. Their shifted payments give \(Hx=C_1,Hy=B_1\). The quartic product is supported only at 8 and 10, so its degree-two clock mask is paid zero:
\[
               I_2-(x+y)I_1+xy I_0=0.
\]
Multiplying through by \(H^2\) gives the third test
\[
                      H^2 I_2-H(B_1+C_1)I_1+B_1C_1 I_0=0 .
\]
This implication is valid also if \(H=0\); neither a sign nor a pivot is assumed for this mixed signed mass.

### Projection

Substitute \(z=N_z/D_z\) in the three tests. Homogenize the two cubic quotients from the off-diagonals at \((N_z,D_z)\), and in the third use the cleared linear quantities before the threefold product. Removing only the recorded factors of \(a,b\) gives required width polynomials \(A_*,B_*,C_*\) of bidegrees \((23,22),(21,21),(24,21)\). The source independently checks the exact inverse Gram and these divisions.

## 3. A complete exact width-field ingress

The exact integer \(b\)-resultants of \((A_*,B_*)\) and \((A_*,C_*)\) have degrees **849** and **909** (bounds 945 and 1011). Independent modular multivariate resultant images check the CRT reconstruction (77 and 78 primes against coefficient bounds of 4583 and 4669 bits). Each exact factorization is multiplied back. Their complete degree/multiplicity ledgers are respectively
\[
 1^{192},4^{21},4^{42},24^9,189;qquad
 1^{204},4^{15},4^{30},24^9,120,189 .
\]
The exact common norm has degree 777 and factors \(1^{192},4^{15},4^{30},24^9,189\). Even an actual leading-degree drop must project to this common norm. Its linear factor is the forbidden \(a=0\).

Specialize over each exact \(a\)-field first. The following removals, where needed, are performed by exact monic division on \(A_*\).

| Field | Original exact \(b\)-degrees of \(A_*,B_*,C_*\) | Exact removals from \(A_*\) | Full simple \((p,a,F'(a))\) | Retained residue degrees |
|---|---:|---|---|---:|
| degree 4, multiplicity 15 | 19,18,18 | none; genuine exact leading drop | 19,15,11 | 19,18,18 |
| degree 4, multiplicity 30 | 22,21,21 | \(b\) three times | 19,17,1 | 19,21,21 |
| degree 24 | 22,21,21 | the monic linear \(\gcd_b(D_z,N_z)\) three times | 17,5,11 | 19,21,21 |

Each retained anchor has its full degree and the complete residual three-polynomial gcd is **1**. In the degree-24 row every removed factor divides the live \(D_z\) over the exact field, not just a reduction. The full leading coefficient makes every algebraic right width integral at an extension of its place, so its reduction must lie in the whole gcd and none is possible.

In the final degree-189 field the full simple place is **\((p,a,b)=(29,23,21)\)** with \(a\)-derivative 11 and anchor \(b\)-derivative 17. All degrees \(22,21,21\) are intact, and the entire \(A_*,B_*\) gcd is \(b-21\), which also divides the actual third polynomial in residue. Every characteristic-zero candidate with this exact \(a\)-field is integral at an extension and forced into that disk.

The geometric common field need not be blamed on separate projected roots: as an optional independent check, at \((17,10,5)\) both *whole pair gcds* equal \(b-5\), with full degrees and derivatives 14 and 13. Exact norm divisibility supplies both roots; their common simple anchor disk makes them the same exact root. Its uniqueness among algebraic conjugates makes the geometric right width an element of the degree-189 left-width field. The geometry alone is therefore not the last contradiction.

## 4. The exact physical stage-eight and stage-ten responses

On the full mod-29 fibre the live signed mass is \(H=4\). Here the exact formula \((x,y)=(C_1/H,B_1/H)\) is safe because we use it only at the full unit place covering the remaining field. This also rules out an exact \(H=0\) candidate on this field. The fixed seven clocks, in the order \((a,z,d,h,e,x,y)\), are
\[
                             (23,22,9,26,5,14,15) .
\]
All are distinct. In particular the four singleton selectors used below have nonendpoint clocks (no distinction from the carrier clock is required).

Use the same quadratic \(S_t\) from §2, measured by its three reads at \(h,a,z\). Let
\[
        T_t=S_t+a(t-a)(t-z)\ell_a/P(a).
\]
The actual grade-four vector is \(v_L(i)=W(c_i)+a(c_i-a)F_i\) at a noncarrier. With \(Av_L+Am_L=(C-z)v_L\), the actual left anchored functional at either adjacent row becomes
\[
 L_i=\ell_t+(P_M(t)-(p_M)_i)\ell_a/P(a)+F_i T_t .
\]
Here \((p_M)_8=0\) by strictness. The mixed grade-ten shifted product at actual physical 10 gives its primitive:
\[
 (p_M)_{10}=
      H(y-x)M(y)\bigg/\int (X-x)MV ,
\]
because \(H=b_{10}(p_M)_{10}v_R(10)\) while the denominator is \((y-x)b_{10}M(y)v_R(10)\). This denominator is a checked unit at the full place. The normalized \([L_i,r_d^{\rm ev}]=0\) equations now read the **actual** \(F_8,F_{10}\), without setting either dormant. The two \([T_t,r_d^{\rm ev}]\) divisors are units. The literal reads are
\[
                         ((p_M)_{10},F_8,F_{10})=(15,21,3)\pmod {29}.
\]
All seven fixed clocks are therefore truly active and distinct in any hypothetical exact candidate. This is not a fitted extra profile for a reverse tableau.

## 5. The active census and decisive ordinary selectors

At every active label set \(\nu_t=\sum_{c_i=t} b_iF_i\), including the actual ordinary weights. There are at most twelve active physical rows: F is zero at the three carriers and at the two physical endpoints, by strictness and the true scalar adjoint linkage. If every \(\nu_t\) were zero, each of the seven distinct fixed active labels would need at least two structural hits. Thus the zero-first-pool case is impossible.

For a nonzero first pool, the paid moments of \(F,C F,\ldots,C^7F\) force at least nine active labels. The physical repeats at \((4,5),(6,7),(13,14)\) show there are at most nine. Therefore the actual first response polynomial on their monic hull \(D_{\rm act}\) is a nonzero **constant**:
\[
                   D_{\rm act}'(t)\nu_t=\gamma .
\]
The second and third response polynomials have degrees at most three and six. Any unequal full pair has nonzero \(\nu_t\tau_t-\mu_t^2=b_i b_jF_iF_j(F_i-F_j)^2\). If one or two (not all three) extra repeat responses are active, there are at least seven singleton labels, forcing the degree-at-most-six polynomial \(\gamma B-Q_*^2\) to vanish identically. This contradicts that actual pair determinant. Thus **all three repeats are active or none is**.

If none is active, the actual cubic \(K=Q_*/\gamma\) matches the original F at all nine singleton labels. Interpolate it at the left half, plateau, repeated sixth clock and actual physical 8, whose responses are \(f_h,-a^2/2,f_z,F_8\). It gives estimate 17 modulo 29 at actual physical 10, instead of its paid 3. All interpolation denominators are units; this rules out the entire no-repeat-active branch.

For the remaining **all three full pairs** case, let \(U(X)=X^2-\sigma X+\tau\) be the monic hull of the two true right extra clocks (physical 11 and 12). Let \(D_0=(X-a)(X-z)(X-d)(X-h)(X-e)(X-x)(X-y)\), so \(D_{\rm act}=D_0U\). For the singletons \(t=h,x,y,e\), the polynomial test
\[
                      J_t=\int X(X-1)D_0(X)U(X)/(X-t)\,dX
\]
has degree ten and isolates the actual ordinary mass \(w_t\) at this nonendpoint label. It kills the two endpoints, even if some *other* active labels share an endpoint; the three literal carrier weights sum to zero at their common clock. Consequently
\[
                   F_t J_t=\gamma t(t-1).
\]
This uses ordinary scalar moments and the genuine pooled first response, rather than a fitted clock quadrature. The three equations for \(h,x,y\) are linear in \((\sigma,\tau,\gamma)\), since \(J_t=j_{t,2}-\sigma j_{t,1}+\tau j_{t,0}\). On the complete mod-29 field their augmented matrix is
\[
 \left[\begin{array}{ccc|c}
      0&23&17&5\\
      9&24&21&14\\
      5&14&22&1
 \end{array}\right].
\]
Its determinant is **22**, making the actual three scalars integral there without any assumption on integrality of the unknown extra clocks. They reduce to \((6,24,19)\). Next \(J_e=8\) gives the actual \(F_e=4\) from its own paid singleton. The true calibrated right response in common units is therefore \(f_R=(8F_e/b^3)(1-X)^2(X-d)\).

The same cubic \(K=Q_*/\gamma\) must match \(F\) at every singleton, still true when all three pairs are active. Its four known singleton values at \(h,x,y,e\) determine it, giving increasing coefficients \((24,14,10,17)\). The two right extra clocks are distinct singleton labels where the true responses agree with \(f_R\); hence **\(U\mid K-f_R\)**. But the actual mod-29 remainder is
\[
                      \boxed{20+13X\ne0.}
\]
The monic quotient calculation proves this obstruction through the whole field place, without choosing or sorting the two quadratic roots. This excludes the final width field and all branches.

**Reflection and domain.** If the repeated boundary is originally the right one, transpose the mixed flag and reflect \(X\mapsto1-X\). All mixed tests through total stage grade ten still follow from the actual mixed flag (reversed pure through grade four is common, and the grade-five mixed product follows from the earned adjoint annihilator). The ordinary scalar selectors and pure F-pool moments in the reflected variable also follow from the original order-eleven payments, since the actual reversed grade-three response is a nonzero scalar multiple of the forward one and the reflected clock is \(1-C\). No reverse ordinary order eleven or reverse grade-five square is asserted. Beyond the ordered positivity of \(H_0\), the exact field eliminations are characteristic-zero algebra under the stated physical premises.

**Both-repeated ingress, not an exclusion.** In the separate both-repeated sibling, the fixed active flank labels are \(h,a,z\) and \(e,d,w\) (\(w=c_{11}=c_{12}\)); only physical 8 and 10 can add more, so at most eight active clocks occur. The eight vanishing first-response moments force every pooled first response zero. If these six flank labels are mutually distinct, each half-clock is an isolated active hit until the middle is counted. Since each active clock requires two hits, physical 8 and 10 must supply those two partners, and the four flank repeat pairs are fully active. The actual left and right marked quartic values at physical 8 and 10 are live by their central adjacent edges. Their models vanish at their own half-clock and their vectors are literal scalar reads there. Thus physical 8 cannot take the left half and physical 10 cannot take the right half. The only disjoint-flank possibility is \(c_8=e, c_{10}=h\), with six active pairs and all twelve noncarrier responses live. This deduction is characteristic zero given the two-front premises; it does not exclude the surviving crossing or any coincident-flank topology.

**Replay.** Run `python3 -B replay.py` with python-flint 0.9.0. It rebuilds both exact integer projections, all coefficient fields and the final ordinary score from the actual mixed equations, using the adjacent repository polynomial utilities by relative path. The stock Lean file checks the cleared scalar/moment laws, exact degree ledger, three-row ordinary determinant and the nonzero polynomial remainder on the supported releases. The full tableau and exact width-field proof are mathematical with exact computation, not an end-to-end Lean stage theorem.
