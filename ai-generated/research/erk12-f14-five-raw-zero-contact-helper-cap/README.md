# A literal zero-output old contact in the F14 + five-raw split

Keep the original F14 primitive/contrast frame, four distinct nonterminal raw clocks and distinct raw terminal \(1\) in the [live contact proof](../erk12-f14-five-raw-one-live-contact-cap). Here **exactly one** nonterminal clock \(q\) is an old evaluation clock, and precisely that raw row has weight zero. The other three nonterminal raw rows are off old, individually live, and the raw terminal is live. The result addresses all four possible **physical positions of this same old-contact helper**, not arbitrary locations or additional zero weights. The original \(h,e,w\) old high chronology, true safe/mixed source ranks and original old evaluated weights are unchanged; there is no tableau deletion or restriction on any helper tap.

The early-mark argument, notation and integral covariance are as in the linked F14 proof. There is **no formula dividing by the contact mass**: the same literal raw primitive plus contrast attachment is allowed with any actuator values there, and arbitrary linear actuator values on the other four rows at first. The original safe comparisons on sizes through eight earn \(\lambda T^jV(L)=I(T^j L)\) for \(j=0,1,2,3\) on all five original source columns. Indeed those comparisons have maximum sizes \(8+j+1\le12\), true input discrepancy zero and primitive degrees at most eleven. The lower rank, first two safe high columns and the size-eight bush span those columns. Thus on the four live rows the degree-three cardinal actuation is **forced**; on the zero-weight row it is not inferred or needed. In particular the original \(d_1,d_2,d_3\) comparisons used below hold for arbitrary initially proposed helper actuators. No \(d_4\) cancellation on a zero-weight helper is asserted. The proof of the zero-mass branch uses only \(d_1,d_2,d_3\).


The true size-nine and size-ten bushes give \(\eta K=\eta CK=0\), \(K=K_8|_{\rm raw}\). Exactly the three off-old entries of \(K\) are nonzero, so either all three of their \(\eta_i\) vanish or none does. The last live nonterminal has a nonzero first adjoint coefficient by its actual later weight pattern: other potential later nonterminals are zero-weight and the literal terminal has \(T=0\). Thus the three off-old \(\eta_i\) are all live. If the contact entry \(\eta_q\) were zero, the first three actual marks would kill the three active discrepancy entries through size eight, while \(\eta C^2K\ne0\) by their three-clock Vandermonde. The third added-leaf mark of the live mixed size-seven input would give \(p_{t,7}\eta C^2K=0\), a contradiction. Hence all four physical \(\eta_i\) are live, even at the zero-output helper. The genuine regular first-mark normalization therefore applies.

## 1. Strict physical positions of the zero-contact helper

The genuine regular \(v\) has \(v_q\ne0\), while \(u_q=\lambda_q v_q=0\). The first three true marked comparisons hold by the fully earned live degree-three rule above. As in the original F14 regular argument, the actual safe size-eight bush unary, the genuine mixed true size-seven unary and the actual size-nine bush give
\[
 Nv=\tau(C-a)v,\qquad
 \eta N(C-a)v=0,\qquad
 d_1v=d_2v=d_3v=0,\qquad \rho\in\operatorname{span}(\eta,\eta C).
 \tag{3}
\]
The proof uses \(v,K\) independent and the genuine \(p_{t,7}\ne0\); a theoretical two-dimensional raw space is not used in place of actual reads.

If \(q\) is the **last nonterminal**, then \(\eta_q=0\) by its zero weight and only the unit row later, contradicting all four active. Suppose \(q\) is first or second. Use the actual physical order \(a,b,c,d\) now, with \(T=(A,B,C_0,D)\); \(u_a\) or \(u_b\) is zero, but \(u_c,u_d\ne0\). The weighted flow of the F14 proof still computes \(\eta N(C-a)v\). Its columns use \(e_i=\eta_i v_i\), all nonzero, not a division by \(u_i\); the only ratios \(E_j=e_j/u_j\) in that gate are at the two receiving slots \(c,d\). In particular the factor \(A-T_i\) removes every contribution from donor \(a\), and the remaining receivers are live and after \(b\). The original strict \(b,c\) column equations and their solution therefore give exactly the same characteristic-zero formula and exceptional pole evaluations from that proof, **with no division by \(u_a,u_b\)**. Its \(u_c\) denominator guard is earned as before. Only \(\tau=0,-1/4\) could remain. They would respectively give \(U_2=U_3=U_4=0\) or \(U_1=U_2=U_3=0\) on precisely three weighted raw slots, each impossible by the distinct nonzero three-site Vandermonde.

If \(q\) is **third**, \(u_c=0\), so the previous \(E_c\) formula cannot be used. Instead no positive reflected weight pays the \(c\) row at all: \(W_{c,i}=T_c\lambda_cN_{c,i}v_i=0\) identically for every earlier \(i\). Keep \(e_i=\eta_i v_i\) and the physical order \(a,b,c,d\). The sole \(c\)-column weighted entry is \(W_{d,c}=e_c\), and its actual second/first ratio is \(D\). At the last column \(d\) that ratio is \(2D/3\). Therefore at \(b\) the required affine ratio \(R_b=\rho_b/\eta_b\) satisfies \(D-R_b=D(B-C_0)/(3(D-C_0))\). Since the weighted \(b\) column has only the \(d\) receiver, its original first and second equations give
\[
 B^2(3D-2B)u_b/6+(D-R_b)e_b=0 .
\]
Here \(e_b/e_d=\Pi'(D)/\Pi'(B)\), \(\Pi(X)=\prod (X-T_i)\) on the four raw \(T_i\); \(e_d=-D^2u_d/2\) by strictness. Substitution gives
\[
       B^2(A-B)(3D-2B)u_b+D^3(A-D)u_d=0 .
\]
This is exactly the live-contact weighted condition with live labels \(A,B,D\) instead of \(A,B,C_0\). The three-site shift recurrence holds on these live slots by the true \(d_1,d_2,d_3\) in (3), namely \((1+j\tau)U_j=j\tau A U_{j-1}\) for \(j=2,3,4\). The actual cubic recurrence of three distinct weighted slots completes exactly the equations of Section 2 in the [live-contact proof](../erk12-f14-five-raw-one-live-contact-cap); its nonzero resultant and undivided exceptions close the third position. In particular the zero helper may transmit, but it cannot bypass the actual adjacent-column gate.

## Replay

Python 3 and SymPy. This independent receipt checks the zero-contact **third** slot, including the actual affine second ratio at the helper and the exact remaining live weighted column. The live-contact packet separately replays the three-site resultant. The full F14+5 proof independently reconstructs the four-slot gate used at the first and second positions; it uses only the two later receiving amplitude denominators which remain live here.

    set -o pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log
