# Nineteen real stages of exactly order eleven in a moving half-contact construction

This is a new strict real tableau on 19 physical stages. It satisfies all ordinary order conditions through eleven, but not twelve. It does not improve the ERK11 or ERK12 stage-count bound. It advances the rational order-ten half-contact layout by moving its scalar mesh, while retaining a genuinely distinct late half-contact.

## Scalar rule, actual suffix rows, and the first-level conditions

Use the pinned nine-stage rational forward bank and quartic decoder \(D(X)\) of `erk12-twenty-f9-r4-radau-eleven`, scaled by \(1/2\). The three exact evaluator and integral contacts are \(0,1/4,1/2\). In zero-based suffix indices the ten clocks \(c_0,\ldots,c_9\) have \(c_3=c_9=1\) and \(c_8=1/2\). Along with the forward contacts 0 and \(1/4\) this gives eleven distinct scalar nodes. Their nodal polynomial \(N\) has \(\int_0^1N=0\), imposed by solving for \(c_0\) as a ratio of moments. The eleven cardinal weights therefore integrate polynomials through degree eleven. Put the weights for 0 and \(1/4\) on the forward rows, keep mass 1 on the terminal unit, and subtract it from the earlier unit mass. The forward half is output-silent but remains a live donor.

The actual suffix matrix \(B\) is strictly lower triangular. Its forward rows are \(I_{c_i}D-\sum_{j<i}B_{ij}D(c_j)\); thus the suffix and output-active forward rows are truthful for every child through size five. Let \(F_t=(t!/|t|)\boldsymbol\Phi_t(A)\). For a short-child tree, meaning all root children have size at most five, set
\[
 h_t(X)=X^{|t|-1}-D(X)F_t^{\mathrm{forward}}.
\]
The genuine cumulative forward discrepancy spaces are \(H_6=K\langle1,(4X-1)^2\rangle\) and \(H_d=K\mathbb R[X]_{\le d-4}\) for \(7\le d\le11\), with \(K=X(X-1/4)(X-1/2)\). Their ranks have already been verified on the genuine forward rooted weights. The exact evaluator and integral contacts make all short-child hosts and all first-level large-child conditions through twelve equivalent to scalar quadrature plus
\[
 b_SC^s B h(c)=\int_0^1 X^s I h(X)\,dX,\quad h\in H_{11-s},
 \quad 0\le s\le5.
\]
Indeed the actual host factor is \(|t|C^s[I_D F_t^{\mathrm{forward}}+Bh(c)]\); add the forward contact contributions and use scalar quadrature.

Write \(q_s=b_SC^sB\), \(\nu_s(X)=(1-X^{s+1})/(s+1)\) and \(\rho_s=q_s-b_S\nu_s(C)\). Fix \(q_0=b_S(I-C)\) and \(q_1=b_S(I-C^2)/2\) except at donor 8, where \(q_1=q_0\) by causality. The first eight receiving rows have 28 strict suffix coefficients; these two full adjoints give the last two receiving rows explicitly. Their scalar abscissae \(1/2,1\) differ and their weights are nonzero.

Prescribe \(B_8H_9=0\) and the alignment \(\rho_2=\alpha B_8+\delta_2e_8^\mathsf T\). To certify the alignment, the code imposes its entry at donor 6. Donor 7 fixes \(\alpha\), because only rows 8 and 9 can read it; \(\alpha=b_8(4c_7-1)/12\). Donor 8 fixes \(\delta_2\). The remaining difference on the first eight donors annihilates \(H_9\), so it has the form of an eight-node cardinal row divided by \(K\) and multiplied by a linear polynomial. Its entries at 6 and 7 therefore force it to vanish identically. The exact row \(B_8\) can be computed before solving the rest: donor 7 fixes its coordinate there, and on donor 6 the degree-two relation in the three possible receiving clocks \(c_7,1/2,1\) fixes its coordinate 6. The latter denominator is \(b_8(1/2-c_7)(1/2-1)-\alpha=-b_8(1-c_7)/6\). These two entries determine the entire \(H_9\)-annihilator row. The verifier then solves the 28-by-28 linear system given by the 24 first-level/contact/alignment conditions in the reduced coordinates and these four additional contact conditions:
\[
 B_8 B H_6=0,\qquad B_8 B(KX)=0,\qquad B_8 C B K=0 .
\]
Here the \(H_6\) requirement counts twice, and all rows are enforced on the actual strict tableau. All solves are certified live in the real box.

## Four regular gates and two exact state reconstructions

Use the following four scalar equations in four free clocks, fixing the two other clocks to the indicated rationals in the verifier:
\[
 B_8 B(KX^3)=0,\quad B_8 B(KX^4)=0,\quad
 \int XN=-1/9513504,\quad G_4=0 .
\]
The last gate \(G_4\) is defined below by a three-dimensional polynomial solve. The previous conditions and the first two gates make \(R=B_8 B\) annihilate \(H_8\): \(KX^2-\tfrac12KX\) belongs to \(H_6\), so all five monomials \(K,\ldots,KX^4\) are paid. The true state-moment equations, rather than a numerical singular six-equation solve, explain the other two gates.

For a short source \(h\in H_6\), set \(v=Bh(c)\). It has \(v_0=v_8=0\). Its first six moments are \(\int X^s I h\), \(0\le s\le5\), by the first-level equations. It also obeys \(B_8v=B_8 Cv=0\) for \(h=K\), by the enforced contact comparisons. Choose a polynomial \(P=K(X)(X-c_0)p(X)\), \(p\in\mathbb R[X]_{\le3}\), by requiring
\[
 \int (1-X)X^j\bigl(P-I K\bigr)=0,\quad j=0,1,2,3 .
\]
Take the candidate \(v_i=P(c_i)\) on the first eight suffix positions, 0 at position 8, and \(P(1)+d\) at position 9, where \(d=\int(I K-P)\). Since the earlier and later unit weights differ by that allocated unit mass, these equations match moments through degree four. The degree-five moment is also correct when \(\int XN=-1/9513504\). This is an exact rational identity checked by the verifier: after clearing the four-by-four determinant its numerator has degree at most four in \(c_0\), and five distinct exact evaluations certify it. The degree-12 scalar quadrature error here is the leading coefficient times \(\int XN\). Both contact comparisons hold for this candidate because \(P\) lies in \(H_8\) and \(XP\) in \(H_9\). The certified eight-by-eight state minor on positions \(1,\ldots,7,9\) makes it the actual state \(BK(c)\).

For the second source take \(h'=K[(4X-1)^2-(4c_0-1)^2]\), so \(w=Bh'(c)\) vanishes at receiving positions 0, 1, 8. Fit \(P'=K(X)(X-c_0)(X-c_1)p'(X)\), \(p'\in\mathbb R[X]_{\le2}\), by the three equations \(\int (1-X)X^j(P'-I h')=0\) for \(j=0,1,2\). Define \(G_4=\int (1-X)X^3(P'-I h')\), and put \(d'=\int(Ih'-P')\). The candidate from \(P'\) and \(d'\) has its degree-five discrepancy equal to \(-3G_4\) when \(\int XN=-1/9513504\). This is another exact rational identity: clearing the three-by-three determinant gives numerator bidegree at most \((5,3)\) in \((c_0,c_1)\); the verifier checks a full 6-by-4 rational grid. Thus both additional moments are paid. The candidate obeys \(B_8w=0\), since \(P'\in H_8\), as does the true state; the seven-by-seven state minor on positions \(2,\ldots,7,9\) gives equality. In particular \(B_8 Cw=0\) as well.

Consequently the two actual \(H_6\) states annihilate \(B_8\), \(B_8 C\), and \(R\). For the remaining third mark, \(\rho_3\) on the first eight donors annihilates \(H_8\), whose annihilator there has dimension three. The rows \(B_8,B_8C,R\) certify a basis by a nonzero three-by-three minor. Donor 8 contributes nothing to these \(H_6\) states, and donor 9 has zero third-mark discrepancy. Thus the additional true third-mark conditions are paid too.

## Why all ordinary order-eleven trees follow

Let \(E^\mathsf T\) be the difference of the two half-stage evaluation rows. From exact scalar quadrature and the contact decoder, the full marked adjoint residual \(b^\mathsf T C^s A-b^\mathsf T\nu_s(C)\) acts by \(\rho_s\) on the suffix vector after subtracting its forward decoder value. In particular the first residual is zero, the next is a multiple of \(E^\mathsf T\), and the second marked residual is a combination of \(E^\mathsf T A\) and \(E^\mathsf T\).

The actual half-stage profiles agree through size nine. To see this, subtract their incoming rows and use \(D(1/2)\) as the literal forward evaluator. The difference on a source \(F_u\) of size at most eight is the contact row \(B_8\) on its suffix discrepancy. For a short-child source this is zero by \(B_8H_9=0\). For a first-level host the polynomial part cancels at the three exact forward contacts; the remaining term is a multiple of \(B_8C^r B h_t\), which was paid on \(H_7\) at \(r=0\) and \(H_6\) at \(r=1\). For the one remaining host with two high ancestors, it reduces to \(R B h_t\) for \(h_t\in H_6\), plus these already vanishing terms. Thus the first and second marked residuals vanish through the needed sizes nine and eight. The third marked residual is needed through size seven; its only non-short hosts are unary extensions of \(H_6\), for which the basis argument above applies. Higher marks need only already paid short-child inputs.

Every tree through order eleven has at most one large child. When there is one, all other children at each output-active row supply a pure clock power. The preceding residual identities replace its outer marked primitive by the scalar factor \(\nu_s\). The latter is the difference of the two scalar moments from the host tree and from the same host with \(s+1\) additional root leaves. This reduces the number of successive large-child branches, with the short-child cases supplied by scalar quadrature. Hence every ordinary order condition through eleven follows exactly.

## Certificate and scope

The verifier proves existence and uniqueness of the four-variable zero in radius \(10^{-61}\) with a rational preconditioner, center correction less than \(1.103\cdot10^{-78}\), and contraction factor less than \(2.2\cdot10^{-28}\). It checks all denominators and the exact state/adjoint rank guards. Two independent original recursions each audit the 3,047 trees through eleven, with every literal residual bounded by (3.72\cdot10^{-29}). A literal size-twelve elementary weight has residual \(2.299773230475886\cdot10^{-8}\) bounded away from zero; the real method is of exactly order eleven. The forward and late halves first differ at size ten. Nothing asserts a 19-stage order-twelve tableau or a new unconditional stage-count bound.

Replay using Python 3 and python-flint with `RK_RESEARCH_DIR` pointing to the repository research directory. No Lean-native claim is made.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python3 -B replay.py | cmp - replay.receipt.txt
