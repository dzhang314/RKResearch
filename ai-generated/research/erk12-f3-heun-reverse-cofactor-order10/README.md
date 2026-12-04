# An exact movable 19-stage ERK method of order ten

This is a real algebraic, strictly order-ten tableau. It uses a three-row Heun head, a literal fifth honest row selected before the rest of the middle clocks, and a genuine cubic multiplier for the reverse adjoint \(N=\nu B\). The proof below verifies all original order conditions through ten; it does not infer order from a partial tableau. The selected method fails a stated size-eleven rooted condition with a certified nonzero residual. This supplies a new construction for the order-twelve search, not a change in an unconditional stage bound.

## Physical stages and a verified prefix

Use \(T=1-X\), where \(X\) is the usual stage abscissa. The first three physical rows are the two Heun rows followed by their actual output evaluation. Decode their three derivatives with
\[
 D(X)\coloneqq(1-X,\ 3X(1-X),\ 3X^2-2X).                         \tag{1}
\]
There is one rough raw row at \(a=19/35\), thirteen distinct honest raw rows, its same-clock mirror, and the retained endpoint \(T=0\). The rough/mirror scores are \(1,-1\); only the old first stage is scored in the head. In the raw matrix \(B\) the rough row is zero. For a compensated stage input the honest row consists of the integral of the decoded old derivative plus \(B\) applied to the compensated input. The mirror uses the rough decoder integral minus the \(\nu\)-pairing of that compensated input. The retained row adds \(-a/\lambda_0\) times the difference of the mirror and rough evaluations, where \(\lambda_0\) is its output score.

Write \(\boldsymbol\Psi_t\coloneqq (t!/|t|)\boldsymbol\Phi_t(A)\) for the normalized Butcher weight vector. The compensated input for \(t\) is its actual raw-stage vector minus the old-stage vector evaluated by (1). On the honest sites, the primitive error for \(t\) is \(A\boldsymbol\Psi_t-X^{|t|}/|t|\), with coordinatewise powers. The first two honest primitive identities integrate \(K(T)=T(T-1)\) and \(TK\) exactly; let \(Jf(T)=\int_T^1 f(u)\,du\). The third independent fourth-grade input is \(X_K=E(JK)-(JK)(a)\mathbf e_r\), where \(E\) evaluates at the raw clocks and \(\mathbf e_r\) is the rough coordinate. Its primitive error on honest slots is
\[
                   \mathbf U\coloneqq B X_K-E(J^2 K).                 \tag{2}
\]
The size-four compensated inputs lie in the span of \(EK\), \(E(TK)\), \(X_K\). In particular all their honest primitive errors are scalar multiples of \(\mathbf U\). This follows from (1) and the two size-three defects \(K,-2K\): the rough deviations of their unary extensions have the same ratio as the respective compensated scalar values at \(T=0\). The other size-four trees give the pure polynomial part. The nine size-five primitive errors are denoted \(\mathbf Z_t\).

The first two honest reflected clocks are \(b=1/5\) and \(x=15/43\). Next choose the real \(y,z\) and the contact parameter \(r\) constructed in `reverse-xsing.py` (approximately \(0.114057505,0.698044363,0.358814263\)). The \(K,TK,\mathbf U\) equations on the first three honest rows give \(r\) as a rational function of \(y\), while allowing one raw tap. The fourth honest row imposes the original nine size-five primitive equations, not just the pure sector. The replay specializes to the guarded real root of a sextic in \(y\), verifies the combined tap rank one, constructs the fourth row, and uses the choice zero for the remaining tap in the final method.

On honest labels prescribe the traces
\[
 \begin{split}
 \mathcal W(T)&\coloneqq \frac{J_5(T)}{T-r},\\
 \mathbf U_i&=\mathcal W(T_i)F_1(T_i),\qquad
 (\mathbf Z_t)_i=\mathcal W(T_i)F_t(T_i),\qquad
        \deg F_1\le1,\quad\deg F_t\le2 ,
 \end{split}                                                          \tag{3}
\]
where \(J_5\) is the monic Jacobi polynomial for weight \(T(1-T)\) on \([0,1]\). The polynomials in (3) are prescribed by the literal first two or first three honest rows. The two fifth-row compatibility residuals, computed on actual rooted primitives, have common degree seven; after removing the four previous honest clocks, the retained cubic has three real roots in the selected sextic embedding. Use the root in \((0.9143,0.9144)\). The replay constructs the actual ninth physical row and checks all nine size-five primitives. The input matrix on the first six raw donors now has rank six. For a new honest clock its remaining primitive relations, after clearing \(T-r\), have degree at most seven. They vanish at eight distinct rational clocks in the same exact field, so they vanish identically. This permits every later honest clock without sacrificing its size-five primitive equations.

The retained endpoint has **zero** \(\mathbf U,\mathbf Z_t\), not evaluation of (3) at zero. This is a compatible local target: each of the combined lower inputs has on the honest slots a scalar polynomial of degree at most four vanishing at \(T=1\), plus a multiple of \(\mathbf U\), with one independent rough value. Their space has dimension at most six, and the first six raw donors see rank six. Thus a relation among the inputs separately kills their scalar polynomials; their pure integrals at zero obey the same relation.

## The scalar mesh and actual global adjoints

Put \(l,u,w,v=9/14,5/7,11/14,6/7\), the last four honest clocks in physical order. Let \(H_f\) have roots \(b,x,y,z,l,u,w,v\). The proof uses the polynomial
\[
 Q(T)\coloneqq\int_0^1
   \frac{T(T-1)J_5(T)-s(s-1)J_5(s)}{T-s}\,ds                         \tag{4}
\]
and the quartic \(d(T)\) in the replay. It vanishes at \(0,r\), and \(d(T)/(T(T-r))\) is the affine interpolant specified by the two literal late ratios at \(w,v\), plus \((T-w)(T-v)\). Those ratios are \(v^2/(2a)\) and \(w^2(3v-2w)/(2av)\) at \(v,w\), respectively.

With \(C_*(T)=(T-1)(T-r)\), choose the real scale \(c_*\) so the already chosen fifth honest clock is a root of
\[
 H_m(T)\coloneqq J_5(T)+c_*\,[\,C_*d/(QH_f)\pmod{J_5}\,](T).
                                                                         \tag{5}
\]
The inverse and remainder in (5) are computed in the exact prefix field. The five middle roots are certified in five disjoint rational brackets, and the physical ordering is the selected fifth honest clock followed by the other four middle roots in increasing reflected coordinate. Put \(H=H_fH_m\), \(C=c_*C_*\), \(P=T(T-1)H\), and
\[
                 M\coloneqq (QH-Cd)/J_5,\qquad
                 \lambda_i\coloneqq M(T_i)/P'(T_i),\qquad
                 \nu_i\coloneqq C(T_i)/((T_i-1)H'(T_i)).              \tag{6}
\]
The last formula applies only to the honest sites; the rough and retained slots have \(\nu=0\). The ordinary raw-score row \(\lambda\) has zero at the rough slot; the physical rough/mirror scores remain \(1,-1\). The origin and retained scalar weights are both \(1/42\).

The remainder in (5) makes (6) polynomial. The scalar weights integrate degree eleven exactly: the cardinal numerator is \(\int_0^1(P(T)-P(s))/(T-s)\,ds\), and its difference from \(M\) has degree at most two by the polynomial-part formula for \(Q\) and Jacobi orthogonality. The same proof is detailed in the [preceding cofactor argument](https://github.com/dzhang314/RKResearch/tree/f4279ba3d7a4f5c02d74de04551fdeb914b9a296/ai-generated/research/erk12-f3-heun-independent-two-clock-order12-veto). The checked guards ensure all honest and retained scalar weights are nonzero. In particular \(H_f\) and \(J_5\) are coprime, and (5) makes \(H_m\) coprime to \(J_5\) because \(C_*d\) is. At the honest roots \(M J_5=-Cd\) is nonzero. There are no unverified shared Jacobi or pole labels.

On honest and retained sites interpret \(\mathcal W(0)=0\). Degree cancellation in the barycentric formula gives:
- \(\nu\) annihilates every polynomial of degree at most ten vanishing at \(1\);
- \(\lambda\mathcal W\) and \(\nu\mathcal W\) have zero scalar moments through degrees eight and six, respectively;
- \(\lambda\mathcal W^2\) has zero scalar moments through four.

For the second line the masses are the degree-four numerator \(-c_*d\) over \((TH)'\), and the degree-five numerator \(c_*J_5\) over \(H'\), respectively. For the last line use the numerator \(c_*^2(1-T)dJ_5/C\) of degree at most eight over \((TH)'\). Its value at zero is zero, and at every honest site it gives the actual signed mass by (6). These checks do not impose positivity of individual weights.

To construct the entire \(B\), require the first three adjoints \((\lambda T^k)B-\lambda T^{k+1}/(k+1)=r_k\nu\), with \(r_k=-1,-a,-2av/3\) for \(k=0,1,2\). Also require \(D_3=s(T)\nu\) and \(N=n(T)\nu\), where \(D_3=(\lambda T^3)B-\lambda T^4/4\) and \(N=\nu B\). The four literal late column solves determine the genuine quadratic \(s\) and cubic \(n\). In each earlier middle column, use only the five later receivers \(l,u,w,v,0\). Its actual five normalized readout rows are \(1,T,T^2,T^3,\nu/\lambda\) there. The replay verifies their divided difference is nonzero, so all these columns can be filled. Now solve every remaining raw row for its six earliest taps using the six-input basis, after subtracting its already assigned later taps.

These local and global calculations are compatible. On each of the six basis inputs its prescribed primitive consists of an integrated scalar polynomial and the prescribed error in (3). Apply \(\lambda T^k\) for \(k\le3\), or \(\nu\), to this vector. The polynomial terms are exactly the integrated input moments and the error terms vanish by the displayed moments; \(\nu n(T)\) annihilates the basis inputs as well. This verifies the required adjoints on the six basis inputs globally. Every adjoint defect is now supported in the first six raw coordinates; the basis is invertible there, so the defects all vanish. This argument deliberately includes the retained site as a physical row rather than using an extrapolated value of (3) there.

## Original rooted conditions through order ten

All inputs of size at most three have zero primitive error on honest and retained sites. We have already described the size-four and size-five errors there. The compensated size-six profiles on honest sites consist of a polynomial of degree at most five vanishing at \(1\), plus terms \(X\mathbf U\) or \(\mathbf Z_t\). Thus both \(\nu\) and \(s(T)\nu\) annihilate these profiles. In a size-seven profile, either all children have size at most five (then the same argument applies with at most one additional leaf factor), or it is a unary extension of a size-six tree. The latter pairs with \(\nu B=n(T)\nu\), which kills the size-six input by the same moments. Consequently \(\nu\) annihilates every compensated input through size seven. The rough and mirror primitives agree on those inputs, and their stage profiles agree through size eight. The endpoint correction has no effect in these grades.

If the largest child at the root has size at most five, expand the original multiplicative recursion. The rough pair cancels, and the pure scalar term is exact. Linear error terms vanish by the moments of \(\lambda\mathcal W\). A product of two nonzero honest errors can only be from sizes \(4+4\) or \(4+5\) before order eleven; the moments of \(\lambda\mathcal W^2\) kill both.

For a larger child \(t\) of size \(m\), all other children together have size at most three at order at most ten. Replace them by their number of leaves: this is exact on honest and retained rows. In the only case where a size-three sibling occurs (\(m=6\)), the rough pair has equal primitives, so its contribution also permits the replacement. It remains to use marked weights of the one primitive. For \(k\) smaller than the remaining order budget, write \(R_k(t)\) for its original full physical elementary error paired with \(T^k\), and \(E_{k+1}(t)\) for the full original profile error \(\boldsymbol\Psi_t-X^{m-1}\) paired with \(T^{k+1}\). The adjoint formula and integration in the two orders give
\[
 R_k(t)=\frac{E_{k+1}(t)}{k+1}
   +(D_k+a^k\nu)S_t+
   \left(\frac{a^{k+1}}{k+1}-{\boldsymbol 1}_{k=0}a\right)
      \big(\Psi_t(\mathrm{mirror})-\Psi_t(\mathrm{rough})\big),       \tag{7}
\]
where \(S_t\) is the actual compensated input. The last term includes the retained-stage correction. For \(m=6\) and \(k\le3\) the extra terms vanish by the size-six pairings just proved; for \(m=7\) use \(k\le2\) and the size-seven pairing; for \(m=8\) use \(k\le1\), the first two adjoints and the equal size-eight profiles; and for \(m=9\) only \(k=0\) is needed and both extra terms cancel identically. Adding leaves to the root of \(t\) realizes \(E_{k+1}(t)\) as a linear combination of original errors of order at most ten and strictly smaller largest-child size. Induction on largest-child size now proves every original condition through ten.

## Replay and strict failure

Run `python3 replay.py` in this directory with SymPy and mpmath. It checks the literal early profiles, real brackets and late-column guards, reconstructs the prescribed full matrix by guarded interval elimination, and certifies the original normalized grade-eleven residual for the root with four leaves and a size-six bush:
\[
                              -0.0015520 < \mathrm{residual} < -0.0015519 .
\]
The independent `audit_originals.py` assembles the tableau from the interval midpoints and runs the full literal rooted recursion numerically. It is not used to establish exact order ten, which is proved above. Neither replay is a Lean formalization.
