# A real 19-stage ERK tableau of strict order eleven

This exact real tableau satisfies all original rooted-tree conditions through eleven and fails a specific order-twelve condition. It improves the verified ordinary order of the Heun reverse-cofactor construction from ten to eleven. It does not improve an unrestricted stage-count bound.

The construction differs from the [transmitting \(7+12\) layout](https://github.com/dzhang314/RKResearch/tree/4634f3d88d5ed247d999e9011e6017735e714239/ai-generated/research/erk12-f7-zero-amplitude-transmitting), which has a dense-four head and a genuine grade-seven rough direction, and the [moving half-contact witness](https://github.com/dzhang314/RKResearch/tree/4d8195d2f4a3426dbaf67ee45bb3dd79999b6e90/ai-generated/research/erk12-moving-half-contact-order11), which has nine forward rows and two physical half contacts. Here the head has three Heun rows, the honest primitive errors begin in size four, and the two late adjoints use the same cubic direction.

First construct five honest rows whose size-four and size-five primitive errors share a prescribed rational factor. Next use six strictly causal matrix corrections to cancel three pairings on actual size-six primitive errors. Finally use the adjoint identities to prove every original order-eleven condition. An outward contraction certificate gives the real clocks needed for the second step.

## Physical rows and scalar weights

For a rooted tree \(t\), use the normalization
\[
 \boldsymbol{\Psi}_t \coloneqq \frac{t!}{|t|}\boldsymbol{\Phi}_t(A).
 \tag{1}
\]
The order condition is then \(\mathbf b^\top\boldsymbol{\Psi}_t=1/|t|\). For a root with children \(t_j\), the stage profile is the entrywise product of \(|t_j| A\boldsymbol{\Psi}_{t_j}\).

Use the reflected clock \(T=1-X\), where \(X\) is the stage abscissa. The first two rows are the Heun stages and the third evaluates the Heun output. Decode data from these stages by
\[
 D(X)\coloneqq(1-X,\ 3X(1-X),\ 3X^2-2X).                              \tag{2}
\]
The remaining rows are one rough raw stage at \(a=19/35\), thirteen honest raw stages, a mirror at that same rough clock, and a retained stage at \(T=0\). The raw matrix \(B\) excludes the mirror, and its rough row is zero. For each \(\boldsymbol\Psi_t\), let \(\mathbf S_t\) be its raw values minus the decoded old-stage values. Add the integral of (2) to \(B\mathbf S_t\) to obtain the raw primitive before retention correction. The mirror subtracts \(\boldsymbol\nu^\top\mathbf S_t\) from the rough primitive. The retained row adds \(-a/\lambda_0\) times the mirror evaluation minus the rough evaluation. The physical rough and mirror output weights are \(1,-1\); only the first Heun stage has nonzero output weight in the head. The raw scalar weight \(\boldsymbol\lambda\) is zero at the rough stage, and \(\boldsymbol\nu\) is zero at the rough and retained stages.

Write \(Jf(T)=\int_T^1 f(u)\,du\) for a polynomial \(f\). The first two primitive identities integrate \(K(T)=T(T-1)\) and \(TK\) exactly on honest stages. For the third independent size-four input use \(JK\) at honest and retained stages with zero rough value. Denote its primitive error by \(\mathbf U\). All size-four tree errors are fixed scalar multiples of it. Write \(\mathbf Z_t\) for the nine size-five primitive errors. The pinned exact prefix replay constructs the first five honest rows with
\[
 \mathcal W(T)\coloneqq\frac{J_5(T)}{T-r},\qquad
 U_i=\mathcal W(T_i)F_1(T_i),\qquad
 Z_{t,i}=\mathcal W(T_i)F_t(T_i)                                      \tag{3}
\]
at honest clocks, using the monic \(J_5\) orthogonal for \(T(1-T)\), affine \(F_1\), and polynomials \(F_t\) of degree at most two. The retained values of \(\mathbf U,\mathbf Z_t\) are zero, not extrapolations from (3). The first six raw coordinates (rough plus five honest) see rank six on the source space of these prescriptions. The prefix checks all nine original size-five primitive equations and their compatibility at any subsequent honest clock. Use the first real root of its defining sextic for \(y\), the upper real root of its fifth-clock cubic, and zero for the free inherited third tap.

Let \(H\) be monic with the thirteen honest clocks as roots. Set
\[
 \begin{split}
 Q(T)&\coloneqq\int_0^1
 \frac{T(T-1)J_5(T)-u(u-1)J_5(u)}{T-u}\,du,\\
 d(T)&\coloneqq T(T-r)q_2(T),\\
 C(T)&\coloneqq c_*(T-1)(T-r),\\
 M(T)&\coloneqq (Q(T)H(T)-C(T)d(T))/J_5(T).
 \end{split}                                                         \tag{4}
\]
The quadratic \(q_2\) is prescribed at the last two honest clocks \(w,v\) so that the ratios \(\rho=\nu/\lambda\) there are \(w^2(3v-2w)/(2av)\) and \(v^2/(2a)\); its free quadratic coefficient is \(\delta\). The physical late honest clocks are \(l,u,w,v\), with \(v=0.73163536\) exactly. Form \(H_f\) from the first four honest factors and these four late factors. The remaining five honest clocks are the roots of
\[
 H_m(T)\coloneqq J_5(T)+c_*
 \left[\frac{(T-1)(T-r)d(T)}{Q(T)H_f(T)}\bmod J_5(T)\right].          \tag{5}
\]
The remainder has degree at most four. Choose \(c_*\) so that the already-verified fifth honest clock is a root. The other four roots \(m_1,\ldots,m_4\), listed in increasing value, occur physically as \(m_2,m_1,m_3,m_4\). Equation (5) makes \(M\) a polynomial. At honest clocks,
\[
 \lambda_i\coloneqq-\frac{c_*(T_i-r)d(T_i)}{T_i J_5(T_i)H'(T_i)},
 \qquad
 \nu_i\coloneqq\frac{c_*(T_i-r)}{H'(T_i)}.                              \tag{6}
\]
The origin and retained scalar weights are \(1/42\).

The scalar weights integrate degree eleven exactly. Indeed, for \(P=T(T-1)H\), the cardinal numerator is the polynomial part of \(P(T)\int_0^1(T-u)^{-1}\,du\) at infinity. Orthogonality of \(J_5\) gives
\[
 \frac{Q(T)}{J_5(T)}
 =T(T-1)\int_0^1(T-u)^{-1}\,du+O(T^{-11}).
\]
Thus the cardinal numerator differs from \(M\) by a polynomial of degree at most two. Dividing its values by \(P'\) changes no moments through eleven. At \(T=0,1\), \(M/P'\) gives the two weights stated above. At honest clocks the masses of \(\boldsymbol\lambda\mathcal W,\boldsymbol\nu\mathcal W,\boldsymbol\lambda\mathcal W^2\) have respective polynomial numerators
\[
  -c_*(T-r)q_2(T),\qquad c_*J_5(T),\qquad -c_*q_2(T)J_5(T)
\]
over \(H'\). The barycentric degree identity shows that these annihilate scalar polynomials through degrees \(8,6,4\), respectively. Also \(\boldsymbol\nu\) annihilates scalar polynomials through degree ten.

## Three size-six pairings and the exact real root

Impose the following raw adjoint identities:
\[
 \begin{split}
 D_k&\coloneqq
  (\boldsymbol\lambda^\top T^k)B-\boldsymbol\lambda^\top T^{k+1}/(k+1),\\
 D_k&=r_k\boldsymbol\nu^\top\quad(k=0,1,2),\qquad
       (r_0,r_1,r_2)=(-1,-a,-2av/3),\\
 D_3&=s(T)\boldsymbol\nu^\top,\qquad
 \boldsymbol\nu^\top B=n(T)\boldsymbol\nu^\top,\qquad
 p(T)\coloneqq q_2(T)F_1(T).
 \end{split}                                                         \tag{7}
\]
Multiplying a row by a polynomial multiplies each entry by its value at that entry's clock. Both \(s\) and \(n\) belong to \(\operatorname{span}\{1,T,p(T)\}\). The last three honest donor columns fix the values of \(s,n\) at \(v,w,u\). The two prescribed ratios make the first three equations consistent at \(v,w\), where there are only one and two later receivers. At \(l\), the four \(D_k\) equations determine its four later coefficients; the remaining \(n\) equation is one scalar condition. The retained donor has no later receiver and both its clock and its \(\nu\) are zero.

The four movable middle donors have five fixed later receivers \(l,u,w,v,0\). The five score-normalized readout rows \(1,T,T^2,T^3,\rho\) are invertible there. Fill the middle columns at those receivers from (7), then solve the six earliest taps of each later row to realize its primitive prescriptions. This gives (7) globally: the remaining differences are supported on the first six donor coordinates, and vanish on the six independent inputs by the scalar and error moments above. For this comparison the scalar part of the primitive is the integral of its input polynomial, and the remainder is a prescribed \(\mathcal W\) multiple as in (3). Both the scalar input polynomials and their integrals vanish at \(T=1\), so the origin need not be included among the raw donors.

For an original size-six tree \(t\), let \(\mathbf E_t\) be its primitive error on honest and retained stages, with zero at the rough coordinate when paired with raw rows. The three additional pairings to make zero are
\[
 (\boldsymbol\lambda^\top T^4)\mathbf E_t=0,\qquad
 (\boldsymbol\nu^\top T)\mathbf E_t=0,\qquad
 (\boldsymbol\nu^\top p(T))\mathbf E_t=0.                               \tag{8}
\]
Rough and mirror profiles agree in size six before imposing these equations: the moments already give \(\boldsymbol\nu^\top\mathbf S_u=0\) for every \(|u|\le5\). Thus there is no retained correction in (8). The reason for the third pairing is the mixed \(4+6\) tree: (3) and (6) give \(\boldsymbol\lambda^\top\operatorname{diag}(\mathbf U)=-\boldsymbol\nu^\top p(T)\).

For each middle receiver, start with a unit correction at that row and cancel its five adjoint readouts using the five fixed later receivers. For each middle donor, start with a unit correction at that coordinate and use the first six donors to annihilate the six lower inputs. An outer product of these two corrections preserves the lower primitives and (7). It is strictly causal when the receiver is after the donor. Label the first three movable middle donors and last three movable middle receivers in physical order. The three readouts in (8) give a \(3\times3\) matrix on the receiver corrections. Pairing the donor corrections with original size-six inputs of indices \(19,14,18\) (zero-based in the replay) gives another \(3\times3\) matrix. Both are invertible. The nine pairings on these inputs determine a unique matrix of nine correction coefficients. Chronology allows its six lower-triangular entries; the other three entries must vanish.

The three selected inputs suffice for all twenty size-six trees. On honest stages the actual compensated inputs of size six are of the form
\[
 P_5(T)+\mathcal W(T)Q_2(T),\qquad P_5(1)=0,\quad
      \deg P_5\le5,\quad \deg Q_2\le2.                                \tag{9}
\]
At retention the rational term is zero, and there is one arbitrary rough coordinate. In the literal rooted recursion the only new rational terms come from \(X\mathbf U\) for children of sizes \(4+1\), and \(\mathbf Z_u\) for a single size-five child. The augmented source space has dimension at most nine. The six lower inputs and three selected inputs already have rank nine on the first six and the three selected middle donors. The scalar part in (9) is unique: after clearing \(T-r\) a difference has degree at most seven at thirteen distinct honest clocks. A polynomial in both summands must then be a multiple of \(J_5\) of degree at most five, and cannot vanish at \(1\) unless it is zero. If a size-six input combination has zero projection modulo the lower inputs, its primitive is therefore the integral of its scalar part plus a linear combination of the lower prescribed errors. The old decoder integral restores exactly the original pure primitive. The three pairings (8) annihilate the lower errors by their polynomial degree bounds. Thus the three selected inputs imply (8) for every original size-six tree.

The eight remaining real parameters are \((l,u,w,\delta,m_1,m_2,m_3,m_4)\). The eight equations are the one late-column condition, the four equations \(H_m(m_j)=0\), and the three forbidden entries of the correction matrix. The replay uses the supplied rational center, a maximum-norm radius \(10^{-42}\) and a rational preconditioner. Using outward intervals and the isolated exact early prefix, it proves that the derivative of the fixed-point map has norm less than \(1/2\) throughout the box and the center displacement is less than half its radius. It checks the denominators, inverse pivots, score and clock guards on the same box. The preconditioner is invertible since its product with the Jacobian at the center is within norm one of the identity. The contraction theorem therefore gives an actual real zero; no floating-point equation solve is used in the certificate.

## Verification of every original condition through eleven

Write the reflected-power pairings of the original primitive and profile errors for a size-\(m\) tree as
\[
 \begin{split}
 R_k(t)&\coloneqq\mathbf b^\top T^k
            \bigl(A\boldsymbol\Psi_t-X^m/m\bigr),\\
 E_j(t)&\coloneqq\mathbf b^\top T^j
            \bigl(\boldsymbol\Psi_t-X^{m-1}\bigr).
 \end{split}                                                         \tag{10}
\]
Powers act entrywise at actual stages. Equations (7), scalar integration in the two orders, and the mirror and retention terms give
\[
 R_k(t)=\frac{E_{k+1}(t)}{k+1}
   +(D_k+a^k\boldsymbol\nu^\top)\mathbf S_t+
   \left(\frac{a^{k+1}}{k+1}-{\boldsymbol 1}_{k=0}a\right)
       \bigl(\Psi_t(\mathrm{mirror})-\Psi_t(\mathrm{rough})\bigr).
                                                                    \tag{11}
\]
The last term includes the actual retained correction.

First, \(\boldsymbol\nu^\top\mathbf S_t=0\) through size seven. Through size six this follows from (3) and (9). For size seven the only case not covered by (3) and the scalar powers is a unary extension of a size-six tree. Its new term pairs with \(\boldsymbol\nu^\top B=n(T)\boldsymbol\nu^\top\), which annihilates (9); it also shows \(\boldsymbol\nu^\top\mathbf E_t=0\) at size six. Conditions (8) imply \(D_3\mathbf S_t=0\) through size seven: the only additional term is \(s(T)\boldsymbol\nu^\top\) on \(\mathbf E_t\). They also imply \(\boldsymbol\nu^\top\mathbf S_t=0\) through size eight. The new cases are a size-six child with one leaf, governed by \(\boldsymbol\nu^\top T\mathbf E_t\), and a unary extension of a size-seven child. For the latter, reduce by \(\boldsymbol\nu^\top B=n(T)\boldsymbol\nu^\top\); the only term not already from size-four or size-five errors is \(n(T)\boldsymbol\nu^\top\mathbf E_t\) for an original size-six tree. It vanishes by (8). Thus rough and mirror profiles agree through size nine.

If all root children have size at most five, expand the rooted recursion. The rough pair cancels, and the pure scalar term is exact. A single error has the form \(\mathcal W\) times a polynomial of degree at most eight, including ideal sibling factors. Two errors give \(\mathcal W^2\) times a polynomial of degree at most four; three would need at least twelve child vertices. The moment identities prove the required equalities.

For a larger child of size \(m\), replace all other children by the same total number of leaves. For \(m\ge7\) the others together use at most three vertices, so their ideal factors are exact on honest stages. The rough pair cancels whenever a nontrivial sibling is present. For \(m=6\) the one extra case is a single sibling of size four. Its error times the ideal size-six factor is an already-vanishing single-error pairing with \(\mathbf U\); its product with the size-six error vanishes by the third identity in (8). After this replacement the original residual is a linear combination of \(R_k(t)\) for \(k\le10-m\).

For \(m=6,k=4\) use (8) directly. Otherwise, use (11). At \(m=6,k\le3\) use (9) and rough/mirror equality. At \(m=7,k\le3\) use the size-seven adjoint cancellations, and at \(m=8,k\le2\) use the size-eight \(\boldsymbol\nu\) cancellation. At \(m=9,k\le1\) use \(D_1=-a\boldsymbol\nu^\top\) and equality of size-nine profiles. At \(m=10\), only \(k=0\) is needed, and both extra terms cancel identically. In each case, expand \(T^{k+1}=(1-X)^{k+1}\). This makes \(E_{k+1}(t)\) a combination of original errors for trees obtained by adding leaves at the root of \(t\), of order at most eleven and strictly smaller largest-child size than \(m\). Induction on that size proves every original condition through eleven.

Two independent original recursions on the assembled physical tableau, using (1) and the unscaled Butcher weight vectors respectively, each enclose all 3,047 residuals through eleven. These enclosures are checks, not substitutes for the exact zero identities above. The same outward tableau gives the normalized residual for the order-twelve root with five leaves and one size-six bush:
\[
 -0.0000506589300 < \mathrm{residual} < -0.0000506589298.
\]
The order is therefore exactly eleven. The packet is not a Lean formalization.

## Replay

The replay checks the hashes of the two early-prefix files in the adjacent [order-ten packet at fdfc87e5](https://github.com/dzhang314/RKResearch/tree/fdfc87e532ae06d62c6e721142662514f7fd5043/ai-generated/research/erk12-f3-heun-reverse-cofactor-order10). From this packet's directory run:

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
python3 -B replay.py | cmp - replay.expected.txt
~~~

Pass the path to the pinned order-ten packet as the sole argument when the two packets are not adjacent. The only external Python dependencies are SymPy and mpmath.
