# A charged four-head pole cannot complete before the third proper event

**Scope.** Let an actual real ordinary 20-stage order-14 lower-triangular tableau have ranks \((e_6,e_7,e_{11})=(13,14,20)\) in the cleared non-\(C(2)\) three-mask \(f_4=4\) cell, nonzero moving ordinary coupling, actual invariant rank three, one irregular pole, and a singleton exterior terminal. Suppose the irregular fibre is one of the two charged local directions and has four distinct actual head values. The other charged direction is an ordinary equal-head repeat. Let \(u,v\) be the first two distinct proper reflected clocks with nonzero ordinary weight, and stop just before the first weighted row of the third such clock. The number of physical rows of the four-head fibre before that stop satisfies:

* It is at most three in all cases. Thus the whole four-head fibre cannot precede the third distinct weighted proper event. This is an original-tableau contradiction, not a deletion argument.
* If its own reflected clock is not twice the other clock, it is at most two.
* When neither clock is twice the other and the irregular clock is first, exactly one of its rows occurs before the stop. When neither is twice the other and it is second, more than one early row forces \(D_3\) entirely onto the first fibre. In that localized case the third clock must be twice the second clock and cannot be a live pole. The latter doubling conclusion also holds when \(v=2u\).
* If exactly three four-head rows precede the stop, the irregular clock is twice the other clock, and the one late row has a nonzero nonformal head fixed by the actual cubic pole moment and the true opposite moving coefficient as in (9).

All counts concern original physical rows in **reflected chronological order**, not order by the numerical clocks. Ordinary weights may be signed or zero, and diagonals are unrestricted except by the original conditions. No unrestricted width claim is made.

## 1. The two actual local directions and the compulsory pole moments

Use the [charged irregular-clock result](../dirk14-width-twenty-unmarked-three-masks-rank-three-irregular-clock/README.md). Put \(Y=I-C\) and \(\beta=(Ybw)^{\mathsf T}\), with componentwise products. Let \(\nu\) be a nonzero local covector on the irregular fibre, annihilating \(1,w,w^2\) there. Its four components are all nonzero. Let \(\eta_\ell\) be the later-minus-earlier row difference of the other literal repeat, from its original rows \(q>p\). These two covectors form \(K\subset M_4\), and
\[
 K A\subset K+\mathbb R\beta,\qquad D_3,D_4\in K.
\]
The coefficients of \(\beta\) on the first and second chronological directions are denoted \(\lambda_0,\lambda_1\), and the \(D_3\) coefficients on these same directions are \(d_0,d_1\). The first proper weighted row has a nonzero cubic defect, hence \(d_0\ne0\). The movement has kernel exactly \(\mathbb R D_3\), so \(\lambda_1\ne0\) and
\begin{equation}
                   d_0\lambda_0+d_1\lambda_1=0. \tag{1}
\end{equation}

At the actual irregular original clock \(\rho\), write \(P=P_*(\rho),\,S=S_*(\rho)\) for the coprime cancelled numerator and denominator, and \(m_j=\sum_{c_i=\rho}b_i w_i^j\). Only the four exterior rows enter this sum. The actual supported Gaussian profile \(\epsilon_i=P-Sw_i\) has nonzero ordinary mass and is orthogonal to \(w\) with ordinary weights:
\begin{equation}
                    M=P m_0-S m_1\ne0,\qquad P m_1-S m_2=0. \tag{2}
\end{equation}
The actual ordinary coupling \(bw\equiv\eta T(c)\pmod{U_r}\) uses a nonzero constant \(T\) at rank three and nonzero effective barycentric coefficient \(\theta_\rho\). Calling it \(\theta\), the actual pairings of \(bw\) with the local \(1,w\) give
\begin{equation}
                          m_1=\theta S T,\qquad m_2=\theta P T. \tag{3}
\end{equation}
This holds at simple and multiple poles, by the effective coefficient definition, with the local \(U_r\) correction killed by \(1,w\). In particular \(m_1,m_2\) are not both zero. The true square equation for the moving covector \(bw\) is \(S_* Z-P_*^2T=V_{\rm off}W\), where \(Z(\rho)=m_3/\theta\) and \(W\) is a nonzero constant (the zero-residual kernel is trivial). Thus the actual cubic ordinary moment enters through
\begin{equation}
                    M_2=P m_2-S m_3=-\theta V_{\rm off}(\rho)W\ne0. \tag{4}
\end{equation}
No cubic or square datum at a pole is replaced by a formal infinite head.

Two consequences will be used. First, \(b\) on the irregular fibre cannot agree with a multiple of \(\nu\) on at least three of its rows. Otherwise \(b=\xi\nu+\Delta e_*\) there, so \(m_j=\Delta w_*^j\) for \(0\le j\le2\). Equation (2) then gives \(M=\Delta(P-Sw_*)\ne0\) and \(Mw_*=0\). Thus \(m_1=m_2=0\), contradicting (3).

Second, if \(b_i(1-\kappa w_i)=\xi\nu_i\) on all four rows for any real \(\kappa,\xi\), summing against \(1,w\) gives \(m_0=\kappa m_1\) and \(m_1=\kappa m_2\). These yield \(M=\kappa(Pm_1-Sm_2)=0\), again contradicting (2).

## 2. The exact local chronology before the third weighted proper clock

For each actual row before the stop, including zero-weight rows, the only contributing proper clocks of the reflected weighted primitive are \(u,v\). At a row of reflected clock \(x\in\{u,v\}\), denote the other of these two numerical clocks by \(z\) and its actual earlier ordinary weighted tap by \(t_z\). Use \(D_2=0\) and write the true \(D_3,D_4\) as residuals of the \(X^2,X^3\) reflected primitive. Direct elimination of the own-clock weighted tap gives
\begin{align}
 D_{3,i}&=b_i x^3/6+t_z z(z-x),\tag{5}\\
 D_{4,i}&=(u+v)D_{3,i}+b_i x^3(x-2z)/12.\tag{6}
\end{align}
These equations include the physical diagonal; any earlier rows at \(x\) are absorbed into its own-clock weighted tap.

Let \(x\) be the irregular clock in reflected coordinates. If \(x\ne2z\), (6) implies that \(b_i\) is a fixed multiple of \(\nu_i\) on **every** early row of that fibre, since \(D_3,D_4\) are each proportional to \(\nu\) there. The multiple is nonzero because the first weighted row of this clock is before the stop. By (2)–(3) there are at most two such rows.

If the literal repeat's clock \(z\ne2x\), its other physical member \(p\) cannot occur before the stop. In fact summing (6) on a completed literal pair gives \((b_q+b_p)z^3(z-2x)=0\), whereas its actual class pool is nonzero by the [regular and off-pole weight guard](../dirk14-width-twenty-unmarked-three-masks-regular-pole-weight-coupling/README.md) and the nonzero constant \(T\). Moreover a weighted alternate-head singleton there would have \(D_3=D_4=0\) and would also contradict (6) before the stop. Thus \(q\) is the only weighted row at \(z\) before the stop, and \(p\) is strictly earlier in original physical order than every early irregular row under consideration. Let \(\lambda_\ell\) be the literal repeat's moving coefficient. On each early irregular row (even before \(q\) in reverse), lower triangularity gives \(A_{p i}=0\); the actual row decomposition \(\eta_\ell A\in K+\mathbb R\beta\) yields
\begin{equation}
 t_z=b_q A_{q i}=b_q B\nu_i+a x b_iw_i,\qquad a=b_q\lambda_\ell, \tag{7}
\end{equation}
for a scalar \(B\) independent of the coordinate. Before \(q\) in reverse the left hand side is simply zero.

When neither clock doubles the other and the irregular clock occurs first, its first weighted row has \(D_{3,i}=b_i u^3/6\) and \(D_{4,i}=b_i u^4/4\). Since the local direction is a line, this fixes \(D_4=(3u/2)D_3\) on the whole irregular fibre. Substituting into (6) at any early irregular row gives \(D_{3,i}=b_i u^3/6\), so \(t_z=0\) by (5). We have \(a\ne0\) by (1), since \(q\) is the second pivot and \(b_q\ne0\). Also \(b_i=\xi\nu_i\) with \(\xi\ne0\). Thus (7) makes all early irregular \(w_i\) equal; distinctness leaves exactly one early row.

If neither clock doubles the other and the irregular clock occurs second, the same substitution \(b_i=\xi\nu_i\) into (5) and (7) shows that all early irregular heads are equal unless \(a=0\). In the latter case (1) forces \(D_3\) to be localized to the first literal repeat. More generally assume this localization and \(u\ne2v\). The first repeat has no other weighted representatives before the third distinct proper event by the preceding literal argument. Its only weighted tap to the actual third pivot is zero: there are no local \(K\) coordinates at the third label, \(\lambda_0=0\), and \(p\) is strictly earlier in original physical order than this pivot. Thus the only possible older weighted proper clock affecting that row is \(v\). The original \(D_3,D_4\) both vanish at the pivot, so (6) applied with clocks \(v,y_2\) gives \(y_2=2v\). The actual \(v\) is a root of the shifted Legendre polynomial in reflected coordinates; the [proved fixed no-doubling gate](../dirk14-width-twenty-unmarked-three-masks-rank-two-repeat-grade-nine/README.md) excludes \(y_2\) from the live poles.

## 3. If the irregular clock doubles the other clock

Now suppose \(x=2z\). Then \(z\ne2x\), so (7) holds. Combine (5) and (7), with \(z(z-x)x=-x^3/4\). The proportional \(D_3\) and the local term in the tap give a single scalar \(\xi\) such that
\begin{equation}
                         b_i(1-\kappa w_i)=\xi\nu_i,\qquad \kappa=3a/2,\tag{8}
\end{equation}
on every early irregular row. By (2) this cannot hold on all four rows. This finishes the complete early-fibre exclusion, including both orientations of the doubled clocks and every placement of zero weights.

If (8) holds on exactly three early rows, let \(w_*\) be the fourth, physically late-in-reflection head, and let \(\Delta\) be its residual in (8). Pair the actual residual \(\Delta e_*\) first with \(P-Sw\), then with \(w(P-Sw)\), using that \(\nu\) kills all degrees at most two. Equations (2), (4) give
\begin{equation}
              \Delta(P-Sw_*)=M\ne0,\qquad M w_*=-\kappa M_2. \tag{9}
\end{equation}
Here \(\kappa\ne0\): if zero, (8) would make \(b\) proportional to \(\nu\) on three rows, already excluded. Hence \(w_*\ne0\) and \(P-Sw_*\ne0\). The required surviving head therefore depends on the actual nonzero cubic moment rather than just its lower-grade formal fit.

## Replay

The two modes verify the reflected elimination, proportional-support contradictions, true cubic residual reduction, and chronological case partition. The cited inputs establish the order, ranks, actual movements, Gaussian moments, and exact no-doubling gate. No hypothetical smaller tableau or Lean build is used here.
