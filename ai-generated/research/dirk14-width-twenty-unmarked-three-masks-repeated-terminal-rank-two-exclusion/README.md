# The complete repeated-terminal invariant-rank-two cell is impossible

**Exclusion.** There is no actual real ordinary width-20 order-14 lower-triangular tableau with \((e_6,e_7,e_{11})=(13,14,20)\), cleared non-\(C(2)\) three masks at \(f_4=4\), nonzero ordinary moving coupling, invariant adjoint rank two, and a repeated exterior terminal. The proof allows arbitrary signs, zero ordinary weights, zero diagonals, and all original live-pole geometries. With the previous singleton-terminal exclusion, this removes the **entire invariant-rank-two** case in the named cleared-mask rank-and-coupling family. Other rank families, including repeated-terminal invariant rank three, are not included. No stage deletion or changed tableau is claimed.

## 1. The exact projected polynomial read has a constant-error subspace

Use the [actual repeated-terminal structure and early chronology](../dirk14-width-twenty-unmarked-three-masks-repeated-terminal-third-cut/README.md) and the [nonvanishing outgoing mixed mode](../dirk14-width-twenty-unmarked-three-masks-repeated-terminal-mixed-direction/README.md). Work in true reflected indexes, with \(Y=I-C\), \(N\) the reflected lower-triangular transpose, and original scalar base \(b\). The original reflected chronology has two local equal-head repeats, the terminal \(s,p\) at reflected clock zero and the first proper \(q_u,p_u\) at clock \(u\). Orient their differences as the earliest reflected coordinate minus its partner. They span \(U_r\), while \(M_4=U_r+\mathbb R\alpha\) and \(M_5=U_r+\alpha\mathcal P_1(Y)\), with \(\alpha=bw,\ \beta=Y\alpha\). Put \(\widehat\alpha=\alpha-\alpha_s\eta_t\). The literal zero row of \(N\) at its first (original terminal) coordinate gives the true terminal-zero decompositions
\[
 \eta_u A=L_0\eta_u+\lambda\widehat\alpha,\qquad
 \eta_t A=L_1\eta_u+c\widehat\alpha+d\beta,\qquad
 D_4=L_2\eta_u+\gamma\widehat\alpha,\qquad
 D_5=L_3\eta_u+\delta\widehat\alpha+\epsilon\beta .
\]
The genuine \(D_3\) is local in \(\eta_u\), and \(D_1=D_2=0\). We will use \(b_s d\ne0\), already paid by the exact mixed-direction packet, not assume away its exceptional geometry.

Project \(U_r\) causally: delete the earliest coordinate of each literal repeat and add its entry to the retained partner. Write \(\pi\) for this projection, \(E\) for zero reinsertion, \(Q=I-E\pi\), \(X\) for the retained diagonal, and \(B=\pi N E\), lower triangular in retained reflected order. Put \(v=\pi b,\ h=\pi\alpha\), and \(a=b_{q_u}\lambda\). The quotient commutes with the clock, and its scalar moments are the original ones because summation kills \(U_r\). This projection is used only for scalar identities, not as an order-preserving physical merge.

For any scalar polynomial \(P\) of degree at most four, write \(P_j\) for its monomial coefficients and \(JP(x)=\int_0^x P(t)\,dt\). The projected read has the exact formula
\begin{equation}
 B(vP(X))-v(JP)(X)
 =h\,\bigl(\gamma P_3+\delta P_4-b_s cP_0-aP(u)
                    +(\epsilon P_4-b_s dP_0)X\bigr). \tag{1}
\end{equation}
Indeed the actual original scalar primitive residual projects to \(h(\gamma P_3+\delta P_4+\epsilon P_4 X)\), since the lower defects are zero or in \(U_r\). The exact correction to replace \(\pi N\) by \(B\pi\) is \(-\pi NQ\). On \(b P(Y)\) the two literal pivot coordinates give
\(Q(b P)=b_s P_0\eta_t + b_{q_u}P(u)\eta_u\).
The actual outgoing rows above therefore give exactly the other terms in (1). In particular the linear condition
\begin{equation}
                              b_s d P_0=\epsilon P_4 \tag{2}
\end{equation}
forces a constant error multiplier. This step uses ordinary nonanchored polynomials; whether their constant term can affect prefix data will be checked physically below.

## 2. The third proper projected pivot is explicit independently of the terminal placement

Let \(z_1,z_2,z_3\) be the first distinct nonzero scalar-live projected clocks, using actual \(v_i\ne0\) witnesses. There are at least three such clocks by the exact real \(X\)-weighted moment form. For any anchored \(P\) of degree at most three, (1) has constant multiplier. Its actual projected commutator \(K_B(vP)=(XB-BX-B^2)(vP)\) lies in \(h\mathcal P_1(X)\). This is the already checked \(m=3\) anchored commutator, and can be verified without any head split assumption: true \(R(P)\in M_4\), true \(Y R(P)-R(XP)-R(JP)-NR(P)\in M_5\), and the causal correction only uses \(N\eta_u,YN\eta_u,N^2\eta_u\in M_5\). Indeed \(Q(bP)\) and \(Q(YbP)\) use only \(\eta_u\) since \(P(0)=0\), and a \(Q\) after application of \(N\) also has no terminal coefficient since its first physical row is zero. Thus projecting its affine head error makes no hypothesis on the other terminal row.

At the first and second witnesses use \(X\) and \(X(X-z_1)\), respectively. Their scalar vector entries are zero on every prior row. If the witness head were zero, the commutator entry \(-B_{ii}^2 v_iP(z_i)\) would force a zero diagonal. Then the anchored pure scalar probes \(X\) or \(X(X-z_1)^2\), respectively, would have zero actual output at the corresponding pivot but nonzero exact primitive there. Their integral is strictly positive after rescaling by the nonzero witness clock, also for negative numerical clocks. Thus both heads are nonzero. For \(P=X(X-z_1)(X-z_2)\) the affine commutator multiplier is zero at these two earlier witnesses (all prefix inputs through each are zero), hence identically zero. The third witness must have \(B_{ii}=0\).

## 3. A doubled-root count forces the projected origin into the prefix

Suppose there is no nonzero-weight projected row at numerical clock zero before this third pivot. Consider all polynomials \(P\) of degree at most four satisfying (2) and \(P(z_1)=P(z_2)=0\). This space has dimension at least two, since there are only three linear constraints on five coefficients. The scalar vector \(vP(X)\) is zero on every prior physical row: all previously weighted proper rows are at \(z_1,z_2\), the clock-zero row has no weight in the prefix, and all zero-base rows contribute zero. The third diagonal is zero, so the output \(B(vP)\) also vanishes through the third pivot.

By (1)–(2) the three values of \(JP\) at the first three proper weighted witnesses then range in a one-dimensional space, given by their three head-to-base values times one scalar. There is a nonzero \(P\) for which all three values vanish. Its primitive \(JP\ne0\) has degree at most five, a root at zero, double roots at \(z_1,z_2\) because its derivative \(P\) vanishes there, and a root at \(z_3\). These are six roots counted with multiplicity, a contradiction. This uses no root condition \(P(0)=0\) and no degree-five scalar or marked primitive test.

Hence a genuinely weighted origin must precede projected third. In particular the terminal pool \(B_t=b_s+b_p\) is nonzero, because the only retained exterior clock-zero row is its original partner \(p\) (all masks have zero weight). It is this actual row \(p\) that precedes the third projected proper witness.

## 4. The original chronology rules out that origin placement

The verified original repeated-terminal cut places \(p\) **after** the first three distinct original weighted proper events \(u,v,x\). The causal projection only changes the proper class \(u\), moving its literal first occurrence to the same-clock partner and possibly canceling its pool. Every weighted proper row at a different numerical clock survives unchanged, including \(v,x\) and any fourth distinct proper event. If an original fourth proper event were before \(p\), at least \(v,x,\mathrm{fourth}\) would survive before \(p\), contradicting its necessary projected placement. Thus \(p\) is between the original third and fourth proper events. Because \(v,x\) survive before \(p\), the leading clock \(u\) must have no retained weighted representative before \(p\). A returned literal mate with nonzero pool would itself supply such a representative, and every weighted alternate-head singleton at \(u\) would do so individually. Neither has occurred before \(p\).

But the verified original **nonzero-terminal-pool before-fourth cut** requires precisely such a first-clock disturbance before \(p\). This contradicts the preceding consequence of the projected origin placement. Both terminal-pool alternatives are therefore excluded.

## Replay

Both exact modes check the two projection-mode coefficients, the confluent polynomial constraints for the doubled-root contradiction, and the causal label count. The actual grade-nine repeat geometry, β nonvanishing, and nonzero-pool fourth-clock cut are pinned mathematical inputs. This is an exclusion of the original repeat-terminal rank cell, not a formal proof in Lean or a claim of unrestricted width twenty.
