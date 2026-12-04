# Two signed triples with one honest double: exclusion in every chronology

Consider the following nineteen-stage explicit real Runge–Kutta attachment. The head is the previously verified seven-row dense-four head with cubic decoder \(D\), literal endpoint selector \(D(1)\), and \(I_1D=A_{7,F}\). The twelve raw rows use the strict block \(B\) and old attachment \(A_{R,F}=I_{\mathbf c}D-BED\), where \(E\) evaluates at the raw clocks. Only the old origin and endpoint are scored in the head. There are seven distinct raw reflected clocks \(a,b,u,d,e,f,g\), off \(0,1\), with nonzero physical raw weights and nonzero scalar pools. Each of \(a,b\) consists of a pair of opposite-weight rough stages and a normally scored carrier. The two first physical raw rows are the first rough copies and have literal zero raw rows. There is one honest double \(u\) and four honest singletons \(d,e,f,g\). All normally scored raw rows are honest on the size-five source space. The order among the carriers, singleton rows, and later copies is unrestricted. **No such real tableau has order twelve.** The proof is algebraic over characteristic-zero fields and all signs; its sole external real callback is the known stage floor in a reducible case.

The independent rational replay is `replay.py`. The exploration note also gives the grouped causal equations for the originally proposed both-early-carrier sequence. Neither is a Lean formalization.

## 1. Obtain two actual rough masks and the adjoint support

Use the normalized Butcher weight vector \(\mathbf F_t=(t!/|t|)\boldsymbol\Phi_t(A)\) and the reflected clock \(T=1-X\). Put \(K=T(T-1)\), \(Q=K^2\). A short tree has each immediate child of size at most four. Its actual forward discrepancy is \(h_t=X^{|t|-1}-D(X)\mathbf F_{t,F}\), read in reflected coordinates. The rational head checks show that the cumulative short source spaces are \(H_5=(QP_1)'\) and \(H_n=KP_{n-3}\) for \(6\le n\le9\). For \(n=7,8,9\), one bush at the new size raises the polynomial degree by one. An honest row means that \(B E h\) on that row gives the literal primitive \(\int_T^1 h\) for \(h\in H_5\).

Apply original size-five-child order conditions with zero to six extra leaves. At each of the seven labels the actual ordinarily pooled size-five primitive error is zero by Vandermonde. Thus the two signed copies at each rough label have equal weight-vector errors at grade six. Their common errors, as \(h\) ranges over \(H_5\), are evaluation of the two nonzero primitive modes at \(a,b\); this rank is two. The true mixed product of a size-five and a short size-six derivative is an original order-twelve root. Subtract the scalar term and the already exact single-error terms marked by five or six leaves. The remaining product, tested on the two independent size-five errors, says that the actual \(H_6\) primitive errors agree separately at each signed pair. In particular the late rough raw rows annihilate \(E H_6\).

The rational map recording (old profile, nominal polynomial) has rank eleven on the short profiles through six, and still eleven on all profiles through six. Subtracting old/nominal-matched short combinations from the actual size-six profiles gives the two masks \(\mathbf R_a=\mathbf e_{a^-}+\mathbf e_{a^+}\), \(\mathbf R_b=\mathbf e_{b^-}+\mathbf e_{b^+}\) as actual combinations of grade at most six, with zero old and nominal components. The true products \(\mathbf b^\mathsf T(\mathbf R_i\odot A\mathbf R_j)=0\) have grade at most twelve. Because rough ordinary weights are opposite and their first receiving rows are zero, both late rough raw rows send \(\mathbf R_j\) to zero, in the sense \( (B\mathbf R_j)_{a^+}=(B\mathbf R_j)_{b^+}=0\).

Let \(\Lambda_i\) be the raw pools, \(R_7\) the raw nodal polynomial and \(\nu_i=1/R'_7(T_i)\). Let \(P_{i,k}\) be the ordinarily weighted grouped raw matrix, receiving label first. The actual unary leaf-marked equations give the pooled rough amounts \(Y_i^{(\ell)}=\kappa_\ell\nu_i\): all their first six moments vanish. For 
\[
    d_j\coloneqq \mathbf b^\mathsf T T^j A-\mathbf b^\mathsf T T^{j+1}/(j+1)
\]
write \(\delta_j\) for its physical raw part. Fubini for the decoder gives \(d_j\mathbf v=\delta_j(\mathbf v_R- E D\mathbf v_F)\). The \(E H_9\) original tests for \(j=0,1,2\) make the grouped \(\delta_j\) zero, and the true mask tests give \(\delta_j\mathbf R_\ell=0\). Thus \(d_j\) has no old part, vanishes on carriers and singletons individually, and is an opposite contrast on each of the three pairs. Use \(\zeta_{j,i}=\delta_{j,i^+}/\lambda_{i^+}\) for the normalized coefficient of its later copy.

## 2. Signed projection from actual higher words

Let \(\mathbf Z\) be the ordinarily weighted late-minus-early neutral receiving difference on \(E H_6,\mathbf R_a,\mathbf R_b\). The one-extension tests give \(\zeta_{j,u}\mathbf Z=0\): every rough row is already zero on those inputs. For \(j+r\le2\), let \(s_{j,r}=\delta_j T^r B\). The actual short words and mask words give
\[
     s_{j,r}E H_8=0,\quad
     s_{j,r}\mathbf R_i=0,\quad
     s_{j,r}B\mathbf R_i=0,\quad
     s_{j,r}B E H_6=0 .
\]
The first costs at most \(8+1+r+j+1\le12\). For the last, the residual of the first primitive has form \(E g+B E h\), with \(g=I_XD\mathbf v_F-D(X)A_F\mathbf v_F\) of degree at most four and zero at both endpoints. The two-extension tests eliminate \(B E h\) after the already paid \(E g\). The two analogous mask statements follow directly from extensions of the actual masks.

Every grouped \(s\) in this list is a multiple \(\chi L\), where \(L_i=\nu_i/K_i\). More generally, the same applies to any tested raw row \(s\) with these four vanishing properties. For a tester input \(w\in E H_6+\operatorname{span}(\mathbf R_a,\mathbf R_b)\), evaluate \(s B w\) using ordinary group means. Its only nontrivial physical averaging correction is at the neutral pair: the rough receiving values are zero, and \(s\mathbf R_i=0\) leaves precisely the carrier coefficient there. Consequently \(0=\chi \mathbf W+\theta\mathbf Z\) as a linear functional on these tester inputs, where \(\mathbf W=\sum L_i \mathbf V_i\) for the ordinary group means \(\mathbf V_i\), and \(\theta=s_{u^+}/\lambda_{u^+}-\overline s_u/\Lambda_u\).

If \(\mathbf Z=0\), then \(\mathbf W\ne0\). At least one \(\kappa_\ell\ne0\): the earliest honest receiver must realize a nonzero primitive from earlier rough rows, and its group ordinary mean cannot hide the nonzero rough input (the neutral pair agrees). Thus if \(\sum\nu_i^2/(K_i\Lambda_i)\ne0\), the rough tester detects \(\mathbf W\). In the zero-sum case, \(z_i=\nu_i/(-K_i\Lambda_i)\) belongs to the evaluations of \(P_5\) and is orthogonal to \(P_4\) under the exact signed \(-K\) quadrature through degree nine. Therefore \(z\) is a nonzero multiple of the monic shifted Jacobi \(J_5\). The \(K\) input then detects \(\mathbf W\): the original six marked \(E K\) tests and scalar exactness give
\[
 \sum_i J_5(T_i) (P_i E K)
       =\int_0^1 J_5(t)\int_t^1 K(T)\,dT\,dt=1/33264 .
\]
It follows that \(\overline{s_{j,r}}=0\) for every \(j+r\le2\) when \(\mathbf Z=0\). This is an exact signed alternative, not a positivity assumption.

## 3. A differing neutral pair is already impossible

If \(\mathbf Z\ne0\), all three neutral adjoints are zero. A nonrough row cannot be last or penultimate, since its first three physical pure moments would have at most one effective receiver at nonzero clock. Relabel the last two physical rough rows \(b^+,a^+\). The normalized coefficient \(\zeta_{0,a}=-a\) is nonzero, and at least one of \(\zeta_{0,b},\zeta_{1,b},\zeta_{2,b}\) is nonzero by the same one-receiver test. The rows \(s_{0,0},s_{0,1}\) isolate the weighted physical \(Q_a^{\rm phys}=\lambda_{a^+}B_{a^+}\); if a nonzero \(b\) coefficient first occurs at \(j\le1\), use \(s_{j,0},s_{j,1}\), otherwise subtract the known \(a\) part from \(s_{2,0}\). The separated rows therefore each obey the four tester identities in section 2. Their grouped rows are \(q_a L,q_b L\). Pick a tester where \(\mathbf Z\ne0\) in \(0=q_i\mathbf W+\theta_i\mathbf Z\); the physical \(Q_i^{\rm phys}\) tap into \(u^+\), divided by its score, has one common ratio to \(q_i\). The tap into \(u^-\) shares this ratio by subtraction from the grouped coefficient. Each singleton tap is grouped directly, and each carrier tap equals its grouped coefficient because the physical rough-mask read is zero. Thus for every nonrough donor the two physical receivers \(a^+,b^+\) have one common two-site ratio.

The last nonrough donor integrates its primitive exactly through degree two on those two sites. The previous nonrough donor, if at a distinct clock, sees a multiple of that two-site rule plus one point at the last clock. If they are the two neutral copies at a common clock, take instead the third-last nonrough donor and combine the two equal-clock points. In either case write \(r\) for the ratio of the two distinct nonzero clock intervals. Matching pure degrees zero and one gives coefficients \(r(2-r),r(r-1)\) after dividing by the last interval. The next moment demands \(-r(r-1)^2=0\), a contradiction.

## 4. A congruent neutral pair forces a redundant or impossible tail

Now \(\mathbf Z=0\), so all grouped \(s_{j,r}\) are zero. Let \(Q_a,Q_b\) be the two grouped rough receiving rows, and \(\Delta_u\) the full grouped ordinary-weighted neutral difference. At \(j=0,r=0,1,2\) the three distinct labels give separately \(\zeta_{0,a}Q_a=\zeta_{0,b}Q_b=\zeta_{0,u}\Delta_u=0\). The terminal label's normalized zeroth adjoint is nonzero, so its corresponding grouped row is zero. At \(j=1,r=0,1\) the other two terms again separate. At \(j=2,r=0\) their weighted sum is zero.

There are two additional exact group identities:
\[
                       \overline{s_0B}=\overline{s_1B}=0,
              \qquad s_j=\delta_jB .
\]
For the first use \(d_0\) on two extensions of the actual short sources through size nine. As \(\bar s_0=0\), the compensating polynomial vanishes under \(s_0\); hence \(s_0B E H_9=0\), paying the whole grouped space. For the second put \(p=s_1B\). The original \(d_1\) tests after two extensions give \(p E H_8=0,p\mathbf R_i=0\). Three extensions give \(pB\mathbf R_i=0,pB E H_6=0\), using the two compensating polynomials killed by the established grouped \(s_1=0\) and \(p E H_8=0\). The signed projection in section 2 makes \(\bar p=0\).

If the terminal is neutral, \(\Delta_u=0\) means \(u^+\) cannot tap the earlier \(u^-\). The latter cannot be in either preterminal slot, since its grouped outgoing column would then have at most one effective later receiver. A nonrough carrier or singleton cannot occupy a preterminal slot either: the terminal's tap into any honest donor later than \(u^-\) is zero, by grouped input agreement and mask agreement (which isolate the carrier coefficient). Thus the final three are the two late rough copies and the neutral terminal.

If the terminal is rough \(a^+\), then \(Q_a=0\). No nonneutral honest row follows the earlier of \(b^+,u^+\) when \(u^-\) precedes \(b^+\): the last such donor would have at most one nonterminal later receiver, and the terminal zero grouped rough row cannot tap it. These are again three final rows. When \(u^-\) instead follows \(b^+\), no later nonneutral honest donor can have more than the single receiving *label* \(u\) (the terminal rough contributes zero), so the final four are \(b^+,u^-,u^+,a^+\). This small extra case is handled below.

### Three final rows

Call their clocks \(p,q,t\) in physical order. Let \(W_p,W_q\) be the corresponding potentially active grouped rows (rough \(Q\) or neutral \(\Delta\)); the terminal grouped row is zero. If both are nonzero, their zeroth and first adjoints vanish and the penultimate clock is \(q=2t\). The second adjoints give \(\zeta_{2,p}W_p+\zeta_{2,q}W_q=0\). The grouped \(s_0 B=0\) gives \(m W_p+q W_q=0\), with normalized tap \(m=p(4t-p)/(2t)\) into the terminal row. The determinant is
\[
                         q\zeta_{2,p}-m\zeta_{2,q}
                              =-\tfrac23\,tp(p-2t)^2\ne0 .
\]
It contradicts active rows. The literal receiver formulas also hold when the terminal is a neutral contrast, because its earlier copy predates these donors.

If just one row is active, it must be \(W_p\) (an active penultimate cannot have three pure moments with one receiver). Let \(x,y\) be the normalized actual transfers \(p\to q,t\); let \(m\) be \(q\to t\). The two grouped \(s_j B\) equalities force the \(s_j\) coefficient at \(p\) to be zero, because each \(s_j\) is supported on the pair contrasts and only \(W_p\) is active. They say \((m-q)x-ty=0\) and \((tm-q^2/2)x-t^2y/2=0\). Here \(x\ne0\) by the exact pure degrees zero through two at \(p\). Hence \(tm=q(q-t)\). Combining with the first two pure moments gives \(p/t=2(q/t)/(q/t-1)\). The second-degree two-node condition then reduces to \(-2(q/t)(q/t-3)/(3(q/t-1)^2)=0\), forcing \(p=q\), impossible.

If both grouped rows vanish, all three later copies are redundant: their differences from the same-clock earlier rows have grouped zero and both rough mask reads zero. Such row differences can tap only differences at already earlier complete pairs (singleton and carrier coefficients are zero), and have zero old attachment difference. Induction in the chronology and original tree recursion identifies all corresponding profiles. Folding the identical later copies retains exact order with sixteen stages, impossible by the established real ERK12 floor.

### Four final rows

Here \(b^+,u^-,u^+,a^+\) is the exact chronology. If \(\Delta_u=0\) then \(u^+\) cannot tap \(u^-\); the grouped neutral column has only the terminal rough receiving label and cannot have exact degrees zero through two. Otherwise \(u^+\) has exact zeroth and first individual moments, since its grouped difference is active. Its sole receiver gives \(u=2a\) and nonzero \(\zeta_{2,u}\), making \(Q_b\) active too. The first two pure moments of \(b^+\) aggregate its two neutral recipients at the same clock \(u\). The resulting normalized tap into \(a^+\), and its second defect, are therefore the same as in the two-active three-row calculation with \(p=b,q=u,t=a\). Applying the same two-row determinant to \(Q_b,\Delta_u\) gives the contradiction. This exhausts the remaining chronology.
