# The adjacent eigenline cannot have a coprime terminal polynomial

Continue the [genuine eigenline chart](../erk10-adjacent-eigenline-dual/README.md), not the cyclic chart. Work over the reals, or any characteristic-zero field. **Every nonzero terminal multiplier \(Q\) in this eigenline chart has a common root with \(H=XL\)**, where \(L=42X^4-84X^3+56X^2-14X+1\). Since \(\deg Q\le1\), the only alternatives left are \(Q=0\) or a multiple of one linear factor of \(H\). The other zero-weight topologies and the global 14–15 interval are not settled. No positivity of clocks or weights, or ordering of their numerical values, is used.

Let \(I=\{1,4,\ldots,14\}\) and \(N=I\setminus\{14\}\) (11 nonterminal live rows); the ten *middle* positions are \(4,\ldots,13\). In the live projection through old grade four the independently earned pure columns are \(s,p\) with \(Cs=\theta s\), not \(p,Cp\); at grade five they span \(s,p,Cp\). Clear both ghosts throughout. Write \(m\) for the number of physical \(s\)-nonzero rows ("carriers"), not the size of the entire \(\theta\)-clock fibre. The old terminal indicator, of model \(H\), gives on **every** row in \(N\)
\[
                  H(c_i)=\alpha s_i+Q(c_i)p_i,\qquad \deg Q\le1.       \tag{1}
\]
Adding a scalar multiple of \(s\) to \(p\) changes only \(\alpha\). As shown in the previous packet, \(bs\in V_2\); the paid sums \(bs=bs^2=bsp=0\) hold separately at the single \(s\)-clock. The previous description of \(F_6\) gives the exact restriction
\[
 E_6|_N=\mathcal P_{\le6}(c)+sK+p\mathcal P_{\le2}(c),\qquad
 \dim(E_6|_N)=9.                                                     \tag{2}
\]
Here and below the two genuine ghost axes and the independent \(e_{14}\in E_5\) account for the three removed dimensions. In particular \(\dim(E_7|_N)=10\).

**Additional unconditional entrance cut.** Evaluation of \(\langle s,p\rangle\) at old 4,5 has rank two. In particular one of 4,5 is a carrier. Let \(x=c_4\ne0\). The powers \(X^k\), \(k=1,2,3\), corrected to zero on the two ghosts using their true grade-three indicators, vanish before row 4. If the projected rows at 4,5 had rank less than two, the row at 4 cannot be zero (its first corrected primitive equals zero, not \(x^2/2\)). The pure errors of all three corrected primitives at 5 must therefore be \(\eta\) times those at 4. With \(t=c_5/x,\ g=A_{54}/x\) this gives
\[
                  (k+1)g=t^{k+1}-\eta,\quad k=1,2,3 .
\]
Subtract twice the middle equation from the other two: \(t^2(t-1)^2=0\), whence \(t=0\) or 1 and \(A_{54}=0\). The actual ghost-column relation \(A_{i3}=\kappa A_{i2}\) and live quadratic exactness give \(2A_{i2}(c_2+\kappa c_3)=c_i^2\) at 4,5 now, with nonzero multiplier by row 4. The row sums therefore make 5 a literal duplicate of old 1 or 4. Merging the duplicate would violate the existing strict thirteen-stage exclusion. The remaining proof is independent of this extra entrance cut.

## 1. A nonzero pooled row and the carrier census

Assume for contradiction \(Q\ne0,\ (Q,H)=1\), including constant \(Q\). Let \(\nu,\mu\) be the pooled rows \(bp,bp^2\) at the middle clocks. Both are unchanged by \(p\mapsto p+\lambda s\), since all three local tests on \(s\) above vanish. At every numerical label, also at \(\theta\), (1) implies \(Q\mu=H\nu\); the possible extra \(bsp\) term sums to zero there.

We first prove \(\nu\ne0\). If \(Q(\theta)\ne0\), shift \(p\) so that \(p=H/Q\) on all of \(N\). No \(Q\)-root can occur there by (1) and coprimality. If \(Q(\theta)=0\), then \(H(\theta)\ne0\), and (1) instead says that *all* nonterminal rows at \(\theta\) have the same nonzero \(s\). Their total ordinary weight vanishes by \(bs=0\); off \(\theta\), \(p=H/Q\). No other root of \(Q\) is possible.

If \(\nu=0\), every numerical label in \(N\) outside the five roots of \(H\) has zero ordinary pool: this follows from nonzero uniform \(H/Q\), or from \(bs=0\) at the exceptional pole just described. This statement concerns the nonterminal pool even if a middle stage has clock 1. The six-site floor for the ordinary degree-nine quadrature makes **each of the five roots of \(H\)** effective, in addition to the true terminal. In the regular-\(\theta\) case the rank in (2) requires at least eight distinct nonterminal clocks (one additional vector \(s\) beyond functions of the clock). Each of at least three non-\(H\) labels needs at least two rows to cancel. The eleven physical positions therefore consist of the five \(H\)-root singletons and three pairs. A carrier cannot be a singleton by \(bs=0\); on a two-row block \(bs=bs^2=0\) forces equal nonzero amplitudes and opposing weights. Consequently \(s\) is itself a function of the clock, contradicting rank nine on eight labels. In the singular-\(\theta\) case the local span at \(\theta\) has dimension at most two (\(1,p\)), so there must be at least seven other labels. The five \(H\)-root singletons and two other cancelling pairs already cost nine rows; the \(\theta\)-block needs at least two. Thus precisely two occur, with \(p\) also uniform there by \(bsp=0\). Again the whole space (2) has dimension at most eight. This proves the assertion in both branches.

For any representative \(p\), let \(D\) be the monic hull of its \(q\) distinct nonzero-amplitude numerical labels; an individual pooled mass may still vanish. Lagrange interpolation and the six \(bp\) clock moments, respectively the two \(bp^2\) clock moments, give \(\nu=P/D',\ \mu=M/D'\) with \(\deg P\le q-7,\ \deg M\le q-3\). Both \(QM,HP\) have degree \(<q\), so their equality at these \(q\) labels holds polynomially. Since \(P\ne0\) and \(Q,H\) are coprime, \(M=HT\) for some nonzero polynomial \(T\); hence **\(q\ge8\) for every shift of \(p\)**. There are at least two \(s\)-carriers by \(bs=0\), and at most three since \(q\le 10-m+1\).

If \(m=2\), the two carriers have equal nonzero \(s\), opposite weights and equal \(p\) by \(bs,bs^2,bsp=0\). Shift to clear both from \(p\). All other eight middle sites then have distinct nonzero amplitudes, at distinct nonzero numerical clocks off \(L\); this follows from \(p=H/Q\) on these noncarriers, with \(Q\) nonzero there (at a singular \(\theta\) there are no such peers). At regular \(\theta\), a genuine noncarrier at \(\theta\), or the old origin with \(\theta=0\), is not discarded.

If \(m=3\), exactly seven noncarriers remain. They must be active, distinct from each other and from \(\theta\); otherwise \(q\le7\). Their clocks are again nonzero and off \(L\). At regular \(\theta\), use the uniform-at-\(\theta\) canonical \(p=H/Q\): it is nonzero there, hence \(\theta\) is nonzero and off \(L\). The three \(s\)'s cannot be uniform, because a shift would then clear all three. At singular \(\theta\), the three \(s\)'s are uniform but the three \(p\)'s cannot be uniform, for the same reason. Thus the triple has an actual nonconstant coordinate, \(s\) or \(p\) respectively. The other nonterminal clocks are exactly the old origin and seven different nonzero noncarriers.

## 2. The actual reverse carrier and its moving successor

Always \(e_{14}\in E_7\), and on \(N\) there is the lower space
\(\mathcal P_{\le7}+sK+p\mathcal P_{\le3}\). The row \(bs\) annihilates it, both ghosts and \(e_{14}\), by the paid local sums. We show this space on \(N\) has dimension ten; the actual \(V_1=E_7^\perp\) is consequently \(Kbs\). In particular the actual reverse quadratic \(u\) is a nonzero multiple of \(s\) and old 13 is the **last carrier**.

At regular \(\theta\), use canonical \(p=H/Q\). On \(N\) its rational numerator space is \(Q\mathcal P_{\le7}+H\mathcal P_{\le3}=\mathcal P_{\le8}\) by coprimality (also for constant \(Q\)). With two carriers there are ten numerical labels if the carrier label is new, in which case its nonzero indicator cannot be in \(\mathcal P_{\le8}/Q\) because it vanishes at nine other labels. If the carrier label is shared with one of the eight noncarriers or the origin, there are nine labels, and \(s\) varies within that fibre. With three carriers, there are nine labels and \(s\) again varies at \(\theta\). All give dimension ten.

At singular \(\theta\) write \(d=2\) or \(3\). On its \(11-d\) off-\(\theta\) rows (all distinct), the same numerator space \(\mathcal P_{\le8}\) is available. When \(d=2\), this already yields rank nine off \(\theta\); add \(s\). When \(d=3\), eight distinct off-\(\theta\) clocks give rank eight. Choose their monic hull \(D_8\), and write \(D_8=QG+HT\) in the displayed numerator space. The actual vector \(G(c)+pT(c)\) vanishes away from the triple and has **nonzero \(p\)-coefficient** there, since \(T(\theta)=D_8(\theta)/H(\theta)\ne0\). Together with the nonzero constant-on-triple \(s\) this adds two directions. No division by \(Q(\theta)\) has been made.

In the three-carrier case put \(v=A^\vee s\) for the actual reduced weighted transpose. Since \(Cs=\theta s\), genuine growth gives \(W_2=\langle s,v\rangle\). In fact \(v_1\ne0\) at the old physical origin: deleting old 1 from \(N\) does not decrease the rank nine of (2). At regular \(\theta\) this is the evaluation of \(\mathcal P_{\le7}/Q\) on the eight remaining labels (use \(Q\mathcal P_{\le6}+H\mathcal P_{\le2}=\mathcal P_{\le7}\)), plus the nonuniform local \(s\). At singular \(\theta\), the seven off-\(\theta\) clocks are distinct, and the same hull argument with \(D_7\in\mathcal P_{\le7}\) adds the two independent local directions. Thus \(e_1\notin E_6\), some \(W_2\)-row is nonzero there, and \(s_1=0\).

The room \(W_2\) is not clock-invariant. Otherwise its coordinate-block projections would annihilate \(1\) at every singleton clock fibre in \(N\) (and both \(W_2\) rows vanish at 14 since \(e_{14}\in E_5\)); its members would vanish in particular at the old origin, whose label is distinct from the triple and the seven noncarriers. Therefore \(W_3=\langle s,v,Cv\rangle\), and \(p\in W_3\) by its old grade-four tests. Its expansion must be
\[
                              p=\lambda s+\kappa C v,\qquad\kappa\ne0,
\]
because \(p_1=s_1=0,\ v_1\ne0\) and \(p,s\) are independent. On all seven noncarriers, therefore, \(v\) is a fixed nonzero multiple of \(L(c)/Q(c)\). This derivation never presumes reverse order ten.

## 3. Lower-order banks on actual singleton rows

In the forward orientation erase the **first** carrier \(a\) from the inputs, and stop before the next carrier. Use \(p-(p_a/s_a)s\) and \(X^k-\theta^k s/s_a\), \(1\le k\le4\), with each clock power separately zeroed on the ghosts. All are genuine grade-four inputs vanishing on 1, 2, 3 and \(a\); on the intervening noncarriers and any earlier noncarriers their values are \(p,X^k\). Their outputs are their exact primitives modulo \(p\mathcal P_{\le1}\) on noncarriers by the actual \(F_5\). Normalizing by the nonzero \(p\)'s gives the [regular front transfer](../erk10-adjacent-ten-label-exclusion/README.md#1-a-local-six-row-statement-and-the-actual-transfer) at **\(h=3\)**: one pure input \(1\), four inputs \(r,Xr,X^2r,X^3r\) for \(r=X/p=Q/L\), output error of degree at most one. The cited proof at \(m=h,h+1\) works verbatim here: at \(m=3\) the first incoming moment makes \(V_m\) constant, the affine errors vanish, and the numerator at infinity \(X^{j+1}Q\) has degree at most five against \(D_3L\) of degree seven. The incoming numerator \(V_m X^jQ\) has degree at most four against \(D_2L\) of degree six. At \(m=4\) these degree gaps persist and \(V_m\) is affine. This gives the identical four-pole equations and previously checked fourth-to-fifth fibre ledger, now at the **third-to-fourth** sites. In particular a distinct fourth site off \(L\) must have clock zero. Here every noncarrier clock is nonzero, so there are at most three noncarriers before the second carrier. For \(m=2\) all eight would be before 13, impossible.

For \(m=3\), at least four of the seven noncarriers are therefore between the middle and last carrier. In the reverse chronology begin at physical 14, then 13 (the last carrier), and use the next four distinct noncarrier sites, stopping before another carrier. Write \(Y=1-C\), \(y_i=1-c_i\) on these four; by symmetry \(L(1-Y)=L(Y)\), they are off \(L\), including if one \(y_i=0\). The normalized reverse response is
\[
 r_i=y_i/v_i=B(y_i)/L(y_i),\qquad B(Y)=\gamma Y Q(1-Y),\quad\gamma\ne0 .
\]
Every residue at \(L\) is nonzero by coprimality. Put \(d=s/s_{13}\). Correct each power \(Y^k\) to \(Y^k-y_{13}^k d\); the numerical values at 14,13 are zero and on all four noncarriers they are exactly \(Y^k\). This costs grade \(\max(k,2)\) in the **linear reverse flag**, because \(s\) is the actual quadratic seed up to scale. The genuine \(v=A^\vee s\) vanishes at 14,13 and has grade three. The old rank gives the terminal-zero part \(W_4^0=\langle s,v,Cv,C^2v\rangle\): the displayed columns are independent by the seven noncarriers and lie in \(W_4^0\); \(E_4\) has dimension nine and \(e_{14}\notin E_4\), so this zero part has dimension four. The first four reverse polynomial primitive errors belong to their respective \(W_k\) for input \(Y^k\) by the paid old integration-by-parts test. Advancing from \(W_1,W_2,W_3\) has the same flag property, vanishing at 14. Thus, on these singleton sites, after division by \(v_i\) the actual common strict matrix has the following **nested** banks:

| total input grade | pure inputs | power inputs (before division) | degree cap of output error after division |
| --- | --- | --- | --- |
| 2 | none | \(Y,Y^2\) | constant (\(W_2\)) |
| 3 | \(v\) | \(Y,Y^2,Y^3\) | affine (\(W_3\)) |
| 4 | \(v,Yv\) | \(Y,Y^2,Y^3,Y^4\) | quadratic (\(W_4^0\)) |

The divided-difference functional on \(m=2,3,4\) consecutive distinct sites now gives a **constant** \(V_m\) for each respective bank: the incoming weights on \(m-1\) sites have \(m-2\) zero moments from its pure inputs. The residue proof from the linked transfer applies with respectively \(j=0,\ldots,m-1\). Its worst numerator degree at the two-site step is \(2+\deg B\le4\) versus \(\deg D_2L=6\) and \(1+\deg B\le3\) versus \(\deg D_1L=5\); the gaps persist at the next two steps. It does not require dividing by a numerical \(y_i\).

## 4. Four nested reverse sites are impossible

Set \(D_i(Z)=\prod_{\ell\le i}(Z-y_\ell)\), \(U_{i,\xi}=B(\xi)/(L'(\xi)D_i(\xi))\) at the four simple roots \(\xi\) of \(L\). Put \(t=y_4,\ z=y_3,\ M_j=\sum_\xi U_{4,\xi}\xi^j,\ N_j=M_{j+1}-tM_j\), so \(N\) are the three-site moments. The four-site transfer reads
\[
 (j+2-S)M_{j+1}=(j+2)t M_j\quad(0\le j\le3),\qquad S=1/V_4 .
\]
Here \(V_4\ne0\) since otherwise the first four positive moments vanish, impossible at four nonzero distinct roots with nonzero residues. Thus \(N_j=S M_{j+1}/(j+2)\) through \(j=3\). For \(w=V_3\) the three-site transfer is
\[
 ((j+2)w-1)N_{j+1}=(j+2)w z N_j \quad(0\le j\le2).
\]
Substitution gives \(((j+2)w-1)M_{j+2}=(j+3)w z M_{j+1}\). Combining with the four-site formula at \(j+1\) yields
\[
    [((j+2)w-1)t-(j+3-S)wz]\,M_{j+2}=0,\qquad 0\le j\le2.          \tag{3}
\]
If \(t\ne0\), the backwards four-site recurrence forces \(M_4\ne0\), since otherwise all moments vanish. Then \(w=0\) contradicts the preceding three-site equation at \(j=2\). The bracket in (3) is affine in \(j\) with nonzero slope \(w(t-z)\); since it vanishes at \(j=2\), it must be nonzero at \(j=0,1\). Thus \(M_2=M_3=0\); the four-site recurrence backwards gives \(M_1=M_0=0\), impossible by Vandermonde.

It remains genuinely possible a priori that \(t=0\). Then \(z,y_1,y_2\) are distinct and nonzero. Some \(M_k\ne0\) for \(1\le k\le4\); the four-site recurrence forces \(S=k+1\) and all other positive moments through four to vanish. For \(k=2,3\) use \(N_j=M_{j+1}\): applying the three-site recurrence at \(j=k-1\) gives \(w=0\); then at \(j=k-2\) it kills \(N_{k-1}\ne0\). For \(k=1\), \(N_0\ne0\) and \(N_1=N_2=N_3=0\). The two-site moments \(O_j=N_{j+1}-zN_j\) have \(O_0\ne0,\ O_1=O_2=0\). Its recurrence at \(j=0\) gives \(V_2=0\) since \(y_2\ne0\). Thus the single incoming coefficient of the two-site divided difference is zero; applying it to the first two power outputs makes \(y_1r_1=y_2r_2,\ y_1^2r_1=y_2^2r_2\). Both \(y_i,r_i\) are nonzero, so \(y_1=y_2\), contradiction.

Finally \(k=4\) gives \(M_1=M_2=M_3=0\). By the four-point Vandermonde kernel, \(\xi U_{4,\xi}=\delta/L'(\xi)\) for one **nonzero** constant \(\delta\). Since \(t=0\), cancel \(D_4=Z D_3\) with the actual factor \(Z\) of \(B=\gamma ZQ(1-Z)\), yielding
\[
                  \gamma\,\xi Q(1-\xi)=\delta D_3(\xi)
\]
at all four roots of \(L\). Their difference is a nonzero cubic (the left has degree at most two, the right is cubic with leading coefficient \(\delta\)), impossible. This exhausts the zero fourth clock, and proves the claimed coprime exclusion.

The [portable scalar receipt](../../lean/RKCert/ReviewedNative/ERK10AdjacentEigenlineNested.lean) verifies the entrance factorization, nested moment elimination and its slope, and the dead two-site determinant over commutative rings on stock Lean 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1. The earlier forward fibre ledger is the linked exact characteristic-zero elimination. The tableau rank deductions and passage to these gates use fields of characteristic zero (Vandermonde, scalar primitives, and the earlier Hermite/degree-nine ledger), not a claim of a ring-level tableau theorem or an end-to-end native proof.
