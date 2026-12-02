# Real DIRK14 width 19: two reverse axes, one forward axis, zero pooled \(q\) is impossible

Use the real terminal-one C(2) ordinary DIRK width-19 \(M_5\) double-gain chart with true stage ranks
\[
       (\dim E_7,\ldots,\dim E_{11})=(14,15,17,18,19).
\]
Assume the actual endpoints and scalar/pure bands of the [reverse normal form](../dirk14-m5-reverse-core-zero-pools/README.md), with \(k=\dim U_r=2,\ z=\dim U_f=1\). Suppose the numeric pool of the signed reverse head \(q\) is zero **at each clock**, but \(q\) is not the zero actual head. There is no such tableau. This proves both cubic entrances of the previously reduced equality case. It does not exclude the same dimensions with nonzero numeric pooled \(q\), or settle other width-19 rank charts.

## 1. A true local grade-nine read forces \(M_4=U_r\)

The [sharp zero-pool equality case](../dirk14-m5-reverse-core-zero-pools/README.md), §2, gives \(f_4=2,f_5=3\), the seven roots of \(G=xD\), \(D=L_7'/56\), and one extra clock \(t\notin G^{-1}(0)\). The raw \(q\) and \(qw\) are supported on these eight distinct clocks. Each \(qw\) pool is nonzero, with
\[
            (qw)_{\rm pool}(r)=\frac{\eta}{[(x-t)G]'(r)},\qquad
                  \eta\ne0 .
\]
Here \(w\) is the true forward head in \(F_6\), and the equality gives the whole forward core \(U_f=\mathbb RH_t\), where \(H_t\) is the indicator of the nonterminal \(t\)-block (the full block unless \(t=1\)). The genuine literal terminal has \(q_s=w_s=0,\ c_s=1\), \(Ae_s=0\). There is no stage outside the seven \(G\)-roots, this mask and the literal terminal. The ordinary numerical quadrature is the exact Lobatto rule with positive fixed pools \(\beta\); in particular \(bH_t\in U_r\). These are pooled identities and say nothing about the signs of individual raw weights.

Write the true forward cubic \(h=\alpha H_t+\gamma w\in F_3\), with \(h\ne0\). The numerical space
\[
                 B_\infty=\operatorname{Ann}U_r
                    =\mathcal P_7(c)\oplus U_f\oplus w\mathcal P_7(c)
\]
is invariant under the clock \(C\); only the lower part of this band need be genuine. In particular \(wH_t\) is in this numerical space by multiplying \(w\) by the numeric \(t\)-clock selector (if \(t=1\) its extra literal terminal entry is zero). If \(\gamma\ne0\), the vector \(hH_t=\gamma wH_t+\alpha H_t\) is actual \(F_9\), by grades \(3+6\), is in \(B_\infty\), and has \(q\)-read \(\gamma(qw)_{\rm pool}(t)\ne0\): the mask's \(q\) pool is zero, even if its clock equals the terminal clock where the terminal \(q_s=0\). If \(\gamma=0\), \(\alpha\ne0\), use instead the actual grade-nine product \(hw=\alpha wH_t\), with \(q\)-read \(\alpha(qw)_{\rm pool}(t)\ne0\). In both cases \(M_4\subset U_r+\mathbb Rq\) annihilates the product (total \(4+9=13\)), while every member of \(U_r\) kills it by the **proved numerical membership**. Hence no member of \(M_4\) can have a nonzero \(q\)-coefficient, and dimension two gives
\[
                              M_4=U_r.                              \tag{1}
\]
No pointwise zero of \(q\) on the mask is used.

## 2. Both forward entrances supply the same actual quartic contrast

If \(\gamma\ne0\), choose the common scale of \(w\) so that \(h=w+\alpha H_t\). Off the mask, \(h^2\in F_6\) and the equality-case fit give \(w=0\) or \(w=P_3(c)\); \(\deg P_3\le3\). At each of the seven \(G\)-roots **both** actual classes occur and \(P_3(r)\ne0\), since the pooled \(q\) at that clock is zero but pooled \(qw\) is nonzero. Put
\[
                   \Theta=(C-t)(P_3(c)-h),\qquad Q(x)=(x-t)P_3(x).
\]
This is a true grade-four contrast with scalar model \(Q\).

If \(\gamma=0\), \(H_t=h/\alpha\) is itself genuine grade three. The proved local-cubic entrance gives the genuine grade-four \(v=(C-t)w\), with \(v=P_0(c)\) on each grid-head class and zero on the mask; \(\deg P_0\le4\). More precisely its actual square in \(F_8\) gives \(P_5(t)=0\) and zero core coefficient by the nonconstant mask amplitudes; division by \(x-t\) is then polynomial, producing \(P_0\). At every \(G\)-root the two actual \(w\)-values are \(0\) and \(P_0(r)/(r-t)\ne0\). Put
\[
                      \Theta=P_0(c)-v-P_0(t)H_t,\qquad Q=P_0 .
\]
This is again true grade four, now including the actual mask correction \(H_t\) available already at grade three.

Thus in both entrances \(Q(r)=(r-t)w_{\rm head}(r)\ne0\) at all seven \(G\)-roots, \(\Theta\) has that scalar value on their actual clean class, is zero on their head class and the entire mask, and has value \(Q(1)\) at the literal terminal. This remains valid at \(t=1\), including \(Q(1)=0\) in the nonlocal case. The two values at each grid clock represent distinct class coordinates, with any number of raw physical copies allowed by \(U_r\).

The ordinary **class** weights at grid heads are zero. In the nonlocal entrance use \(bh\in M_3\subset U_r\); in the local entrance use \(bv\in M_4=U_r\). Pair with the numeric selector of each fixed grid clock, on which \(h\) or \(v\) is zero at clean and is a fixed nonzero value at the head. The other \(b\)-weights are exactly the clean \(\beta_r\) after the reduction; \(bH_t\in U_r\) also erases the entire mask in any quotient by \(U_r\), even if the mask has more than two distinct amplitudes. For the separate signed \(q\) weights, the actual zero numeric pool says \(W_{\rm clean}+W_{\rm head}=0\) at each fixed grid clock. Its true \(qw\) pool then gives exactly
\[
                W_{\rm clean}(r)=-\frac{\eta}{Q(r)G'(r)},\qquad
                           r\in G^{-1}(0).                           \tag{2}
\]
This is an actual two-class subtraction, not replacing one of the classes by its zero numeric mass. The only divisions are by the displayed guarded fixed-clock values.

## 3. The exact two-cut elimination transfers without a literal mask fold

Use the [two-reverse zero-forward elimination](../dirk14-m5-two-reverse-zero-forward-exclusion/README.md), §§2–4, as a scalar and causal lemma, *not* as an assertion of \(z=0\). The data it uses are: the true grade-four \(\Theta\) with model \(Q\); its support on the seven fixed clean \(G\)-classes and perhaps the literal terminal; \(Q\ne0\) there; the \(H=L_6+L_7\) grade-eight scalar leak; \(M_4=U_r\); one actual weighted clean base class at each Lobatto node and no weights in other quotient coordinates; the seven independent clean \(W\)'s given by (2). We verify the two causal transfers explicitly.

**Forward.** At a fixed clean nonterminal root \(r\), every \(U_f\) and \(w\) term vanishes. The same true pure cap through \(F_7\) and the actual \(E_8\) band leave just the same grade-eight scalar line \(H\). Let \(u,v\) be the first two proper clean clocks in original earliest-representative chronology. Both exist, and \(Q(u)Q(v)\ne0\). The true input \(C\Theta\) is zero through all earlier actual stages, even at an earlier head with the same clock as the clean receiver. At \(u\) its grade-seven commutator refunds the diagonal. The next true input \(C(C-u)\Theta\) clears all earlier copies at the first clean clock. Its grade-eight commutator is zero at \(u\), which kills the single \(H\)-coefficient by fixed \(H(u)\ne0\), and so refunds the actual diagonal at \(v\). These are first physical representative diagonals, not an invariant or a sum across later signed copies. The two highest monic inputs \(C^3\Theta,C^2(C-u)\Theta\) differ through grade six and therefore have the same sole scalar leakage coefficient at grade eight. The resulting five fixed equations for the quartic model and that coefficient are exactly
\[
 \begin{aligned}
 J[xQ](u)&=J[x^2Q](u)=J[x(x-u)Q](v)=0,\\
 J[x^3Q](u)+\lambda H(u)&=J[x^2(x-u)Q](v)+\lambda H(v)=0 .
 \end{aligned}
\]
The old fixed rank witness gives the unique projective \(\widehat Q\) for each of the 30 ordered \(u,v\), with no quartic degree equality assumption.

**Reverse.** Work with the real reversed transpose in physical order. Quotient the actual covectors by \(U_r=\operatorname{Ann}B_\infty\), not by arbitrarily merging an off-grid clock's amplitudes. At a grid \(G\)-root the local trace is exactly \(\operatorname{span}(1,w)\), which is the two-class space because there are exactly the two distinct amplitudes. Use actual class sums with insertion at their last reverse representatives. At the mask \(t\) use its local trace \((1,w)\) on the nonterminal block, without assuming that it takes only two amplitude values in the local-cubic entrance. Select independent columns of this two-row trace matrix from **right to left** in actual reversed physical chronology. Every omitted column is a linear combination of the selected columns to its right. Express each raw coordinate's trace by those same later representatives. Globally this defines a quotient \(\pi\) with kernel \(U_r\), an insertion \(E\) with \(\pi E=1\), and \(I-E\pi\) with image \(U_r\). If \(t=1\), the literal terminal is a separate projection because \(e_s\in B_\infty\), and is inserted at its own index. Matrices \(\pi,E\) commute with the clock values on their domain/codomain. A retained output at index \(i\) receives only rows at original indices at most \(i\). Therefore the projected \(N'=\pi N E\) is lower triangular in those indices; a future column cannot enter any such original row. This also proves the exact class-sum special case on the grid. We have not asserted a lower-triangular RK method after quotienting, or changed any raw weight signs.

The projected scalar base \(\beta=\pi b\) is now exactly the ordinary grid clean distribution: the mask coordinates have zero base because \(bH_t\in U_r\). The reflected origin \(y=0\) is anchored and the actual original clean origin at \(y=1\) has its last reverse representative at the very end. Thus the first three nonzero weighted base clocks in the projected reverse chronology are distinct fixed interior Lobatto nodes, even with intervening \(W\)-live mask pivots or heads. The scalar primitive errors for degrees at most three are in \(U_r\) by (1), and the only projected correction comes from advancing \(I-E\pi\) of the input. Its image \(\pi N U_r\) lies in \(W\mathcal P_1\) by the true \(M_4\to M_5\) advance. It has rank at most one since \(Nd\in M_4\) for \(0\ne d\in M_3\subset U_r\); rank zero would make the first nonzero base row integrate both \(y,y^2\) by its diagonal alone, impossible. Hence the same single affine band \(W L(y)\ell(p)\) governs the errors for degree \(\le3\). At degree four the true error and the projection correction still lie in \(W\mathcal P_1\), as in the old proof. The formulas (2) give the identical clean ratio \(W_x/\beta_x\propto 1/V_x\), \(V_x=\widehat Q(1-x)G'(1-x)\beta_{1-x}\), in reflected coordinates.

All hypotheses of the quoted affine-tap calculation are therefore reestablished. In particular the single unknown tap component is genuinely an affine function on the first three reflected nodes and cancels in their second divided difference. The fixed necessary affine test is identical for each of the 30 forward pairs and 120 reverse triples. Its 3,600 exact algebraic evaluations have nonzero products 29895 and 178144 at the two completely split primes 202751 and 202987. This is the existing certificate for the fixed \(D\)-roots, involving no reduction or fitting of the moving exceptional clock \(t\). It excludes both zero-pooled cubic entrances.

## Replay

Run `bash replay.sh`, `lean -j1 ZeroPoolOneForward.lean`, and `sha256sum -c SHA256SUMS`. The shell replays the immutable fixed-rank and affine certificate with its exact operands. The module checks the cleared two-class residue and the causal rightmost-pivot entry. The new physical transfer and branch exhaustion are mathematical, not a native full-tableau theorem.
