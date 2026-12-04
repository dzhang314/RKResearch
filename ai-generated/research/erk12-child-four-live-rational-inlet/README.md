# A rational twelve-row inlet with genuinely active fourth-child defects

Two exact rational ERK inlets use a lowest stage defect at **child size four**, not the familiar honest-through-four model. The initial branch has five old low rows, then several physically live scalar stages with four nonzero size-four defects. It pays fifth Beta through six on width ten and fourth Beta through seven on width eleven. A second rational, retuned branch has **both fourth and fifth Beta true through six on width ten**, fourth Beta through seven on width eleven, and **third Beta through eight on width twelve**. Every claimed order is verified in both literal rooted recursions. Neither is an ordinary order-twelve tableau.

## 1. The earlier scalar row and its true fourth-child actuator

Retain the old first five rows of the [early live-e tape](../erk12-early-live-e-two-mode-inlet) in unscaled coordinates. Use a different sixth row at clock \(w\):
\[
 \left(\frac{w(2w^2-9w+12)}{12},\,0,\,-\frac{w^2(w-3)}3,\,
       \frac{-12k+2w^3-3w^2}{12},\, k\right),
 \qquad k=\frac{w^2(w-2)}{12}.
\]
Substitution in the original rooted recurrences makes this row honest through every child of size at most three. Its four size-four child primitives all differ from \(w^4\) by the same nonzero value \(-w^2(w-2)^2\). There is a genuine quartic primitive tape \(B(X)\) supported on the first six: for every original \(F_t\) of size \(n\le4\), \(B(X)F_t=X^n/n\). The checker solves exactly on an independent subset of those actual rows and verifies the polynomial identity on every child. Therefore the literal coefficient of \(X^4\) in \(B(X)\) gives zero response through child size three and unit response of the normalized actual primitive at every child of size four.

Use this coefficient at distinct clocks to give stages 7–9 arbitrary uniform fourth-child discrepancies while keeping their smaller primitives honestly exact. Scaling the whole tableau by \(h\) scales their fourth-child discrepancy by \(h^4\). On any such active coordinate, \(D_i\) denotes its common normalized primitive discrepancy \(U_t(c_i)-c_i^4\) for children \(t\) of size four. The old stages 2–5 carry no output weight in these constructions.

## 2. Two exact cancellation identities give a width-ten Beta row

Choose five active scalar sites on the first nine physical rows, including the origin and the new sixth stage. Let \(p\) be the degree-four scalar cardinal rule for sixth Beta on these five sites, and let \(q\) be the degree-five cardinal rule for fifth Beta on the same sites plus \(c_{10}\). With \(D\) on the first nine physically specified by the actuator, solve exactly
\[
 pD=0,\qquad q_{\rm old}(C-c_{10}I)D=0 .
\]
These are two linear equations in the three new stage amplitudes; the remaining amplitude is a genuine free rational parameter. The first condition makes \(p\) true through five: the only nonnominal root at this size is a unary over a fourth-size child. Append the strict tenth row by the literal adjoint \(qA_{10}=p\), using its strictly nonzero new weight. This fixes the new clock and produces an honest lower primitive through child size three, with another uniform fourth-child discrepancy. The adjoint gives \(qD=0\) and pays every unary through six. The second displayed condition now gives \(qCD=0\). These identities exhaust all nonunary discrepancies through six. For the original fixture \(h=1/5,w=3/2\), added clocks \(0.41,0.53,0.74,0.87\), and free amplitude \(1/7\), the four early fourth-child discrepancies are all nonzero and all their fifth-Beta weights are nonzero.

Append an actual unit at eleven by \(q_4(I-C)=5q\), \(q_4 A_{11}=q\), with its nonzero new mass. Every nonunary through seven has a child of size at most three, so the literal leaf shift pays it. This proves true fourth Beta through seven on eleven.

## 3. Why the untuned active support requires an earlier change

This comparison concerns a third-Beta candidate through six restricted to those same seven active scalar sites, not arbitrary output on the four older rough axes. Let \(R_j\) denote the nodal polynomial on the first \(j\) active scalar sites of the untuned branch, and let \(D(X)=d_6X^6+d_5X^5+\cdots\) interpolate the seven physical discrepancies. Let \(s_6\) be the sum of the six earlier clocks. Reducing \(CD\) and \(C^2D\) modulo \(R_7=(X-1)R_6\) in the fourth-Beta scalar rule, and \(D\) modulo \(R_5\) in the earlier sixth-Beta rule, gives
\[
 (d_5+s_6d_6)(1-c_{10})\ell_5R_5=0.
\]
For clarity: \(\ell_4D=0\) and the fourth-Beta \(CD\) mark give \(\ell_5D=d_6\ell_5 R_6\); its \(C^2D\) mark then gives \(\ell_6D=d_6\ell_6R_6-(d_5+s_6d_6)\ell_5R_6/6\). Reduce this last polynomial on the five-site sixth-Beta rule, which pays \(D\), to obtain the displayed equality. The factors \(1-c_{10}\) and \(\ell_5R_5\) are nonzero.

Hence \(D'=D-d_6R_6\) has degree at most four, and \(\ell_5D'=\ell_6D'=0\) from the fifth-Beta \(D,CD\) marks. A third-Beta row on these active sites would give
\[
 0=\ell_3((X-1)D')=4d_6\ell_4R_6 .
\]
The first equality holds because the values of \((X-1)D\) and \((X-1)D'\) on the seven sites agree and their reduced polynomial has degree at most five. On the untuned fixture \(\ell_4R_6\ne0\), so \(d_6=0\), and the supposed third-Beta mark would give \(\ell_3D=\ell_4D=\ell_5D=\ell_6D=0\). This is impossible for the nonzero degree-at-most-four \(D\) vanishing at the origin: \(D/X\) has degree at most three, and its pairing against \(D\) is the positive integral of \(X(D/X)^2\) with the third-Beta density. This explains the missing low direction without assuming positivity of any stage weight.

## 4. A different rational routing through a nonunit repeat

Use the physical clocks of stages 7 and 8 as \(41/100,53/100\), and write \(R_4\) for the nodal on the first four active scalar clocks. Set \(P_j=\ell_j R_4\) and choose
\[
 c_9=1+\frac{P_5P_6}{P_4P_6-P_5^2},\qquad
 c_{10}=1-\frac{5P_6}{P_5}.
\]
Their exact values are \(235628755/1015000054\) and \(194303/820908\). Then \(\ell_4R_6=0\). Write \(b_4\) for the scalar fourth-Beta row on those six physical sites: it is already exact through degree six. Its product with \(I-C\) is literally \(5q\). Use the formerly free early amplitude to make \(b_4D=0\); the other two fourth-child linear marks then follow.

Put \(\lambda=5/(1-c_{10})\). The exact difference \(b_4-\lambda q\) does not use the newest row. Its needed adjoint through size five has scalar target \(\ell_5-\lambda\ell_6\) on the first eight physical rows. The chosen \(c_9\) makes that target exactly realizable on the four old scalar sites, and its actual \(D\) mark vanishes, checked rationally in the replay. Prescribe that physical adjoint by adding a true through-four null tap on physical stage 9 and rebuilding the tenth strict row. The tap changes the real size-five inputs but leaves every earlier \(D\) amplitude and both original cancellation identities intact. We now have both fourth and fifth Beta through six on the same first ten.

Share the fourth-Beta weight at \(c_{10}\) with a genuine eleventh row at that same **nonunit** clock and give it the true fifth-Beta adjoint. Its primitive agrees with the earlier row through child size five, because the old fourth-Beta row was already true through six and the fifth-Beta target is. Thus the new leaf identity holds on the actual through-six input space, even though the split is not a literal equality across the two same-clock coordinates. It pays fourth Beta through seven. A final guarded unit at twelve now pays third Beta through eight. At this grade every nonunary still has a child of size at most three, so the shifted leaf reduction remains valid. Both normalized and unscaled replays check all original trees (37, 85, and 200 at the respective grades).

## Replay

Use Python 3 and python-flint with RK_RESEARCH_DIR pointed to the research directory. The referenced initial tape is hash-pinned. All assertions use exact rational arithmetic.

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log
