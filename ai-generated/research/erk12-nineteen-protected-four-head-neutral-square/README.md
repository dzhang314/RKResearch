# Neutral escaping four-head square rigidity and the protected four/five origin chart

**Result.** Retain the original real strict nineteen-stage ordinary rooted ERK12 protected full-spread flags
\[
 bA=bY,\quad(bA)_{18}\ne0,\quad(f_5,f_6)=(5,7),\quad F_6=F_5+CF_5,
        \quad(\dim L_4,\dim L_5;r,q)=(4,5;4,q),\qquad q\in\{4,5\}.
\]
Here \(C=\operatorname{diag}(c)\), \(c=A\mathbf1\), \(Y=I-C\), grade is rooted size minus one, and \(U,K\) are the maximal clock-invariant parts of \(F_6,W=L_5\). Assume **original neutrality** \(BF_6\subset K\), \(B=\operatorname{diag}(b)\), and escaping \(w=Ad\notin U\) for \(d=Ac-c^2/2\). At \(q=5\), the genuine cubic marker \(Q\) and square coefficient \(P\) are complementary fixed cubics \(F=QP\), with \(Q(0)=0\). The first positive fixed failure is at a root of \(Q\), and its later positive root has the literal rank and path restrictions below. At \(q=4\), either \(F=QP\) or the exact six-root saturation and accessory guards of §2 hold. The \(q=4\) six-root case is not claimed to be an identity. None of these statements uses the nonneutral coupling \(T\) or changes the unrestricted width bound.

Throughout write \(P_j\) for degree at most \(j\) and
\[
         F(X)=X(132X^5-330X^4+300X^3-120X^2+20X-1),
                  \quad w^2=U_1+wP(c),\quad
                  F(c)=e_{19}+U_0+wQ(c).
\]
The latter two identities are the actual square and marker, not a fit on nominal quadrature nodes.

## 1. Two actual accessory labels are the only possible geometric exceptions

The low portion of the [original escaping-square proof](../erk12-nineteen-nonneutral-four-three-escaping-square/README.md) uses only true grades and at least six effective primal labels: the four additional marks of \(d\) force \(d\in U\), the three additional marks of \(Ad\) allow \(w=Ad\) as the exact head, and the true grade-six \(w^2\) gives \(P\in P_3\), \(U_1\in U\). Its grade-four and grade-five comparisons give
\[
     F_4=\mathbb Rd+wP_1(C),\qquad
     F_5\cap U=\langle d,u_*\rangle,\qquad
     U=\langle d,u_*,Cu_*\rangle .
\]
The original \(d\)-line is supported at \(\theta=c_2\ne0\), with constant nonzero \(d_2\) on its support. The true grade-five product \(dw\) is one-clock, so its \(wP_2\) quotient component vanishes on too many effective labels and the product is in \(F_5\cap U\). Its only one-clock direction at \(\theta\) is \(d\) (since \(u_*,Cu_*\) are independent modulo \(d\)). The old row 2 has \(w_2=0\), therefore \(dw=0\) on the full original tableau.

The invariant quotient \(U/\mathbb Rd\) has dimension two and equals the span of the first two iterates of \(u_*\) there. Since the induced diagonal clock operator is semisimple, the support of this cyclic quotient consists of **exactly two distinct numerical labels**. Call their set \(\mathcal A\); one can be the \(d\)-clock, but no other label carries an accessory direction. Localization outside \(\mathcal A\) gives \(U^a=0\) or the actual localized \(d\)-line (only at \(\theta\)).

Now take a genuine effective label \(a\notin\mathcal A\), i.e. \(w^a\notin U^a\). Choose an actual stage there with \(w_i\ne0\); it is not on the \(d\)-support since \(dw=0\), nor is it the literal terminal since \(w_{19}=0\). Both \(U_0,U_1\) vanish on this coordinate. Consequently the same actual coordinate gives \(w_i=P(a)\) from the square and \(F(a)=Q(a)w_i\) from the marker, hence \(F(a)=Q(a)P(a)\). This retains a numerical unit peer if it is not the literal terminal. It uses no division by \(Q(a),P(a)\) or by an ordinary weight.

## 2. Count, degree and both accessory labels at the six-root saturation

The [original neutral census](../erk12-nineteen-full-spread-neutral-head-census/README.md) gives \(N=4+q\) effective primal labels, with nonzero signed pool \(M_a=sw^a\) at every one. Thus \(F-QP\) has at least \(N-2\) distinct roots in degree at most six. When \(q=5\), there are at least seven roots, so \(F=QP\) exactly. As \(F\) is simple of degree six, both \(Q,P\) are exact simple complementary fixed cubics, and in particular \(Q\ne0\).

For \(q=4\) take the alternative \(F-QP\not\equiv0\). **Both** labels of \(\mathcal A\) must actually be effective: if either is not, the other seven (or more) effective labels all give roots. Thus the six effective labels outside \(\mathcal A\) are exactly the six roots, all simple, and the degree remains six (any leading cancellation would have forced equality). A common root of \(F,Q\) outside those six would itself give a seventh root, impossible. Neither accessory can be at a root of \(F\): if \(Q(a)\ne0\) there, localization of the marker forces \(w^a\in U^a\) since this is not the terminal unit; if \(Q(a)=0\) there, it would give an extra root. In particular both accessory labels are genuinely off \(Z(F)\). At either accessory label, any actual \(w\ne0\) stage must read its accessory \(u_*\ne0\), because otherwise \(dw=0\) also clears the \(d\)-read and the two same-coordinate tests from §1 would give an extra root. The literal terminal is already \(w=0\). When \(Q=0\) this forces **all six fixed \(F\)-roots** to be effective, and both additional heads are the two off-fixed accessory labels. A numerical unit accessory is not excluded.

These conclusions are geometrical necessary conditions; they do not conflate an effective label with an individual nonzero ordinary score.

## 3. Original neutral four/five: the origin and firstness restrictions

Now \(q=5\) and thus \(K=0\), and \(F=QP\) is earned. From \(BF_6=0\), every individually nonzero score is truly honest on \(U,w\). The original neutral census has independent constants at exactly the seven fixed Lobatto nodes and gives their positive ordinary pools. At each such node two honest scores would have identical local \(\langle1,U,w\rangle\) reads, impossible in the full local coordinate room since \(K=0\). Thus there is exactly one original honest score per fixed label, with its positive mass. Off that set there is no ordinary weight. On each positive fixed label its first true constant failure occurs precisely at the honest score: the other coordinates are raw, and their entire coordinate space is spanned by the pure features since the full fibre is spanned by \(1,U,w\). This does not reorder any stage.

Put \(z=P(c)-w\). If \(a\) is a positive Q-root with any earlier positive fixed failure at \(b\), its true strict-prefix \(z\)-read cannot match \(U^a\). To see this, take the actual degree-two \(f=Q/(X-a)\). The input \(z f(c)\) vanishes at the other Q-roots, and at any other site is in \(U\) except the inert terminal contribution, since \(Q(c)z=e_{19}+U_0\). If it matched \(U^a\) on that earlier prefix as well, a localized \(U\) subtraction would give a true grade-six input, with model \(Pf=F/(X-a)\), vanishing on all strict predecessors of the failure at \(a\). Its advance is zero through both failures. The independent grade-seven pure \(JF\) coefficient then requires the same fixed two-clock primitive determinant at \(b,a\) to vanish, which is excluded by the [twenty exact orientations](../erk12-nineteen-nonneutral-four-three-fixed-cubic-firstness/README.md#3-exact-fixed-primitive-receipt). Their fixed \(P(X)X(X-b)\) is proportional to \(F/(X-a)\); no nonneutral hypothesis is needed for the scalar gate. This is the genuine primitive payment, not the nonneutral bilinear form argument.

Write \(h=2bYA-bY^2=sH(C)\) with \(0\ne H\in P_1\): the true \(h,hC,hC^2\) fit in \(L_4=sP_3\), and polynomial comparison on nine effective labels gives the degree cap; \(h_{18}\ne0\). The original \(h\operatorname{diag}(w)\in W=sP_4\) by \(w\odot E_6\subset E_9\) and \(hE_9=0\). On each of the at least seven effective nonaccessory labels there is an actual simultaneous nonzero \(s,w\)-read (because \(M_a\ne0\)); at it \(w=P\) by §1. Comparing the polynomial coefficients at these distinct labels proves
\[
                            h\odot z=0
\]
on the original coordinates. Indeed the \(sP_4\) coefficient of \(h\operatorname{diag}(w)\) is exactly \(HP\).

At a positive Q-root \(a\) with the just-proved prefix mismatch, its head is effective, so \(M_a\ne0\). The original rational equality \(FS=QM\) of the neutral census is \(S=M/P\) here. It says \(s z^a=0\). On the full raw room of the fibre, \(U^a\) together with the restriction of \(z\) spans the raw coordinates: the pure span there is \(U^a+\mathbb R w^a\), and the proved mismatch means the \(z\)-read is outside \(U^a\) there. If \(s\) vanished at the actual honest \(a\)-score, the last identity and \(sU^a=0\) would then force the entire localized \(s\)-row zero, contrary to \(M_a\ne0\). Thus \(s\ne0\) at this actual score, where \(z=P(a)\ne0\), so \(H(a)=0\).

One nonzero affine \(H\) cannot vanish at two such distinct positive failures. If \(Q(0)\ne0\), its three roots are positive, and the second and third would supply two. Hence \(Q(0)=0\). Moreover, if any positive P-root failure preceded the first positive Q-root, both positive Q-root failures would supply zeros. Thus the first positive fixed failure is a root of \(Q\); its later positive root \(a\) is the unique root of \(H\).

## 4. Exact rank and literal path, using only the two neutral accessory labels

At this later \(a\), split off the actual \(d\)-block if the numerical clock coincides with \(\theta\). The true grade-seven \(d\odot u_*\) is supported there, has no terminal \(JF\)-coefficient, and its \(wP_4\) coefficient vanishes off that one clock at at least eight effective sites, so it belongs to \(U\). This earns the separate \(d\)-indicator block. The mismatch is on the nondirty complement, and forces exactly one nonzero local accessory direction \(u\) there: without it the square makes every pre-failure raw \(w=P(a)\). Thus there are exactly two nondirty raw rows and the one honest ordinary score (full original local rank on \(1,U,w\), with \(K=0\)). Both raws must precede it; otherwise the pre-failure nondirty restriction either can be matched by its lone nonzero \(u\), or has \(u=0,w=P(a)\) by the square and full coordinate rank. The same argument shows the accessory is nonzero at both; their \(w\)-values must differ, since a common \(P(a)\) gives zero mismatch, a common zero removes the head, and any other common value forces their \(u\) to be a nonzero constant by the square, contrary to independent raw features.

The actual pure grade-eight product \(w\odot u_*\) has nonzero localized \(s\)-pool at \(a\): the two opposite \(su\) contributions have unequal \(w\) and the nonzero \(sw\) forces neither contribution to vanish. Outside the **two** accessory labels the product is identically zero, because \(u_*\) is there in the \(d\)-line or zero and \(dw=0\). This is the neutral replacement for the nonneutral coupling support argument; it needs no statement about \(T\). The true \(E_7+CE_7\) has annihilator \(sP_2\); hence \(\dim E_8\ge16\). Equality would make all \(sP_2\) kill this product, impossible by a two-site Vandermonde. The genuine \(h,hC\) then give the exact rank seventeen and annihilator \(hP_1\), and the succeeding marks give \(E_9=\ker h,E_{10}=\mathbb R^{19}\).

Thus \(hA\) and the actual third residual \((bY^2)A-bY^3/3\) lie in \(hP_1\), by \(AE_8\subset E_9\) and the true order payment at grade eight. Both vanish on the whole later \(a\)-fibre. On its original honest score \(j_a\) with weight \(\omega_a\), the actual alignment and second adjoint then give
\[
 (bA^3)_{j_a}=(bY A^2)_{j_a}=\omega_a(1-a)^3/6\ne0.
\]
The unit terminal has zero \(bY\), so the two-edge advance ending at a nonzero \(bY\)-score uses an actual index at most 18. Consequently \(j_a\le16\). No extrapolation of the rank or of this physical path to neutral four/four was made.

This is a written ingress and rank transfer, with the fixed primitive replay above. The surviving origin-cubic four/five and the six-root four/four case are not excluded.
