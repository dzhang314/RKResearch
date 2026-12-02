# Real DIRK14 width 19, \(M_5\): no nonlocal cubic with two reverse axes and one forward axis

**Scoped exclusion.** Use the real ordinary order-14 width-19, literal-terminal-one C(2), full-\(E_{11}\) \(M_5\) chart, with true endpoint and low flags and \((k,z_{\rm core})=(2,1)\). Assume at least one numerical-clock pool of \(q\) is nonzero. If the actual forward cubic has nonzero head coefficient, \(h\notin U_f\), no such tableau exists, **both** for \(f_5=3\) and \(f_5=4\). The literal mismatch \(M_4\ne U_r\) is independently impossible in the only residual eight-head shell; the matched \(M_4=U_r\) exit then re-pays the fixed affine-tap gate. An \(h\) contained in \(U_f\) is not excluded here. This is not a general 19-stage exclusion. The cheap identity case in §1 also applies to \(k=1,z_{\rm core}=1\), where the nonlocal cubic has at least nine head labels.

## 1. The actual square already fixes the off-core head

Use the [reverse/forward caps and numerical closure](../dirk14-m5-reverse-core-zero-pools/README.md), before its zero-pool assumption. Write \(U_f=\mathbb R u\) at its unique clock \(\tau\), \(G=xD,\ D=L_7'/56\), and \(S\) for the degree-at-most-four head part of the actual terminal \(e_s=G(c)+u_s+wS(c)\). Here \(u_s\) is a multiple of \(u\) and \(c_s=1\). Both true endpoints have \(u=w=0\). Rescale the canonical head to write \(h=w+\gamma u\) using the genuine \(F_3\) cap. It stays real and orthogonal to \(u\) on that clock. Put \(m=\#\operatorname{supp}_{\rm clocks} w\ge11-k-z_{\rm core}\).

The genuine square has grade six, so
\[
                         h^2=w P(c)+\xi u,\qquad \deg P\le3 .
\tag{1}
\]
On every head label off \(\tau\), this says that its nonzero head values are exactly \(P(c)\), and the terminal relation gives \(\Delta=G+SP=0\) at those labels. In particular \(P\not\equiv0\). This does not use any grade-five saturation, or assign \(w\) an earlier true grade.

If \(\Delta\equiv0\), then \(\deg P=3,\ \deg S=4,\ P\mid G\). The actual grade-four contrast
\[
                        \Theta=(C-\tau)(P(c)-h),\qquad Q=(x-\tau)P
\tag{2}
\]
is zero on heads off \(\tau\) and on the entire core clock, and is \(Q(c)\) on every clean row. Its nonzero scalar model has at most five supported labels in the eight-node Lobatto grid. Thus its grade-plus-localization budget is at most \(4+5-1=8\). The [clean-class gate](../dirk14-m5-clean-class-zero-forward-core/README.md), §1, excludes this without any pointwise ordinary-weight sign assumption. The same identity is forced whenever at least eight head labels lie off \(\tau\), so all \(m\ge9\) are excluded, also when \(f_5=3\).

Suppose \(\Delta\ne0\). At \(k=2,z_{\rm core}=1\), necessarily \(m=8\) and \(\tau\) is the eighth active head label. The seven off-core head labels are precisely the simple roots of \(\Delta=\omega H_{\rm off}\), with \(\omega\ne0\) and \(H_{\rm off}\) their monic degree-seven hull. If \(G(\tau)=0\), the true \(\tau\)-block equation is \(u_s+S(\tau)w=0\), since \(\tau\ne1\). The two nonzero orthogonal axes \(u,w|_\tau\) force \(S(\tau)=0\), giving an eighth distinct zero of \(\Delta\), impossible. Thus \(G(\tau)\ne0\). The case \(\tau=1\) remains allowed at this step; a true terminal row at that clock is a separate row throughout the proof.

## 2. The two literal complementary amplitudes

On the nonterminal \(\tau\)-block divide the terminal relation by \(-G(\tau)\) and write \(1=a w+b u\). Put \(p=P(\tau)\). Then
\[
                  1-a p\ne0 \quad\text{since}\quad
                  G(\tau)(1-a p)=\Delta(\tau)\ne0 .
\]
There cannot be a nonterminal row of this block with \(u_i=0\): its unit equation would require \(1=a w_i\) and \(w_i\ne0\), and (1) with \(h_i=w_i\) would give \(w_i=p\).

On this block \(h=w+\gamma u\) and \(h^2=p h+\theta u\), \(\theta=\xi-\gamma p\). Rewrite the unit as \(1=a h+b' u\), \(b'=b-a\gamma\). If \(b'=0\), then \(a\ne0,\ h=1/a\) at the whole nonterminal block. As \(h,u\) are independent there (since \(w|_\tau\ne0\) and \(w\perp u\), with both zero at any true terminal), the square implies \(p=1/a\), a contradiction. Thus \(b'\ne0\) and the exact equation
\[
                   b' h^2=(b'p-a\theta)h+\theta
\tag{3}
\]
gives at most two actual values of \(h\); there are at least two since otherwise \(u=(1-a h)/b'\) is also constant, making \(h,u\) dependent. The local numerical trace on these two states is exactly \(\operatorname{span}(1,h)=\operatorname{span}(w,u)\). In particular **each state has \(u_i\ne0\)**. If \(\tau=1\), the literal terminal has \(u=w=0\) and is separated by \(e_s\).

At every different label the local trace is \(1,w\), with \(w\in\{0,P(c)\}\), or just a single actual value. Since \(B_\infty=\operatorname{Ann}U_r\) is clock-invariant and has those local generators, it is exactly the space of arrays constant on the resulting literal classes. Isolating each numerical block uses the clock spectral projector; at \(\tau=1\) the actual terminal is isolated by \(e_s\). Therefore the true class space has dimension 17. In particular vectors constant on the two \(\tau\) classes and zero elsewhere belong to \(B_\infty\), whether or not they are also true grades \(E_9,E_{10}\).

## 3. A genuine grade-nine product forces the literal flag equality

Let \(H_*=(x-\tau)H_{\rm off}\). The actual \(q\mathcal P_3\subset M_7^0\) annihilates the \(w\mathcal P_3\) part of \(F_6\), so the eight numerical \(qw\)-pools have moments zero through six. They are therefore \(\eta/H_*'(r)\). They cannot all vanish: the actual localized terminal \(q\)-read is
\[
             G(r)\,q_{\rm pool}(r)+S(r)\,(qw)_{\rm pool}(r)=0
\tag{4}
\]
at each clock (the core is killed and \(q_s=0\), also at \(\tau=1\)). If all \(qw\) pools vanished, the nonzero numerical \(q\) pools would be restricted to the seven roots of \(G\), contrary to the at-least-eleven requirement from the paid degree-nine scalar \(q\) moments. Thus \(\eta\ne0\), including \((qw)_{\rm pool}(\tau)\ne0\).

Denote the two actual \(\tau\) states by \(i=1,2\) and their reverse class sums by \(W_i\). The actual \(q u=0\) read is \(W_1u_1+W_2u_2=0\). Since the \(u_i\) are nonzero and the \(qw\) pool is nonzero, both \(W_i\) are nonzero. The true product \(hu\) has grade nine and is class-constant, and
\[
                 q(hu)=W_1u_1(h_1-h_2)\ne0 .
\tag{5}
\]
This is a signed two-state read, not a statement on the individual raw weights. In the \(k=2\) chart \(M_4\subset U_r+\mathbb Rq\). Every \(U_r\)-part kills the actual product by its already justified class membership, while \(M_4\) annihilates its true grade nine. Therefore no \(M_4\) row has nonzero \(q\)-part. \(\dim M_4=2=\dim U_r\) proves \(M_4=U_r\). In particular \(E_9=B_\infty\) **genuinely** on this residual, not merely as an assumed numeric equality.

For \(f_5=4\), \(u\in F_5\), so \(hu\) in fact has grade eight. Then \(q\in M_5\) would already annihilate it, immediately contradicting (5). At \(f_5=3\) one must not reuse this grade-eight payment. The next two sections finish that case using \(M_4=U_r\).

## 4. True ordinary classes and reverse residues

The actual \(bu\in U_r\): it belongs to \(M_6=U_r+q\mathcal P_2\), and local support and at least five raw \(q\)-labels kill its head part. Also \(bw\in U_r\). Indeed \(bw\in M_6\), and at least three nonzero numeric \(q\) pools are off the eight head labels. Summing \(bw=u_r+qB(c)\) there forces the quadratic \(B\) to vanish at those three distinct labels. The \(U_r\) parts have zero numerical sums, because they annihilate the scalar unit on each clock.

It follows that every off-\(\tau\) head class has zero ordinary class weight, since \(w=P(c)\ne0\) on it, and both nonterminal \(\tau\) classes have zero ordinary weight by the independence of the \(u,w\) traces. On the other classes the ordinary weight is supported on the eight fixed clean Lobatto clocks by the literal terminal identity. Scalar exactness gives the positive standard class masses \(\beta_r\), so all eight are actually present. The class count is seven off-core heads, two complementary classes, and eight clean classes, agreeing with the already justified dimension 17. There may be two duplicate pairs or one three-member class; no case imposes a sign on the individual weights.

For completeness the reverse clean class residue is
\[
                      W_{\rm clean}(r)=
                          -\frac{\eta\omega}{Q(r)G'(r)},\qquad G(r)=0 .
\tag{6}
\]
Indeed \(P,G\) are coprime: a shared root would be a root of \(\Delta\), hence an actual head clock off \(\tau\), where the nonzero amplitude is \(P(r)\). So \(Q=(x-\tau)P\) is nonzero at every root of \(G\). In the Cauchy transform \(\mathcal C(s)=\sum_\lambda q_{\rm pool}(\lambda)/(s-\lambda)\), all poles are among the roots of \(G H_*\) (the actual terminal is \(q\)-silent). Its numerator with that denominator has degree at most four by the moments through nine. Its value is \(-\eta S\) at every head clock outside the roots of \(G\), by (4). At a shared head/clean clock both sides vanish: the Cauchy transform has only simple poles and the terminal identity for its actual nonzero head forces \(S=0\). The eight head contacts fix the numerator, so
\[
                    \mathcal C=-\frac{\eta S}{G H_*}
                         =\frac{\eta}{P H_*}-\frac{\eta\omega}{QG}.
\]
At a shared clock, the first term is exactly its physical head-class residue, using the nonzero constant \(w=P\) there. Subtracting it yields (6); if there is no head the first term is regular. The clean literal terminal has \(W=0\), including when a different class shares numerical clock 1.

## 5. Verified transfer to the fixed quartic affine-tap obstruction

The actual contrast (2) is a genuine grade-four clean-only array with model \(Q\), and is nonzero on the seven \(G\)-root clean classes by (6). In particular there are six proper clean clocks. On every clean row the true \(F_7\) strip is zero, and \(F_8\) has the same single scalar leakage line \(H_8=L_6+L_7\); other contributions \(U_f,w\mathcal P_5\) vanish on clean. Thus §2 of the [fixed quartic affine-tap proof](../dirk14-m5-two-reverse-zero-forward-exclusion/README.md) applies word for word to (2): the two original proper clean diagonals refund using true grade-seven/eight commutators, the three smaller actual grade-seven primitive contacts are exact, and the two highest have the same \(H_8\) coefficient by their degree-six input difference. For each ordered pair of proper clean roots, five fixed homogeneous equations give the same projective quartic \(\widehat Q\) by the checked ranks. The synthetic row is only a rank witness; no terminal \(Q(1)\ne0\) premise is needed.

Use true reverse-last class sums with insertion at the last physical reverse representative. This remains lower triangular with either kind of signed duplicate. Since \(M_4=U_r\), actual reflected scalar primitive errors through degree three die after projection. The insertion correction is the single possible line \(\pi N U_r\subset W\mathcal P_1\): \(N d_{\rm ref}\in M_4=U_r\) kills one of the two directions. Its rank cannot be zero by the same actual first nonzero weighted proper base row applied to \(y,y^2\). The degree-four error and correction are also in \(W\mathcal P_1\). The first three actual nonzero reflected weighted clean clocks are distinct fixed proper roots, because the literal origin class is last in reverse-last order, and every dirty class has ordinary sum zero. Thus the hypotheses of the fixed affine-tap proof §3 hold with
\[
                 V_r=\widehat Q(1-r)G'(1-r)\beta_{1-r}.
\]
Its exact three-point affinity eliminates the sole free cubic tap. All 30 forward ordered pairs and 120 reverse ordered triples fail, with exact products \(29895,178144\) at the two split places. This applies the replay to its **same fixed** Lobatto operands, not to a newly reduced unknown clock. It removes \(M_4=U_r\), finishing the unsaturated nonlocal cubic and hence the entire stated nonlocal case.

## Replay and scope

~~~sh
python3 -B replay.py
lean -j1 NonlocalCubic.lean
sha256sum -c SHA256SUMS
~~~

The replay byte-pins and reruns the existing exact cheap-clean and affine-tap arithmetic at their tested split primes. The Lean module checks the cleared local two-state square, the residue expansion, and the nonzero signed product identity. Actual flag, chronology, and the use of the fixed arithmetic are the mathematical proof; no native theorem about the whole width-19 stage bound is claimed.
