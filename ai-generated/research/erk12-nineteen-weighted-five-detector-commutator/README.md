# The literal five-detector weighted commutator exit

**Result.** Let an original real strict nineteen-stage ERK
tableau have ordinary order twelve. Write
\(C=\operatorname{diag}(A\mathbf1)\), \(Y=I-C\), and
\(E_g\) for the actual numerical rooted profile space
through grade \(g\) (rooted size minus one).
The following hypotheses are inconsistent:

* \(Y_{19}=0\), \(e_{19}\in E_6\), \(\dim E_8\le17\).
* An original clock-invariant rank-two row space \(K\)
  and a row \(s_0\) give the exact flags
  \(\operatorname{Ann}(E_7)=K+s_0P_1(Y)\) and
  \(\operatorname{Ann}(E_6)=K+s_0P_2(Y)\).
  Evaluation of \(K\) at original \((j,18)\), for
  some \(j\in\{15,16,17\}\), is an isomorphism;
  \(s_0\) is zero on those two omitted positions.
* The five latest retained nonterminal positions
  have five distinct numerical clocks and nonzero
  \(s_0\)-reads. The retained score \(\bar b\)
  (subtract the unique \(K\)-row matching \(b\)
  at \(j,18\)) has nonzero \(Y\)-marked
  score at the latest retained nonterminal.

Here \(P_i\) is the degree-at-most-\(i\) polynomial space,
and retained order is the original order with \(j,18\)
omitted. The proof does not require a primal marker,
invariant eighth space, nonzero second marked score,
or ordinary order of any shorter tableau.

## 1. Original numerical cuts and signed weighted decoder

Write \(u,v\) for the two latest retained reflected
clocks, with \(u\) physically latest and \(u\ne0\).
The four tail coefficients at 15--18 are an
isomorphism on the actual \(\operatorname{Ann}(E_7)\):
the two omission reads determine the \(K\)-part;
the two retained reads fix the affine part.
The same computation on the quadratic room gives
\[
 \operatorname{Ann}(E_6|_{1:14})=\mathbb R q_*,
 \qquad q_*=s_0(Y-uI)(Y-vI),\qquad (q_*)_{14}\ne0 .
\]
Both rows have zero terminal component since
\(e_{19}\in E_6\), and the last nonzero invariant
coefficient is certified at the third distinct detector.
Consequently \(E_7|_{1:14}\) and \(E_6|_{1:13}\)
are onto their respective literal coordinate rooms.

Let \(y=Y/u\). For \(\rho\in yP_3\), subtract from
\(b\rho(y)\) the unique \(\operatorname{Ann}(E_7)\)-row
canceling the original 15--18 reads. The terminal
read is already zero. The resulting supported
first14 row is the unique truly weighted order-eight
output \(\lambda_\rho\) of this density because
\(4+7\le11\) and the grade-seven projection is full.
Right advance by \(A/u\) pays the reflected primitive
density \(J\rho\) through grade six by Fubini;
indeed \(u^{-1}\int_z^1\rho((1-X)/u)dX
=(J\rho)((1-z)/u)\), also for signed \(u\).
It agrees at that grade with the right mark by \(y\)
of \(\lambda_{J\rho/y}\). Their difference is the
unique \(q_*\) multiple determined by the zero
literal advance at column14.

In normalized reflected clocks \(1,t,P,Q,X_0\) for the
late five, the last three named clocks are the actual
14,13,12. Divide the folded ratio \(\bar b_i/(s_0)_i\)
by its latest nonzero value, giving \(f_1=1,f_t=\psi\).
For a monomial \(y^m\), its normalized decoder read is
\(T_z(y^m)=f_z z^m-p_m(z)\), where \(p_m\) is the
affine interpolation of \(1,\psi t^m\) at \(1,t\).
This follows first by the clock-invariant \(K\)
correction (the normalization is the same at all
sites), and then by the unique affine correction.
The preceding genuine primitive for \(m=1,2,3,4\) is
\[
 zT_z(y^m)=\frac{P(z-1)(z-t)}{(P-1)(P-t)},T_P(y^m)
 +(m+1)\sum_{k>i}
   \frac{(s_0)_k(A/u)_{ki}}{(s_0)_i}T_{y_k}(y^m).
                                                        \tag{1}
\]
Use the literal column \(i\) at clock \(z\). Within
decoder support the sum for column13 can use only
14, and for column12 only 13,14. In particular
there is no unproved primitive transport to the
retained strict comparison.

Four earlier scalar sublemmas now apply by their
actual numeric hypotheses (1), which have just
been derived in this more general situation:

1. [Unit exclusion at physical14, §§2–3](../erk12-nineteen-two-head-linear-weighted-eight-prefix-unit/README.md#2-a-putative-literal-unit-at-14):
   under \(P=0\), its exact four-monomial Cramer
   system at 13 and augmented determinant at 12
   are precisely (1) with zero correction. It
   requires only the distinct clocks and latest
   nonzero ratio; \(t\ne0\) follows within that case.
2. [Third folded score](../erk12-nineteen-two-head-linear-weighted-eight-third-score/README.md):
   if \(P\ne0,f_P=0\), its column-13 symbolic changes
   rescale the formal coefficients of (1) to the
   earlier calibrated system, without moving an
   actual clock. Its column-12 augmented test
   includes the unit alternative, and gives \(f_P\ne0\).
3. [One-source veto](../erk12-nineteen-two-head-linear-weighted-eight-one-source-veto/README.md):
   consecutive zero 14-reads would create an
   exact strict nonzero advance at a latest nonunit.
   Its Vandermonde and cross-polynomial arguments
   therefore give \(Q\ne0\) and both original
   \(A_{14,13},A_{13,12}\ne0\), without assuming
   \(X_0\ne0\) or nonzero second marked weight.
4. [Twelfth unit and double-zero veto](../erk12-nineteen-two-head-linear-weighted-eight-twelfth-unit/README.md):
   the exact gap-three calculation in (1) excludes
   \(X_0=0\), then the distinct-clock root count
   excludes any two zero monomial 14-reads.

Their older chart hypotheses were used to earn
the rank cuts, nonzero ratio and equations that
are now established independently. These four
scalar proofs use no actual eighth rank assumption.

## 2. Weighted-nine and the actual adjacent coefficient

Take the full rows \(b\rho(y)+a\) for \(\rho\in yP_2\)
and \(a\in\operatorname{Ann}(E_8)\).
They satisfy the true weighted grade-eight tests,
since \(3+8\le11\), and already kill 19.
At least five parameters are available to kill
the four original coordinates 15--18.
A nonzero solution has nonzero density because
\(\operatorname{Ann}(E_8)\subseteq\operatorname{Ann}(E_7)\)
and the latter tail read is injective.
Its supported row \(\lambda\ne0\): testing the
genuine scalar starred combination \(\rho((1-c)/u)\)
gives the strictly positive scalar integral of its
square on \([0,1]\); this uses no sign of any score.

If \(\lambda\) ended by physical12, then the unique
weighted-eight decoders \(\lambda,\lambda y,\lambda A/u\)
of \(\rho,y\rho,J\rho\) would all vanish at 13 and 14.
A one-term \(\rho\) would force two separate monomial
14-zeros from \(\rho,y\rho\). For two terms,
the different reciprocal factors in \(J\rho\)
and \(y\rho\) give an invertible two-by-two system
forcing two zeros. Hence all three terms must be
nonzero, and \(\rho,y\rho,J\rho\) are independent
(by lowest degree for the first, different reciprocal
factors for the other two). The detector functionals
\(T_P,T_Q\) both kill their three-dimensional span
in dimension four, so \(T_Q\) is proportional to
\(T_P\ne0\). This contradicts (1) at 13 on two
distinct nonzero monomial reads: the ratio varies
affinely with \(m+1\), with nonzero slope from
\(A_{14,13}\). The literal last read is therefore
\(m_*=13\) or 14.

The true cost-two operator \(R=A^2+AC-CA\) sends
\(E_6\) into actual pure \(F_8\): for any rooted
model \(p(X)\), the two extensions and the two
mark/extension orders have signed scalar combination
\(I^2p+I(Xp)-XI p=0\), since for the forward primitive
\(I\), \(I^2p(X)=\int_0^X(X-t)p(t)dt\).
Thus the weighted-nine row \(\lambda R\) annihilates
the original \(E_6\) and is supported through
\(m_*-1\le13\) by strictness. The full grade-six
coordinate cut implies \(\lambda R=0\). But its
actual column \(m_*-1\) has the nonzero read
\(\lambda_{m_*}A_{m_*,m_*-1}(c_{m_*-1}-c_{m_*})\),
with the adjacent edge and distinct clock both earned.
This is the contradiction.

Run `python -B replay.py` for the four existing
exact scalar replays and the strict adjacent receipt.
The original-rank transfer is written, not native Lean.
