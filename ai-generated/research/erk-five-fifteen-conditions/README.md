# Fifteen of the seventeen order conditions in five explicit stages

A rational one-parameter family satisfies every rooted-tree condition through order five except the tall tree and the tree with a leaf and a three-vertex tall tree joined to the root. Their failures are linked by the usual simplifying assumption \(D(1)\). The family does not give an ordinary fifth-order method, or prove that thirteen is the smallest possible size of an order-five obstruction.

## 1. Shared order-condition argument

Suppose an RK tableau has \(B(5)\) and \(D(1)\):

\[
 (j+1)\mathbf b^T\! C^j\mathbf1=1\quad(0\le j\le4),
 \qquad \mathbf b^T\! A=\mathbf b^T(I-C).
 \tag{1}
\]

Suppose its stage-order two and three defects are supported only on zero-output-weight stages:

\[
 b_i\bigl(2(A\mathbf c)_i-c_i^2\bigr)=
 b_i\bigl(3(A\mathbf c^{\odot2})_i-c_i^3\bigr)=0
 \quad(1\le i\le s).
 \tag{2}
\]

**Theorem.** Over every commutative ring, (1) and (2) imply fifteen of the seventeen denominator-cleared order conditions through order five. The exceptions are

\[
 120\mathbf b^T\! A^3\mathbf c=1,\qquad
 30\mathbf b^T\! C A^2\mathbf c=1.
 \tag{3}
\]

Their residuals satisfy

\[
 (120\mathbf b^T\! A^3\mathbf c-1)
 +4(30\mathbf b^T\! C A^2\mathbf c-1)=0.
 \tag{4}
\]

**Proof.** Define

\[
 \mathbf v\coloneqq A\mathbf c,\qquad
 \mathbf w\coloneqq A\mathbf c^{\odot2}.
 \tag{5}
\]

Multiplying (2) by any stage vector and summing, then using the five quadrature conditions, gives

\[
\begin{aligned}
6\mathbf b^T\!\mathbf v&=1,&
8\mathbf b^T\!C\mathbf v&=1,&
10\mathbf b^T\!C^2\mathbf v&=1,\\
20\mathbf b^T\!(\mathbf v^{\odot2})&=1,&
12\mathbf b^T\!\mathbf w&=1,&
15\mathbf b^T\!C\mathbf w&=1.
\end{aligned}\tag{6}
\]

For the fourth identity multiply the first defect in (2) by \(2v_i+c_i^2\), then use the fourth moment. The identity \(D(1)\) gives

\[
 \mathbf b^T\! A\mathbf f+\mathbf b^T\!C\mathbf f
 =\mathbf b^T\!\mathbf f.
 \tag{7}
\]

Apply (7) to \(\mathbf c^{\odot3},\mathbf v,C\mathbf v,\mathbf w\) in turn:

\[
 20\mathbf b^T\!A\mathbf c^{\odot3}=1,\quad
 24\mathbf b^T\!A\mathbf v=1,\quad
 40\mathbf b^T\!AC\mathbf v=1,\quad
 60\mathbf b^T\!A\mathbf w=1.
 \tag{8}
\]

Finally set \(\mathbf f=A\mathbf v\) in (7) and use the second identity in (8) to obtain (4). All computations use multiplication by integers, not division; no field, ordering, or explicitness is needed. \(\square\)

## 2. Rational family

Choose a rational parameter \(a\) and put

\[
 x\coloneqq\frac{2a}{3},\qquad
 z\coloneqq\frac{3/5-a}{1-2a}.
 \tag{9}
\]

Require that \(0,a,z,1\) be distinct, \(a\ne1/2\), and that the weight at 1 below be nonzero. Use the five abscissae \((0,x,a,z,1)^T\), and put \(b_2=0\). Choose the other four weights as the ordinary interpolatory quadrature weights at \(0,a,z,1\). The quadrature is exact through degree four: its monic node polynomial \(t(t-a)(t-z)(t-1)\) has integral zero on \([0,1]\) because

\[
 a+z-2az=\frac35.
 \tag{10}
\]

Thus \(B(5)\) holds.

Construct the strictly lower-triangular rows with the indicated row sums. The third stage has \(a_{32}=a^2/(2x)\), making both stage-order identities hold there since \(x=2a/3\). For stage four, solve

\[
 x a_{42}+a a_{43}=z^2/2,\qquad
 x^2a_{42}+a^2a_{43}=z^3/3.
 \tag{11}
\]

At stage five set

\[
 a_{52}\coloneqq-\frac{b_3a_{32}+b_4a_{42}}{b_5},
 \tag{12}
\]

then solve

\[
 \begin{aligned}
 a a_{53}+z a_{54}&=1/2-x a_{52},\\
 a^2a_{53}+z^2a_{54}&=1/3-x^2a_{52}.
 \end{aligned}\tag{13}
\]

All systems are nonsingular under the stated hypotheses. The first column is determined by the row sums. Conditions (2) hold because stage two is the only possible exception to stage order three and has output weight zero.

The choice (12) gives \((\mathbf b^T\! A)_2=0\). To verify \(D(1)\), compare the rows \(\mathbf b^T\! A\) and \(\mathbf b^T(I-C)\). Both vanish at coordinates two and five. Their evaluations on \(\mathbf c,\mathbf c^{\odot2}\) are \(1/6,1/12\), by quadrature and stage order. The two distinct nonzero abscissae \(a,z\) imply equality on coordinates three and four. Their evaluations on \(\mathbf1\) agree, so coordinate one agrees too.

From (11), \(a_{43}=z^2(z-a)/a^2\). From \(D(1)\) and its two moment identities, \(b_5a_{54}=(1-2a)/(12z(z-a))\). The sole path contributing to the tall weight gives

\[
 120\mathbf b^T\! A^3\mathbf c
 =120 b_5 a_{54}a_{43}a_{32}x
 =5(1-2a)z=3-5a.
 \tag{14}
\]

Equation (4) then gives

\[
 30\mathbf b^T\! C A^2\mathbf c=\frac{2+5a}{4}.
 \tag{15}
\]

Both residuals are nonzero since \(a=2/5\) would give \(z=1\), excluded above.

### A concrete rational example

For \(a=1/3\),

\[
 A=\begin{pmatrix}
 0&0&0&0&0\\
 2/9&0&0&0&0\\
 1/12&1/4&0&0&0\\
 88/125&-324/125&336/125&0&0\\
 -19/4&81/4&-114/7&25/14&0
 \end{pmatrix},\qquad
 \mathbf b^T=(5/48,0,27/56,125/336,1/24).
 \tag{16}
\]

The exceptional denominator-cleared weights are \(4/3\) and \(11/12\) respectively; all other fifteen equal one. There are no negative output weights. It is a genuine fourth-order method.

## 3. Formal status

The shared ring proof is in [PaidStageOrderThree.lean](../../lean/RKCert/ReviewedNative/PaidStageOrderThree.lean). It establishes ten nonquadrature identities and the coupled residual without division. [FiveStageFifteenOrder.lean](../../lean/RKCert/ReviewedNative/FiveStageFifteenOrder.lean) checks the literal rational example on every reviewed constructor presentation of every tree through order five, not just a hand-chosen list. The two exceptional shapes are identified by order five and tree factorial 120 or 30, respectively. The general rational family proof is written.

Any set of literal order conditions excluding both exceptional trees fails to prove the five-stage obstruction. This does not establish the global minimum cardinality of an obstructing set.

The integer numerator scales are 31,500 and 336. A second native check verifies all the integer identities, after multiplying the target by 12. Its transport theorem extends (16) to any nonzero commutative unital ring in which the scales are units (in particular, if \(7!\) is invertible), with the same two nonzero residuals. All nine audited declarations pass Lean 4.34.1, 4.36.0, and 4.37.1 with standard axioms only.

Run python3 -B replay.py for 55 exact rational parameter replays using the shared tree metadata and an independent literal-tree evaluator. The general parameter construction is not yet Lean-certified.
