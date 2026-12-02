# Real DIRK14 width 19: exclusion of the invisible early affine pole

This excludes a **scoped** branch of the real, literal terminal-one C(2), full-\(E_{11}\) width-19 \(M_5\) chart with actual ranks
\[
 (\dim E_7,\dim E_8,\dim E_9,\dim E_{10},\dim E_{11})=(14,15,17,18,19).
\]
Use exactly the [older escaping invisible affine-pole geometry](../dirk14-m5-one-reverse-two-forward-invisible-pole/README.md): \(k=1,z=2\), nonzero pooled reverse head, \(d\in U_r\), \(f_5=4\), \(F_4\ne U_f\), affine grade-four factor \(L(x)=x-\tau\), and the corresponding eight clean, seven off-pole head, two pole complementary, and one \(h\)-mask literal classes. The branch closed here is that **at least one of the two exceptional pole classes precedes the fourth projected weighted nonzero class in reverse-last order**, as in the [reflected-contact packet](../dirk14-m5-invisible-class-reflected-contacts/README.md). This is not a statement about the late-pole cohort, the invariant quartic, or the unrestricted stage bound.

We keep distinct the forward clock \(x=c\), reflected clock \(y=1-c\), and actual versus class ordering. Write \(D=L_7'/56\), \(G=xD\), \(H_8=L_6+L_7\), where \(L_i(1)=1\) for the shifted Legendre polynomials. The support of each coordinate class is a set of physical rows, possibly including the one actual signed duplicate. The ordinary **class pools** are precisely the positive eight-node Lobatto quadrature weights \(\beta_r\) at the clean classes, zero elsewhere. No assertion about either individual ordinary weight at the duplicate is needed.

## 1. Only 720 projected orders are physically possible

For projected covectors, the reverse class representative is the **last physical reverse** row. Therefore the projected order reversed is the order of the **earliest physical forward** representatives. The clean class containing the literal physical forward origin is at clock \(x=0\), and its earliest physical forward representative is the original first row. Hence it is last in reverse-last order, even if it is the repeated class. Its reflected clock \(y=1\) is the seventh and last projected nonzero weighted class. The literal forward terminal is a singleton at \(y=0\) and is excluded from “nonzero weighted.”

Thus the first six projected nonzero weighted clocks are precisely the six roots of \(D(y)\), in some physical chronological order, and the previous \(2{,}520\) unrestricted first-five tuples narrow to \(720\) first-five tuples, with the sixth being the missing interior node. The forward \(x\)-clock of this sixth is denoted by \(\alpha\): it is the first interior clean class in earliest-forward order.

Recall the true order of the reflected quotient: with \(\pi\) summation on literal classes and \(E\) insertion at their last physical reverse representatives, \(N'=\pi N E\) is triangular in that class order, \(\beta=\pi b\) in reversed indexing, and \(W=\pi q\). The low projected defect and signed duplicate correction are exactly those of the [reflected-contact proof](../dirk14-m5-invisible-class-reflected-contacts/README.md), §§2–3. In particular the true division is by a single common nonzero factor in the clean residue
\[
 \frac{\beta_r}{W(r)L(1-r)}=\mathrm{const}\,V_r,
 \qquad V_r=P(1-r)G'(1-r)\beta_r,
 \quad r\in \{1\}\cup D^{-1}(0).
\]
Here \(W(r)\) means the **clean class** value, not the aggregate across possibly shared numeric labels. The same convention is used at any other class below. The factor \(L(1-r)\) is nonzero by \(\tau\notin G^{-1}(0)\).

## 2. Two actual reverse cutoffs

Let \(a,b\) be the first two projected nonzero weighted clocks, and \(A_j\) the first \(j\) such clocks. Use
\[
 F_j(y)=\prod_{r\in A_j}(y-r),\quad p_j=y F_j,\quad J f(y)=\int_0^y f.
\]
For \(j=3,4,5\), the **true** projected error of \(p_j\) is \(W\mathcal P_{j-1}\). The early exceptional class condition makes it zero at the corresponding \(W\)-live pole class: the anchored degree-one through degree-three exact-zero outputs there force all weighted nonzero donor taps zero by its actual at-most-three-node anchored Vandermonde. Consequently the projected error for \(p_j\) is \(W L(1-y)\) times a polynomial of degree at most \(j-2\). It uses the actual grades five, six and seven, respectively. No high numerical \(M_8\) equality is used.

At each of the first \(j\) weighted clean rows, the actual numeric primitive \(N'(\beta p_j)\) is zero, since the input is zero on the terminal and every weighted row seen by causality. Thus up to one common nonzero factor the error polynomial is the unique \(T_{j-2}\) of degree at most \(j-2\) interpolating the \(j\) fixed values
\[
          T_{j-2}(r)= V_r\,Jp_j(r)\qquad(r\in A_j).
\]
Its existence/codimension-one compatibility for each \(j=3,4,5\) is exactly the previous divided-difference condition. The further first-two condition is
\[
 a^3(a-2b)V_a+b^3(2a-b)V_b=0 .
\]
Together these four fixed linear rows determine \(P\) up to nonzero scale, as proved previously. We use their signed maximal minors as coefficients of the actual projective \(P\).

An off-pole head class has \(\beta=0\) but \(WL\ne0\). If it precedes the \((j+1)\)-st projected nonzero weighted row, its actual primitive \(N'(\beta p_j)\) also vanishes (again its own weight is zero, regardless of its clock, and all earlier weighted input entries are zero). Hence its reflected clock must be a real root of \(T_{j-2}\). In particular a head before the fourth weighted row would be simultaneously a root of \(T_1,T_2\); a head before the fifth would be simultaneously a root of \(T_2,T_3\). Over the \(720\) first-five orders, the exact degrees of these three polynomials are \(1,2,3\), respectively, and both consecutive resultants are nonzero. The replay verifies these exact real guards by the two fixed split-prime censuses described below.

It follows that **every one of the seven off-pole head classes is strictly after the fifth weighted clean class in reverse-last order**. Equivalently its earliest physical forward representative comes before the earliest physical forward representatives of the five latest interior clean classes. This assertion is about the true first occurrence of a head class in forward chronology, not about the later copy of a physical duplicate.

## 3. The forward grade-eight primitive cannot realize this cutoff

Let \(P\) be the actual projective quartic and \(v\) the true forward grade-four head \(Ah\) normalized as in the original escaping proof, so off the pole and off the \(h\)-mask it has exactly the values \(w\), and those equal \(P(x)\) on the actual off-pole heads. On the \(h\)-mask, subtract a genuine multiple of \(h\) so that \(P(c)-v-\gamma h\) is zero there (unnecessary if that mask has clock \(\tau\)). The true grade-five contrast
\[
       \Theta=(C-\tau)(P(c)-v-\gamma h)
\]
is then zero on every nonclean physical row and exactly \(Q(c)=(c-\tau)P(c)\) on the clean ones. This includes the true physical origin and terminal; their values need not be zero. There is no assertion that \(v=w\) on the exceptional complementary classes: the multiplier removes their entire clock. Both the genuinely occupied head hull \(H_{\rm off}\) and the forward identity \(G+SP=\omega H_{\rm off},\ \omega\ne0\), are those of the usual low affine pole.

The genuine grade-seven input \(\Xi=C(C-\alpha)\Theta\) is supported on at most the five latest interior clean classes and the literal terminal: the anchor clears the original origin class, and the second factor clears every physical member of \(\alpha\). Its true scalar model is \(x(x-\alpha)(x-\tau)P(x)\) of degree at most seven. From the established cutoff, \(\Xi\) is zero through the earliest forward representative of every off-pole head. It is also zero through the earliest representative of the clean class at \(\alpha\), by definition of that first interior clean. The physical lower-triangular \(A\) therefore produces actual zeros at all seven such head representatives and at that actual \(\alpha\) row. Even a signed copy elsewhere contributes nothing to these earlier physical reads: every physically nonzero input class has its first representative too late.

The actual \(Y=A\Xi\) belongs to \(E_8\) with scalar model \(I_1-\tau I_0\), where in forward variable \(x\) we write
\[
 I_0(x)=\int_0^x t(t-\alpha)P(t)\,dt,\qquad
 I_1(x)=\int_0^x t^2(t-\alpha)P(t)\,dt .
\]
Its difference from the scalar model is genuinely in \(F_8\). The actual \(E_8=\mathcal P_7(c)\oplus U_f\oplus w\mathcal P_4(c)\) band has a single scalar leakage line for pure \(F_8\), namely \(H_8\). Indeed all indicated core/head columns are genuinely pure through grade eight, the scalar correction vanishes at the literal origin, and the paid moments through degree five force it proportional to \(L_6+L_7\). Thus the actual scalar error adds \(\epsilon H_8(c)+u_Y+w U_4(c)\) with \(u_Y\in U_f,\ \deg U_4\le4\). On the clean class at \(\alpha\),
\[
       I_1(\alpha)-\tau I_0(\alpha)+\epsilon H_8(\alpha)=0 .
\]
The guard \(H_8(\alpha)\ne0\) is fixed by the split-prime check. At all seven off-pole heads the core value vanishes and \(w=P(c)\), so the degree-at-most-eight polynomial
\[
     I_1-\tau I_0+\epsilon H_8+P U_4
\]
has their full monic degree-seven hull as a divisor. Write it as \(H_{\rm off}\) times an affine polynomial (or zero). Form the two anchored fixed polynomials
\[
     K_j(x)=H_8(\alpha)I_j(x)-I_j(\alpha)H_8(x)\qquad(j=0,1).
\]
The true zero at \(\alpha\) removes \(\epsilon\) upon this multiplication. Using \(H_{\rm off}\equiv G/\omega\bmod P\), the divisibility requires
\[
     K_1-\tau K_0 \equiv G(\lambda+\mu x)\pmod P
\]
for some real \(\lambda,\mu\). This is a linear dependence of the remainders of \(K_1,K_0,G,xG\) in the four-dimensional space \(\mathbb R[x]/(P)\). It makes no assumption on the roots of the actual unknown hull, or even on the roots of \(P\). All four vectors are over the fixed algebraic field, since the earlier paid contacts already determine the projective \(P\) and \(\alpha\). The fourth determinant is nonzero on every one of the \(720\) cases as checked below. Contradiction.

## 4. Reproduction and scope of the exact arithmetic

The standalone `replay.py` enumerates the \(720\) first-five orders at each split prime. It constructs the four actual fixed contact rows, their five signed maximal minors, the three interpolated reverse cut polynomials, both consecutive Sylvester determinants, and the forward \(4\times4\) remainder determinant from §3. It tests all cofactor guards, the six leakage guards, exact interpolation degrees and the displayed products. The outputs in order \(T_1,T_2,T_3\) leading coefficients, consecutive Sylvester determinant products, and the forward determinant product are
\[
\begin{array}{c|rrrrrr}
202751&134949&78753&70437&5415&173286&151528\\
202987&40831&42437&126591&103200&79522&10900.
\end{array}
\]
The split primes preserve the distinct six roots of \(D\), the endpoint guards, all primitive denominators and all interpolation or \(P\)-remainder pivots. To infer the real statements, reduce through any prime of the splitting field above a listed split prime; each ordered real solution maps to a tuple of the six distinct reduced roots. No unknown stage coefficient, \(\tau\), sign, or head clock is reduced modulo a prime. The census only rejects the fixed rank/coprimality identities required by the real physical proof.

Run `python3 -B replay.py`, `lean -j1 AnchoredLeak.lean` and `sha256sum -c SHA256SUMS`. The portable Lean module checks the scalar elimination of the leak, not the chronological, band, or finite-census arguments as a whole. This exclusion does not cover a late invisible pole.
