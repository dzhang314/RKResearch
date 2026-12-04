# A Jacobi-amplitude seventeen-row inlet and its arbitrary-completion obstruction

A new strict seventeen-row ERK tableau has **second Beta exact on all 1,205 original rooted trees through size ten**. Its earlier first unit stage is physically present but has zero coefficient in both the constructed third- and second-Beta rows. This is a different real inlet from the prior two-exception construction. No real nineteen-stage order-twelve tableau can extend these fixed seventeen physical rows, even if the two new rows and every output weight are arbitrary. Neither assertion changes the unrestricted real stage interval.

## 1. Actual low-stage amplitude and the four exact equations

Use normalized rooted profiles \(F_t\), the actual primitives \(U_t=|t|AF_t\), and
\[
 \ell_m(f)\coloneqq\int_0^1\frac{(1-X)^m}{m!}f(X)\,dX .
\]
A row true for \(\ell_m\) through size \(k\) evaluates each actual \(F_t\) of size at most \(k\) to \(\ell_m(X^{|t|-1})\). Replacing one small child by leaves is an equality on pointwise honest stages, not a replacement of the rooted order conditions by scalar quadrature.

Use the six-row polynomial primitive from the [early live-e construction](../erk12-early-live-e-two-mode-inlet). In unscaled clocks the degree-five primitive modes are \(L(T)\varepsilon_t+K(T,w)\eta_t\), with
\[
 L(T)\coloneqq \frac{T^3(3T^2-15T+20)}{48},\qquad
 K(T,w)\coloneqq T^2(T-2)^2(T-w).
\]
The tape is pointwise honest through child size four. Stage 7 at \(2h\) and stage 8 at \(wh\) make \(K=0\). On stage 9 at \(r\) use the derivative correction from stage 8; this cancels \(K\) and leaves \(J(T)\coloneqq L(T)-5K(T,w)/16\), since \(L'(w)/K'(w,w)=5/16\). The derivative corrections from stages 8 and 9 on stage 10 are independently usable; solve their actual two by two system to prescribe its \(L\)-mode amplitude while keeping the other mode zero.

Define
\[
 \begin{split}
 G_0(X)&\coloneqq495X^5-825X^4+450X^3-90X^2+5X,\\
 G(X)&\coloneqq G_0(X)/(3G_0(2h)),\\
 P_5(X)&\coloneqq X(X-2h)(X-wh)(X-r)(X-a).
 \end{split}
\]
Exact integration gives \(\ell_j G_0=0\) for \(j=3,4,5,6\) and \(\ell_2G_0=1/336\). The four equations in \((h,w,r,a)\) are
\[
  G_0(wh)/3=G_0(2h)L(w),\qquad
  G_0(r)/3=G_0(2h)J(r/h),\qquad
  \ell_4 P_5=\ell_5 P_5=0.
\]
The replay certifies a real solution in a rational radius-\(10^{-32}\) box. The preconditioned displacement is less than \(4.96\cdot10^{-6}\) of the radius, and the contraction norm is less than \(7.19\cdot10^{-27}\). All divisions, the old five clock distinctions, the derivative control matrix, and later physical pivots are separated from zero. The head has \(h\simeq .2195104672784\), \(w\simeq1.8247021725942\), \(r\simeq .6055362509621\), \(a\simeq.1163427081994\). Stages 1 and 7–10 now have the actual \(G(c_i)\) mode. The old coefficients for \(\ell_4,\ell_5\), written \(r_4,r_5\), are scalar degree-five cardinals on these five sites. They pay all actual profiles through six: \(G\) has degree five, its \(\ell_4,\ell_5\) moments vanish, and the only nonscalar term at size six is the single primitive amplitude for a child of size five.

## 2. Two parallel shifted references

On the same five clocks plus 1 take the scalar cardinals \(r_3,r_6\) for \(\ell_3,\ell_6\). Scalar \(\ell_3\) is exact through degree six because
\(\ell_3((X-1)P_5)=-4\ell_4(P_5)=0\). Append the eleventh primal row by solving the literal adjoint \(r_3 A_{11}=r_4\) with a nonzero new mass in \(r_3\). In other words, the new row equals \((r_4-r_{3,\mathrm{old}}A_{10})/r_{3,11}\). The scalar moment of degree one gives clock 1. Subtracting the old contributions in this identity gives the new vertex's honest lower primitives through child size four, and its prescribed \(G(1)\) amplitude for child size five. Thus \(r_3\) pays the grade-seven nonunaries by the linear \(G\) and \(XG\) marks, and unaries by its adjoint. On this same eleven-row tableau \(r_6\) is true through six by scalar degree five and \(\ell_6G=0\).

At clock \(c_{12}=31/50\) use the nonunit leaf transfer
\[
 q_5(C-c_{12}I)=(1-c_{12})r_5-6r_6,\qquad q_5A_{12}=r_6 .
\]
The first identity fixes the old entries, its scalar mass fixes the new entry, and the second identity fixes the new strict primal row. Both old references are true through six; this pays \(q_5\) through seven. At stage 13 split the old \(e=2h\) mass of \(r_4\) equally between the existing stage 7 and a new stage at \(e\). Give the split weight \(r'_4\) literal adjoint \(r_5\), as in the earlier live-e construction. The new primitive is identical to the old e primitive through child size five. The old \(\ell_4\) scalar rule is exact through degree six, since \(\ell_4(XP_5)=\ell_4 P_5-5\ell_5 P_5=0\), and therefore its nonunaries through seven remain exact after the split. At \(c_{14}=83/100\), combine the two true grade-seven rows:
\[
 q_4(C-c_{14}I)=(1-c_{14})r'_4-5q_5,\qquad q_4A_{14}=q_5 .
\]
This pays \(q_4\) through eight. All completed rows here preserve the honest lower primitives and the common \(G\) amplitude. The transfer argument is direct: for nonunaries through size nine, at least one child has size at most four. Replace that child by leaves, remove one leaf, and use the displayed left identity plus induction on size. The right identity pays every unary. For each newly appended row, its pointwise lower honesty follows by comparing the integrated adjoint with its old honest scalar contributions; there is no imposed pointwise model at inactive rough rows.

## 3. A two-row extension which switches off the old unit weight

Extend by clocks \(x,y\), choosing \(x=47/100\). Form the actual old weighted row
\[
 s_2\coloneqq (1-x)(1-y)r_3-4(2-x-y)q_4+20q_5 .
\]
It represents \(\ell_3((X-x)(X-y)f)\) on every original profile through size seven. Solve \(s_{2,11}=0\) linearly for \(y\), with nonzero coefficient:
\[
 1-y=\frac{4(1-x)q_{4,11}-20q_{5,11}}
               {(1-x)r_{3,11}-4q_{4,11}}.
\]
The resulting \(y\simeq1.92843683\) is distinct from both \(x\) and every earlier clock. The eventual third-Beta old weights are \(s_{2,i}/[(c_i-x)(c_i-y)]\), with the old unit coefficient exactly zero. Determine their two remaining masses at \(x,y\) from scalar degrees zero and one. Polynomial division by \((X-x)(X-y)\) proves scalar exactness through degree eight. Denote this physical row by \(q_3\), and set \(s_1=q_3(C-yI)\) on the first fifteen rows. Its integrated target is \((1-y)\ell_4-4\ell_5\), with available literal row \((1-y)q_4-4q_5\) through size seven.

Set the fifteenth row to solve \(s_1A_{15}=(1-y)q_4-4q_5\), and the sixteenth to solve \(q_3 A_{16}=q_4\). Both are strict solves with nonzero new mass. The physical leaf identities \(s_1(C-xI)=s_2\) and \(q_3(C-yI)=s_1\), with the above actual adjoints, give the two successive grades eight and nine, using the same small-child argument. Both new stages have amplitude \(G\). The denominators in every displayed row solve are separated from zero in the real enclosure.

For the seventeenth stage set \(q_{2,i}=3q_{3,i}/(1-c_i)\) at the old nonunit clocks and set \(q_{2,11}=0\) at the old unit. Add the new mass to reach \(\ell_2(1)\) and solve the primal row with \(q_2A_{17}=q_3\). The new mass is about \(-.000307466447\). This row really has clock 1 and literally satisfies \(q_2(I-C)=3q_3\), even with the earlier physical unit present. This gives all second-Beta conditions through ten; any nonunary at size ten still has a child of size at most four. The replay checks all 1,205 original profiles by normalized and independently unscaled recursions. These outward checks illustrate the exact transfers; the transfer identities, not small numerical residuals, establish the theorem.

## 4. Why this seventeen-row head cannot be completed

Suppose the fixed head extends to a strict nineteen-stage order-twelve tableau. Its row \(b^\top A\) is true for \(\ell_1\) through eleven and has support among the first eighteen stages. At the old five rough rows use the actual three-chain primitive discrepancy \(\mathbf D=6A^2\mathbf c-\mathbf c^{\odot3}\). Its four rough labels, all different from 1, are \(2h/3,h,2h,wh\); the twin values at \(2h\) are \(4h^3,-8h^3\), and the other old active discrepancies are zero. As in the [fixed-prefix support exclusion](../erk12-two-exception-unrestricted-prefix16-veto), the rooted linear and squared \(\mathbf D\) marks imply that an old rough weight can be nonzero only at the new eighteenth clock \(d\). This uses Vandermonde separation and the nonzero twin determinant, not positivity of the weights. There is no restriction on the new primal row.

For one fixed size-five child with nonzero original \(\varepsilon_t\), its actual discrepancy divided by \(\varepsilon_t\) equals \(G(c_i)\) on every old active stage except the newest unit stage. The old active stage 11 at 1 has exactly \(G(1)\); only stage 17 can deviate since its integrated Beta row changes to \(\ell_2\). The prior transfer proof and direct original-tree guards show this. At any new or old rough stage the same quotient definition is still meaningful, with no assumed value. Thus the correction from \(G\), weighted by \(b^\top A\), is a signed collection supported on labels in \(\{1,d\}\).

The rooted linear \(\mathbf H\) marks and scalar moments require
\(\ell_1(Gp)\) plus this signed correction to vanish for every polynomial \(p\) of degree at most five. Indeed \(Gp\) has degree at most ten, and the marked root with the selected size-five child and \(j\) leaves has size \(6+j\le11\). But for all such \(p\),
\[
  \ell_1(Gp)=\ell_1(G)p(1)+\ell_1((X-1)G)p'(1)
\]
because the remaining term has a factor \((X-1)^2\) times a polynomial of degree at most three and is annihilated by the \(\ell_3,\ldots,\ell_6\) orthogonality. Its derivative coefficient is \(-2\ell_2G\ne0\). Choose \(p=(X-1)(X-d)\) when \(d\ne1\), and \(p=X-1\) when \(d=1\). The correction vanishes at every possible label, while \(p'(1)\ne0\), a contradiction.

More generally, for this same Jacobi \(G\), a defect correction supported on **at most five distinct labels in a set containing 1** cannot buy the grade-eleven linear marks: use the product over those labels. The obstruction is on this polynomial-amplitude construction, not on unrestricted tableaux.

## Replay

Use Python 3 and python-flint and set RK_RESEARCH_DIR to the research directory. The parent code is hash-pinned. Run the exact-root and original-profile guards as follows:

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log
