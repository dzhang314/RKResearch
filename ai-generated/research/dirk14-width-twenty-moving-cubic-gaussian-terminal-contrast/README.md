# A Gaussian terminal contrast excludes both remaining moving-cubic cases

**Theorem.** There is no original real ordinary lower triangular width-twenty Runge–Kutta tableau of order at least fourteen with genuine ranks \((e_6,e_7,e_{11})=(13,14,20)\), one nonzero quadratic-defect value at its sole clock, and a genuinely moving cubic error \(Ag\). The previous moving-square proof leaves exactly two terminal-invisible cases; both are excluded by the same literal scalar contrast here. This is not a claim about every width-twenty order-fourteen tableau.

Use the [moving-square signature](../dirk14-width-twenty-single-value-moving-cubic-square-signature/README.md): the ordinary weighted coupling is zero, \(f_4=3\), and either \(z_f=1\) with the affine factor of \(Ag\) vanishing at one, or \(z_f=2\) with the extra true invariant line at clock one. Write \(g=Ac-c^{\odot2}/2=d\chi\), \(d=a^2/2\), where \(a=c_1\ne0\) and the original actual indicator \(\chi\) has individually zero ordinary weights. Let \(J\) denote the scalar primitive
\[
                            JP(x)\coloneqq\int_0^x P(t)\,dt.         \tag{1}
\]
Grades are rooted-tree sizes minus one. The actual unary extension of a stage vector of profile \(P\) has scalar profile \(JP\), with a genuine pure error in the next grade.

## 1. Each remaining case gives the same actual strict-zero input

The aim is to find a nonzero scalar profile \(P=(x-1)p(x)\), \(\deg p\le3\), carried by a genuine fourth-grade vector \(Z\) whose numerical values can be nonzero only on exterior rows with zero head \(w\) at Gaussian clocks, where all pure values through grade seven vanish. There are two cases.

* **Forward rank one.** The true \(H=Ag-a g\in F_3\) vanishes on \(\chi\). In the exterior the head equations are \(H=wR(c)\), \(H^2=wQ(c)\), \(L_7(c)=wS(c)\), with \(\deg R=1,\ R(1)=0,\ \deg Q\le4\). The literal physical weighted terminal is outside \(\chi\), has \(c_s=1\), so \(w_s S(1)=1\) and \(w_s\ne0\). Its \(H_s=0\) then implies \(Q(1)=0\). Define
  \[
         Z\coloneqq Q(c)-R(c)H-Q(a)\chi,\qquad
         P\coloneqq Q=(x-1)p .                                      \tag{2}
  \]
  The true \(R(c)H\) belongs to \(F_4\), so \(Z\in E_4\) has scalar profile \(P\). It vanishes on \(\chi\), and where \(w\ne0\) outside that mask one has \(Q=wR^2=R(c)H\) from the true square identity. At the remaining exterior rows \(Z=P(c)\). The polynomial \(Q\) cannot vanish identically: otherwise all nonzero exterior \(w\)'s would occur at the sole zero of \(R\), and the full physical support of \(w\) would use at most that label and the original mask clock. The genuine one-exit band requires at least seven effective labels.

* **Forward rank two.** Use the true cubic head \(w=Ag-a g\in F_3\), zero on \(\chi\), and the extra localized invariant \(\phi\) at numerical clock one from the signature. The true relations outside the mask are \(w^2=wQ(c)+\nu\phi\), \(L_7(c)=wS(c)+\gamma\phi\), with \(\deg Q\le3\). Define
  \[
          Z\coloneqq(C-I)\bigl[Q(c)-w-Q(a)\chi\bigr],\qquad
          P\coloneqq (x-1)Q=(x-1)p .                                \tag{3}
  \]
  This is a true \(E_4\) vector with scalar profile \(P\). It vanishes on the mask and at every raw row of clock one, independently of the raw weights and the value of \(\phi\) there. Away from these supports, \(w^2=wQ\), so it vanishes wherever \(w\ne0\), and otherwise has value \(P(c)\). Here \(Q=0\) identically would confine the support of the actual head to one numerical clock, contrary to the genuine six effective labels.

Thus both formulas have the stated exact support. At any exterior zero-head active row the extra pure line, if present, is zero (its clock is one, excluded by (3)), and so is the original mask value. All of \(F_7\) vanishes there by the real head band. Its clock is an actual Gaussian root of \(L_7\), since \(L_7=wS\) away from the two excluded pure supports.

There are **at least four distinct active numerical labels**. Indeed zero coupling gives \(bw\in U_r\) and the actual seven positive Gauss numerical ordinary weight pools. At every Gaussian root \(\rho\), the full true local \(bw\)-sum is zero because \(U_r\) is invariant and annihilates the constant vector. On the exterior at that root, the head has at most two possible values, zero and one specified nonzero value: from \(wR(\rho)^2=Q(\rho)\) for nonzero \(w\) in (2), using \(R(\rho)\ne0\), or from \(w=Q(\rho)\) for nonzero \(w\) in (3). Any actual nonzero-head group therefore has weight pool zero. The actual mask \(\chi\) has no individually weighted contribution; the other extra line in (3) is at one, not at a Gaussian root. Thus the full positive Gaussian weight at \(\rho\) is carried by actual exterior zero-head rows. Since \(p\) is nonzero of degree at most three, at least four of the seven Gaussian labels have \(P(\rho)\ne0\) and supply a genuine nonzero \(Z\)-row.

## 2. Two literal Gaussian receivers would force incompatible primitives

Let \(\xi\) be the clock of the first actual nonzero \(Z\)-row, and \(\zeta\) the clock of the first different active row. They are distinct genuine Gaussian roots in \((0,1)\), and the latter exists by §1. The actual commutator
\[
                            K_A\coloneqq CA-AC-A^2                  \tag{4}
\]
has zero scalar profile on any input, by \(xJ-Jx=J^2\). At the first active row \(K_AZ\in F_6\) is therefore zero by the earned pure-value vanishing there. The actual strict prefix of \(Z\) is zero, so the commutator's entry at this row is minus its literal diagonal squared times the nonzero input. The diagonal is zero. For the genuine inputs \(Z,CZ,C^2 Z\), the actual unary outputs at the same row are zero by that diagonal and the same strict prefix. Their pure errors have grades at most seven and vanish there. Hence
\[
                 JP(\xi)=J[xP](\xi)=J[x^2 P](\xi)=0.                \tag{5}
\]
If \(\deg p\le2\), (5) gives \(\int_0^\xi (x-1)p(x)^2\,dx=0\), impossible since \(\xi\in(0,1)\) and \(p\ne0\).

If \(p\) is cubic, normalize its nonzero leading coefficient to one. The three conditions (5) determine its lower three coefficients uniquely: the Gram form of \(1,x,x^2\) with weight \(1-x\) on \([0,\xi]\) is positive definite. The actual new input \((C-\xi I)Z\in E_5\) is zero on the full strict prefix of the \(\zeta\)-row, since every earlier nonzero \(Z\) has clock \(\xi\). Its pivot value is nonzero. Its true commutator is in \(F_7\), so the same actual reasoning refunds this row's diagonal. The unary reads of this input and its first clock mark are grades at most seven and have zero actual output and pure correction. Thus
\[
                  J[(x-\xi)P](\zeta)=J[x(x-\xi)P](\zeta)=0.          \tag{6}
\]
This uses actual chronology even when the same Gaussian root is interposed many times or the class at clock one is physically repeated.

## 3. The seven-node Gaussian certificate

For each first Gaussian root \(\xi\), the three equations (5) for the monic cubic have coefficient matrix
\[
       G_{ij}=J[(x-1)x^{i+j}](\xi),\qquad
       d_i=-J[(x-1)x^{i+3}](\xi),\qquad 0\le i,j\le2 .
\]
At each complete split prime \(643,673\), the exact replay verifies that all seven determinants of \(G\) are units. At **each** of the 42 ordered distinct pairs \((\xi,\zeta)\), both evaluations in (6), computed with the exact resulting coefficient vector, are nonzero in that reduction. The fast path solves the linear systems by row reduction; the direct path uses expansion of determinants and Cramer's rule at the other prime.

To pass from the residue fields to the real algebraic roots, localize \(\mathbb Z\) at the chosen prime and adjoin all seven roots. The leading coefficient of the Legendre polynomial is a unit, so each root is integral; reduce the full factorization at a prime above it. The reductions are the seven distinct checked roots. The integrals' denominators through seven and the Gram determinant are all units in this reduction, so the uniquely determined monic cubic also reduces to the one checked. A vanishing real evaluation would reduce to a forbidden zero. This excludes (6) and proves the theorem.

The result eliminates the moving cubic in this one-defect-value rank cell. The complementary invariant cubic and the other quadratic-defect values require their separately stated proofs. No unrestricted width-twenty bound is claimed.

## Replay

Both modes verify the complete Gaussian split, solve each exact three-dimensional Gram system and check both primitives at every distinct ordered pair. No numerical approximate tableau or unproved survivor assumption is used.
