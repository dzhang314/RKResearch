# The early pair of outer Gaussian nodes is impossible

**Theorem.** In the real nineteen-stage, fourteen-clock, neutral aligned late-surplus chart with head-length-one single-clock second adjoint and a minimal interior donor, **exactly one** Gaussian node occurs among the first four distinct nonzero clean clocks. Indeed the exceptional second clock cannot be Gaussian, and the [first-four alternative](../erk12-late-surplus-one-adjoint-solitary-offgauss-four-clean/README.md) permitted only one node or the two extremes. We exclude the latter on the original normalized stage prefix, without any choice of later fixed-stage chronology, quadratic-dirty clock, or second cubic value at the exceptional clock.

Use the [nine-stage prefix theorem](../erk12-late-surplus-one-adjoint-solitary-offgauss-outer-prefix/README.md). The six distinct nonfixed clean clocks in normalized units are \(1,2,a,c,w,b\), with the two extremes \(a,c=(5\mp\sqrt{15})/4\) in either order and the Gaussian midpoint \(b=5/4\) last. The two actual cubic values at 2 are \(1\) and \(u\ne1\). The only otherwise undetermined location and cubic value are \(w\) and \(v_w\). The scale \(s=2t/5\) belongs to the fixed number field; the donor \(t\) runs through all five interior Lobatto abscissae, including the midpoint.

## The original sixth-grade space determines the missing cubic value from its clock

Recall \(\boldsymbol\chi=\mathbf H+4\mathbf v/3,\ \mathbf H=LZ\mathbf v\). In terms of the normalized clock \(z\), put
\[
 P(z)=z^2(z-2)/4,\quad B(z)=(z-2)P(z),\quad
 J(z)=z^3(3z^2-15z+20)/48,\quad
 D_0(z)=-\tfrac54(z+z^2/5-26/15)+\tfrac43 .
\]
On \(1,a,c\), the values are \(v=P(z),\ \chi=J(z)+D_0(z)v\); this last formula also holds at \(w\). At 2 both classes have \(\chi=1/3\). At \(b\), \(v=25/256,\ \chi=-25/384\). At the origin and all dirty stages both values vanish. In particular the first dirty stage has \(\chi=0\) by strict triangularity, and its whole fibre is constant through grade six.

Every actual sixth-grade defect \(\mathbf Y\) constant across the two classes at 2 restricts on nonzero clean stages to the form
\[
                 Y(z)=(z-2)v_z Q(z)+\chi_z D(z),\qquad
                         \deg Q\le2,\quad\deg D\le1.                 \tag{1}
\]
Indeed the [original sixth-grade decomposition](../erk12-late-surplus-one-adjoint-solitary-fixed-rank/README.md) gives \(\mathbf d,\mathbf v\mathcal P_3(Z),\boldsymbol\chi\mathcal P_1(Z)\); the first vanishes on clean stages. On the two different cubic values at 2 the \(\boldsymbol\chi\)-term is equal, so the cubic multiplier vanishes there. The coefficients \(Q,D\) are uniquely determined by values on \(1,2,a,c,b\): the evaluation matrix with rows
\[
   \bigl((z-2)v_z,\ z(z-2)v_z,\ z^2(z-2)v_z,\ \chi_z,\ z\chi_z\bigr)
\]
is invertible in the fixed number field and at its specified good place, by exact elimination.

Take the [fixed polynomial defect](../erk12-late-surplus-one-adjoint-fifteen-clock-pole/README.md) \(\mathbf Y=F(\mathbf c)-\mathbf e_{19}\), with \(F(X)=X(132X^5-330X^4+300X^3-120X^2+20X-1)\); its values on our prefix are precisely \(F(sz)\). Solve (1) on the five known sites. It follows at \(w\) that
\[
 v_w=N(w)/G(w),\quad
 N(X)=F(sX)-J(X)D(X),\qquad G(X)=(X-2)Q(X)+D_0(X)D(X).              \tag{2}
\]
There is no exceptional zero denominator: after removing the exact common factor \(X-2\), the respective degrees five and two remain unchanged at the good place and the reductions are coprime. Since \(w\ne2\), the original equation forces \(G(w)\ne0\).

## Two extensions must obey the same five-coefficient interpolation

Use the genuine grade-at-most-six vectors
\[
              L\boldsymbol\chi+\mathbf v,\qquad
              LZ(Z-2I)\mathbf v-\tfrac23\mathbf v.                    \tag{3}
\]
They are indeed constant across the two cubic classes at 2. For a stage there with cubic value \(h\in\{1,u\}\), the original clean incoming coefficients at 1 and 2 total \(4(1+2h)/3\) and \((1-h)/3\) respectively. The values of the first input on those sites are \(-1/3,1/3\); the values of the second input are \(1/4,0\). After adding the indicated cubic multiples, (3) therefore takes values \(-1/3,1/3\), respectively, independently of \(h\).

Here is how to evaluate (3) on all other sites without fitting any tableau coefficient. For each input (respectively \(\chi\) and \(z(z-2)v\)), interpolate its values on \(0,1,2,a,c\) by the quartic \(S(X)=\sum_{j=1}^{4}s_j X^j\). For any row at normalized clock \(z\), the incoming sum of this polynomial on its clean predecessors is exactly
\[
 \int_0^z S(X)\,dX+
 \left(2s_1+\tfrac43s_2+(2-z)s_3\right)v_z+
 \tfrac45s_4\left(H_z-(z^2-2)v_z\right).                             \tag{4}
\]
This is just the four clean moment equations of the first-four proof. The inputs themselves vanish at dirty predecessors. Through the first occurrence of \(w\), (4) is already the incoming sum of the actual input: all earlier clean sites match \(S\). On the row at \(b\) the only mismatch is at \(w\), so add \(\lambda_w\bigl(\text{input}(w)-S(w)\bigr)\), where \(\lambda_w\) is that actual grouped incoming coefficient.

To find this coefficient, set \(\Delta=(w-2)v_w-B(w)\ne0\), the nonalignment required by the first-four proof. Formula (4) for \(B\), combined with \(L\mathbf v=(I-Z)\mathbf v\), gives
\[
 \lambda_w\Delta=\tfrac45\bigl(\chi_b-J(b)-D_0(b)v_b\bigr)
                    =-375/1024 .                                     \tag{5}
\]
This equation also proves that the coefficient itself is nonzero. Thus (2), (4), and (5) give the actual values of both vectors (3) as rational functions of the single candidate clock \(w\), valid for either orientation of the Gaussian extremes.

Apply (1) to each vector. Interpolate its values on \(1,2,a,c,b\) using the same invertible matrix, and evaluate at \(w\). Clearing only the already justified denominators yields two univariate degree-17 equations. In the common characteristic-zero splitting field each is divisible by
\[
           [X(X-1)(X-2)(X-a)(X-c)]^2(X-2)^2 .
\]
This product has degree twelve and none of its roots is admissible. For each of the five donors, both remaining quintics retain degree five and are coprime at the compatible place above \(10,000,019\). Their characteristic-zero resultant is therefore nonzero. There is no possible \(w\) and thus no original tableau in this two-outer subchart.

The verifier constructs the exact field polynomials, performs all collisions' divisions there, and checks every denominator and the degree-preserving reductions. Run the shared input verifier and then 'python3 check.py | diff -u check.expected.txt -' with SymPy and python-flint. This proof excludes no one-Gaussian prefix and does not change the unrestricted nineteen-to-twenty stage interval.
