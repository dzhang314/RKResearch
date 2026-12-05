# A fourteen-clock minimal donor cannot have the doubled clean clock among its Gaussian recipients

**Theorem.** Consider a real nineteen-stage ERK tableau of order twelve in the neutral, aligned late-surplus, full-spread chart with a single adjoint escape of head length one, a single-clock second adjoint, fourteen distinct abscissae and an interior compensated donor with three nonzero recipient pools. The second distinct nonzero clean clock \(e=2s\) is **neither a fixed clock nor one of this donor's Gaussian nodes**. Thus the [off-Gaussian alternative](../erk12-late-surplus-one-adjoint-solitary-fixed-rank/README.md) is necessary: all three Gaussian nodes carry nonzero cubic-defect transfers, and so does \(e\), where two different cubic classes participate with opposing scalar transfer. The result does not exclude that remaining alternative or change the unrestricted real 19–20 bound.

Only the Gaussian exclusion is new. Suppose \(e\) is Gaussian. Write normalized clocks \(z=c/s\), normalized tableau \(L=A/s\), normalized cubic defect \(\mathbf v=A\mathbf d/(fs^2)\) with \(f=c_2\), and fifth-grade defect \(\mathbf H=LZ\mathbf v\), where \(Z=C/s\). The [four-active theorem](../erk12-late-surplus-one-adjoint-solitary-gauss-four-actives/README.md) gives the first four distinct nonzero clean clock labels \(1,2,x,y\), in physical order. The cubic at the first and third is \(-1/4\) and \(v_x=x^2(x-2)/4\). On the fibre 2 it has exactly two values: 1 first, then 0 at a stage with grouped Simpson quadrature before \(x\). On every other fibre the relevant stage features are constant. Crucially, the same theorem proves
\[
                            v_y\ne y^2(y-2)/4.                         \tag{1}
\]
We will show that the **original scalar quartic stage equation** forces equality. No post-\(y\) tableau coefficient or ordering is needed for this last step.

For a clean row \(j\) of clock \(z\), let \(t_a\) be the sum of its coefficients in \(L\) on earlier **clean** stages at clock \(a\). Put \(\theta=f/s\ne0\). Its incoming sum on dirty stages is \(-2v_j/\theta\), all at clock \(\theta\). Removing these scalar contributions from the [first three true scalar moment identities](../erk12-late-surplus-one-adjoint-two-gauss-exclusion/README.md#a-repeated-forward-clock-must-change-its-cubic-defect) gives
\[
 \sum t_a a=z^2/2+2v_j,\qquad
 \sum t_a a^2=z^3/3+4v_j/3,\qquad
 \sum t_a a^3=z^4/4+(2-z)v_j.                                       \tag{2}
\]
These formulas do not set the incoming dirty weight to zero. The factors of \(\theta\) cancel after its actual contribution has been removed.

The clean scalar quartic discrepancy satisfies, on every clean row,
\[
 K_j\coloneqq\sum t_a a^4-z^5/5=(4/5)H_j+v_j P(z),                  \tag{3}
\]
with a single polynomial \(P\) of degree at most two. Indeed the full scalar quartic discrepancy belongs to \(F_5=\mathbb R\mathbf d+\mathbf v\mathcal P_2(Z)+\mathbb R\mathbf H\). Removing the dirty contribution adds \(2\theta^3 v_j\), still within the same space. The coefficient of \(\mathbf H\) is \(4/5\): on the zero-cubic Simpson stage \(K=4/15\) and \(H=1/3\), with \(d=v=0\). The identity \(L\mathbf v=(I-Z)\mathbf v\) also gives
\[
         H_j=2(1-z)v_j+\sum_{a\ne2}t_a(a-2)v_a .                    \tag{4}
\]
Multiplying by \(a-2\) removes any ambiguity about the two earlier cubic classes on the exceptional label. Dirty stages have zero cubic value.

At the first clean row of clock 1, \(K=-1/5,\ H=0,\ v=-1/4\), whence \(P(1)=4/5\). At the first row of clock 2 with \(v=1\), the only earlier nonzero clean clock is 1 with grouped coefficient 4 (apply \(L\mathbf v\)). Hence \(K=4-32/5=-12/5,\ H=-1\), and \(P(2)=-8/5\). At the first \(x\)-row, the first two equations of (2) determine the grouped weights on 1 and 2. Equations (3) and (4) then give
\[
 H_x=-x^2(x-1)(6x-13)/12,\qquad
 K_x=-x^2(3x^3-25x+25)/15,\qquad P(x)=-4(x^2-2)/5 .
\]
Here \(v_x\ne0\), and \(x\ne 1,2\). Thus the uniquely interpolated polynomial is \(P(z)=-4(z^2-2)/5\).

Now take the first \(y\)-row. With \(v=v_y\), solve (2) for its three grouped weights on \(1,2,x\). The coefficient determinant is the product of the three nonzero nodes and their Vandermonde determinant, hence invertible. From these weights compute \(K_y\) and \(H_y\) by their definitions and (4). Direct substitution, verified identically over \(\mathbb Q(x,y,v)\), gives
\[
        K_y-(4/5)H_y-vP(y)
                 =(x-y)(y-2)(y^3-2y^2-4v)/5.                         \tag{5}
\]
The left side is zero by the actual quartic equation (3). The labels \(x,y,2\) are distinct. Thus \(v_y=y^2(y-2)/4\), contradicting (1) and excluding the whole Gaussian-exception chart.

Run the pinned shared verifier and `python3 check.py | diff -u check.expected.txt -` with SymPy. The last exclusion consists of universal rational identities, not a new numerical scan or a new Lean theorem.
