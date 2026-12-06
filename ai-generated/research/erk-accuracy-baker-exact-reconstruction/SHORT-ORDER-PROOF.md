# A sufficient theorem using high stage extension order and backward rows

This is a general version of the reasoning used in the exact Curtis and Baker constructions. It applies to any RK tableau, not just explicit methods, over a commutative unital ring in which \(p!\) is a unit.

Let \(\mathbf c=A\mathbf1\), \(C=\operatorname{diag}(\mathbf c)\), and define the stage-extension defects and backward rows as in the [m-symmetry proof](../erk-accuracy-feagin-exact-reconstruction/SYMMETRY-PROOF.md):

\[
 \mathbf E_t\coloneqq A\boldsymbol{\Phi}_t(A)-\frac{\mathbf c^{\odot |t|}}{t!},
 \qquad
 \mathbf d_a^T\coloneqq \mathbf b^T\! C^a A-
       \frac{\mathbf b^T\!(I-C^{a+1})}{a+1}. \tag{1}
\]

Choose \(q\ge1\) with \(2(q+1)>p-1\), and assume:

1. Quadrature: \(\mathbf b^T\!\mathbf c^{\odot k}=1/(k+1)\) for \(0\le k\le p-1\).
2. At every index where \(b_i\ne0\), the corresponding component of \(\mathbf E_t\) is zero for all \(|t|\le q\).
3. For each \(a\) with \(0\le a\le p-q-2\), every nonzero component of \(\mathbf d_a\) is at an index with the same stage-extension property through \(q\), and
\[
 \mathbf d_a^T\!\mathbf c^{\odot k}=0\quad(0\le k\le p-a-2). \tag{2}
\]
4. For the same \(a\), verify the remaining contractions
\[
 \mathbf d_a^T\! C^k A\boldsymbol{\Phi}_u(A)=0
 \quad (|u|\ge q+1,\ k\ge0,\ k+|u|\le p-a-2). \tag{3}
\]

**Theorem.** These hypotheses imply every rooted-tree order condition through order \(p\).

**Proof.** For a tree with root children \(t_i\), expand
\(\boldsymbol{\Phi}_{[t_1,\ldots,t_\ell]}(A)=
\bigodot_i(\mathbf c^{\odot |t_i|}/t_i!+\mathbf E_{t_i})\).
The term with no defects gives the exact elementary weight by quadrature. At a nonzero output index, a nonzero defect must have order at least \(q+1\). Since the total child order is at most \(p-1\), no term with two defects can contribute. A single-defect elementary weight has the form \(\mathbf b^T C^a\mathbf E_t\), \(a+|t|\le p-1\). If \(|t|\le q\), it vanishes. Otherwise \(a\le p-q-2\).

For such \(a\), we claim \(\mathbf d_a^T\boldsymbol{\Phi}_t(A)=0\) whenever \(a+|t|\le p-1\). Expand \(\boldsymbol{\Phi}_t\) itself. On the support of \(\mathbf d_a\), all defects of order at most \(q\) vanish, and again at most one other defect can occur. The defect-free term is annihilated by (2). A single remaining defect gives \(\mathbf d_a^T C^k \mathbf E_u=0\): the first term in (1) vanishes by (3), its clock-power term by (2). This proves the claim.

The same induction on \(|t|\) as in the m-symmetry theorem now proves \(\mathbf b^T C^a\mathbf E_t=0\). The base \(t=\bullet\) is immediate. In the induction step, the elementary weights of \(t\) and of its rooted sum with \(a+1\) extensions of \(\bullet\) are determined by smaller root children. Their respective values are \(1/t!\) and \(|t|/((|t|+a+1)t!)\). Therefore
\[
 \mathbf b^T\! C^a A\boldsymbol{\Phi}_t(A)
 = \frac{\mathbf b^T\!(I-C^{a+1})\boldsymbol{\Phi}_t(A)}{a+1}
 = \frac{1}{(|t|+a+1)t!}
 = \frac{\mathbf b^T\!\mathbf c^{\odot(|t|+a)}}{t!}.
\]
All remaining elementary-weight terms vanish, as asserted. \(\square\)

For \(p=10,q=6\), the backward rows needed are \(a=0,1,2\). If furthermore \(\mathbf d_0=0\), only the contractions \(\mathbf d_1^T A\boldsymbol{\Phi}_u=0\) for \(|u|=7\) remain in (3). At \(a=2\) the admissible set is empty. Thus there are only 48 such extra identities, beyond quadrature, the stage-extension property through six, and backward row support/moments. The Baker certificate verifies these all exactly; the Curtis proof exploited equal-clock groups to establish the needed moments automatically. Neither construction needs an all-tree order-ten nonlinear solve.
