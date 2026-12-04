# What can be changed in the repeated six-row Lobatto inlet?

The [real order-twelve construction](../dirk14-reverse-matched-fourteen-real-sites/README.md) starts with a repeated interior Lobatto stage and a measured endpoint. It is tempting either to put a nonzero coefficient on the measured row’s diagonal or to tune the split between the two interior copies. The first change is impossible in the class below. The second is a change of coordinates, except at the boundary where a discrepancy loses a support point.

## A double, not a simple, obstruction on the sixth diagonal

Normalize the inlet’s nonzero time scale to one. Let \(A\) be lower triangular on its first six rows, \(\mathbf c=A\mathbf1,\ A\mathbf c=\mathbf c^{\odot2}/2,\ c_1=0,\ c_5=c_6=1\). Write \(\boldsymbol\beta^\top\) for row six. Assume \((A,\boldsymbol\beta)\) has ordinary order at least six and
\[
 \mathbf h\coloneqq A\mathbf c^{\odot2}-\mathbf c^{\odot3}/3,\qquad
 \mathbf f\coloneqq A\mathbf h,\qquad
 h_2\ne0,\quad \operatorname{supp}\mathbf h\subseteq\{2,4\}.
 \tag{1}
\]
These are inlet assumptions, not properties of arbitrary DIRK methods. A measured cell with a nonzero diagonal is allowed at the outset.

We first identify the four scalar quadrature sites. If \(h_4\ne0\), the two zero elementary-weight combinations \(\boldsymbol\beta^\top\mathbf h\) and \(\boldsymbol\beta^\top C\mathbf h\) force \(c_2=c_4\) unless both corresponding weights vanish. With both zero the effective scalar support is contained in \(0,c_3,1\), impossible because \(x(1-x)(x-c_3)^2\) vanishes there but has positive integral. If \(h_4=0\), the same conclusion about coincidence requires an explicit **repeated-clock assumption** \(c_2=c_4\); the two moments alone then only imply \(\beta_2=0\). We impose that assumption in the single-support case. Write \(u=c_2=c_4,\ v=c_3\). No further collision is possible by the same scalar argument. Orthogonality of \(x(x-1)(x-u)(x-v)\) to \(1,x\) gives \(u+v=1,\ uv=1/5\). The quadrature weights at \(0,u,v,1\) are \(e,w,w,e\), respectively, where \(e=1/12,\ w=5/12\). Thus
\[
 \boldsymbol\beta^\top=(e,l,w,w-l,d,e-d).
 \tag{2}
\]
The parameter \(l=w\) is excluded by \(\boldsymbol\beta^\top\mathbf h=0\) and \(h_2\ne0\).

The goal is to determine \(d\), since \(e-d=a_{66}\). The first three rows are now fixed: row two integrates \(1,x\) to \(u\), and row three integrates \(1,x,x^2\) to \(v\). In particular \(h_2=u^3/6\), and if \(u=(5-\epsilon\sqrt5)/10\) then \(f_3=(1+\epsilon\sqrt5)/1800\), nonzero for both signs. Also \(h_4=-lh_2/(w-l)\) and \(f_6=\boldsymbol\beta^\top\mathbf h=0\). Subtract \(u\boldsymbol\beta^\top\mathbf f=0\) from \(\boldsymbol\beta^\top C\mathbf f=0\). Only stages three and five contribute, so
\[
              d f_5=-w(v-u)f_3/(1-u)=-1/2160 .
 \tag{3}
\]
In particular \(d\ne0\). Now \(\boldsymbol\beta^\top\mathbf f=0\) fixes \(f_4\) independently of \(d\). Row four is fixed: its total coefficients at \(0,u,v\) are determined by its values on \(1,x,x^2\), and its split at \(u\) is determined by \(f_4\), as \(h_2\ne h_4\).

To determine row five, put \(\mathbf g=A\mathbf c^{\odot3}-\mathbf c^{\odot4}/4\). The order conditions give \(\boldsymbol\beta^\top(C-uI)\mathbf g=0\), while \(g_1=g_6=0\) and direct substitution at stage three gives \(g_3=3 f_3\). Comparison with (3) yields \(g_5=3 f_5\); no additional stage-space hypothesis is required. The five inputs \(\mathbf1,\mathbf c,\mathbf c^{\odot2},\mathbf c^{\odot3},\mathbf h\) are independent on the first five coordinates: four distinct clock evaluations separate cubics, and \(h_2\ne h_4\) separates the repeated coordinates.

Let \(A^{(e)}\) be the reference with \(d=e\) and the same \(l\), and \(\boldsymbol\beta_e^\top\) its last row. Its explicit six row formulas are in replay.py; they give order six in both Lobatto embeddings. The fifth row in any candidate must therefore be
\[
       A^{(d)}_{5,:}=(1-e/d)\boldsymbol\beta_e^\top+(e/d)A^{(e)}_{5,:}.
 \tag{4}
\]
Both sides agree on the five independent inputs just identified, using \(f_5^{(d)}=(e/d)f_5^{(e)}\). Rows one through four are unchanged. The reference fifth row has zero fifth coefficient, so \(a_{55}=(d-e)/(12d)\).

One actual size-six condition remains. At the first four sites \(\mathbf f^{(d)}=\mathbf f^{(e)}\); at the sixth both are zero. In \(\boldsymbol\beta^\top A^{(d)}\mathbf f^{(d)}\), the sixth summand is zero by \(\boldsymbol\beta^\top\mathbf f^{(d)}=0\). Subtract the zero reference value \(\boldsymbol\beta_e^\top A^{(e)}\mathbf f^{(e)}\) and use (4). The result is
\[
 \boldsymbol\beta^\top A^{(d)}\mathbf f^{(d)}
 =(d-e)e(f_5^{(d)}-f_5^{(e)})=\frac{(d-e)^2}{2160d}.
 \tag{5}
\]
Since \(\mathbf f\) has zero exact weight vector, the left side must vanish. Thus \(d=e\) and the sixth diagonal is zero. Its obstruction is quadratic in the displacement: a first-derivative calculation would miss it.

## Why the remaining interior-weight split does not change order

There is a useful general algebraic fact behind this calculation. Given an RK matrix \(A\), let \(U_n(A)\) be the span of the pairs \((\boldsymbol\Phi_t(A),p_t)\) for rooted trees of at most \(n\) vertices, where \(p_t\) is the exact polynomial weight vector: \(p_\bullet=1\), extension integrates from zero, and rooted sum multiplies. Thus \((\mathbf0,0)\) and \((\mathbf v,0)\) are pairs of different kinds when \(\mathbf v\ne\mathbf0\). In a proof of ordinary order the second component keeps track of the exact target, not just the dimension of the stage vectors.

For \(i<j\), let \(S\) be the identity except that \((S\mathbf v)_j=(1-\tau)v_i+\tau v_j\), with \(\tau\ne0\). Set \(A'=SAS^{-1}\) and \(\boldsymbol b'^\top=\boldsymbol b^\top S^{-1}\). These are still lower triangular when \(A\) is, and \(S\mathbf1=\mathbf1\). Suppose all weight vectors through size \(k\ge1\) agree at \(i,j\), and \((\mathbf e_j,0)\in U_{2k+1}(A)\). Then
\[
 U_n(A')\ \subseteq\ (S,\mathrm{id}) U_n(A)\quad\text{for every }n.
 \tag{6}
\]
Indeed extension intertwines exactly. For a rooted sum, the discrepancy between \(S(\mathbf v\odot\mathbf w)\) and \(S\mathbf v\odot S\mathbf w\) is \(\tau(1-\tau)(v_i-v_j)(w_i-w_j)\mathbf e_j\). It vanishes if either factor has size at most \(k\); otherwise the rooted sum has at least \(2k+1\) vertices and the supported correction is available at that size with exact polynomial zero. The same remains true after applying \(S^{-1}\) since \(S\mathbf e_j=\tau\mathbf e_j\). Induction on a tree built by extension and rooted sum proves (6). Consequently every order possessed by \((A,\boldsymbol b)\) is retained by \((A',\boldsymbol b')\). No baseline order assumption entered the inclusion.

In this inlet take \((i,j)=(2,4), k=3\). All corresponding columns through size three agree because \(c_2=c_4\) and \(A\mathbf c=\mathbf c^{\odot2}/2\). In a full continuation **retaining** the support in (1), if \(h_2,h_4\) are distinct and nonzero, then
\[
       \mathbf e_4=\frac{\mathbf h^{\odot2}-h_2\mathbf h}{h_4(h_4-h_2)} .
 \tag{7}
\]
The two terms have exact polynomial zero and sizes at most seven. Taking \(l_0=w/2\) and \(\tau=(w-l_0)/(w-l)\) gives exactly the conjugated inlet and the requested output split; replay.py verifies the full matrix intertwining. The first three sizes, and \(\mathbf h' = S\mathbf h\), transform exactly. For \(l\ne0,w\), applying (7) also in the new coordinates gives the reverse inclusion in (6). This proves equality of the filtered spaces, equality of every stage rank, and ordinary order equivalence for a transformed continuation. It does **not** assert that an arbitrary continuation is a conjugate of another one.

At \(l=0\), the shear remains invertible as a matrix but \(h'_4=0\), so (7) cannot be applied backwards on this evidence. The forward order transfer still holds. The fourth site now has \(f'_4=(1-\epsilon\sqrt5)/1800\ne0\). The loss of the second supported discrepancy is a genuine change to investigate, not just another regular value of \(l\).

Run replay.py with Python and SymPy. The table identities are exact computations over the indicated rational function field and \(\mathbb Q(\sqrt5)\); the filtered argument is a mathematical proof, not a Lean certificate. There is no change to an unrestricted stage-count bound.
