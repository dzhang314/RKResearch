# The first nonzero inactive clock must be a Gaussian recipient

**Theorem.** Retain the real fourteen-clock, nineteen-stage, neutral aligned full-spread solitary chart of the [four-active chronology](../erk12-late-surplus-one-adjoint-solitary-gauss-four-actives/README.md), with one adjoint escape of head length one, a single-clock second adjoint, and a minimal interior donor whose exceptional clock is Gaussian. The first four distinct nonzero clean labels are cubic-active. The **fifth** is necessarily one of the other two Gaussian sites. In particular every nonzero fixed stage has at least five distinct nonzero clean predecessor clocks. This does not exclude the two possible Gaussian-first alternatives.

Keep the preceding normalized coordinates: \(L=A/s,\ Z=C/s,\ \mathbf v=(A\mathbf d)/(fs^2),\ \mathbf H=LZ\mathbf v\), where \(f=c_2\ne0\) and \(2s=e\) is exceptional. Call the four active clean labels in order \(1,2,x,y\), in units of \(s\). The first previous theorem shows that \(v_x=x^2(x-2)/4\), and that the clean values of \((Z-2I)\mathbf v\) agree with \(B(Z)=Z^2(Z-2)^2/4\) on \(0,1,2,x\), but not on \(y\). These statements apply to both actual cubic-value classes at the exceptional clock 2.

## A first fixed row would determine both unknown active clocks

Suppose the first inactive nonzero clock is fixed, with normalized value \(z\). Its row is individually truthful through grade six. On the dirty part its total incoming coefficient is zero because \(v_z=0\). Every feature through grade six is constant on that dirty fibre, so it contributes nothing to each evaluation below. On its clean predecessors, only \(0,1,2,x,y\) occur. Define
\[
 Q(X)\coloneqq X(X-1)(X-2)=B'(X),\qquad
 R(X)\coloneqq B(X)+k(X-x)Q(X),\qquad
 k\coloneqq\frac{(y-2)v_y-B(y)}{(y-x)Q(y)}.
\]
The five labels are distinct, and \(k\ne0\) by the earlier chronology. Thus \(R\) agrees with \((Z-2I)\mathbf v\) on every clean predecessor. Both \(L(Z-2I)\mathbf v\) and \(LZ(Z-2I)\mathbf v\) are scalar-model-zero defects through grade six, so their values at \(z\) vanish. The individually truthful scalar row can integrate \(R\) and \(XR\), of degrees at most four and five. Additionally \(Q(X)(X-x)(X-y)\) vanishes wherever its clean predecessors lie and has degree five. Writing \(I\) for the definite integral from zero to \(z\), the three necessary equations are
\[
          I(R)=0,\qquad I(XR)=0,\qquad I\big(Q(X)(X-x)(X-y)\big)=0.
\]
Put \(a_j=I(X^j Q)\) and \(b_j=I(X^j B)\). The first two give the linear system with rows \((a_{j+1},-a_j)\) on \((k,kx)\) and right side \(-b_j\), for \(j=0,1\). The third gives \(y=(a_2-xa_1)/(a_1-xa_0)\). The named divisions and the two-by-two determinant are units at the same exact place in **all** 72 admissible fixed-clock assignments, as checked below. These formulas determine \(x,y,k\) in the known clock field. By definition of \(R\) they also determine \(v_y=R(y)/(y-2)\). There is no sampling of a free fourth clock or of a stage coefficient.

## Compute the earlier fifth-grade defect from the original rows

One more fixed-row requirement concerns \(\mathbf H=LZ\mathbf v\). We first need its actual values at \(x,y\). At a clean row \(j\) of normalized clock \(a\) and cubic value \(v_j\), write \(t_\ell\) for its total incoming coefficient in \(L\) from **clean** stages at numerical clock \(\ell\). Its first three positive-degree clean scalar moments are
\[
 \sum_\ell t_\ell\ell=a^2/2+2v_j,\quad
 \sum_\ell t_\ell\ell^2=a^3/3+4v_j/3,\quad
 \sum_\ell t_\ell\ell^3=a^4/4+(2-a)v_j .
\]
Indeed write \(\theta=f/s\). Every dirty predecessor has clock \(\theta\), and the incoming coefficient sum on them is \(-2v_j/\theta\) by \(A\mathbf d=fs^2\mathbf v\). Removing those contributions from the actual first-, second- and third-degree clean-row identities of the [solitary resonance](../erk12-late-surplus-one-adjoint-fourteen-clock-resonance/README.md) gives the three formulas. In particular the unknown physical value of \(f\) cancels.

For the first \(x\) there are only two distinct earlier nonzero clean clocks \(1,2\); the first two moments determine their grouped coefficients. For the first \(y\), all three moments determine those at \(1,2,x\). Zero predecessors have no effect. On either row
\[
       H_j=2(1-a)v_j+\sum_{\ell\ne 2}t_\ell(\ell-2)v_\ell .
\]
This uses \(L\mathbf v=(I-Z)\mathbf v\); multiplying earlier cubic values by \(\ell-2\) eliminates any need to split the weights on the two classes of clock 2. The values of \(\mathbf H\) at \(x,y\) are constant on their entire fibres.

On the first occurrence at 2, \((Z-2I)\mathbf v\) evaluates only at preceding clock 1, or equivalently \(H_i=(L\mathbf v)_i=-1\) since earlier nonzero cubic entries occur only at clock 1. On its first zero-cubic occurrence \(H_i=1/3\) by the [grouped Simpson row](../erk12-late-surplus-one-adjoint-solitary-fixed-rank/README.md). The local dimension at 2 is two, so \(\mathbf H+(4/3)\mathbf v\) is constant \(1/3\) on **every** occurrence there. Its values at the five clean labels \(0,1,2,x,y\) are therefore
\[
        0,\quad -1/3,\quad 1/3,\quad H_x+(4/3)v_x,\quad H_y+(4/3)v_y .
\]
At 1 the first stage has \(H=0,v=-1/4\) and its fibre is constant; the zero fibre is truthful. The individually truthful fixed row must integrate the degree-at-most-four interpolant of these five values. But the true feature \(\mathbf H+(4/3)\mathbf v\) has zero scalar model and its extension lies in \(F_6\), so that integral must vanish.

The replay uses all four nonmidpoint minimal donors, each of its three possible exceptional Gaussian labels \(e\), and each of the six nonzero fixed labels as the possible first fixed clock: \(4\cdot3\cdot6=72\). At the compatible degree-eight clock-field place above \(10,000,019\), every reconstruction, the two smaller moment inversions, and the final five-point interpolation have nonzero denominators. **All 72 integrals are nonzero.** These are reductions of exact algebraic expressions in specified clocks, not in unspecified lifting parameters; hence the fixed-first subchart is excluded.

Run the shared input verifier and `python3 check.py | diff -u check.expected.txt -` with SymPy and python-flint. This is a written proof with exact arithmetic; there is no new unrestricted stage bound or Lean endpoint.
