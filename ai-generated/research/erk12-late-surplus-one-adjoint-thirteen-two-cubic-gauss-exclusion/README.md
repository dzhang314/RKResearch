# A fifth-grade defect constant on both changing cubic fibres, and a Gaussian exclusion

**Theorem.** In the [remaining real thirteen-clock minimal-donor chart](../erk12-late-surplus-one-adjoint-thirteen-fixed-resonance-exclusion/README.md), at most one of the two cubic-varying clean abscissae can belong to the Gaussian triple of the minimal donor. More generally there is a genuine fifth-grade defect constant on every numerical abscissa, and the entire grade-six subspace of fibrewise-constant defects has an explicit five-dimensional basis. No claim about a tableau of unrestricted width is made.

Use normalized coordinates \(z=c/s\), \(Z=C/s\). The exceptional clean numerical labels are 2 (physically \(e=2s\)) and a distinct normalized label \(h\). Both carry two different cubic values, so \(1,v\) form a local basis at each through grade six. On 2, the two early cubic values have \(\chi=1/3\); hence this is the value at all stages on 2. On \(h\) write \(\chi=\alpha+\beta v\), a single affine function on the whole fibre. Define
\[
    \psi=\chi-\frac{\beta}{h-2}(Z-2I)\mathbf v,\qquad
    g=(Z-2I)(Z-hI)\mathbf v .
\]
Both are genuine defects of grade at most five. The first is \(1/3\) on 2, \(\alpha\) on \(h\), and the second vanishes on both. All other fibres are already constant, including the pure dirty fibre where \(v=\chi=0\). In particular these are defined from the actual differing values and do not identify stages that supply opposite transfers.

Replacing \(\chi\) by \(\psi\) in the original sixth-grade space does not change it:
\[
              F_6=\mathbb R\mathbf d+\mathbf v\,\mathcal P_3(Z)
                                         +\psi\,\mathcal P_1(Z).
\]
A vector there is constant on both exceptional fibres if and only if its multiplier of \(\mathbf v\) vanishes at 2 and \(h\). Therefore the fibrewise-constant part is exactly
\[
                  \mathbb R\mathbf d+g\,\mathcal P_1(Z)
                                         +\psi\,\mathcal P_1(Z).
\]
These five generators are independent by the known full-spread dimensions. The minimal donor's numerical weights on its Gaussian sites are proportional to \(5,8,5\), and its total scalar transfer on every other label is zero. It follows without qualification that **both** weighted Gaussian means of \(g\) and \(\psi\) vanish. The same statement for \(\chi\) is generally false when the spread at \(h\) contributes a marked cancelling pool.

## If both changing labels were Gaussian, the third Gaussian would be pointwise cubic-zero

Suppose the changing labels \(e\) and \(sh\) are two of the physical Gaussian sites; write \(c_*\) for the third. At that third site, the other two zero \(g\)-values and the strictly positive Gaussian weight imply \(g=0\), hence \(v=0\) there. All seven fixed fibres are now one-dimensional and truthful, and dirty cubic values are zero. There are five nonfixed clean labels: the Gaussian triple and two others. At least four labels must have a nonzero cubic value, so the active labels are precisely the two exceptional Gaussian ones and the two non-Gaussian nonfixed clean ones.

Every stage of the nonfixed fibres has \(F(c_i)-(\mathbf e_{19})_i=F(c_i)\), where \(F(X)=X(132X^5-330X^4+300X^3-120X^2+20X-1)\). In particular the fixed marker is constant on both varying fibres, and therefore belongs to the five-dimensional subspace above. Its restrictions to the three Gauss sites satisfy \(F(u)=(a+b u)\psi_u\): the \(d,g\) terms vanish at each site. The [leading-coefficient calculation](../erk12-late-surplus-one-adjoint-fifteen-clock-pole/README.md) shows \(\sum\omega_uF(u)\ne0\), so \(b\ne0\) by the zero mean of \(\psi\). Moreover no Gaussian \(F(u)\) is zero. The physical pole \(r=-a/b\) consequently satisfies
\[
 \sum_{u\in G}\omega_u F(u)\prod_{\ell\ne u}(r-\ell)=0,\qquad
 \psi_u=\frac{F(u)(e-r)}{3F(e)(u-r)} .                                \tag{1}
\]
The second formula uses \(\psi_e=1/3\). Formula (1) has no real pole at the midpoint donor. For the four other donors the [previous 24 full-degree coprimality checks](../erk12-late-surplus-one-adjoint-solitary-gauss-four-actives/README.md) prove that neither other Gaussian \(u\ne e\) can have \(\psi_u=J(2u/e)\), where \(J(z)=z^3(3z^2-15z+20)/48\). This is an arithmetic statement entirely in \(u,e,r\), independent of this new application.

## The second changing fibre must nevertheless have exactly this forbidden value

Call the cubic aligned on a clean stage when \((z-2)v=B(z)=z^2(z-2)^2/4\). Until its first clean predecessor violating this relation, the original quartic moment forces
\[
                         \chi=J(z)+D_0(z)v,\qquad
                    D_0(z)=-z^2/4-5z/4+7/2 .
\]
This compares actual stage values and is insensitive to the choice of cubic class at the label 2.

At the first occurrence of the inactive Gaussian \(c_*\), or at the first nonzero fixed stage, there must already have been a nonaligned clean predecessor. Otherwise its zero cubic would force \(\chi=J(z)\). At the former target \(\chi=\psi\), contradicting (1); at the latter \(\chi=0\), whereas \(J\) is a nonzero oriented integral of \(B\) at nonzero \(z\).

What can supply the first nonalignment? If the second numerical label \(h\) has not yet changed its cubic from its first read, every previously seen nonzero cubic label other than 2 has a single cubic value. The [quartic induction through four clean labels](../erk12-late-surplus-one-adjoint-solitary-offgauss-four-clean/README.md) applies on this prefix: the third distinct nonzero clean clock \(x\) has \(v=x^2(x-2)/4\), and, if a fourth new label appears while all earlier labels are still aligned, it has the same formula. Repeats at a one-valued label preserve the displayed equality, and 2 cannot violate it regardless of its cubic value. There are only four active labels in all. Thus before the inactive Gaussian or any nonzero fixed label, **the first differing read at \(h\)** has to occur, and its predecessors are still aligned. The first read at \(h\) was aligned as well. On these two actual stages with different \(v\)-values the displayed identity gives the same affine law \(\chi=J(h)+D_0(h)v\). This pins \(\alpha=J(h)\), so \(\psi_{sh}=J(h)\). That is exactly the forbidden Gaussian value in (1), a contradiction.

The argument does not assume zero signed cubic transfer at either exceptional Gaussian or a truthful physical Gaussian stage on either of them. Run the shared verifier and 'python3 check.py | diff -u check.expected.txt -' with SymPy and python-flint. The two-exceptional chart with at most one Gaussian exceptional label remains open.
