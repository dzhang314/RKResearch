# The first fresh-site condition in the spectral inlet is finite

This is a test of the order-thirteen branch using the additional ninth-size annihilator from the [original fixed-geometry obstruction](../dirk14-sixteen-mark-thirteenth-order-fixed-geometry-exclusion/README.md). Keep the five-site inverse-mark functional, early nine physical stages and global small-tree trace of the [new spectral inlet](../dirk14-five-site-spectral-inlet-real-order-twelve/README.md). The leading quartic coefficient of \(L\), the choice of the third measured root and the chronological ordering after row nine are **not fixed**. The marks on a fresh rough site must still obey the common scalar quadratic \(f^2+Sf-\kappa T=0\) for the fixed \(S,\kappa,T\).

All three early primitive obstructions vanish on this inlet. Nevertheless, in the **extra-annihilator-used** branch, none of its eligible fresh sites can be the tenth row. This does not exclude order thirteen on any other inlet or on the branch where neither adjoint uses the extra row. The portable part is the moment system below: it supplies candidate new stages before a scalar quadrature is fitted.

## Turn chronology into a four-column rank test

Use \(K_s,\nu,\pi\) from the spectral construction. On its five old marked clocks \(r\ne s\), the normalized moments \(m_k=\nu(X^k)\) satisfy (3) of that proof, and the cardinal factors are \(\sigma r/f(r)\) for one fixed nonzero normalization \(\sigma\). By the original extra-row proof, for any input with scalar part \(X(X-s)V\) vanishing through row nine, the required extension on weighted coordinates has scalar part \(X(X-s)K_sV\) and marked part \(f(X-s)D_V\) with \(D_V\in P_3\). A hidden second-coordinate term never affects a fresh site.

Suppose that the tenth site has clock \(x\) distinct from the old ones and nonzero mark \(f(x)\). Add that site to the five old ones with the same normalized inverse-mark convention, and call the resulting six-site functional \(\widetilde\nu\). It satisfies
\[
       \widetilde\nu((X-x)p)=\nu(p).
 \tag{1}
\]
Hence its moments are \(n_0=t,\ n_{k+1}=xn_k+m_k\). A scalar input \(V\in P_4\) can be accompanied by a quadratic \(q\) with \(q(y)=-yV(y)/f(y)\) on the six sites exactly when \(\widetilde\nu(V),\widetilde\nu(XV),\widetilde\nu(X^2V)\) all vanish. Its full input vector then vanishes through stage ten, so the tenth extension must vanish too. The cubic \(D_V\) must fit \(-y(K_sV)(y)/f(y)\) at all six sites; in particular \(\widetilde\nu(K_sV)=0\). This implication already gives
\[
 \widetilde\nu\circ K_s\in\operatorname{span}(\widetilde\nu,\widetilde\nu\circ X,
                                   \widetilde\nu\circ X^2)\qquad\text{on }P_4 .
 \tag{2}
\]
Conversely, the second interpolation condition for a cubic, \(\widetilde\nu(XK_sV)=0\), follows from (1), (2) and \(\nu(K_sV)=\nu((\alpha+\beta X)V)\). Thus (2) is the chronological compatibility of the three specified extension columns, not a full order condition.

The five rows
\[
 \left(n_k,\ m_k,\ m_{k+1},\ \sum_{j=0}^5 [X^j](K_s X^k)\,n_j\right),\qquad 0\le k\le4 ,
 \tag{3}
\]
must have rank at most three. Importantly, this matrix depends on the spectral functional and \(s\), not on the five-site quadrature representation of that functional. Eliminating the two fixed middle columns using their first two rows leaves three quadratic minors in the free inverse-mark moment \(t\). Their pairwise resultants have greatest common divisor a square-free degree-six polynomial in \(x\), calculated exactly over \(\mathbb Q\). A Sturm sequence gives exactly two real zeros. They lie near .190528815 and .930302511; at each, a nonzero subresultant gives a unique \(t\).

The actual required mark is then
\[
             f(x)\coloneqq \sigma x/\widetilde\nu(\pi).
 \tag{4}
\]
The denominator is checked on both real root intervals. In order of increasing root, the original quadratic residual lies in \((-6.844,-6.843)\cdot10^{-8}\) and \((4.042,4.043)\cdot10^{-9}\), respectively. Neither value is zero. This check is independent of \(F,L\) and the choice of their free coefficient.

## Check a measured tenth stage separately

The only other candidate is the third unmarked measured site, one of the six available roots of \(T\) distinct from the earlier \(0,s\). The three singular-on-nine inputs evaluate there to their scalar parts \(P_j\); their required extensions evaluate to the anchored primitives \(I_j=JP_j-\chi JP_j(s)\). Lower triangularity requires \((I_j(x))_{j=0}^2\) proportional to \((P_j(x))_{j=0}^2\). For each of the six choices at least one two-by-two minor has absolute value greater than \(3.96\cdot10^{-10}\). Thus no measured placement is missed.

Run `python -B replay.py` with python-flint alongside the pinned spectral inlet and its predecessor (or set `RK_RESEARCH_DIR` to their common parent). This is a mathematical necessary-condition theorem and an exact arithmetic replay, not a Lean-native or class-wide stage result.
