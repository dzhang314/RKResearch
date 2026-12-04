# A twenty-stage order-thirteen DIRK tableau with the five-rough spectral inlet and six terminal order-fourteen identities

The [five-rough inlet](../dirk14-five-rough-genuine-inlet-at-spectral-cut-center/README.md) could not be completed with its proposed four projective weights \(D_i\). We keep the **actual first eight rows**, including all five rough stages and the measured stage with nonzero diagonal, and the same ten-node scalar quadrature. We change the physical support and hence its projective weights. The result is a **full real lower-triangular twenty-stage method of exact order thirteen**. Of fourteen specified order-fourteen cut pairings, the six at prefixes 14, 15 and 16 hold exactly. All eight at prefixes 10 through 13 fail. Thus the new tableau earns the terminal identities that were missing from the earlier [order-twelve construction](../dirk14-six-measured-eight-central-cuts-real-order-twelve/README.md) with eight early pairings. It is not a new DIRK order-fourteen upper bound.

## Attach real terminal stages to the existing inlet

Let \(P\) be the inlet's monic quartic with four simple real virtual roots \(z_i\), let \(Q(X)=X-\tau\) use its genuine **physical** pole, and let \(\Omega_i\) be the corresponding virtual quadrature weights. All five rough inlet abscissae and the first nonorigin measured abscissa are now fixed.

Use the beta-moment construction of the [seven complete adjoints](../dirk14-two-hidden-causal-moment-real-order-thirteen/README.md). Choose \(\theta=-6/31\) and use \(\mu_0=1,\ \mu_j=j\mu_{j-1}/(\theta+j)\). In reverse coordinate \(u=(1-c)/d\), write \(P_b(u)=P(1-du)\), \(Q_b(u)=Q(1-du)\). The equation \(\mu[uP_b(u)]=0\) has a bracketed simple root \(d\simeq0.94571707392804\). Write \(K(v)=\mu[u(P_b(u)-P_b(v))/(u-v)]\). At the four roots \(v_i=(1-z_i)/d\) interpolate a cubic with values \(-v_iQ_b(v_i)/K(v_i)\). Adjust it by a multiple of \(P_b\) to vanish at \(1\). The resulting quartic has four distinct real roots, three bracketed and the prescribed root \(1\). These are the first four rough clocks in **reverse** order. Indeed the five cardinal moments of orders 1 through 5 on this hull are proportional to \(\mu_1,\ldots,\mu_5\): the four tests on \(uP_b(u)/(u-v_i)\) are its four interpolation equations, and the fifth test is \(\mu[uP_b]=0\).

For a fifth normalized rough \(w\), put \(n_1=-K(w)/P_b(w)\), \(n_{j+1}=wn_j+\mu_j\). These are the five-site cardinal moments with the same normalization: delete \(w\) from the hull and use the five-site cardinal identity on \(uQ_b(u)\). The new terminal equation is
\[
 \det\big[n_j,\ \mu_j,\ \mu_{j+1},\ n_{j+1}/(j+1)\big]_{j=1}^4=0.
\]
The interval \((0.83530,0.83546)\) brackets a real root \(w\simeq0.83539025696594\); the derivative after multiplying by \(P_b(w)^2\), the denominator \(P_b(w)\), and a three-by-three minor of the first three columns are nonzero there. Thus this determinant is the promised span condition, not the product of a vacuous rank loss. These five terminal sites and the five inlet sites have physical hull \(G_{10}\).

At each virtual root \(z_i\), interpolate the cubic with value
\[
 -Q(z_i)^2/[\Omega_iP'(z_i)G_{10}(z_i)].
\]
Its three bracketed, simple real roots supply the three remaining rough sites. This uses a **cubic** to recover all three sites jointly, rather than the impossible quadratic for the earlier fixed projective weights. Two go into the early slots, \(0.13149305426\) and \(0.42056504001\), and one into the first late slot, \(0.61987117840\). On the complete thirteen-site rough hull \(G\), the rough weights are
\[
 b_j=\kappa Q(c_j)^2/[P(c_j)G'(c_j)],
\]
where \(\kappa\) is the inverse of the interpolant's leading coefficient. The six measured sites retain their scalar quadrature weights and the hidden site has weight zero. The roughs, measured sites, virtuals and pole are separated as required by the residue calculation. The measured stages are precisely \(1,8,10,12,13,20\); there is one hidden stage at 2.

The residues of \(\kappa Q^2/(PG)\) at the four virtual roots are \(-\Omega_i\). Its decay implies exact transfer of all scalar moments through degree thirteen. Put \(g=P/Q\) on roughs and zero on the other weighted sites (constant multiples are immaterial). Cardinal interpolation on the thirteen roughs gives
\[
 \mathbf b^\top\!(\mathbf g\odot p(\mathbf c))=0\quad(\deg p\le10),\qquad
 \mathbf b^\top\!(\mathbf g^{\odot2}\odot p(\mathbf c))=0\quad(\deg p\le7).
\]
The cardinal numerators are respectively \(\kappa Qp\) and \(\kappa Pp\), of degree at most eleven. In particular these identities are not consequences of small numerical residuals.

## Build the actual lower-triangular matrix

Retain the first eight physical rows. Extend the nine inlet inputs on the new ninth rough and on all subsequent rows from the first nine donors. They are the six scalar powers through degree five together with the hidden singleton \(\mathbf h\), its image \(\mathbf f\), and \(C\mathbf f\), where \(C=\operatorname{diag}(\mathbf c)\). On roughs \(\mathbf f\) is proportional to \(P(\mathbf c)=Q(\mathbf c)\odot\mathbf g\). The first-nine interpolation determinant is nonzero at the new ninth clock. Their exact targets are unchanged from the inlet; the hidden coordinate of each target comes directly from its original row.

For the reverse moments, let \(d_j=\mathbf b^\top\!(I-C)^j A-\mathbf b^\top\!(I-C)^{j+1}/(j+1)\) and \(\ell=\mathbf b^\top\!\operatorname{diag}(\mathbf g)\). We impose seven **complete** row identities:
\[
 d_0=d_1=0,\qquad d_2\in\mathbb R\ell,\qquad
 d_3,\ell A\in\ell\mathcal P_1(I-C),\qquad
 d_4,\ell(I-C)A\in\ell\mathcal P_2(I-C).
\]
Here \(\ell\mathcal P_j(I-C)\) consists of \(\ell\) times polynomials in \(I-C\) of degree at most \(j\). The five terminal roughs give genuine causal compatibility: at three and four donors the primitive targets satisfy \(\mu_{j+1}/(j+1)=(\mu_j-\mu_{j+1})/\theta\); deleting the unit clock gives the same relation with parameter \(\theta+1\). At five donors the determinant and rank-three minor above put the primitive targets in the allowed span. These are precisely the triangular cardinal-basis conditions of the linked seven-adjoint construction. The sixth reverse rough gives the full square system on the terminal plus six roughs. Thus enforcing the seven rows on the last seven stages is lower triangular: its allegedly forbidden upper entries vanish algebraically, not by truncating numerical errors. On the nine forward inputs the residuals already vanish by scalar integration by parts and the proved marked moments. The complete repair therefore preserves the actual forward inputs. In the normalization used by the replay \(d_2/\ell\simeq-0.092140618365\ne0\); the marked row is a genuine order-condition context of cost three.

The original vectors through tree size seven lie in
\[
 V=\mathcal P_6(\mathbf c)+\mathbf g\odot\mathcal P_3(\mathbf c)+\mathbb R\mathbf h .
\]
In particular we have only **one** hidden direction. On this space also require \(d_5V=0,\ \ell (I-C)^2 A V=0\), already true on the nine input vectors by the same cardinal moments. Solve for their residual corrections supported on the first twelve coordinates; the twelve-by-twelve minor is nonzero. On the last nine coordinates solve for two output columns annihilated by the seven complete rows and paired to the identity by \(\mathbf b^\top\!(I-C)^5,\ell (I-C)^2\). This nine-by-nine minor is nonzero as well. Their product changes only positions with row index at least 12 and column index at most 12. Thus every entry is lower triangular, **including the one diagonal overlap**, and both projected equations now hold without changing any earlier action.

## Why all 20,299 exact order equations follow

The low forward tree induction gives scalar profiles plus hidden corrections, and on weighted stages the first marked factors are \(f\) at cost four, \(f\mathcal P_1(c)\) at cost five, and \(g\mathcal P_3(c)\) at cost six. Consider a tree of size at most thirteen.

* When every child has size at most six, multiply these known factors. A scalar part is integrated by the scalar quadrature. One marked factor loses at least three scalar degrees, and two lose at least six; the preceding cardinal moment ranges suffice. In the only triple-mark case for an unmarked output, all three factors are \(f\). For a marked output, the only new triples are \(gf^2\) times at most one power of \(c\). They vanish exactly: the cardinal numerators of \(bf^3\) and \(bgf^2p_1\) are proportional to \(Q^2P^2\) and \(QP^2p_1\), both of degree at most eleven. No claim about general third powers of \(g\) is needed. Hidden terms have zero output weight.
* Otherwise there is a **unique** child of size at least seven. First establish \(\ell (I-C)^j\boldsymbol\Phi_t(A)=0\) when \(|t|+j\le10\), for the exponents required here. Before extending the large child, the other children and the exterior clock factors use at most two vertices, so they are scalar. Expand their clock factors in \(I-C\). The complete equations for \(\ell A,\ell(I-C)A\) reduce to smaller trees within this same induction. The third possible row, \(\ell (I-C)^2A\), occurs only when that child has size seven, precisely the projection on \(V\).
* Next establish the usual scalar moment for \(\mathbf b^\top\!(I-C)^j\boldsymbol\Phi_t(A)\) when \(|t|+j\le13\). The other branches and exterior factors now use at most five vertices. Their scalar parts give \(d_i,\ i\le5\): the first two vanish, \(i\le4\) reduces to the preceding marked induction, and \(i=5\) has a size-seven child so the projection on \(V\) suffices. A nonscalar weighted side factor first costs four vertices and has the form \(g\) times a polynomial of degree at most its cost minus three. It consequently gives only \(\ell (I-C)^i A,\ i\le2\), handled as above. The remaining scalar contribution is the ordinary integration-by-parts identity \(\int_0^1(1-x)^j\int_0^x p(t)\,dt\,dx=\int_0^1(1-x)^{j+1}p(x)/(j+1)\,dx\).

Taking \(j=0\) proves all the ordinary rooted-tree equations through order thirteen on this exact real solution. An independent direct enumeration of all 20,299 original elementary weights gives outward error at most \(1.36\cdot10^{-79}\). At order fourteen the original tree with six leaf children and one seven-vertex star child gives
\[
 \mathbf b^\top\!C^6 A\mathbf c^{\odot6}-1/98
 \in(-5.115323\cdot10^{-8},-5.115321\cdot10^{-8}).
\]
The upper stage count for order fourteen has not changed.

## Which of the fourteen cut pairings survive?

Recompute the actual four projective values from the six late roughs with hull \(H_6\): \(D_i\propto H_6(z_i)/Q(z_i)\), with \(D_4=1\). They are **not** the scalar spectral values attached to the original failed join. The first three are approximately \(39.3822,34.7425,-898.571\). For each of the fourteen pairs from the [spectral calculation](../dirk14-four-rough-spectral-center-fourteen-cuts/README.md), `fivebridgecuts.py` constructs the physical left and right vectors with disjoint chronological supports. The left row has form \(\mathbf b^\top\pi(C)+\ell\rho(C)\); the right column has scalar part \(H(\mathbf c)\), a marked part \(gq\), and a correction at the one hidden coordinate. It checks those support restrictions independently on the twenty coordinates.

For the six pairs at prefixes 14–16 the left cost \(l\) is three or four and the right grade is \(r=12-l\). The seven complete equations send the row to its exact scalar reverse integral plus an \(\ell\)-polynomial of degree at most \(l-2\). Pair it with the right column: the scalar quadrature is exact through degree \(l+1+r=13\); the single-mark terms have degree at most \(10\) and the double-mark term at most \(7\). The hidden term vanishes. Since the actual triangular bilinear pairing is zero, the exact integral \(\int_0^1\pi(x)JH(x)\,dx\) is zero for **all six**. This is an analytic consequence of the complete adjoints and the cardinal identities, not a zero inferred from a rounded value.

For the eight pairs at prefixes 10–13 the left cost is five or six; no such complete identities were obtained. All eight ordinary integrals are rigorously separated from zero, as `expected.txt` records in the same basis. The left and right profiles are available as tree combinations: \(d_2\) gives the nonzero marked row, and the inlet high numerator nonzero at its pole gives the missing cubic mark direction on the right. Thus these are actual constraints on any order-fourteen continuation **preserving this marked geometry**. They say nothing about all real twenty-stage tableaux. At prefixes 10 and 11 the first condition at 10 is the explicit linear combination \(E(\widehat\pi_{11},H S_{11})-uE(\pi_{11},H S_{11})\) of the two prefix-11 conditions, where \(u\) is the seventh early rough clock and \(E(\pi,F)=\int_0^1\pi JF\). The second test at 10 uses a different right polynomial. This reduces the number of independent early tests to attempt; vanishing of only a linear combination does not prove vanishing of its summands.

**Replay.** Run `python -B replay.py` and `python -B export.py` with python-flint and the pinned sibling proofs; compare `expected.txt` and `tableau.tsv`. The latter gives outward physical coefficients of the certified real root. No Lean-native order-fourteen result is claimed.
