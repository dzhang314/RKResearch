# The extra retained origin before the first pole is impossible in the two-clean zero-pool pair

**Exact theorem.** Use the original real ordinary DIRK14 tableau of width twenty with \((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\), \(\dim U=0,\ f_5=3\), hidden cubic, zero-\(\xi\)-pool active double, two ordinary weighted exterior cleans and one literal exterior unweighted first ghost. Use the same principal array dropping only the other exterior pure axis. There is no additional actual retained numerical zero before the first physical pole. In particular this excludes the late extra-origin fifth-pole arrangement and not the literal exterior ghost. Neither the no-extra-origin fifth or sixth sibling nor any other exterior/rank allocation is excluded. The unrestricted real width bound stays 20–21.

## 1. Exact dispatch and field

The [strict predecessor cap](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-seventh-exclusion/README.md) puts the first physical pole at a fifth or sixth proper retained debut, only fifth if an actual extra retained origin precedes it. The [before-fourth origin exclusion](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-later-origin-before-fourth-exclusion/README.md) puts this origin strictly after the off-pole fourth clock \(d\). Thus any putative origin before the first pole has exactly the chronology of the pinned [actual late-origin identity](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-fifth-late-origin-read/README.md), with no extra origin earlier than fourth. This dispatch does not count the literal exterior first row as a retained live origin.

Choose a place above seven on the actual algebraic parameter field. The [good-place theorem](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-later-fourth-late-origin-p7-good-place/README.md) supplies the integral quantities and unit denominators for the true fourth and origin equations. The [exact F49 ingress and collision theorem](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-later-fourth-late-origin-p7-f49-collision-exclusion/README.md) reduces the first-three role to the single formal one in \(K=\mathbb F_7[u]/(u^2+2u+3)\), and already excludes \(X=1\) for \(X=\overline{2d}\). Here the normalized residue pole is 1. The Stage A determinant and literal frozen factorization receipt are pinned, and its exact guards keep only this irreducible quadratic. All subsequent computations are in \(K\) and apply under either embedding into the actual residue field. We now exclude every noncollision \(X\ne1\), even if its residue equals an earlier proper residue.

## 2. The true noncollision equation, without fourth-diagonal division

Before reduction the actual late-origin commutator gave the cleared equality
\[
 \mu_0\,\rho\,P_4(d)(d+\delta+\delta_o)
                          =\delta^2 d W_3(0)(d-\rho),
\tag{1}
\]
with \(P_4\) the monic complementary Gauss quartic, \(\mu_0\) the genuine affine fit intercept, and \(\delta,\delta_o\) the actual fourth and extra-origin diagonals. Put \(L=d+\delta+\delta_o\). Its exact expression is \(L=d(1+\theta)+\kappa U(d)-\alpha\), by substituting the original fourth read \(\delta=V(d)/d\) and origin formula into the sum. Under doubling, \(\lambda,\kappa,\theta\) are unchanged, \(\mu_0,\rho,L,d,\delta\) scale by 2, \(P_4\) by \(2^4\), \(W_3\) by \(2^3\), and \(V\) by \(2^2\), all with the corresponding argument change. Both sides of (1) scale by \(2^7\). Thus it remains exact under this normalization; the equation is not inferred by dividing through a zero residue.

In residue the doubled pole is 1 and \(P_4(X)=(X-1)^4\). The only collision division here is now legitimate: \(X-1\ne0\) by the collision theorem, so (1) reduces to
\[
                \mu_0 L(X)(X-1)^3=\delta^2 X W_0,\qquad W_0=W_3(0)
\]
in doubled residue notation. Use the actual \(\delta=V(X)/X\) with \(X\ne0\) from the good-place theorem, then multiply by \(X\), obtaining
\[
                N(X)=\mu_0 X L(X)(X-1)^3-W_0 V(X)^2=0 .
\tag{2}
\]
There is no division by \(\delta\), by \(W_3(X)\), or by a tap. In particular no case of repeated earlier numerical residues is lost. The exact same \(X\) obeys the true fourth equation \(F_4(X)=X(X-t)U-(X+U)V=0\).

## 3. Two exact polynomial divisions close every noncollision residue

From the pinned calibration (1) of the collision proof, write \(W_0=2+2u\ne0\). Then
\[
 \begin{aligned}
 L(X)&=(1+5u)X+2+2u,\qquad \mu_0=2W_0,\\
 V(X)&=5uX^2+(4+6u)X+5,\\
 F_4(X)/W_0&=f(X)=X^3+2X^2+(2+6u)X+3+4u .
 \end{aligned}
\]
These follow by direct multiplication using \(u^2=4+5u\). Set \(q=X^2+(1+2u)X+1+6u\). The two required exact identities in \(K[X]\) are
\[
\begin{split}
  N(X)/W_0
    &=2X L(X)(X-1)^3-V(X)^2\\
    &=\big[(2+3u)X^2+(6+4u)X+2+3u\big] f(X)+(6+2u)q(X),\\
  f(X)&=(X+1-2u)q(X)+(2+6u)X+1+4u .
\end{split}
\tag{3}
\]
Both can be checked simply by multiplying back with \(u^2=4+5u\); no resultant or additional factorization is used. The scalar \(6+2u\) is nonzero and \(2+6u\) is a unit in \(K\). A simultaneous zero of \(N,F_4\) therefore must be a zero of \(q\) and of \((2+6u)X+1+4u\). The latter has root \(X=2+3u\), whereas \(q(2+3u)=4+2u\ne0\). This is impossible over any residue extension, so the noncollision branch is closed. The collision and chronology dispatch in §1 completes exactly the stated extra-origin theorem. No fifth primitive, Hermite selector, or additional scanning is needed for this closure.
