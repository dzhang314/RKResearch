# Real width-20 DIRK14: a tight nonterminal quadratic candidate needs five literal ghost axes

**Scoped result.** Take an original real lower triangular 20-stage method of order 14 with nonzero last weight, last abscissa different from one and actual \(e_6=14\). Then at most one physical row has \(b_i\ne0,\ d_i=0\), where \(d\) is the original second reflected adjoint defect. The genuine pure ranks must be \(f_2,f_3,f_4,f_5=1,2,3,4\), every vector of \(F_5\) vanishes off a literal five-coordinate subspace \(K\) with \(b_i=d_i=0\), and \(K\) is exactly the largest clock-invariant subspace of \(F_6\). That codimension-one mask case is **not** excluded here.

Use the actual pure and ordinary spaces \(F_j,E_j\), grade one less than rooted-tree order, \(C=\operatorname{diag}(\mathbf c)\), and \(Y=I-C\). The [tight original rank lemma](../dirk14-width-twenty-original-terminal-rank-ingress/README.md#4-what-survives-at-the-two-tight-reflected-edges) gives
\[
\begin{gathered}
        D_1=0,\ C(2)\text{ fails},\quad (f_6,f_7)=(7,8),\quad
        F_7=F_6+CF_6,\quad L_7(c)\in F_7,\\
        M_j\coloneqq\operatorname{Ann} E_{13-j}
                     =d\mathcal P_{j-2}(Y),\quad 2\le j\le7 .
\end{gathered}
\]
Here \(L_7\) is the shifted Legendre polynomial with \(L_7(1)=1\). In particular the genuine \(d\)-moments vanish through degree eleven. The [separate zero-pool exclusion](../dirk14-width-twenty-tight-quadratic-nonzero-pools/README.md) gives at least thirteen distinct numerical clocks with nonzero pooled \(d\).

## 1. Two clean rows would require a nontriangular Gauss pair

Call an actual coordinate *clean* here if \(b_i\ne0,\ d_i=0\). At such a row the actual coordinate vector \(\mathbf e_i\in E_6\) since it kills \(M_7\). Decompose \(\mathbf e_i=H_i(c)+f_i\), \(H_i\in\mathcal P_6,\ f_i\in F_6\). For \(q\in\mathcal P_6\) the ordinary rooted pairing gives
\[
                       \int_0^1 H_i(x)q(x)\,dx=b_iq(c_i).
\]
Every \(F_6\) vector vanishes at the clean row since \(\mathbf b\odot F_6\subset M_6\). The same holds for \(F_7=F_6+CF_6\). Consequently \(L_7(c_i)=0\), \(H_i(c_i)=1\), and two clean physical rows cannot share a clock: evaluating that same \(H_i(c)\) at the other clean row would have to give zero.

The seven roots of \(L_7\) are simple and lie in \((0,1)\), by its orthogonality for the positive ordinary integral. Its Gaussian cardinal rule is exact through degree thirteen: divide by \(L_7\), integrate away the quotient of degree at most six, and interpolate the remainder. The cardinal-square tests give positive weights. The displayed reproducing relation at all seven Gaussian cardinals now says \(H_i\) is exactly the cardinal belonging to \(c_i\), and \(b_i\) the corresponding Gaussian weight. This does **not** assume the actual tableau's other nodes are Gaussian.

For any two clean rows \(i,j\), applying \(A\) to \(\mathbf e_j=H_j(c)+f_j\) gives the actual pure error \(A\mathbf e_j-(JH_j)(c)\in F_7\), where \(JH_j(x)=\int_0^x H_j(t)\,dt\). Hence
\[
                            A_{ij}=(JH_j)(c_i).
\]
All 42 distinct ordered Gaussian pairs on these seven nodes have nonzero such integral. For an exact check before dividing by the nonzero simple-root derivative, form the product over \(\zeta\ne\xi\) of \(\int_0^\zeta L_7(x)/(x-\xi)\,dx\). The quotient is polynomial, by exact synthetic division; thus this is a symmetric polynomial in the seven roots, with denominators at worst the integers \(1,\ldots,7\). At the two split primes 643 and 673 the leading coefficient 3432 is a unit and the seven modular roots are distinct; the two full products are respectively 326 and 125. Because the monic rescaling has prime-integral coefficients and the product is symmetric in its roots, these are valid reductions of the actual rational product. Nonzero reduction excludes a zero characteristic-zero factor; no arbitrary real tableau parameter is reduced modulo a prime. In particular both possible off-diagonal entries between two clean rows would be nonzero, contradicting physical lower triangularity. There is at most one clean row.

## 2. All fifth-grade defects are jointly silent

For \(f\in F_5\), the true product grade and the order pairing give
\[
                        d\odot f=dP(Y),\qquad
                        \mathbf b\odot f=dQ(Y),
                        \quad \deg P\le5,\quad \deg Q\le3 .
\]
Indeed \(d\) kills \(F_5E_6\subset E_{11}\), and the true ordinary \(5+8=13\) pairing puts \(\mathbf b\odot f\) in \(M_5\). Thus \(\mathbf b\odot P(Y)-dQ(Y)\) is supported on clean rows. Multiply by the monic hull \(S\) of that zero- or one-element clock set (in \(Y\)-coordinates); then \(\mathbf b\odot (SP)(Y)=d(SQ)(Y)\) literally. Pair against \((SP)(Y)\): the ordinary integral of \((SP)^2\) through degree twelve is zero by the \(d\)-moments through degree ten. Real positivity forces \(P=0\). The two pointwise identities then give \(d\odot f=\mathbf b\odot f=0\).

Let \(K\) be the literal coordinate subspace on the joint-zero rows. We proved \(F_5\subset K\), and \(K\subset F_6\): a vector in \(K\) kills \(M_7\), so is in \(E_6\), and its scalar part is zero by the actual degree-six ordinary Gram and \(\mathbf b\odot K=0\). The largest \(C\)-invariant \(U\subset F_6\) contains the clock-invariant \(K\). The genuine outgoing grade-six three-detector argument gives \(\dim(F_7/U)\ge3\). Thus
\[
                          4\le f_5\le \dim K\le \dim U\le5.
\]
The first inequality uses \(C(2)\) failing and strict pure growth: \(f_3\ge2,\ f_4\ge3\).

## 3. The only survivor is a codimension-one fifth mask

If \(F_5=K\) of dimension four, the [two-debut literal mask argument](../dirk14-width-twenty-tight-quadratic-nonzero-pools/README.md#3-the-true-fourth-to-fifth-advance-contradicts-the-coordinate-mask) applies with exactly those dimensions. For clarity: at the first two distinct nonzero unmasked physical debuts \(a,t\), place \(x(x-a)(x-t)q(x)\), \(\deg q\le1\), just on the literal mask axes. It agrees with the same scalar vector throughout the prefix; the two exact integrations (the grade-five primitive discrepancy vanishes off \(K\)) have rank two. But the two rows kill \(F_4\), so their rank on \(K\) is at most one. Scalar moments ensure two distinct nonzero unmasked clocks since all masked weights are zero.

If \(F_5=K\) of dimension five, then \(U=K\). The real one-exit compression supplied in the [preceding rank-band proof](../dirk14-width-twenty-tight-quadratic-nonzero-pools/README.md#1-a-zero-pool-at-every-clock-forces-at-least-sixteen-defect-active-physical-rows) depends only on actual \(F_6,F_7\), not on its use of the all-zero-pool hypothesis for later ordinary bands. It gives \(F_6=K\oplus w\mathcal P_1(c)\), \(F_7=K\oplus w\mathcal P_2(c)\). Use the prefix through the first three distinct nonzero unmasked physical clocks \(a_1,a_2,a_3\). For a degree-at-most-five polynomial \(p\) vanishing on the unmasked clocks in the prefix, subtract its scalar values on the mask by an actual vector in \(F_5=K\). The resulting input and its \(A\)-image are zero through the prefix. Hence the grade-six discrepancy has unmasked pivot values \(-Jp(a_j)\).

* If no unmasked origin occurs in that prefix, take \(p=\prod_j(x-a_j)q(x)\), \(\deg q\le2\). The three integration values have rank three: simultaneous zero gives the primitive a zero at \(0\) and three double roots, impossible in degree six. The unmasked \(F_6\) trace has rank at most two.
* If an unmasked origin occurs, multiply the same mask polynomial by \(x\), now with \(\deg q\le1\). The integration values have rank two by four distinct double roots. But the grade-six discrepancy is zero at that origin, and \(w\) there is nonzero since \(L_7(0)\ne0\) and \(L_7(c)\in F_7\). Thus the affine head multiplier must have zero constant coefficient, so the three values have rank at most one.

This excludes the other equality \(F_5=K\). The only remaining ranks are therefore \(f_5=4,\ \dim K=\dim U=5,\ f_4=3\); strict earlier pure growth and the nonzero original quadratic give \(f_2=1,f_3=2\). Moreover the literal first row is a joint ghost: \(c_1\ne0\) (otherwise the first row is zero and the pure \(L_7(c)\) cannot take its nonzero value at zero), and the original \(g=A\mathbf c-\mathbf c^{\odot2}/2\in F_2\subset K\) has \(g_1=c_1^2/2\ne0\). At least thirteen numerical \(d\) pools are nonzero by the separate theorem. With five joint ghosts and at most one clean row this leaves exactly fourteen or fifteen physical \(d\)-active rows; this does not assert all those rows have distinct clocks.

## Replay

Both modes check the fixed Gaussian exact products and the small rank allocation. The actual grade budgets, real Gram, and physical prefix arguments above are mathematical rather than a new Lean-native result.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
