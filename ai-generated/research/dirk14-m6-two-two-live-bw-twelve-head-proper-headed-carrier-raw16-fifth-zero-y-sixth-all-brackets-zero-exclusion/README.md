# Real DIRK14: the three true sixth brackets cannot all vanish

**Scope.** Original real ordinary width-19 lower triangular order-14 RK, full \(E_{11}\), actual \(M_6(2,2)\) with live numerical \(q,bw\) pools, twelve actual heads and escaping fourth, unique proper formal headed mark, proper shared headed carrier and its literal weighted inverse retained raw16. Retain the original two actual fifth zeros \(A_{13,13}=A_{15,13}=0\); keep raw19 and compensate only the earlier pivot18. For its literal new exterior sixth raw12, **the simultaneous zero** \(V_P(z)=W_f(z)=V_f(z)=0\) is excluded. This does not exclude \(V_P(z)=0\) with either of the other two brackets nonzero. No assumption is made about the sixth diagonal and no stronger stage bound is claimed.

## 1. Actual primitive zeros yield two low-degree necessary resultants

Use the [true two-zero earlier fifth equation](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-fifth-zero-y-zero-sixth-leading-degeneracy-exclusion/README.md#1-the-possible-loss-of-degree-is-an-actual-joint-vanishing) \(F(x,\omega)=0\), with \(\omega^2x^2(x+1)\) removed from its exact rational numerator. The same guard and true earlier \(B_v\) law earn exactly that equation before the sixth. By the [linear-factor exit](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-fifth-zero-y-sixth-linear-factor-exclusion/README.md), \(T=3(x-1)^2\omega-(7x^2-19x+7)\ne0\). By the [whole leading-drop exit](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-fifth-zero-y-sixth-leading-x-exclusion/README.md) the prior \(F\) has nonzero \(\omega^8\) coefficient at the actual \(x\). These two exclusions have no additional diagonal hypothesis at raw12.

Let \(P=X(X-1)(X-y)(X-u)(X-v)\) and \(f\) be the anchored degree-at-most-four polynomial interpolating the four earlier physical ratios \(B_s\) at \(1,y,u,v\). The [three original paid bracket reads](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-fifth-zero-y-sixth-primitive-differences/README.md) give exactly
\[
 B_z(V_P(z),W_f(z),V_f(z))=(I^2P(z),I^2 f(z),I^3 f(z)).
\]
If the three brackets vanish, the three right-hand values vanish, even when \(B_z\) has arbitrary original sign. Since the actual sixth \(z\ne0\), it is a common root of the ordinary polynomials
\[
 J_P=\frac{I^2P}{X^3},\qquad J_f=\frac{I^2f}{X^3},\qquad K_f=\frac{I^3f}{X^4}
\]
of degrees at most \(4,3,3\), respectively. These are exact anchored divisions in the polynomial ring before evaluating \(z\). No leading coefficient or possible repeated root at the sixth is divided away. In particular the fact that \(z\) is a multiple nonzero root of \(K_f\), since \(J_f=4K_f+XK_f'\), does not require that \(K_f\) actually be cubic.

Clear coefficients with only known unit denominators. The two padded \(X\)-resultants are \(\operatorname{Res}_X(K_f,J_f)\) and \(\operatorname{Res}_X(J_P,J_f)\). In either case a finite common root makes the corresponding padded Sylvester determinant zero even if a leading degree drops: the powers of that finite root annihilate all polynomial rows. Nothing sufficient is inferred about the sixth from a resultant by itself. Before the next projection remove only exact factors supplied by the physically nonzero \(T\) or the following earlier guards, with their known nonzero coefficient denominators:
\[
 x,\ x-1,\ x+1,\ x-2,\ 2x-1,\ \omega,\ \omega+1,\ q_2,\ d_*,
 N,\ H,\ u,\ u-1,\ u-x,\ u-y,\ v,\ v-1,\ v-x,\ v-y,\ v-u,\ B_v,\ \text{fourth slope}.
\]
These and the earlier exposure ratios \(B_1=-L(1),B_y=-L(y)\) are the same genuine previous nonzero calibrations as in the parent packets. The resulting two exact \((x,\omega)\) polynomials have bidegrees \((118,81),(86,62)\); these are checked in both modes.

## 2. The original characteristic-zero fibres give three explicit clock clashes

Take both padded \(\omega\)-resultants against the exact prior \(F\). Their \(x\)-degrees are \(2043,1538\), and their exact common gcd has degree \(1325\). The full primitive factors and multiplicities are listed by ascending coefficients in [checks.py](checks.py); the whole product is checked, including its quotient degrees and cofactor coprimality. The factors other than the three below are excluded by:
- the earlier \(x,\ x\pm1,\ x-2,\ 2x-1,\ q_2,\ d_*\) guards;
- \(x^2-x+1>0\) for real \(x\);
- the already proved genuine leading-drop exit, for \(x^2-3x+1\) and \(x^3-4x^2+6x-5\).

For each of the remaining three irreducible \(x\) factors (in ascending-coefficient format in the source), specialize **all three actual cleared \(\omega\) equations**, \(F\) and both reduced padded \(X\)-resultants, over its original rational number field. Their only possible finite common root violates the indicated original earlier clock gap:
\[
\begin{array}{c|r|l}
\text{factor} & \deg x & \text{forbidden exact clock identity}\\\hline
F_6 & 6 & v=x\\
F_{14} & 14 & v=1\\
F_4 & 4 & u=y .
\end{array}
\]
The checker verifies each exact root representation in the original \(\mathbb Q[x]/F_{\deg x}\), verifies the indicated original rational gap **numerator** vanishes at that exact root, and synthetically strips its full exact multiplicity from each specialized equation in characteristic zero. At an actual tableau all those denominators are already nonzero, so the gap itself would vanish. All clocks here are normalized: the coincidences would identify physical raws (13,16), (13,17), and (14,15), respectively, not introduce a repeated literal terminal. These are physical coincidences, not modular discards; one never infers an exact zero gap from only a residue coincidence.

To check there is no missing finite \(\omega\), the three stripped equations in each field have constant joint gcd. The replay verifies this with a tame prime: the defining irreducible \(x\) factor has unit leading coefficient and a simple chosen root, the exact root representation has \(p\)-integral coefficients, and at least one nonzero stripped equation retains its full specialized degree. A simple-root Hensel lift embeds the original field into \(\mathbb Q_p\). Every monic common factor would have integral coefficients under this embedding, because it divides a polynomial with unit leading coefficient; thus it reduces to a monic factor of the same positive degree dividing all three residue polynomials. Their residue gcd is 1. Full exact field Euclidean reduction gives the same three degree-one original gcds as a secondary audit. Therefore the sole exact roots above cannot yield an admissible earlier bank. In the remaining genuine sixth whenever \(V_P(z)=0\), at least one of \(W_f(z),V_f(z)\) is nonzero; those cases use a different actual read and are not settled here.

## Replay

Standard uses the actual cardinal primitive, padded FLINT determinants and integer-polynomial gcd. Direct uses Newton interpolation, a distinct earlier measured-ratio expression for \(F\), and fraction-free Sylvester elimination on the first two determinants. It verifies the two big norm quotients independently from signed scalar integer subresultants and the 2079 and 1557 integer samples needed for their exact padded degree bounds 2078 and 1556; its exact interpolation works on the quotient by the recorded degree-1325 factor. The scalar evaluation retains both possibilities of a padded leading-degree drop before forming the ordinary resultant. Both modes explicitly check the three exact forbidden roots, root-removal multiplicities, and degree-preserving residual field places. FLINT is needed for the sparse coefficient ring in both modes; the second, independent outer direct projection uses Python integer subresultants.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
