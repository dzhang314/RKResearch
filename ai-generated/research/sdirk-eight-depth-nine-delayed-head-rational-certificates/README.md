# Original rational witnesses for full-chain head detection

**Claim.** All four entire characteristic-zero candidate algebras in the [single-pencil delayed-head proof](../sdirk-eight-depth-nine-delayed-head-single-rank-pencil/README.md) admit explicit inverses for every reconstruction pivot, all 15 pairwise clock differences, both nonlinear square separators, and both nodal integrals. Neither a good prime nor a selected algebraic or real embedding is needed. This gives another exact arithmetic proof of the same **two individually nonzero heads** for an order-eight strict SDIRK tableau with at most ten stages and a nine-edge path ending at an individually nonzero output weight. It does not exclude such a path by itself. The physical argument is the linked written proof; this packet is not an end-to-end native Lean theorem.

## From original coefficients to a small algebra

Let \(g\ne0\) be the common diagonal, \(u\) the normalized first clock shift on a side whose head is assumed lost, and \(Y\) the opposite shift. The local physical proof, before this arithmetic, gives \(u\in\{1,2\}\). Two original cubics \(M(g,u,Y)\) and \(L(g,u,Y)\) vanish by the three-edge coupling and the two-site determinant. The integer projection in the [original table](../sdirk-eight-depth-eight-adjacent-singleton-rank-pencils/README.md) is \(\operatorname{Res}_Y(M,L)=56g^2 S(g,u)\). It remains valid for a common affine root at a degree drop. At the two values of \(u\), respectively, \(S\) is a nonzero constant times \(g^{12} f_{1,3}^2 f_{1,12}\) or \(g^{24} f_{2,3}^2 f_{2,12}\). Only \(g=0\) is discarded. The earlier packet independently recovers both complete original specializations by direct integration and 49 padded determinant evaluations each.

For each \(f=f_{u,d}\), work in \(K=\mathbb Q[X]/(f)\). Write \(M=\sum m_jY^j,\ L=\sum l_jY^j\) after setting \(g=X\). Both cubic leading coefficients and the quadratic coefficient of \(m_3L-l_3M\) are units in \(K\). Normalize the latter difference to a monic quadratic \(Q\). If \(d=3\), use \(h=Q\) **without selecting either opposite root**. If \(d=12\), the remainder of \(M\) modulo \(Q\) is linear with a unit linear coefficient; take its monic associate \(h\). Thus every physically possible \(Y\) induces a homomorphism from \(T=K[Y]/(h)\). Conversely both original cubics vanish identically in all four \(T\). Their respective ranks over \(\mathbb Q\) are \(6,12,6,12\), not root counts or numbers of tableaux. Irreducibility, separability and splitting of the opposite polynomial are not required.

For each distinct inverted base polynomial \(a\), the archive gives \(s,t\in\mathbb Q[X]\) with the **unreduced** identity \(as+ft=1\). For a quadratic \(h=Y^2+h_1Y+h_0\), the norm of \(a+bY\) is its product with \(a-bh_1-bY\). The generator checks this product is scalar and inverts it by a recorded base identity. Independently, the verifier clears all denominators and checks every coefficient of every integer Bézout identity by plain convolution. There are 37, 37, 34 and 34 distinct identities. A further 33 explicit element–inverse products per algebra identify the physical quantities by role:

- the twice-hopped sandwich \(D\) and all 15 pairwise differences among the six recovered clocks;
- six diagonal pivots of the triangular moment array and six endpoint products \(r_iH_i\);
- the defects in each of the last two coordinates after fitting the square on the first four, and the two nodal integrals;
- the determinant of the original four-row fitting matrix.

Every claimed unit maps to a nonzero value under every specialization to a characteristic-zero field.

## Why the separators are physical

Use opposite head profile \(\phi_Y(1-x)\) against front profile \(\phi_u(x)\). At a lost head \(H\), the original support and the consecutive taps give \(D\ne0\Rightarrow H_4\ne0\); the local \((C-qI)H=\tau NH\) identity gives \(c_4=q\). The two singleton sandwich marks recover \(c_5,c_6\). The last three clocks are already fixed by \(g,Y\). For each \(j=0,\ldots,5\), \((rN^{5-j})_iH_i\) on the six-site suffix is supported on its first \(j+1\) rows, and its moments through degree \(j\) are paid. The 15 differences and the diagonal pivots make the six-stage recovery unique. The verifier uses the binomial expansion of \((J-gI)^n\), not the generator's polynomial integration or Vandermonde solve, to check all 21 moment equations. It checks every strict tap by the undivided weighted row equation and checks every reflected tap after cross multiplication.

In the opposite normalized prefix, put \(A^\#=gI+N^\#\), \(R^\#=C^\# A^\#-A^\# C^\#-(A^\#)^2\), \(d^\#=A^\#c^\#-(c^\#)^2/2\). Form four genuine columns by applying \(R^\#\) to \(1,c^\#,(c^\#)^2,(N^\#)^2 1\). The square \((d^\#)^2\) has a unit separating residual on **each** remaining row; the direct verifier checks both augmented \(5\times5\) determinants. In contrast, for each of the 16 length-four linear words in \(A^\#,C^\#\), subtracting its scalar-profile multiple of \((c^\#)^4\) gives a vector in those four columns over the entire algebra. Thus the elementary linear-word tests here cannot replace the nonlinear square.

When the lost head is signed the opposite prefix is ordinary, where the square has to belong to \(R E_2\). When the lost head is ordinary and \(Bd\ne0\), the actual signed square follows only via \(Bd=\alpha d'\), \(\alpha\ne0\), and \(B(d^2)/\alpha^2\) in the signed grade-four pure space. The six individual weights used for local normalization are already nonzero. When the ordinary head is lost and \(Bd=0\), the first four defects are nonzero, so their individual weights vanish. The ordinary moments force both \(\int_0^1\prod_{i=4}^9(x-c_i)\,dx\) and its first \(x\)-moment to vanish, whereas both are certified units. There is no assumption that all original weights are nonzero.

## Replay

From this directory in the repository layout, with Python and python-flint 0.9.0:

~~~
python3 -B certify.py | cmp - original-exact.txt
python3 -B direct.py | cmp - direct-exact.txt
~~~

The first route regenerates the whole rational archive and compares its **decompressed bytes**. For an optional from-empty regeneration, copy this directory to a scratch sibling with the same pinned original table available, omit the archive, then run python3 -B certify.py --emit and compare its decompressed JSON with the distributed archive. The second route reads the archive without calling the generator, a GCD algorithm, an equation solver, or a finite-field implementation. It verifies unit identities over the integers, two genuine integral cubics, an independent binomial moment calculation, reflected original matrices, augmented determinants and elementary symmetric nodal sums. In the JSON, a rational polynomial is a pair [positive common denominator, ascending integer numerators]; an extension element is its pair of reduced constant and linear coefficients. The compressed archive is 60,368 bytes.
