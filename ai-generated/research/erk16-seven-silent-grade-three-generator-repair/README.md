# Repair of the grade-three-generator step in the seven-silent exclusion

In the three-label, zero-weighted-quadratic real ERK16 chart, exactly seven individual nonorigin zero weights are impossible. This supplies the missing actual grade-three generator in the [published erratum](../erk16-seven-silent-grade-three-generator-erratum/README.md); the later chronological calculations themselves are unchanged.

## A tilted-line lemma

Use the original one-drop forward spaces \(W_m\) of [the silent-axis saturation theorem](../erk16-low-seed-silent-axis-saturation/README.md), with \(W_m=F_m\) for \(m=5,6,7\) and \(\dim W_{10}=10\). Assume the following actual properties in a proposed rank-one residual:

* \(V=\mathbb R\mathbf q\), where \(\mathbf q\) is the actual forward quadratic defect, a nonzero constant on its own physical one-clock support, and that support is silent.
* There is a coordinate subalgebra \(S\) containing \(W_{10}\) with \(F_8\cap S=W_8\).
* The weighted cyclic image is contained in the actual three-clock reverse \(U\), as in the saturation theorem. In particular there are two distinct nonzero clean scalar clocks off the support clocks of \(U\).

These hypotheses do not specify whether the physical support of \(\mathbf q\) is a single site or a same-clock block. Then an actual cyclic generator for the constant-polynomial line belongs to \(F_3\).

To prove this, choose an original cyclic generator \(\mathbf w\in F_5\) giving the actual degree-three trace of \(F_5/V\). The product \(\mathbf q\odot\mathbf w\in F_7\) is supported on only one clock. Its degree-at-most-five quotient polynomial must vanish on at least eight clocks, since the rank-nine cyclic \(W_{10}/V\) has at least nine nonzero distinct clock components. Thus \(\mathbf q\odot\mathbf w\in V\) and \(\mathbf w\) is constant on the support of \(\mathbf q\).

Also \(A\mathbf q\notin V\). If it lay in the line, evaluate at the first physical \(\mathbf q\)-site: strictness gives zero there, making \(A\mathbf q=0\) everywhere. The first nonzero abscissa is on this support, because its quadratic defect is minus its abscissa squared. At the first later nonzero abscissa outside the support, all preceding nonzero values are the single support clock, so the preceding \(\mathbf c\)-vector is a constant multiple of \(\mathbf q\) there. Its true \(A\mathbf c\) would vanish, contradicting \(2A\mathbf c=\mathbf c^{\odot2}\) at this nonzero clean-of-\(\mathbf q\) site. With no such outside site, \(\mathbf b^\mathsf T\mathbf c=0\) since all support sites are silent, also a contradiction.

Two actual marks from \(A\mathbf q\in F_3\) into \(F_5\) give
\[
                   A\mathbf q=p(C)\mathbf w \pmod V,
                                      \quad p\ne0,\quad\deg p\le1 .
\tag{1}
\]
This is only the degree-one bound pointed out in the erratum. If \(p\) is constant, it already earns \(\mathbf w\in F_3\) since \(V\subseteq F_2\). To exclude linear \(p\), use two genuine products with different rooted budgets:
\[
        (A\mathbf q)^{\odot2}\in F_6,\qquad
        \mathbf w\odot A\mathbf q\in F_8\cap S=W_8 .
\tag{2}
\]
The second membership uses \(S\) closed under pointwise products, and the actual \(5+3=8\) pure grade. Their quotient traces have degrees at most four and six, respectively. At any physical head outside the support of \(\mathbf q\) with \(w_i\ne0\), (1)–(2) give polynomials \(R,B\) with
\[
             p(c_i)^2w_i=R(c_i),\qquad p(c_i)w_i=B(c_i),
                                    \quad\deg R\le4,\quad\deg B\le6.
\tag{3}
\]
Their difference \(R-pB\) has degree at most seven and vanishes on at least nine distinct such numerical clocks from the genuine rank-nine \(W_{10}/V\). Thus \(R=pB\) as polynomials, and a linear \(p\) forces \(\deg B\le3\). At a head with \(p(c_i)=0\), (3) still gives \(B(c_i)=0\); we never divide by that head's multiplier.

It remains to exclude this cubic. Causally quotient the actual constant block of \(\mathbf q\) by retaining differences from its earliest original site. On these difference reads both \(\lambda=\Phi\mathbf1\) and \(\Phi\mathbf w\) are zero, and elsewhere the reads are individual. At an original \(\mathbf w\)-head the \(A\mathbf q\)-read equals \(B(x)\), including a possible root of \(p\), by (3); at every original \(\mathbf w\)-clean read it is zero. Its \(s\)-th clock marks, \(0\le s\le3\), have true unary advances in \(F_7\), since the actual input \(A\mathbf q\) is in \(F_3\). The section correction belongs to \(\Phi AV\subseteq\Phi F_3\), also zero on the original clean rows. The scalar primitives of \(B(X)X^s\) pay into \(F_7\). Thus subtracting the pure inputs from these scalar inputs gives the [same clean-only scalar equations and two clean stops](../erk16-low-label-forward-grade3-two-invariant-exclusion/README.md#2-an-exact-scalar-identity-on-the-clean-rows) for \(B\). The polynomial \(B\) is nonzero by (1) and the actual head values, so the factored cubic contradiction applies. This eliminates the tilted line.

## Apply the lemma to seven zero weights

At exactly seven nonorigin zeros the unaffected parts of the [one-axis chronology](../erk16-three-label-seven-silent-one-axis-chronology/README.md) give rank-one \(V\) equal to the literal quadratic-defect axis, the coordinate algebra \(S=W_{10}\), and \(F_8\cap W_{10}=W_8\). The actual live offseed clocks give the clean stops; original scalar quadrature has at least eight clocks with some live site and at most three numerical clocks support the reverse \(U\). Thus the lemma applies and corrects precisely the missing \(F_3\) step. The now-applicable [exact-six head pools](../erk16-seven-silent-exact-six-head-pools/README.md), [sixth-head collision](../erk16-seven-silent-sixth-head-clean-collision/README.md), and [final seventh-head contradiction](../erk16-three-label-seven-silent-complete/README.md) exclude exactly seven zeros without an extra generator assumption.

Accordingly this scoped three-label branch requires at least eight independently silent nonorigin physical stages. The unconditional stage bound is unchanged.
