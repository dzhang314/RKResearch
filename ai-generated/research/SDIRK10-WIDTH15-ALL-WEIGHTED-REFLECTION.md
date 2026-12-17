# Every all-weighted strict SDIRK10 tableau at width fifteen has ordinary adjoint reflection

**Lemma.** Let \((A,b)\) be a real strict 15-stage SDIRK tableau of ordinary rooted order at least ten, with every individual \(b_i\ne0\). Then its actual weighted adjoint, with physical stages and weights reversed, is again strict SDIRK of ordinary order at least ten. Forward and adjoint primitives also have the mixed rooted outputs through grade nine. No assumption on the quadratic defect, its rank or zero count, the numerical clocks, or the signs of the weights is required.

Let \(c=A\mathbf1\), \(C=\operatorname{diag}c\), \(q=b^{\mathsf T}\), and \(B=\operatorname{diag}b\). Let \(E_j\) be the genuine original rooted column space (stage grade is tree order minus one). The saturated width-fifteen recurrence gives
\[
 (\dim E_0,\ldots,\dim E_8)=(1,2,4,6,9,11,13,14,15).
\]
These are the ordinary-order ranks: the strict commutator \(M=CA-AC-A^2\) is lower triangular with nonzero diagonal \(-\gamma^2\), its model \(xJ_0-J_0x-J_0^2\) is identically zero, and \(ME_{j-2}\) together with \(\min(j+1,10-j)\) Hilbert-separated clock columns supplies the rank recurrence. The two parity bounds saturate width fifteen; see [the tracked recurrence](SDIRK10-FIVE-GAUSS-CLOCKS.md). In particular the cited ranks do not require a five-clock hypothesis.

For \(0\le j\le4\), every original rooted vector in \(E_j\) has a unique polynomial model through grade \(j\): equality of vectors gives equal \(j+1\) clock moments, and their Hilbert matrix is nonsingular. The map onto \(\mathcal P_j\) is split by \(p\mapsto p(c)\). Write \(F_j\) for its kernel, so \(\dim F_j=(0,0,1,2,4)_j\). The actual weighted rows \(v^{\mathsf T}B\), \(v\in F_j\), annihilate \(E_{9-j}\) by the ordinary rooted product test. They are independent under the invertible \(B\); by the displayed ranks,
\[
                  \{v^{\mathsf T}B:v\in F_j\}=\operatorname{Ann}(E_{9-j})
                    \qquad(0\le j\le4).
\]
Consequently the weighted original low flags are exactly \(q\mathcal P_j(C)+\operatorname{Ann}(E_{9-j})\).

Let \(D_j\) be the rows generated from \(q\) by right words in \(A,C\) through grade \(j\). Assign each word its reflected scalar model in the original variable \(x\), using \(J_1 h(x)=\int_x^1 h(t)\,dt\) for right \(A\) and \(x\) for right \(C\). A word of grade at most \(j\) paired against any genuine original rooted column through grade \(9-j\) has the prescribed integral: apply its right word to that column as actual original rooted operations, then move the resulting scalar primitives by the identity \(\int hJ_0 f=\int (J_1 h)f\). This uses only original ordinary order. Thus a row of \(D_j\) with model \(p\) differs from \(q\,p(C)\) by an element of \(\operatorname{Ann}(E_{9-j})\). In particular the grade-one test gives
\[
 qA=q(I-C),
\]
because the difference annihilates all of \(E_8=\mathbb R^{15}\).

The reverse inclusion of the low flags needs only dimensions. The row model of right multiplication by \(M\) is \(J_1x-xJ_1-J_1^2=0\). Hence \(D_{j-2}M\subset \operatorname{Ann}(E_{9-j})\cap D_j\) for \(j=2,3,4\). Right multiplication by \(M\) is injective. Also \(q\mathcal P_j(C)\) has dimension \(j+1\) and its intersection with this annihilator is zero, by the true Hilbert moment tests against clock columns through grade \(j\le9-j\). Starting at \(\dim D_0=1,\dim D_1=2\), this gives \(\dim D_j\ge(4,6,9)_{j-2}\) at \(j=2,3,4\). Those lower bounds meet the upper bounds from the already proved containment. Thus, exactly,
\[
                     D_j=q\mathcal P_j(C)+\operatorname{Ann}(E_{9-j})
                       =\{v^{\mathsf T}B:v\in E_j\},\qquad 0\le j\le4.
\]

Now \(N=B^{-1}A^{\mathsf T}B\) is the actual normalized adjoint, with \(N\mathbf1=(I-C)\mathbf1\) by the grade-one identity. Transpose each right word and multiply by \(B^{-1}\); its actual numerical column uses \(N,C,\mathbf1\), since \(B,C\) commute and \(q^{\mathsf T}=B\mathbf1\). Replacing \(C\) by the actual reflected clock \(I-C\) is an invertible affine change of generating operators and leaves every filtered word space unchanged. The preceding equality of rows therefore says that the actual reflected numerical word flags equal the original rooted flags through grade \(4=\lfloor(10-1)/2\rfloor\). Over \(\mathbb R\), \(10!\) and all individual \(b_i\) are units. The [half-grade reflection theorem](RK-ROOTED-REFLECTION-FROM-NUMERICAL-FILTRATIONS.md) now gives the asserted mixed outputs and ordinary order for the reflected tableau, without requiring any comparison above grade four. Reversing the actual physical stages makes \(N\) lower triangular with the same nonzero common diagonal.

This is a written, proof-only application of the tracked half-grade theorem; no new Lean or stage-width conclusion is asserted. It applies to the seven-weighted-dirty sole-clean census because all fifteen individual weights there are nonzero. It does not by itself exclude any clean position or assert the same result with dead stages.
