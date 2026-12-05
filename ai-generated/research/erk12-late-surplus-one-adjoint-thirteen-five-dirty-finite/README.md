# Exactly three or four dirty predecessors, and a finite census at five dirty clocks

**Thirteen-clock theorem.** In the real nineteen-stage [mixed-recipient chart](../erk12-late-surplus-one-adjoint-thirteen-fixed-mixed-closure/README.md), suppose exactly five distinct clock labels carry the forward quadratic defect. The known half clock is purely clean. All thirteen numerical abscissae range over a finite algebraic set. More precisely, after dividing each clock by the minimal donor clock, the two ordered mixed recipients have at most **22,216 candidate pairs**, across every possible initial order of the dirty labels. This upper count over complex candidates is not a tally of methods. No claim of finiteness of all tableau coefficients is made.

The main point is a sharper structural restriction that does not require thirteen clocks, a minimal donor, or knowledge of the value of the fourth dirty clock.

## Obtain a second equation using only the first three dirty clocks

Work over a characteristic-zero field. Assume the genuine forward defect \(\mathbf d\coloneqq A\mathbf c-\mathbf c^{\odot2}/2\) equals a single nonzero polynomial \(P(c_i)\), of degree at most two, on all of its nonzero components (the dirty stages). Assume that some clean stage has nonzero clock. The stage conditions used here are \(F_3=\mathbf d\mathcal P_1(C)\), \(F_4=\mathbf d\mathcal P_2(C)\), as established in the [chart](../erk12-late-surplus-one-adjoint-thirteen-clock-mixed-recipients/README.md). Concretely, \(A\mathbf d\) is a linear polynomial in the clock times \(\mathbf d\), and \(AC\mathbf d\) is a quadratic times \(\mathbf d\). For a polynomial \(h\) of degree at most two or three, respectively, the vector
\[
    A h(\mathbf c)-\left(\int_0^{c_i}h(x)\,dx\right)_i
\]
is a linear or quadratic in the clock times \(\mathbf d\), respectively. These are just the stage moment identities; integrals here are formal polynomial primitives.

**Exactly three or four distinct dirty clocks precede the first nonzero clean clock \(w\), and \(P_0=P(0)\ne0\).** With at most two dirty predecessor labels, the vanishing of \(A\mathbf d\) and \(AC\mathbf d\) at that clean row kills both grouped dirty transfers. Its clean predecessors are zero-clock. Consequently \((A\mathbf c)_i=0\), contradicting \(w^2/2\ne0\).

First suppose \(P_0=0\). Then all dirty labels are nonzero and \(P(\mathbf c)-\mathbf d\) vanishes on every predecessor through the first nonzero clean row. Its primitive \(\int_0^xP\) agrees with \(P(x)\) times a single linear polynomial at the first three distinct dirty labels. It also agrees at zero, so the equality is a polynomial identity of degree at most three. For \(P(x)=b x+c x^2\) with \(bc\ne0\), the integral at its nonzero root \(r=-b/c\) is \(br^2/6\ne0\), which forbids divisibility. The remaining possibilities are monomials; their primitives cannot vanish at the nonzero clean clock, though the same actual stage identity requires this. Thus \(P_0\ne0\).

Independently of the values at clean zero, \(C(P(\mathbf c)-\mathbf d)\) vanishes on every predecessor up to the first clean nonzero clock. Hence \(I(x)=\int_0^x yP(y)\,dy\) agrees with \(P(x)\) times a quadratic at every preceding dirty label, and \(I(w)=0\). Five distinct dirty predecessors would give a polynomial identity of degree at most four. Since \(P_0\ne0\), divisibility of \(I\) by \(P\) makes \(P\) divide \(I(x)/x^2=P_0/2+P_1x/3+P_2x^2/4\). These polynomials have the same degree; comparing coefficients leaves only a constant \(P\), which contradicts \(I(w)=0\). This proves the count.

To avoid introducing a new free parameter for the next event, let \(x_1,x_2,x_3\) be the first three distinct dirty labels and \(s_1,s_2,s_3\) their elementary symmetric functions. Define
\[
 F(x)\coloneqq P_0\prod_{i=1}^3(x-x_i)+s_3P(x)
       = Q_0x+Q_1x^2+P_0x^3,\qquad
 Q_0\coloneqq P_0 s_2+s_3P_1,\quad Q_1\coloneqq-P_0s_1+s_3P_2.       \tag{1}
\]
Then \(F(\mathbf c)-s_3\mathbf d\) vanishes both on clean zeros and on dirty stages of the first three labels. Its image under \(A\) vanishes through the first new event. Consequently \(J(x)=\int_0^xF(y)\,dy\) agrees with a quadratic in the clock times \(\mathbf d\) at those rows, just as \(I(x)\) does.

* **First clean next.** Both \(I(w)\) and \(J(w)\) vanish. Since \(w\ne0\), the two quadratic polynomials \(I(X)/X^2\) and \(J(X)/X^2\) have zero resultant.
* **Fourth dirty next.** Let \(L\) be the monic polynomial with roots the first four distinct dirty labels. Write \(D_j=\sum_i x_i^j/[P(x_i)L'(x_i)]\), summing now over all four. The third divided difference kills quadratics. Applying it to \(x^2,I/P,J/P\) on these four labels gives
\[
 \begin{pmatrix}
 P_0&P_1&P_2\\ P_0/2&P_1/3&P_2/4\\ Q_0/2&Q_1/3&P_0/4
 \end{pmatrix}
 \begin{pmatrix}D_2\\D_3\\D_4\end{pmatrix}=0.                       \tag{2}
\]
The column is not zero: otherwise \(x_i^2/P(x_i)\) is constant on all four points, by the rank-three Vandermonde on \(1,x,x^2\) and its standard divided-difference null vector. The degree-two polynomial identity \(x^2=kP(x)\) would contradict \(P_0\ne0\). Therefore the determinant in (2) vanishes. **Its entries involve only the first three dirty labels**, not the fourth. For instance it excludes the entire fourth-dirty-next route when \(P\) is linear and nonconstant.

## Apply the alternative to two unrestricted mixed clocks

At thirteen clocks and five dirty labels, the two mixed recipients are both nonfixed. Divide clocks by the minimal donor \(t\ne0\), and represent the mixed pair by the two indeterminates \(a,b\). The other dirty labels are the three known Gaussian ratios \((1\pm\sqrt{15}/5)/2,1/2\). Scaling all clocks, with \(A\) and \(\mathbf d\) scaled in degrees one and two, does not change the necessary vanishing conditions above. The amplitude polynomial is known up to scalar from
\[
      \int_0^1 x^j(x-a)(x-b)P(x)\,dx=0,\qquad j=0,1.                   \tag{3}
\]
These two rows always have rank two on the admissible real set. The first row cannot vanish (test \((x-a)(x-b)\) itself). A dependency would force a cubic multiple of \((x-a)(x-b)\) to be the unique monic Gauss cubic for \([0,1]\); this would make the off-triple \(a,b\) Gauss nodes. Use the cross product of the rows for \(P\).

For each of the 60 possible ordered first triples, the [true first-three tableau inlet](../erk12-late-surplus-one-adjoint-thirteen-five-dirty-variable/README.md) is one bivariate polynomial \(N(a,b)\). The clean resultant or the fourth-dirty determinant yields a second polynomial \(H(a,b)\). Remove from \(N\) only linear factors for proved-impossible clock collisions, by exact characteristic-zero division over \(\mathbb Q(\sqrt{15})\). At a split place over \(10,000,019\) we verify preservation of total degrees and gcd one for each of the resulting **120 pairs**. This proves that the characteristic-zero curves share no component. Indeed a primitive nonconstant factor of \(N\) over the local discrete valuation ring retains its full degree under reduction, by degree preservation for the product; a common factor would therefore survive in both reductions. Coprimality over the coefficient field also gives geometric coprimality after algebraic closure.

Affine Bézout bounds each finite intersection by \(\deg N\deg H\). Their sum is 12,916 for first-clean and 9,300 for fourth-dirty. Finally neither mixed label can itself be the known half \(\tau=1-u/2\): with one label \(\tau\) fixed and the other still completely free, the existing exact one-variable stage test rejects every one of 1,500 first-clean and 3,000 fourth-dirty choices. Since the Gauss triple is purely dirty and there are no other dirty labels, \(\tau\) is purely clean. The ten fixed/Gauss labels, this half clock, and the finite mixed pair exhaust all thirteen.

This leaves the five-dirty chart finite in its **clock sets only**. Six dirty clocks with two nonfixed mixed recipients, or a solitary dirty clock, remain separate. The unrestricted real stage interval stays 19–20. Run the shared verifier `python3 ../../tools/verify-inputs-v1.py .` at revision `0a2ba11be6c558fc3bb2c641fe80586041818df7`, then `python3 check.py | diff -u check.expected.txt -` with SymPy and python-flint. This is exact arithmetic and a written proof, not a new Lean result.
