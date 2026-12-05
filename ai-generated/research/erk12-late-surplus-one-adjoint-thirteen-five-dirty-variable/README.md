# At thirteen clocks and five dirty labels, both mixed recipients must be nonfixed

**Theorem.** Under the [thirteen-clock mixed-recipient hypotheses](../erk12-late-surplus-one-adjoint-thirteen-clock-mixed-recipients/README.md), suppose the genuine forward quadratic defect is nonzero at exactly five labels. Then **neither** mixed recipient is a fixed Lobatto node. This eliminates an unrestricted real variable for the mixed numerical clock; it is not an experiment at a set of chosen clocks. Six dirty labels and a solitary dirty label remain separate cases.

The three Gauss labels of the minimal donor \(t\) are entirely dirty, and the other two dirty labels are the two mixed recipients. Both mixed labels cannot be fixed by the preceding theorem. Suppose one is fixed at \(a\) and the other has unknown forward clock \(v\), distinct from the fixed and Gauss nodes. On every dirty stage \(d_i=P(c_i)\) for a nonzero quadratic-or-lower polynomial \(P\). As before,
\[
 \int_0^t x^j(x-a)(x-v)P(x)\,dx=0,\qquad 0\le j\le1.              \tag{1}
\]
These two rows on the three coefficients have rank two for every allowed real \(v\). The first row cannot be identically zero, by testing the square of \((x-a)(x-v)\). A row dependency would make the monic cubic \((x-a)(x-v)(x-\ell)\) orthogonal to all quadratics, hence equal to the monic Gauss cubic on \([0,t]\), contrary to \(a\) being a fixed rather than a Gauss node. Thus their cross product represents the coefficient vector of \(P\) up to a nonzero scale everywhere in the claimed scope.

## Prove that a fourth event of either kind is impossible

Let \(a_1,a_2,a_3\) be the first three distinct dirty numerical labels in actual forward order. They must precede the first nonzero clean stage, by the two dirty moments in the preceding theorem; \(a_1=c_2\ne0\), but \(a_2\) or \(a_3\) may be zero. The scale of \(P\) is determined by \(P(a_1)=-a_1^2/2\). The incoming-row determinant (4)–(6) of that theorem now gives a polynomial equation in \(v\). The replay derives its numerator from the original three tableau rows before doing any elimination. All amplitudes at the five dirty labels are nonzero.

Beyond these three dirty labels, either a nonzero clean clock occurs before a fourth distinct dirty label, or a fourth distinct dirty label occurs first. Repeats of the three dirty labels and clean zero-clock stages cause no problem.

* **First clean.** At the first clean nonzero clock \(w\), the stage is honest through grade four since \(F_4=\mathbf d\mathcal P_2(C)\). The three grouped dirty coefficients kill both \(\mathbf d\) and \(C\mathbf d\). Thus they are proportional to \(1/[P(a_i)L'(a_i)]\), where \(L(X)=\prod_{i=1}^3(X-a_i)\). Put \(U_k=\sum_i a_i^k/[P(a_i)L'(a_i)]\). From the genuine sums on \(\mathbf c,\mathbf c^{\odot2},\mathbf c^{\odot3}\), one has \(U_1\ne0\), \(w=3U_2/(2U_1)\), and \(9U_2^2=8U_1U_3\). Also \(\int_0^w xP(x)\,dx=0\), since \(C(P(\mathbf c)-\mathbf d)\) vanished on every predecessor. Writing \(P=P_0+P_1X+P_2X^2\), the last condition is
\[
            8P_0U_1^2+8P_1U_1U_2+9P_2U_2^2=0.                     \tag{2}
\]
Both equations are independent of the chosen common denominator and polynomial scale.
* **Fourth dirty.** Write \(I(z)=\int_0^z xP(x)\,dx\). The actual vector \(AC(P(\mathbf c)-\mathbf d)-I(\mathbf c)\) belongs to \(F_4=\mathbf d\mathcal P_2(C)\). Before the first nonzero clean stage the input to \(A\) is zero. Consequently \(I(a_i)/P(a_i)\) at the first four distinct dirty clocks must agree with one polynomial of degree at most two, up to a common sign. Equivalently the four columns of evaluations of \(P,XP,X^2P,I\) have zero determinant.

## Exact characteristic-zero deflation, then a good-place proof

The coefficients of (1) and of the inlet polynomial are in \(K[v]\), where \(K\) is an explicitly verified degree-eight number field containing the five fixed interior nodes and both Gauss radicals. The field is presented in the replay by an irreducible polynomial, and the displayed square roots are checked by multiplication. Every admissible \(v\) must satisfy the first-three inlet polynomial. For each case it is nonzero. We remove from it **only factors divided out in characteristic zero** that divide a forbidden collision polynomial or an actual dirty-amplitude guard. These cannot vanish at a real solution. The implementation may use a modular gcd to decide to *try* an exact division; it does not infer characteristic-zero deflation from a modular saturation.

At a checked place above \(10{,}000{,}019\), every coefficient of the resulting inlet polynomial is integral and its leading coefficient remains a unit. Thus every candidate \(v\) is algebraic and integral there (a constant nonzero inlet already excludes the case). If a true next row existed, the reduced inlet and the corresponding reduced first-clean pair or fourth-dirty determinant would have a common root. The replay obtains gcd one for all **2,040** first-clean cases and **4,080** fourth-dirty cases, including dirty stage labels coinciding with the physical origin. No dirty weight or tap magnitude was specialized.

Run the shared verifier `python3 ../../tools/verify-inputs-v1.py .` at revision `0a2ba11be6c558fc3bb2c641fe80586041818df7`, then `python3 check.py | diff -u check.expected.txt -` with SymPy and python-flint. This is exact arithmetic and a written proof, not a new Lean certificate.
