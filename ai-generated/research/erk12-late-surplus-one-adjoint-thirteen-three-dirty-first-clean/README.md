# The first nonzero clean clock must repeat the third dirty clock

**Theorem.** In the real nineteen-stage [thirteen-clock five-dirty chart](../erk12-late-surplus-one-adjoint-thirteen-five-dirty-finite/README.md), exactly three distinct dirty abscissae occur before the first nonzero clean stage. The clock of that stage is the **third** of these three distinct dirty clocks. In particular it is one of the two mixed recipients, not the purely clean half clock. Normalizing by the minimal donor and naming the first nonzero clean label \(a\), at most **216 ordered mixed pairs** remain. This replaces the earlier 22,216-pair upper count on the same five-dirty chart. Neither count is a count of methods.

The repetitions here concern numerical labels: clean zeros and repeats of previously seen dirty labels can intervene between the two stages at \(a\). No inference that they are physically consecutive is needed.

## The actual four-point row excludes the entire fourth-dirty route

Use the normalization and amplitude polynomial \(P\) from the plane-curve census. The five dirty labels are the three fixed Gaussian ratios, and two unknown distinct mixed labels \(a,b\). The only other nonzero clean label outside the fixed set is the known half ratio \(k=(1-u/2)/t\). The first positive clean fixed clock requires at least two earlier nonzero clean nonfixed labels. Hence the first nonzero clean clock \(w\) is either \(k\), or (by naming the mixed labels) \(a\).

For every real tableau the first clean row satisfies
\[
 C_w(a,b)\coloneqq 6P_0+4P_1w+3P_2w^2=0.                             \tag{1}
\]
This is the true primitive of \(xP(x)\) at \(w\), divided by \(w^2/12\); the polynomial has degree two in \(b\). By the previous structural theorem, exactly three or four dirty labels precede \(w\). Assume four, in original order. Their first three enforce the real inlet determinant \(N=0\), and the first-three divided-difference determinant \(D=0\) from the fourth-dirty alternative. There is an additional independent constraint when the fourth label is specified: the original four dirty rows give
\[
 M\coloneqq\det\left(P(x_i),\ x_iP(x_i),\ x_i^2P(x_i),       \int_0^{x_i} zP(z)\,dz\right)_{1\le i\le4}=0.                 \tag{2}
\]
This follows because the integral agrees with \(P\) times a quadratic at all four actual dirty rows, before any clean nonzero predecessor. The fourth dirty label is one of the two unused labels, not a free parameter.

Eliminate \(b\) from (1) and (2) **in characteristic zero**. Specifically, take the resultant \(\operatorname{Res}_b(C_w,M)\), then exactly remove known forbidden factors \(a=0\) or a Gaussian-ratio collision. Only proved label-collision factors were divided from \(M,N\) themselves. The remaining projected polynomial preserves its degree in \(a\) at the compatible good place; its leading coefficient is a unit. Both \(\operatorname{Res}_b(C_w,N)\) and \(\operatorname{Res}_b(C_w,D)\) must vanish at the same true \(a\). Every nominal degree in the eliminated variable is checked before computing the reductions, so these are the reductions of the actual resultants even when their evaluations at an individual \(a\) are singular. The common gcd is one for **120** ordered cases with \(w=a\) and **3,000** with \(w=k\). This excludes four dirty predecessors in characteristic zero, without assuming \(b\) is locally integral.

## Three dirty predecessors determine the first clean label

Let \(F(x)\) be the cubic from the first-three alternative, so that \(F(\mathbf c)-s_3\mathbf d\) is zero on every predecessor of the first clean stage in this case. Write \(F(x)=Q_0x+Q_1x^2+P_0x^3\). In addition to (1), that clean stage therefore gives
\[
          6Q_0+4Q_1w+3P_0w^2=0.                                     \tag{3}
\]
Compute the characteristic-zero resultant of (1) and (3) in \(b\), again exactly removing only forbidden factors in \(a\). Its degree is preserved at the good place. An admissible \(a\) must also annul \(\operatorname{Res}_b(C_w,N)\).

* For \(w=k\), the projected gcd is one in all 25 half-ratio cases and all 60 ordered first triples.
* For \(w=a\), the projected gcd is one whenever the third dirty label is **not** \(a\): 48 of 60 orders. For the six orders whose two companions are Gaussian the gcd has degree six, and for the six with the other mixed recipient among the companions it has degree twelve. These are upper bounds on the number of possible \(a\)'s in characteristic zero, since the first projected polynomial is degree-preserving. Even counting repeats across orders there are at most \(6\cdot6+6\cdot12=108\) such values. The three \(b\)-coefficients of (1) for \(w=a\) have gcd one (with a degree-preserving reduction), so for each admissible \(a\) it is a nonzero polynomial and supplies at most two possible \(b\)'s.

This is a restriction on the real clocks in tableaux, not an assertion that all 216 pairs are real, admissible or realized. The six-dirty branch remains separate. The unrestricted real bound remains 19–20. Run the shared verifier `python3 ../../tools/verify-inputs-v1.py .` at revision `0a2ba11be6c558fc3bb2c641fe80586041818df7`, then `python3 check.py | diff -u check.expected.txt -` with SymPy and python-flint. This packet contains a written proof and exact arithmetic, not a new Lean theorem.
