# A twelve-clock minimal donor with several dirty clocks needs three mixed clocks

**Theorem.** On the real nineteen-stage, neutral, aligned late-surplus, full-spread chart with one adjoint escape of head length one, a single-clock second adjoint and a minimal interior compensated donor, suppose there are twelve distinct abscissae and the forward quadratic defect occurs at more than one abscissa. Exactly **three** abscissae must carry both a clean and a dirty stage.

The local feature dimensions sum to fifteen; each mixed status costs an extra dimension. The [four marked donor moments](../erk12-late-surplus-one-adjoint-fourteen-clock-resonance/README.md) force at least two mixed clocks off the donor's three Gaussian nodes, with nonzero dirty and clean transfers there. Thus it is enough to exclude two. Suppose their physical abscissae are \(a,b\). All three Gaussian sites must have nonzero dirty transfers because the four moments require at least five dirty transfer labels. All are purely dirty and their net transfers have the actual Gaussian proportions \((5,8,5)\). Outside the five required labels, only the reflected half clock and the one undetermined clock \(\xi\) can additionally be dirty: all seven fixed labels have a clean stage, so a dirty fixed label would have to be mixed.

The two mixed clocks determine the quadratic defect polynomial up to a single nonzero multiplier. In fact, writing \(t>0\) for the interior donor clock, its four marked moments and the exact three-point Gauss rule give
\[
 \int_0^t x^j(x-a)(x-b)P(x)\,dx=0,\qquad j=0,1.                     \tag{1}
\]
These rows on the coefficients of the quadratic-or-lower \(P\) are independent. The first cannot vanish by testing \((x-a)(x-b)\). A dependency would make a monic cubic divisible by \((x-a)(x-b)\) orthogonal to all quadratics, so it would be the monic Gaussian cubic. This contradicts \(a,b\) lying off the Gaussian triple. Consequently the cross product of the two moment rows is an everywhere valid projective representative \((P_0,P_1,P_2)\). Its entries are computed by the Gaussian rule, not by fitting any stage coefficient.

Let \(w\) be the first nonzero clean clock. By the [twelve-clock predecessor theorem](../erk12-late-surplus-one-adjoint-twelve-three-before-exclusion/README.md) there are four distinct preceding dirty clocks. Thus two necessary equations already concern only \(w\) and the first three dirty clocks. The first is obtained by evaluating the stage primitive of \(xP(x)\) at \(w\):
\[
                      6P_0+4wP_1+3w^2P_2=0.                          \tag{2}
\]
The second is the [fourth-dirty determinant](../erk12-late-surplus-one-adjoint-thirteen-five-dirty-finite/README.md), which does not depend on the value of the fourth clock. In terms of the elementary symmetric functions \(s_1,s_2,s_3\) of the first three,
\[
       2s_1P_0^2P_2+s_2P_0P_1P_2-2s_3P_0P_2^2
                    +s_3P_1^2P_2+P_0^2P_1=0.                        \tag{3}
\]
The eleven known abscissae alone cannot furnish those first three and \(w\): the 225,000 four-predecessor tests in the [eleven-clock proof](../erk12-late-surplus-one-adjoint-eleven-multidirty-exclusion/README.md) used only these four known labels and allowed every value of the fourth dirty clock. Therefore \(\xi\) must occur among these four. Known fixed labels, including the origin, are allowed as dirty precisely when they are mixed. A clean \(w\) can coincide with an earlier dirty label only when mixed.

We enumerate all 25 choices of donor and reflected half index, all two-element mixed subsets of the nine off-Gauss labels, and every nonzero off-Gauss \(w\): 7,200 choices. Both (2) and (3) are now polynomials in the physical variable \(\xi\). The degree of (2) is at most \(2\,\mathbf1_{\xi\in\{a,b\}}+2\,\mathbf1_{w=\xi}\). Whenever its reduction lies below that bound, the replay verifies its actual degree in characteristic zero. In 4,925 choices (2) is a nonzero constant. For the others its leading coefficient is a unit at the checked place over \(10,000,019\), so any characteristic-zero candidate is integral there. Any attempted removal of a collision or zero dirty amplitude is performed by **exact** division only. The gcd with (3) is one in all 28,350 remaining first-three tests, including those with a dirty origin. This excludes exactly two mixed labels.

The three mixed labels that the theorem forces use all fifteen local dimensions. In particular every stage feature through grade six is constant on each occupied clock/status pair. The compensated fixed-weight argument therefore makes every clean stage at a fixed clock individually truthful through grade six. Neither the three-mixed chart nor the solitary-defect chart is excluded here. The real stage interval remains 19–20.

Run the shared input verifier at revision `0a2ba11be6c558fc3bb2c641fe80586041818df7` followed by `python3 check.py | diff -u check.expected.txt -` with SymPy and python-flint. This is a written proof backed by exact arithmetic, not a Lean theorem.
