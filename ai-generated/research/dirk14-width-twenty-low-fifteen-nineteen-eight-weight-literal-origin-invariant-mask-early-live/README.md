# An invariant mask forces three live initial proper heads

In the normalized real width-twenty DIRK14 seven-pair chart with \((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\), assume eight ordinary nonzero weights, a weighted literal first class, and clock-invariant \(U=F_6^0\subset K\). Then the sixth head is nonzero at all first three distinct nonzero retained base-live debuts in physical order. In particular, none of those three physical rows is ordinarily weighted. This is an exclusion of the early-dead branch for invariant masks, not of the whole invariant chart.

## 1. The actual one-clock cut

The [normalized mask flag](../dirk14-width-twenty-low-fifteen-nineteen-seven-pair-mask-prefix/README.md) gives the invariant rank-five mask space \(K\) of genuine unweighted class indicators and \(U=\ker_K\alpha\) of rank four. If \(CU\subset U\), then \(\alpha\circ C\) is a scalar multiple of \(\alpha\): it kills the codimension-one kernel. Thus any indicator with a nonzero coefficient under \(\alpha\) has one fixed numerical clock \(\sigma\), even if several physical indicators have that clock.

Let \(a,b,r\) be the three distinct nonzero retained base-live labels at these first three proper debuts, taking \(r\) as a proposed dead-head label, with no restriction on its physical position among the three. The unmasked proper labels are precisely the nonzero weighted class clocks, since the literal origin is weighted, other unweighted classes are masked, and the retained later raw of a masked dirty pair is scalar-dead. By the [one-parameter hull](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-parametric-chronology/README.md), the three labels are distinct roots of \(W_T=J_7+TJ_6\). Put
\[
             G(x)\coloneqq x(x-a)(x-b)(x-r),\qquad
             p_0\coloneqq(x-\sigma)G,\qquad p_1\coloneqq x p_0.
\]
Both inputs have degree at most six. They vanish at \(\sigma\), so each genuine prefix mask compensation belongs to \(U\): all indicators with \(\alpha\ne0\) have zero coefficient. They also vanish at zero and the three proper labels. Subtracting the full physical prefix mask values therefore makes both actual inputs zero through the third proper debut, including zero values on both raws of masked pairs whose first raw occurred in the prefix.

The real pure grade-six advance and degree-six scalar primitive law put both compensated discrepancies in \(F_7\). After projection along \(K=F_7^0\), this space is the head times affine clock polynomials. On the three proper rows the projected discrepancies are exactly the negatives of the primitives at the respective clocks. Hence if the projected head is zero at \(r\), then \(\mathcal Jp_0(r)=\mathcal Jp_1(r)=0\), where \(\mathcal Jp(x)=\int_0^x p(s)\,ds\). On an unmasked proper row the projected head is the actual head. If \(I_j=\mathcal J(x^jG)(r)\), we obtain \(I_1=\sigma I_0,\ I_2=\sigma I_1\) and thus
\[
                              I_0 I_2-I_1^2=0 .
\tag{1}
\]
No division by any primitive or any head coordinate has entered the argument.

This invariant mask hypothesis is automatic in the particular two-exterior case, independently of any chronology join. Indeed two weighted exterior singletons leave six weighted dirty labels and four exterior ghost axes. As in [seven-pair normalization](../dirk14-width-twenty-low-fifteen-nineteen-seven-zero-pool-all-pairs/README.md#1-all-genuine-fifth-inputs-are-constant-on-each-dirty-fibre), the true \(F_4\) trace on the dirty support is a polynomial of degree at most four. It vanishes at the six distinct weighted dirty labels since all \(F_6\) values there are zero. Thus \(F_4\) is supported on the four ghost axes, and so is \(U=F_5+CF_5\) with \(F_5=F_4+CF_4\). Dimension four gives equality with their coordinate span, which is clock-invariant. The argument also applies to other invariant \(U\) irrespective of how its support is distributed.

## 2. A small norm accounting for all physical orders

Let \(s=a+b\) and \(p=ab\). Integrating \(x^jG\) after \(x=ry\) gives
\[
 I_j=\frac{r^{3+j}}{420}K_j,\qquad
 K_j=-\frac{420\,r^2}{(j+4)(j+5)}
       +\frac{420\,rs}{(j+3)(j+4)}-\frac{420\,p}{(j+2)(j+3)}
       \quad(j=0,1,2).
\]
The sign of \(r\) does not change this oriented polynomial identity. Because \(r\ne0\), (1) implies the following cleared quartic vanishes:
\[
 \begin{split}
 D(a,b,r)&\coloneqq (K_0K_2-K_1^2)/7\\
          &=2r^4-8r^3 s+23r^2p+7r^2s^2-35rsp+35p^2 .
 \end{split}
\]
Form \(N(T)\) by multiplying \(D\) over all roles, one distinguished root index \(r\) and an unordered pair of other root indices \(a,b\). This includes every physical ordering: the dead-head label is distinguished, and the other two positions can be exchanged because \(D\) is symmetric in \(a,b\). There are \(7\binom62=105\) factors. The product is symmetric in the seven roots and is a polynomial in \(T\) with coefficients in \(\mathbb Z[1/6435]\) by the fixed-leading monic hull. In any residue calculation the factors are still counted by indices, not by distinct residue values.

As \(T\to+\infty\), six roots approach the simple roots of \(J_6\) and one root has size comparable to \(T\). The 60 factors using only bounded roots stay bounded. The 15 factors with unbounded distinguished root are \(O(T^4)\). The other 30 factors have the unbounded variable in \(a\) or \(b\), and \(D\) is at most quadratic separately in either of those variables, so they are \(O(T^2)\). Thus \(\deg N\le15\cdot4+30\cdot2=120\).

Both exact modes interpolate \(N\bmod p\) at \(p=127,137\), with full degree 120 and the following irreducible-factor degrees:
\[
            [5,10,37,68]\quad\text{and}\quad [2,118],
\]
all multiplicity one. Neither prime divides \(6435\); after clearing rational denominators, their leading coefficients are units, so the primitive integer part has the same degree and modular factor degrees. Gauss's lemma preserves the degree of each possible rational factor in these two reductions. A proper factor at \(137\) would have degree \(2\) or \(118=120-2\). Neither is a subset sum of the degrees at \(127\). Hence \(N\) is irreducible over \(\mathbb Q\).

## 3. A forbidden quadratic place for every root

Use \(u^2-u+2=0\) over \(\mathbb F_{19}\) and \(t=1-2u\), whose minimal polynomial is \(t^2+7=0\). The degree-seven \(W_t\) has seven distinct nonzero roots with factor degrees \(1,1,2,3\) over the quadratic field. The two modes each check that exactly one of the 105 factors vanishes at \(t\), and
\[
                             N(t)=0,\qquad N'(t)=18 .
\]
They use first-order root equations in the exact ring of dual numbers; the root variation is \(-J_6(r)/W_t'(r)\), with safe units from the square-free grid. The equality concerns the reduced polynomial \(N\), since the norm exactly multiplies the factors on the lifted monic root list.

The coefficients of \(N\) are \(19\)-integral, so Hensel's lemma lifts that simple root to the unramified quadratic extension of \(\mathbb Q_{19}\). Irreducibility gives a field isomorphism from the field of any characteristic-zero root \(\theta\) of \(N\) to the field of the lift over \(\mathbb Q\). Pulling back the place gives \(t\) in the residue field of \(\mathbb Q(\theta)\), and that field is exactly \(\mathbb F_{19^2}\) because it is contained in the residue field of the unramified extension. Extend the valuation to any full tableau coefficient field, first along a transcendence basis if necessary. No ordered-field embedding of the actual tableau is used.

An actual invariant-mask tableau with an early-dead head gives \(N(\theta)=0\), so the resulting place falls under the [square-free quadratic place exclusion](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-squarefree-quadratic-complete/README.md). This is a contradiction. Hence all first-three heads are live. Since every true \(F_6\) vector is zero at ordinary weighted raws, those three physical rows are necessarily unweighted. No restriction is asserted at the fourth or later debut.

## Replay

Both modes use the split and interpolation infrastructure of the pinned comparison-norm source. They evaluate either the explicit quartic or the determinant of the three primitive coefficients, and use independent interpolation methods. This replay is small and does not rerun the square-free quadratic sweep.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
