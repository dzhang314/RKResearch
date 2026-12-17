# Rational abscissa obstructions from output quadrature

The order conditions for bushy trees imply that the output quadrature integrates each polynomial of degree at most \(p-1\) exactly on \([0,1]\). Pool the weights at equal abscissae, retaining only pools with nonzero total. Neither triangularity, positivity, nor containment of the abscissae in \([0,1]\) is needed below. These are bounds on the number of pooled abscissae, not on the minimum RK stage count.

| Order | Minimum number of nonzero rational output pools proved here |
|---:|---:|
| 16 | 13 |
| 17 | 14 |
| 18 | 15 |
| 19 | 16 |
| 20 | 17 |

At order ten, a rational output quadrature whose support is reflection-symmetric requires at least **eight** such abscissae. An explicit positive rule attains eight for quadrature alone; no RK construction is asserted.

## Modulo eight for orders 16–20

Let \(k=p-4\). If at most \(k\) distinct rational abscissae carry nonzero pooled weight, take a degree-\(k\) product \(P\) of primitive integer linear factors vanishing on them, padding by additional rational linear factors if necessary. The exact output quadrature gives
\[
                         \int_0^1 X^jP(X)\,dX=0
                         \qquad(0\le j<p-k).
\]
The numerator of each moment after scaling by 16 lies in \(\mathbb Z_{(2)}\), so can be reduced modulo eight. A monomial of degree \(i\) then contributes \((16/2^v)s^{-1}\bmod 8\), where \(i+1=2^v s\) and \(s\) is odd.

Normalize each factor by an odd unit. Modulo four, the types are \(X+a\) for \(a=0,1,2,3\), or \(1+bX\) for \(b=0,2\). Modulo eight, each factor lifts from its displayed representative by adding either zero or four times the complementary monomial (the constant for monic factors and \(X\) for constant-normalized factors). Products of two corrections vanish. Therefore for each factor type present, only the parity of the number of its nontrivial lifts matters. The resulting moment correction divided by four is the binary moment vector of the product with one factor of that type removed, times the complementary monomial. The base moment vector must first vanish modulo four, then its quotient by four must belong to the span of those binary vectors. This procedure is exhaustive even for rational abscissae with even denominators; it never assumes degree preservation after reduction.

The replay finds respectively 1,233, 1,658, 1,883, 2,308, and 2,551 modulo-four survivors at these five values of \(k\), with none lifting modulo eight. This extends the [modulo-four approach](README.md) at these particular orders. It does not provide rational constructions attaining the lower bounds.

## Reflection-symmetric rational quadrature at order ten

Center the interval with \(x=2c-1\), and take the uniform probability measure on \([-1,1]\). A symmetric rational support of at most seven points is contained in \(\{0,\pm a_1,\pm a_2,\pm a_3\}\), padding the pairs as needed. Write \(a_i^2=u_i/U_i\) with \(u_i,U_i\) squares of coprime integers. Exactness would give zero integral for \(x^2\prod_i(U_i x^2-u_i)\). Multiplication by 315 expresses this integral as the multilinear homogeneous expression whose \(U_i=1\) form is
\[
                  35-45\sum_i u_i+63\sum_{i<j}u_i u_j-105u_1u_2u_3.
\]
Modulo two the homogeneous expression is \(\prod_i(U_i-u_i)\), so some pair is odd/odd. If just the first pair is odd/odd, it reduces to \((1,1)\) modulo eight, and the expression reduces to
\[
                    2[3U_2 U_3+u_2U_3+u_3U_2+3u_2u_3].
\]
Each other square pair is \((1,0)\) or \((0,1)\) modulo four, making the bracket 3 or 1, not zero. If two pairs are odd/odd, normalize their denominators to one modulo sixteen; their ratios are 1 or 9. Substitution gives \(8U_3-24u_3\bmod 16\), forcing the third pair to be odd/odd. Normalize all denominators to one modulo 32. Now the three ratios are \(1+8z_i\), and substitution leaves the constant \(-16\bmod32\): the linear changes are multiples of \(24\cdot8\) and all higher changes are multiples of 64. This is impossible.

For a matching example, the four pairs in centered coordinates have the following per-node weights:

| Centered abscissae | Weight per node |
|---|---:|
| \(\pm1\) | \(46201/1451520\) |
| \(\pm1/5\) | \(4609375/32864832\) |
| \(\pm7/9\) | \(176969853/1001960960\) |
| \(\pm5/13\) | \(815730721/5391671040\) |

Use \(c=(1+x)/2\) with the same weights on \([0,1]\). By symmetry the odd centered moments vanish. The even moments through degree eight are exact, whereas the computed minus exact centered degree-ten moment is \(235264/169401375\). Thus the rule is positive and has exact degree nine.

## Reproduction

Run `python -B verify-mod8-live.py` in this directory. The code independently tests the modulo-32 result by enumerating all primitive square residues, and checks the proposed positive rule with exact rational arithmetic. These finite arithmetic certificates are not Lean proofs.

## Seven rational clocks at order ten: parity, endpoints and reflected pairs

**Result.** Suppose seven distinct rational abscissae have nonzero pooled weights in a quadrature exact through degree nine. Exactly three reduced denominators are even: two have 2-adic valuation one, and the third is divisible by four. The other four clocks have the same numerator parity. At least two denominators are divisible by three. In particular, both endpoints cannot occur. Eight is sharp for endpoint-containing quadrature by the positive rule above; no unrestricted seven-clock rule or RK tableau is asserted.

Write the node polynomial \(P=\sum_i C_i X^i\) as a product of seven primitive integer linear factors. Exactness gives \(\int_0^1 X^jP=0\) for \(j=0,1,2\). Multiply by 8 and reduce in the rationals with odd denominators modulo eight. The only nonzero monomial reads are at denominators 2, 4, 6, 8, 10, with values 4, 2, 4, 1, 4. In particular modulo four,
\[
 C_7=2C_3,\qquad C_6=2C_2,\qquad C_5=2C_1.
\]
The degree \(d\) of \(P\bmod2\) counts the odd-denominator clocks, so \(d\le4\). Above degree \(d+1\) every term contains two even leading coefficients and vanishes modulo four. If \(1\le d\le3\), the displayed identities would give \(0=C_{4+d}=2C_d\pmod4\), impossible. If \(d=0\), then \(2^i\mid C_i\), and the \(j=1\) moment reduces to the nonzero \(4C_0\bmod8\). Hence \(d=4\), and the same identities give \(C_3=C_2=0\bmod2\). The product \(X^a(X+1)^{4-a}\) has both coefficients zero only for \(a=0,4\), proving common parity and excluding the two endpoints together.

Reflect if necessary so the odd-denominator clocks have even numerator. Up to a unit in the local ring at 2, \(P=FG\), where \(F\) is monic with four roots even modulo two, and \(G=\prod_{i=1}^3(1+b_i X)\) with each \(b_i\) even. In \(F\), the coefficient at degree \(i\) is divisible by \(2^{4-i}\). Write \(G=1+g_1 X+g_2 X^2+g_3 X^3\). The \(j=2,1\) moment equations modulo eight give \(g_1=0\) and \(g_2=4\), respectively. Thus the sum of the \(b_i/2\) is even and their second elementary symmetric function is odd: exactly two are odd. Each \(b_i\) has the valuation of its corresponding denominator, unchanged by reflection. At the prime 3, multiply by 9 and reduce modulo 3. Only the denominator 9 survives, so \(C_7=C_6=0\) modulo 3. At least two factors therefore lose their leading coefficient.

**Reflected pairs.** In centered coordinates \(x=2c-1\), seven rational nodes can contain at most one pair \(\{\pm a\}\), \(a\ne0\). If the midpoint is a node, they cannot contain even one pair.

With two such pairs factor \(P=Q(x^2)(x^3-s_1x^2+s_2x-s_3)\), with \(Q(t)=(t-a^2)(t-b^2)\). Put \(m_j=\int_{-1}^1 x^{2j}Q(x^2)\,dx/2\). The three moments are \(s_1m_1+s_3m_0=0\), \(m_2+s_2m_1=0\), and \(s_1m_2+s_3m_1=0\). If \(m_1\ne0\), then \(s_3=s_1s_2\): the cubic splits as \((x-s_1)(x^2+s_2)\), so its rational roots provide a third pair. The identity \(m_2+s_2m_1=0\) contradicts the symmetric modulo-32 obstruction above. If \(m_1=0\), then \(m_2=0\), so adjoining any rational third pair contradicts the same obstruction.

With a midpoint and one pair, write \(P=x(x^2-u)(x^4-s_1x^3+s_2x^2-s_3x+s_4)\), \(u=a^2\). For \(Q(t)=t-u\), the zeroth and second moments give a homogeneous system for \(s_1,s_3\) with determinant up to sign
\[
 m_1m_3-m_2^2 = \frac{4}{33075}(15-70u+63u^2).
\]
Its discriminant \(1120\) is not a rational square. Thus the quartic is even, and the two resulting pairs again contradict the symmetric obstruction. No positivity of weights or location of nodes is used.
