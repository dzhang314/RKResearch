# Prime-field output quadrature and coefficient reduction

**Result.** Order ten over \(\mathbb F_{11}\) requires at least eight abscissae whose pooled output weights are nonzero. The possible support sizes are 8, 9 and 11; the eight-pool rule is unique. An order-ten rational tableau with coefficients integral at 11 therefore needs at least eight such abscissae before reduction. If it has exactly eight, their reductions are distinct and their pooled weights in residue order \(0,\ldots,10\) are \((6,6,7,5,10,0,0,0,10,5,7)\). This includes coefficients in \(\mathbb Z[1/10!]\). It does not limit rational coefficients with denominators divisible by 11 or settle any unrestricted stage count.

## All solutions of the scalar equations

For prime \(\ell>p\), combine equal abscissae and extend the weights by zero to a function \(w\) on \(\mathbb F_\ell\). Write
\[
L(a)=\sum_{k=1}^{\ell-1}\frac{a^k}{k}.
\]
For each \(0\le j\le\ell-2\), the sum of \(a^jL(a)\) over the field retains only \(k=\ell-1-j\), because the sum of positive powers is \(-1\) at positive multiples of \(\ell-1\) and zero otherwise. Its value is \(1/(j+1)\). Thus the first \(p\) moment equations have all solutions \(w(a)=L(a)+f(a)\) with \(\deg f\le\ell-p-1\): these \(f\) give zero moments by the same power sums (also \(\sum_a1=0\)), and the kernel has dimension \(\ell-p\) by the Vandermonde rank. Put \(d=\ell-p\). Any \(d\) prescribed zeros determine one such \(f\), and some solution always has at least \(d\) zeros. Every minimum-support solution therefore appears when interpolating \(-L\) on the \(d\)-element subsets.

For the smallest prime strictly above each order, an exact scan gives:

| Order | Prime | Minimum pools | Minimizers |
|---:|---:|---:|---:|
| 9 | 11 | 7 | 2 |
| 10 | 11 | 8 | 1 |
| 11 | 13 | 9 | 1 |
| 12 | 13 | 9 | 1 |
| 13 | 17 | 11 | 33 |
| 14 | 17 | 11 | 3 |
| 15 | 17 | 12 | 2 |
| 16 | 17 | 13 | 1 |
| 17 | 19 | 15 | 1 |
| 18 | 19 | 15 | 1 |
| 19 | 23 | 16 | 13 |
| 20 | 23 | 16 | 1 |

In particular the order-fourteen minimum over \(\mathbb F_{17}\) is eleven. The three coefficient triples of \(f\) are \((0,4,13),(10,1,16),(13,2,15)\). These are scalar quadrature results. They apply as prefilters over factorial-localized coefficients because reduction cannot increase the number of nonzero weight pools.

## Why higher 11-powers do not strengthen the support floor alone

An \(\mathbb F_\ell\) quadrature of support \(k\) with \(k\le p\le 2k\) and all supported weights nonzero lifts to \(\mathbb Z_\ell\) when nodes and weights may both move. Use all \(k\) weight variables and select \(p-k\) node variables. A left-null vector of their \(p\)-by-\(p\) moment Jacobian is a polynomial of degree below \(p\) vanishing at all the distinct nodes, with derivative zero at the selected ones. Thus it has at least \(p\) zeros counted with multiplicity, and is zero. The resulting invertible Jacobian lets those variables absorb the next base-\(\ell\) digit of each residual. The supported weights stay nonzero and the nodes stay distinct modulo \(\ell\).

For the eight-pool \(\mathbb F_{11}\) solution, the mod-121 lift has nodes \((77,56,2,3,4,8,9,10)\) and weights \((94,83,40,82,32,32,82,40)\). The exact replay checks all ten moments. The proof yields an 11-adic rule, not an eight-node rational rule integral at 11 and not a full order-ten RK tableau.


Run `python -B verify-prime-field-support.py` from this directory. The replay uses exact integers only.

## Quadratic stage defects on the eight-clock order-ten support

An order-ten RK tableau over \(\mathbb F_{11}\) with at most 15 stages and exactly eight distinct abscissae among individually nonzero output weights has zero pooled quadratic-defect moments of powers 1 through 4 at every abscissa. This uses no triangularity. The hypothesis excludes extra abscissae carrying cancelling nonzero weights. For a characteristic-zero tableau the conclusion concerns its reduction, not its unreduced coefficients or the real stage bound.

Put \(d_i=(A\mathbf c)_i-c_i^2/2\) and \(M_k(x)=\sum_{c_i=x}b_i d_i^k\). The order conditions give \(\sum_x x^j M_k(x)=0\) for \(0\le j\le9-2k\). For example, in the triangular test system \(t'=1,\ y'=t,\ z'=t^j(y-t^2/2)^k\) from zero initial data, the exact \(z\) is zero and one RK step gives this sum times the step size to the power \(1+j+2k\). This is a formal polynomial test of the rooted-tree identities, with factorials through order ten invertible.

Ordinary quadrature fixes the eight weighted labels and their nonzero masses \(w_x=M_0(x)\) as above. The eight first-defect equations give \(M_1=0\) pointwise. A singleton then has zero defect. If \(M_2\ne0\), its six moments require at least seven contributing labels. The stage budget forces exactly seven double labels and one singleton. On the set \(I\) of double labels, put \(v_x=\prod_{y\in I\setminus\{x\}}(x-y)^{-1}\). The second and third moments give \(M_2=u v\) with \(u\ne0\), and \(M_3(x)=v_x P(x)\) with \(\deg P\le2\), by the Vandermonde nullspaces.

On a double label the two defect values satisfy a quadratic. Their power recurrence with \(M_1=0\) gives \(M_4=M_3^2/M_2+M_2^2/w_x\). The first term summed over \(I\) is zero, because it is \(v_x P(x)^2/u\) and the degree is at most four. Hence the zeroth fourth moment would force \(\sum_{x\in I}v_x^2/w_x=0\). The eight omissions from the ordered support above give \(9,9,3,2,6,6,2,3\), all nonzero. This proves \(M_2=0\).

After grouping nonzero defects by value at each abscissa, vanishing powers 1 through \(k-1\) require at least \(k\) distinct nonzero values of nonzero net weight if \(M_k\ne0\). This is the Vandermonde matrix on those distinct values multiplied by an invertible diagonal of the values themselves. At most three labels have three weighted stages and at most two have four, by the seven spare stages. Thus four moments force \(M_3=0\), and then two force \(M_4=0\). In particular every weighted stage at a singleton or double label has zero defect, since its mass \(w_x\) is nonzero. At a label with up to four weighted stages, any nonzero defect must cancel at its own value and there must be a zero-defect stage carrying weight. For strict SDIRK, if the first weight and common diagonal \(\gamma\) are nonzero, the first defect is \(\gamma^2/2\), so its abscissa must have at least three weighted stages. Either its defect cancels at that value or there are at least five distinct nonzero defects of nonzero net weight there.

Exact replay of the eight residues, using the complementary product from the derivative of \(X^{11}-X\):

~~~python
from math import prod
w = dict(zip((0, 1, 2, 3, 4, 8, 9, 10), (6, 6, 7, 5, 10, 10, 5, 7)))
residues = []
for omitted in w:
    I = set(w) - {omitted}
    v = {x: -prod(x-y for y in set(range(11)) - I) % 11 for x in I}
    assert [sum(v[x]*x**j for x in I) % 11 for j in range(7)] == [0]*6 + [1]
    residues.append(sum(v[x]**2*pow(w[x], -1, 11) for x in I) % 11)
assert residues == [9, 9, 3, 2, 6, 6, 2, 3]
~~~
