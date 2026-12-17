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
