# Every single internal bad gap fails the twelve-site low DIRK12 chart

Consider $S=\mathbb Z[1/12!]$ and twelve **distinct rational** scalar sites, including 0 and 1. Suppose every proper $x$ and $1-x$ is an $S$-unit. Permit **one arbitrary nonunit pairwise gap** among the ten proper sites, with no restriction on its outside primes or powers. All other gaps are $S$-units.

**Result.** There is no factorial-only solution of the five low triangular reverse equations and eight cubic-profile moments of the [twelve-site interface](../dirk12-twelve-scalar-unit-gap-obstruction/README.md), with degree-eleven scalar weights. With no bad gap the earlier proof already excludes the chart. Thus as long as both endpoint gaps remain units, a paid continuation using this interface needs **at least two distinct bad internal pairs**. This is a statement about *pairs of sites*, not about two different primes.

The claim includes zero scores and arbitrary chronology. No assumptions about the scalar quadrature signs, forward-bank scale, copy locations or top pairings are needed. It does not rule out a bad endpoint gap, a repeated rational site, another reverse interface, or a general 17-stage DIRK12 method. The arbitrary-ring upper remains 18.

## Enumerating every exceptional denominator

The published complete five-prime S-unit equation gives exactly 1,137 possibilities for a proper clock separated from both endpoints, as in the [all-unit packet](../dirk12-twelve-scalar-unit-gap-obstruction/README.md). Draw an edge when the difference of two such clocks is a unit. Designate one *nonedge* $x_i,x_j$; the eight remaining proper sites must form an eight-clique in the common neighborhood. This counts each mesh once, because the nonedge is unique. The input contains no prime or height cutoff on the nonedge. Its unpaid part is obtained by stripping $2,3,5,7,11$ from the cross-numerator of the reduced fractions (their individual denominators are units).

The exhaustive result is **17,958,105** meshes. All actually occurring unpaid parts are primes and appear in the table below. The program tests primality after finding a genuine clique, rather than silently discarding a composite or prime-power case.

| Outside part | Meshes | Paid scalar weights |
|---:|---:|---:|
| 13 | 12,157,200 | 1,105,200 |
| 17 | 2,515,590 | 141,946 |
| 19 | 1,597,860 | 87,454 |
| 23 | 863,775 | 38,521 |
| 29 | 306,900 | 10,682 |
| 31 | 286,110 | 9,214 |
| 37 | 76,230 | 2,242 |
| 41 | 53,460 | 1,258 |
| 43 | 39,600 | 980 |
| 47 | 29,700 | 530 |
| 53 | 9,900 | 172 |
| 61 | 1,980 | 34 |
| 67 | 2,970 | 56 |
| 71 | 14,850 | 246 |
| 79 | 990 | 6 |
| 131 | 990 | 8 |
| **Total** | **17,958,105** | **1,398,549** |

## Two independent scalar sieves

Let $p$ be the unpaid gap part and $U$ the eleven distinct reduced labels in $\mathbb F_p$. The two coincident evaluations are the only two with a nonunit Vandermonde denominator; each has exactly one factor of $p$. Their two cardinal numerator polynomials, reduced mod $p$, are respectively unit constants times
\[
N_U(T)=\prod_{u\in U}(T-u).
\]
Therefore the exact scalar rule takes values in $S$ **if and only if** $I(N_U)=0\pmod p$, where $I(T^k)=1/(k+1)$. No division by the bad gap is made in the residue field. The [Python replay](check.py) builds the product from its eleven distinct residue bits and integrates its coefficients.

The [C++ cross-check](crosscheck.cpp) enumerates intersections by direct increasing arrays rather than the Python bitset recursion. It tests the nodal integral by an independently computed rational rule on the integer nodes $0,\ldots,11$. That rule integrates every polynomial of degree at most eleven and its common denominator is $958003200=2(12!)$, a unit at every outside prime. Work modulo the full unpaid gap part *whether or not it is prime*. At the two candidate gap endpoints the linear factors coincide up to a unit. For each partial clique the cross-check maintains the product values at $2,\ldots,11$; at 0 and 1 the fixed factors already vanish. For the last site the integral is affine in its rational clock, so a single modular cross-multiplication suffices. The two programs give the same per-cofactor counts; no list of millions of meshes is distributed.

For all 293,349 paid non-13 meshes the Python replay additionally reconstructs the integer Lagrange numerators $H_i$ and verifies both exact exceptional divisions. When testing the first reverse tap it uses $H_i/p$ at the two collision endpoints, $H_i$ elsewhere. It uses the *unmodified* $H_i$ in cofactor interpolation. The [separate 13 packet](../dirk12-twelve-scalar-one-thirteen-gap/README.md) covers the other 1,105,200, including its lone zero-terminal case and its fourth-row failures at 67 or 373.

## The unique new candidate geometry

The remaining 15 gap primes together yield only 88 meshes with a possible first live tap, including 14 with at least one silent proper site. All allowable placements of a silent site are checked by direct five-equation rational elimination: none survives the third proper row. On the all-live branch the two admissible phases yield 1,489 ordered pairs and 11,912 triples. Exactly two triples satisfy the rational third-row equality. They merely exchange the first two nonterminal positions on the same mesh, with the bad pair $-1,11/6$ (gap $17/6$):
\[
0,1,-1,11/6,-1/2,1/6,1/2,2/3,5/6,4/3,3/2,2.
\]
For the reverse prefix $1,2/3,4/3,11/6$, the first two proper rows are paid. The uniquely forced third row is
\[
(-135/216832,\;5/58344,\;-7/408,\;-5/24).
\]
The alternate chronology interchanges the middle two entries. Both have an unpaid factor 17. The independent Vandermonde and original low-row solver verifies these literal taps, not just the normalized phase equations.

There is also a direct residue explanation: the scalar weights at $2/3,4/3$ are $-53703/862400$ and $12393/1897280$, both zero modulo 17. At $11/6$ the triple $(y,w,G)\pmod{17}$ is $(2,12,8)$. On this row the terminal has ordinate zero and the earlier proper power inputs vanish. Thus the two actual power reads force $6G=wy^3$, but the residual is $3\pmod{17}$. The [stock Lean receipt](ThirdLive17.lean) checks that finite row obstruction on all four target releases. The complete enumeration, S-unit completeness theorem and low-to-arithmetic reductions are not asserted to be formalized.

## Reproduce

Keep this directory next to the preceding 13-gap and unit-gap packets. Run:

~~~sh
python3 -B check.py /tmp/all-internal-gap.json > /tmp/all-internal-gap.txt
cmp survivors.json /tmp/all-internal-gap.json
cmp exact.txt /tmp/all-internal-gap.txt
python3 -B make-input.py /tmp/gap-input.txt
c++ -O3 -std=c++17 crosscheck.cpp -o /tmp/gap-crosscheck
/tmp/gap-crosscheck < /tmp/gap-input.txt > /tmp/gap-counts.txt
cmp crosscheck.txt /tmp/gap-counts.txt
lean ThirdLive17.lean
sha256sum -c SHA256SUMS
~~~

Use the 13-gap packet's own replay to cover its full chronological finish. The Python programs need only the standard library.
