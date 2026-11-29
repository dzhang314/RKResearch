# A single internal 13-primary gap still cannot pay the DIRK12 reverse chart

**Theorem.** Let $S=\mathbb Z[1/12!]$. Take twelve *distinct* rational scalar clocks, including 0 and 1. All proper clocks and their distances to 1 are $S$-units. Among the proper clocks permit one pair whose difference is $13^e$ times an $S$-unit, $e\ge1$, while all other pairwise differences are units. No such mesh admits the [five low reverse actions and eight cubic-profile moments](../dirk12-twelve-scalar-unit-gap-obstruction/README.md) with degree-eleven scalar weights and factorial-paid physical taps. In fact it already fails by the fourth proper reverse row, in any chronology with the terminal at 1 first. We impose no copy locations, top equations or nonvanishing scalar weight assumptions.

The case of *no* bad pair is the preceding [all-unit result](../dirk12-twelve-scalar-unit-gap-obstruction/README.md). The two results concern this particular reverse interface, not arbitrary DIRK methods or a new stage bound. Multiple bad pairs, a bad gap incident to 0 or 1, non-13-primary bad differences, and repeated rational sites are not covered here.

## Exact search with the 13-valuation retained

Use the same complete 1,137-element list of $x$ for which $x,1-x$ are units, rebuilt from the published [five-prime S-unit count](https://bmatschke.github.io/solving-classical-diophantine-equations/#data-for-s-unit-equations). Designate the unique bad pair. If its primitive difference has unpaid part $T=13^e$, each of the eight remaining proper sites belongs to the common neighborhood of the two endpoints in the unit-gap graph, and those eight must form a clique. This enumerates every mesh exactly once. There are **12,157,200**; the enumeration checks every allowed power and only $T=13$ actually appears.

At 13 there are exactly eleven distinct residues, two missing field labels $r,s$ different from 0 and 1. The necessary scalar test is $\rho(r)=\rho(s)$, where $\rho(x)=\sum_{k=1}^{12} x^k/k$ in $\mathbb F_{13}$. Indeed the degree-eleven moments on the full residue field have precisely the score vectors $\rho+\theta$, by the [harmonic moment calculation](../dirk12-factorial-quadrature-f13/README.md). The two absent labels must both have zero score. This leaves the five possible omitted pairs $(2,12),(3,11),(4,10),(5,9),(6,8)$.

The actual scalar test does **not** cancel the bad denominator. Write $H_i=27720I(\prod_{j\ne i}(d_jX-n_j))$ as in the all-unit proof. At the bad endpoints the unique Lagrange weight is associated over $S$ to $H_i/T$, and at all other sites it is associated to $H_i$. Both divisions by $T$ must be exact. This leaves **1,105,200** meshes; on this class the harmonic filter happens to have the same count. For a first live tap the comparison is $w_1\mid w_i$ because $1-x_i$ is still a unit. It uses the corrected $H_i/T$ where appropriate; the cofactor interpolation instead keeps the original $H_i$ since $w_i/g_i=H_i d_i/[(x_i-1)27720\prod d_j]$ is an identity over $\mathbb Q$.

One paid mesh has zero terminal weight. It is impossible: at the first proper row of nonzero scalar weight $w$, the $KW_1$ equation forces diagonal $y/2$, while $KW_0$ then gives $wy/2=wy$; all preceding scalar contributions are zero. There is such a nonzero proper weight since the scalar rule integrates $X(1-X)$ to $1/6$.

Of the other meshes, 212 have a possible first live tap, including 22 with a silent proper site. The two live-row phases and the cofactor interpolation apply as in the all-unit proof. In fact any silent rows before the first live row have vanishing $G$ by $KW_2$; a silent row between the first two live rows must have zero tap to the first live row by $KW_1$, so also has $G=0$. The exact replay tests every silent placement. There are 45,312 third-row tests on the nonsilent branch. Four satisfy the rational equations, and two of the four pay every forced tap so far. The silent branch supplies two further three-row prefixes. An independent Vandermonde solve and direct rational row elimination check the surviving coordinates.

## The four survivors, and a general early-weight gcd criterion

The four surviving ordered prefixes occur on just two meshes, neither of which contains a copy triple $z,3z/2,2z$.

* **All live:** the bad pair is $-2/5,5/7$ and the first three proper rows are $-2/5,5,1/3$ or $5,-2/5,1/3$. Their three scalar weights are divisible by 373. For the seven possible next sites, in ascending order, the residues of $6G_x-w_x(1-x)^3$ modulo 373 are $244,1,277,124,340,204,156$.
* **Silent:** the bad pair is $-4,1/3$ and the first three proper rows are $-4,5,1/3$ or $5,-4,1/3$. The third weight is zero; both preceding weights are divisible by 67. The corresponding seven residues modulo 67 are $60,14,18,62,61,53,26$.

At either prime all prior proper scalar weights vanish, while the terminal has $y=0$. In the selected fourth row only the self tap $t$ contributes to $KW_1$ and $KW_2$. They give $2twy=wy^2$ and $3twy^2=wy^3+3G$; elimination gives $6G=wy^3$, **without division by the weight**. Every displayed candidate violates this equality. A second rational calculation at each possible fourth position finds a unique five-tap row and verifies directly that at least one denominator is divisible by the listed prime. Thus these are local obstructions to each globally chosen geometry, not a claim that no method exists in either characteristic.

More generally, on this twelve-site interface let $p>12$ be a prime at which **all** scalar clocks remain separated. The first two proper live weights of any complete paid chart cannot both reduce to zero at $p$. Indeed their normalized first-two cubic phases $h_i=G_i/w_i$ are $p$-integral by the low equations. If both weights vanish then $G_i$ vanishes at these two sites. All $g_i=1/(x_i\prod_{v\ne i}(x_i-v))$ on the proper sites are local units. Hence the affine function $G_i/g_i=A+Bx_i$ is integral at $p$ and zero mod $p$ everywhere: subtract at the two distinct sites, and divide by their unit gap. Now take the first proper site in the reverse chronology with weight nonzero mod $p$; one exists by the $X(1-X)$ scalar test. The preceding calculation forces $6G_i=w_i(1-x_i)^3\ne0$, contradiction. Thus an outside prime shared by those earliest live numerators must divide a scalar-clock gap. This criterion itself does not require exactly one gap, and explains the two final residue primes.

## Replay

Keep this packet adjacent to the previous unit-gap packet (the common search routines are imported by file path). From this directory, with Python 3.10+:

~~~sh
python3 -B check.py /tmp/one-thirteen-survivors.json > /tmp/one-thirteen.txt
cmp survivors.json /tmp/one-thirteen-survivors.json
cmp exact.txt /tmp/one-thirteen.txt
sha256sum -c SHA256SUMS
lean FirstLiveFiber.lean
~~~

The [portable Lean companion](FirstLiveFiber.lean) proves the divided-free first-live implication, the two-zero-affine identity, and both explicit residue tables on stock Lean 4.34.1, 4.35.0, 4.36.0, and 4.37.0-rc1. The global exhaustive search and valuation argument are exact mathematical and Python results, not an end-to-end Lean theorem.
