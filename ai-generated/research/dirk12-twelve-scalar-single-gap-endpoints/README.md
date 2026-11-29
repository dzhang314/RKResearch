# Every anchored twelve-site low reverse chart needs at least two nonunit gaps

**Theorem.** For twelve distinct scalar abscissae in $S=\mathbb Z[1/12!]$ including 0 and 1, the [DIRK12 five-low-action interface](../dirk12-twelve-scalar-unit-gap-obstruction/README.md), eight positive cubic-profile moments and degree-eleven scalar quadrature cannot be realized by factorial-only weights and physical reverse taps if **at most one unordered pair of abscissae has a nonunit difference**. There is no endpoint-unit assumption in this combined statement. The failed tap lies no later than the fourth proper reverse row, whatever the remaining chronology or the chosen forward bank.

The [no-gap proof](../dirk12-twelve-scalar-unit-gap-obstruction/README.md) covered 927,498 anchored meshes; the [internal-gap proof](../dirk12-twelve-scalar-single-internal-gap/README.md) covered 17,958,105 with one bad internal pair. This packet covers the remaining 7,981,380 with the bad pair incident to an anchor. The combined **26,866,983** rational meshes have no height cutoff. This does not rule out two or more bad pairs, repeated rational abscissae, modifying the low reverse equations, or arbitrary width-17 methods. The uniform width bound remains 18.

## Unit-affine normalization that keeps the bad endpoint

First suppose the exceptional pair is $\{0,v\}$. Among the nine proper regular sites (all except $v$) let $a$ be the least in the usual rational order. Normalize the physical scalar coordinate $x$ to $t=(x-1)/(a-1)$. The scale is a unit since both 1 and $a$ are regular. The normalized anchors $0,1$ correspond to the physical $1,a$, and the unique bad pair is now internal, with endpoints $u=-1/(a-1)$ and $v'=(v-1)/(a-1)$. Both are units. Thus the complete [internal-gap graph](../dirk12-twelve-scalar-single-internal-gap/README.md) supplies the normalized mesh, including all possible exceptional primes; we do not assume $v$ itself solves the anchored S-unit equation.

Conversely take any such normalized mesh, designate an endpoint $u$ of its bad pair, and set the physical coordinate $x=1-t/u$. Normalized $u,0$ map to physical $0,1$. For the normalized 1 to represent the least regular proper site, all eight other regular nonanchor normalized sites must lie below 1 if $u>0$ and above 1 if $u<0$. This criterion is imposed directly in the common-neighbor clique enumeration. The two constructions are inverse, with no affine multiplicity or sign duplication. This gives **3,990,690** meshes with the gap at 0.

For a gap at 1 take the mirror $x\mapsto1-x$ of each origin-gap mesh. Reflection preserves scalar degree-eleven exactness and permutes the weights, but it need not preserve the reverse chronology; the two **physical** meshes are tested separately for all its chronological equations. The count at either anchor is also $2/9$ times the internal-gap count: the ordered choice of two regular anchors gives $10\cdot9$ markings, while assigning e.g. 0 to a bad endpoint and 1 to a regular gives $2\cdot10$. An affine symmetry fixing an ordered pair is the identity. This is a count check, not the enumeration used for the proof.

## Scalar valuations and the first tap in the correct frame

At an exceptional prime $p$ there are eleven distinct physical residue labels. The bad endpoint numerator check is equivalent to the integral of their degree-eleven nodal polynomial vanishing modulo $p$, as in the internal-gap proof. This must be tested on the *physical* $x$ labels after inverse affine transformation, not the normalized $t$ labels. Reflection preserves this test by $t\mapsto1-t$ in the integration functional. The [exact result](crosscheck.txt) is **311,152 paid meshes at each endpoint**. The Python residue-mask integral and independent compiled twelve-point quadrature agree on all geometric and scalar counts.

For each surviving orientation recompute the exact integer Lagrange numerators $H_i$ in the physical frame. Write $V_i=H_i/p$ at the two bad endpoints and $V_i=H_i$ elsewhere; the replay checks both divisions are exact. Each $V_i$ is associated to $w_i$ over $S$. The first nonzero physical weight must pay the literal terminal tap $w_i(1-x_i)/(2w_1)$. Its criterion is $w_1\mid w_i(1-x_i)$, **not** simply $w_1\mid w_i$: if the bad gap is at 1, the bad proper ordinate $1-x_i$ carries exactly one factor $p$, and the terminal weight also uses its corrected numerator $V_1$. The same care is used for the second-body trapezoid; the interpolation of $G/g$ uses the original $H_i$ in the fraction field. No free nontrapezoidal second tap is promoted to a causal solution without the direct rational low-row verification.

## The sole surviving geometry

Across both orientations, 127 meshes have a possible first live tap, two of them with a silent proper score. The silent cases do not admit the first three physical rows. On the all-live branch the 2,502 ordered phases lead to 20,016 triple tests. Exactly two prefixes on one physical mesh admit the first three paid low rows. The scalar clock set is
\[
 0,1,7/20,2,-1,1/8,1/5,1/4,1/3,1/2,3/4,4/5 .
\]
Its only bad gap is $1-7/20=13/20$. The reverse prefix is $1,7/20,1/8,1/3$, or the same with its first two proper rows interchanged. It does not contain a scaled Boole triple. More generally it admits no paid fourth row even without a copy requirement. The three proper weights have common numerator factor 229; at 229 the first three weights and cubic coordinates vanish. The fourth site must obey $6G=w(1-x)^3$ by the actual $KW_1,KW_2$ equations, with no division by a score, as in the [first-live lemma](../dirk12-twelve-scalar-one-thirteen-gap/FirstLiveFiber.lean). In increasing order of the seven available sites, the residues of $6G-w(1-x)^3$ modulo 229 are
\[
 33,133,147,11,209,113,139.
\]
All are nonzero. Independently, for each of the two orders and seven fourth sites, direct rational elimination gives a unique five-tap row having a denominator divisible by 229.

## Replay

Keep this directory alongside the unit-gap, 13-gap and single-internal-gap packets. From here:

~~~sh
python3 -B check.py /tmp/endpoint-survivors.json > /tmp/endpoint-exact.txt
cmp survivors.json /tmp/endpoint-survivors.json
cmp exact.txt /tmp/endpoint-exact.txt
python3 -B ../dirk12-twelve-scalar-single-internal-gap/make-input.py /tmp/endpoint-input.txt
c++ -std=c++17 -O3 crosscheck.cpp -o /tmp/endpoint-count
/tmp/endpoint-count < /tmp/endpoint-input.txt > /tmp/endpoint-count.txt
cmp crosscheck.txt /tmp/endpoint-count.txt
lean FourthLive229.lean
sha256sum -c SHA256SUMS
~~~

The portable file checks the last seven modular residues and arithmetic total on four stock Lean releases. The S-unit, affine-normalization, exhaustive search and low-action arguments are mathematical with exact replay, not a kernel proof of the whole theorem.
