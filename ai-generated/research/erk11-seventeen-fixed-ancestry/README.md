# A moving-scale ancestry floor for every continuation of Stepanov's first fourteen stages

**Theorem.** Keep the first $j=11,12,13,$ or $14$ physical rows of the [certified fifteen-stage Stepanov ERK10 seed](../erk10-stepanov-native-upper/README.md), allowing a common nonzero scale of those rows. Every ordinary explicit continuation of order at least $p\ge11$ over the reals needs at least
\[
                       s\ \ge\ p+j-5
\]
physical stages. All suffix entries and all output weights are free. The algebraic proof works at every embedding of the seed tower into any ordered field. It is a conditional ancestry floor, not an improved unrestricted minimum.

| Fixed scaled initial rows $j$ | Necessary width for order 11 | For order 12 |
|---:|---:|---:|
| 11 | 17 | 18 |
| 12 | 18 | 19 |
| 13 | 19 | 20 |
| 14 | 20 | 21 |

Thus an order-eleven attempt at 17 stages retaining the first eleven must change row twelve. An order-twelve attempt at 20 retaining the first thirteen must change row fourteen. The construction is not required to retain *any* old output weights. Eleven is the smallest ancestry length tabulated, not a mathematical lower limit on where the test can be restricted; the verified prefix-zero vector itself restricts to every shorter prefix.

## The actual ten-term null vector

Normalize each size-$n$ derivative column $v_t$ so the polynomial model is $X^{n-1}$. A child integration then uses $n A v_t$. The explicit [rooted combination](alias.json), with independently regenerated tower coefficients, has numerical value **zero in every one of the first fourteen physical coordinates and nonzero in coordinate fifteen**. Its ten trees use sizes two through six. Its nominal combination is the rational polynomial
\[
       P(X)=X^5-2X^4+\frac43X^3-\frac13X^2+\frac1{42}X .
\]
For the first twelve through size six the numerical column matrix has rank 11; adjoining the model powers has rank 12. The displayed $P$ spans its whole nominal-alias space. The first eleven do have a full size-five decoder (raw and jointly augmented ranks $9,9$). None of these numerical ranks is based on rounded radicals: the replay works in the field with basis $1,r,s,rs,t,rt,st,rst$, $r^2=3,s^2=7,t^2=147+42s$. The final radicand is not a square in $\mathbb Q(s,r)$: a square root in this quadratic extension would be either in $\mathbb Q(s)$ or $r\mathbb Q(s)$, whereas the norm of $147+42s$ down from $\mathbb Q(s)$ is $21^3$, not a square. The first two radicals give the usual biquadratic degree four. Every nonzero packed field element remains nonzero under any field embedding.

## Strict truncation and the Beta moment

Write $\ell_k(f)=\frac1{k!}\int_0^1(1-X)^k f(X)\,dX$. If an ordinary method has order $p$, append $k$ unary ancestors to a size-$n$ child. The normalized rooted equation gives
\[
            b A^k v_t=\frac{(n-1)!}{(n+k)!}
                         =\ell_k(X^{n-1})
            \qquad(n+k\le p).
\]
Strict lower triangularity makes this actual row zero past slot $s-k$.

Rescale the fixed input by $a\ne0$ and set $S=1/a$. Its size-$n$ old column acquires the factor $a^{n-1}$. Multiply the old null coefficient at this size by $S^{n-1}$: its new actual combination still vanishes on the first fourteen, and its nominal polynomial is $P(SX)$. For $u=S-1$ the fifth Beta integral is
\[
 \ell_5(P(SX))=\frac{S}{69854400}
 (210u^4-84u^3+28u^2-7u+1).
\]
The parenthesis equals
\[
 210(u^2-u/5)^2+\frac{98}{5}(u-5/28)^2+\frac38>0.
\]
In particular the sign is exactly that of $S$, not just nonzero at the published scale.

For all $k>5$, $J^{k+1}=J^{k-5}J^6$ for integration $J$ from zero and $J^6(P(S\,\cdot))(x)=x^6\ell_5(P(Sx\,\cdot))$. Hence
\[
 \ell_k(P(S\,\cdot))=
 \frac{S}{69854400(k-6)!}\int_0^1 (1-x)^{k-6} x^7 Q(Sx)\,dx
\]
with $Q$ the same strictly positive quartic (its argument is $Sx$, before translating by one). The nonzero sign propagates. For an arbitrary ordered field, the two square summands here integrate to nonnegative values by the positive rational Gram matrix for $x^7(1-x)^{k-6}$, while the constant $3/8$ integrates strictly positively. Thus no completeness or embedding of the ordered coefficient field into the reals is required.

If a putative continuation had $s\le p+j-6$, append harmless strict zero stages with zero output until $s'=p+j-6$. Take $k=s'-j=p-6\ge5$. Then $bA^k$ has support within the fixed $j$ rows and must be exact on all the size-at-most-six trees in the null combination. Its actual value there is zero; the corresponding Beta integral is nonzero. This contradiction proves the floor.

## Verification

Run the following from this directory. When used outside the repository, each Python script accepts the path to the parent research directory as its first argument.

    python3 -B exact.py
    python3 -B certificate.py
    python3 -B generate.py
    lean AncestryAlias.lean
    lean BetaQuartic.lean
    sha256sum -c manifest.sha256

The packed kernel calculation checks every relevant tree-product and strict stage application from the actual coefficient array (cleared by one common positive denominator), all fourteen zero coordinates, failure at the fifteenth, and all six nominal coefficients. Its generated integer cache is checked, not assumed. The second stock file checks the exact Beta, translation, and square coefficients. All four target Lean releases check both files. The identification with the authenticated input, the rooted strict-truncation implication, and the all-orders positive propagation are mathematical bridges; this is not yet a formal universal lower-bound theorem on the repository's Mathlib-typed RK API.
