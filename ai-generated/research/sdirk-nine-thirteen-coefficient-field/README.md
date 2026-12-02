# Coefficient field and field transfer for the 13-stage strict SDIRK tableau

The exact minimum is 13 over every real closed field and every algebraically closed field of characteristic zero. More precisely, the specific archived tableau generates a coefficient field of degree **768** over $\mathbb Q$. All its elementary weights lie in a subfield of degree **24**. Nevertheless, no ordinary Runge–Kutta tableau over that smaller field realizes the *complete* elementary-weight series, even with more stages. This last statement does not rule out a different order-nine tableau over a smaller field.

## The tableau field

Let $F=\mathbb Q(q,z)$ be the degree-24 field in the construction. For each of the five two-stage blocks write $\Delta_i=S_i^2-4P_i$ for the discriminant of its monic quadratic. The physical coefficients belong to

$$
L\coloneqq F(\sqrt{\Delta_1},\ldots,\sqrt{\Delta_5}).\tag{1}
$$

Indeed, evaluation at the two roots of each block is the change of basis from the archive to the ordinary stage basis. Conversely, the first abscissa is $\gamma$, so the abscissae determine $q=(1/\gamma-2)/7$. In the specified physical stage order, the normalized values $h=c/\gamma-1$ for the second two-stage block sum to $6-z$; their sum recovers $z$. Each pair difference gives the corresponding square root. Since the abscissae themselves are row sums of the physical coefficients, both the abscissae and the full tableau generate exactly $L$.

The two defining polynomials for $q,z$ are irreducible over $\mathbb Q$, as checked by [archive reconstruction](../sdirk-nine-thirteen-real-upper/produce.py). Their degrees 8 and 3 are coprime, so the tensor product of their fields is $F$. Each row below specifies simple roots of the two polynomials modulo a prime $p$. Lifting these roots gives an embedding of $F$ into $\mathbb Q_p$. The script evaluates the *archived* $P_i,S_i$ in that embedding, lifting to enough precision to cancel any powers of $p$ in a denominator.

| $p$ | $q$ | $z$ | Discriminants modulo $p$, in archive order | Nonsquare mask (decimal) |
|---:|---:|---:|:---|---:|
| 37 | 30 | 7 | 8, 35, 17, 16, 8 | 23 |
| 43 | 38 | 25 | 8, 40, 2, 20, 8 | 29 |
| 43 | 38 | 27 | 8, 10, 2, 35, 3 | 21 |
| 43 | 38 | 40 | 8, 4, 4, 39, 30 | 25 |
| 103 | 93 | 56 | 8, 43, 40, 4, 22 | 22 |

The discriminants are units at all five embeddings. A square unit must reduce to a square. The five masks have rank five over $\mathbb F_2$, so every nonempty product of distinct discriminants is nonsquare in at least one embedding. The five square classes are independent. The multiquadratic extension in (1) therefore has degree $2^5$ over $F$, giving $[L:\mathbb Q]=768$.

Any field containing a copy of $L$ inherits the exact tableau, its positive-order equations, its nonzero diagonal, and its nonzero order-ten residual. Every real closed field contains a copy of the field of real algebraic numbers, and every algebraically closed field of characteristic zero admits an embedding of $L$. The [field-general Lean lower bound](../../lean/RKCert/SDIRKStageFloor.lean) then gives the stated exact minima. This does not establish an upper bound of 13 over every ordered field or over the rationals.

## Why the complete series does not descend to an ordinary tableau over the trace field

The block algebra computes every elementary weight in $F$, without assuming an order cutoff. In the real physical representation, all 13 abscissae are distinct. The [verified rounding](../sdirk-nine-thirteen-real-upper/table.py) also establishes nonzero final weight, nonzero final-row coefficients into stages 2 through 12, and nonzero coupling from stage 1 to stage 2. The [exact field replay](coefficient-field.py) checks that the rounded gaps and absolute values are larger than the rounding errors.

To see what this forces on another representation of the same full series, take the algebra spanned by all Butcher weight vectors. Identify vectors if their difference has zero elementary evaluation in every one-input tree context, extending the pairing linearly. This kernel is invariant under extension and multiplication by any Butcher weight vector, because both operations can be composed with a context. The quotient, including multiplication by the abscissa vector, is determined by the full elementary weights: its presentation from formal linear combinations of trees has precisely the relations that give zero in every such context.

For the archived tableau, interpolation in the abscissa vector puts each stage indicator in the span. Any nonzero ideal of this coordinate algebra contains one of these indicators. The final indicator is detected directly by the final weight. Each indicator at stages 2 through 12 is detected by extension, multiplication by the final indicator, and output evaluation. The indicator at stage 1 is detected by the same argument along the two-step path through stage 2, inserting the stage-2 indicator between extensions. Hence the kernel is zero, and multiplication by the abscissa vector on the quotient has all 13 abscissae as eigenvalues.

Now consider an ordinary tableau over any real subfield $K$ with the same complete series. After extending scalars to $\mathbb R$, its quotient is the same. Multiplication by its abscissa vector is diagonal in the stage coordinates, so the eigenvalues on its invariant span and the ensuing quotient must be among its original abscissae. All 13 archived abscissae therefore belong to $K$. They generate $L$, proving the required non-descent when $K$ does not contain $L$.

Run `python3 -B coefficient-field.py | diff -u coefficient-field-exact.txt -` from this directory. This addendum is an exact written proof with a standalone replay, not a Lean certificate.
