# A real fourteen-stage second-Beta ninth-order witness with a genuinely dense first eleven

Unlike the [two rational witnesses](../erk11-fourteen-rational-second-beta/README.md), this [literal fourteen-row tableau](literal.json) simultaneously has second-Beta precision nine on all **486** actual rooted conditions and a genuine dense size-six decoder on its **first eleven** physical rows. The coefficient field has degree nine and exactly three real embeddings. The second-Beta size-ten bush fails at all three. Therefore this weighted precursor, with its sharp dense head, exists over the real algebraic numbers. The actual one-, two-, and three-edge tap rows provide the third Beta through eight on thirteen rows, the fourth Beta through seven on twelve, and the fifth Beta through six on eleven.

It is nevertheless **not** the initial segment of an ordinary 17-stage order-eleven tableau. A [general literal-prefix theorem](POSITIVE-SHIFTS.md) requires the first-, second- **and** third-Beta outputs through eight on these fourteen. Here the first two construction targets (dense six and $\ell_2$ through nine) are both satisfied, but an exact physical augmented-rank obstruction excludes $\ell_1$ through eight. No ordinary minimum is changed.

## Geometry

Use the rational variable-horizon eight-stage opening of the [mirror family](../erk10-sixteen-rational-mirror-family/README.md). Its dense size-five decoder gives polynomials through degree four. Its eighth row is an honest size-six evaluation at $\xi=67/110$ after scaling by $\xi/\theta$. In scaled coordinates the genuine size-six source is the three-dimensional space of polynomials of degree at most five obeying
$$F(0)=F(\xi)=0,\qquad F(\xi v/\theta)=\lambda F(2\xi/\theta),$$
where $v=\theta(12\theta^2-45\theta+40)/(15(\theta-2)^2)$ and $\lambda=v^3(3v^2-15v+20)/16$.

Use these seven high clocks in *reverse* order:
$$1,\quad a=1/3,\quad a,\quad b=1/6,\quad c=1/10,\quad d=37/42,\quad \xi.$$
The final listed clock is literally the eighth low stage, merge-checked by equality of all physical taps. Thus the two blocks count $8+7-1=14$. Origin and the six distinct high clocks give the interpolatory second-Beta scalar quadrature through degree eight. Split the aggregate mass at $a$ in two equal parts. With $y=1-x$, $M_j=w y^j$ on the raw rows, construct the strict block $K$ by $KM_0=M_1/3$, $KM_1=M_2/4+U$ with the single opposed pair $U$. The remaining two terminal vectors $KM_2-M_3/5$ and $KU$ must annihilate the genuine size-six source. With the earliest donor choices the aggregate first pressure at $a$ is $W_a(1-a)^3/20$; its fixed entry at $b$ is zero because $1-b=5(1-a)/4$. Thus the untouched pressure ray is tested by the monic
$$P(X)=X(X-\xi)(X-c)(X-d)(X-a).$$
Choosing $\theta$ so $P$ belongs to the source makes the terminal linear system consistent. The [constructor](construct.py) solves **every** terminal test on the actual rooted source (rank five), assembles the true cross and high blocks, and separately checks all 486 rooted conditions. The new three early high evaluations yield a full first-eleven decoder: for each of six desired polynomial coefficients the direct eleven-unknown system is consistent on all 37 actual trees through size six, with rank eleven. Being nominally able to interpolate at three clocks was not taken as sufficient proof.

## Exact certificates

The primitive degree-nine factor is stored in ascending order in [the literal](literal.json). Coefficient lists in that file are in the power basis of $\theta$, not decimal enclosures. The degree-nine polynomial is irreducible over $\mathbb Q$ by full-degree reduction at 23; it has exactly one real root in each of $(1.36,1.37),(2.32,2.33),(12.18,12.19)$ and no other real roots, by an exact rational Sturm count. Equalities hold in the field and therefore at every embedding; real-root and interval arguments are used only for existence and location.

* Run **python3 -B construct.py** to regenerate the literal byte for byte, checking the full degree-nine pressure factor, its true lower opening and all size-nine payouts. SymPy is used for polynomial factoring and field inverses.
* **python3 -B independent.py** needs only Python's standard library. It checks irreducibility, the real root count, and all 486 second-Beta conditions plus the three lower tap rows. Its ordinary leaf-growth enumeration, unnormalized rooted factorial, common denominator, monic integral generator and unreduced-convolution integer implementation are independent of the constructor. The second-Beta normalized size-ten bush defect is $-20171/34927200$.
* **python3 -B ranks.py** checks physical rank 14 through size eight. Appending the first-Beta target makes it **15**, while the second- and third-Beta targets leave it at 14. All these exact ranks in the irreducible field hold at each real embedding.
* **sha256sum -c manifest.sha256** checks all frozen sources, literals and successful logs. These are exact mathematical and executable certificates; they do not instantiate a Lean statement.
