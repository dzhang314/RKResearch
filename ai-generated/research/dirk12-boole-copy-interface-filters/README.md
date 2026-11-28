# Two obstructions to shortening the uniform Boole tableau

The [18-stage order-twelve construction](../dirk12-eighteen-factorial-boole/README.md) uses nine old stages, twelve suffix rows, and three whole-row copies. A fourth nonzero whole-row copy cannot be added while retaining the same dense size-six interface, even if the old bank is redesigned. The literal tableau also cannot be shortened while preserving its exact scalar stability function. Neither fact rules out a different 17-stage method.

## The fourth nonzero old copy cannot be pure

Work over a field of characteristic zero or characteristic greater than seven. Write $D$ for a dense size-six decoder with values in polynomials of degree at most five, and $J_c$ for integration from $0$ to $c$. For a nine-row bank, the six decoded bush vectors are independent. The [dense-decoder floor](../dirk-dense-six-prefix-floor/README.md) gives at least three independent true residual vectors in $\ker D$. Each residual is in the span of the actual size-at-most-six rooted-tree weight vectors. The bush vectors and residual space intersect trivially by application of $D$, so those actual weight vectors span all nine coordinates.

A row $i$ is pure through size seven if its Butcher weight for each such tree $t$ is $(|t|/t!)c_i^{|t|-1}$. On every actual rooted weight vector through size six, purity gives the same value as evaluating after $D$ at $c_i$. The actual row $A_i$ also agrees with $J_{c_i}D$ there: apply purity to the extension $[t]$, which gives $c_i^{|t|}/t!$. By the spanning argument,

$$
 \operatorname{ev}_{c_i}D=\mathbf e_i^{\mathsf T},\qquad
 A_i=J_{c_i}D.
$$

In particular two such rows cannot have the same clock.

Suppose row $j$ were a fourth nonzero pure row in causal order. Let $P(X)$ be the zero-constant primitive of $D\mathbf e_j$, of degree at most six. At each of the three earlier nonzero pure clocks $c_i$, causality gives $P(c_i)=A_{ij}=0$; evaluation gives $P'(c_i)=0$. These are three distinct double roots, in addition to the root at zero. Thus a nonzero $P$ would have degree at least seven, whereas $P'(c_j)=1$ forces $P\ne0$. This contradiction rules out the fourth nonzero row. The multiplicity argument itself works at any old width if the two displayed identities are required directly. A pure row at clock zero contributes a double root at zero and would raise the required primitive degree to eight.

Over a nonzero commutative ring where $12!$ is invertible and the pure rows include zero, reduce at a maximal ideal. The dense decoder and the pure equalities survive. No two such rows can become equal in clock in the residue field, by the just-proved field evaluation equality; the other pure rows remain nonzero in clock because the pure zero row survives. This rules out the same four-copy shortcut over the factorial localization.

## A unit test for the third copy

Suppose the earlier pure clocks are $0,a,b$ and the third nonzero pure clock is $c$. Its decoder column is necessarily the derivative of $F(X)=X^2(X-a)^2(X-b)^2$ divided by $F'(c)$. In $\mathbb Z[1/12!]$ this assertion can be read first in its fraction field. The evaluation equality for this column gives value $1$ at $c$ and zero at all three earlier clocks. Its coefficient of degree five is $6/F'(c)$, so a paid column forces $F'(c)$ to be a unit. In particular,

$$
 3c^2-2(a+b)c+ab
$$

is a unit: it is a factor of $F'(c)=2c(c-a)(c-b)(3c^2-2(a+b)c+ab)$. At the literal Boole clocks $(a,b,c)=(1/3,1/2,2/3)$, the derivative at $c$ is $7/243$, and the computed Hermite column agrees exactly with the actual scaled decoder column.

## The literal stability function requires eighteen stages

For the published literal tableau put

$$
 P(z)=\det(I-zA+z\,\mathbf1\mathbf b^{\mathsf T}),\qquad
 Q(z)=\det(I-zA).
$$

The scalar stability function is $P/Q$. Exact rational arithmetic gives $\deg P=18,\ \deg Q=14$. Reduction at 41 preserves both degrees and has gcd one, so the polynomials are coprime over the rationals as well. A separate evaluation checks both determinant polynomials at all nineteen residues $0,1,\ldots,18$. An $s$-stage tableau has determinant polynomials of degree at most $s$, so no tableau of smaller width has this same rational function. This argument does not require diagonal implicitness or preservation of any internal stage rows.

Run the independent arithmetic replay in this directory:

~~~sh
python3 -B check_stability_and_copy.py
~~~

The portable Lean companion checks the cleared derivative identity and the degree inequality after the multiplicity argument. The spanning and causality argument above is a separate source proof.
