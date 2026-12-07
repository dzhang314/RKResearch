# A 17-stage order-eleven SDIRK tableau with nonzero nonunit diagonal

**Theorem.** If a strict SDIRK tableau over a commutative ring is required only to have a common *nonzero* diagonal, there is a 17-stage tableau of exact ordinary order eleven. Such a tableau exists over a finite local ring and also over a characteristic-zero ring. This contrasts with the existing 18-stage lower bound for a common **unit** diagonal. No field or real lower bound is changed.

Let

$$K=\mathbb F_{17}[\tau]/(\tau^2-3),\qquad D=K[\epsilon]/(\epsilon^2).$$

The polynomial $X^2-3$ is irreducible over $\mathbb F_{17}$: 3 is not a square. Thus $K$ is a field of order $17^2$, and $D$ is a nonzero local ring. The element $\epsilon\ne0$ has square zero, hence is not a unit. Also $11!$ is a unit in $D$.

The [literal certificate](sdirk17-order11-nonunit-witness.json) records two strict-lower matrices $A,L$ and two weight rows $b,v$ of length 17. A pair $[a,b]$ represents $a+b\tau\in K$, with both entries residues modulo 17. Define

$$\widetilde A=A+\epsilon(I+L),\qquad \widetilde b=b+\epsilon v.$$

All entries above the diagonal are zero, and every diagonal is precisely $\epsilon\ne0$.

## Exact verification

For an unordered rooted tree $t=[t_1,\ldots,t_k]$, define the stage weight vector recursively by

$$F_\bullet=\mathbf1,\qquad F_t=\prod_{j=1}^{k}(\widetilde A F_{t_j}),$$

where the product is componentwise. Write $\delta(t)=|t|\prod_j\delta(t_j)$ for the tree factorial. Ordinary order eleven is the finite list of identities

$$\delta(t)\widetilde b^T F_t=1\qquad (1\le |t|\le11).$$

These are valid factorial-cleared equations over $D$.

The [standalone verifier](verify.py) uses only integer modular arithmetic and the standard library, with no external solver, construction circuit, floating data, or earlier tree enumerator. It enumerates rooted unordered trees by adding one leaf at every vertex and sorting the root's children recursively. Every nontrivial tree arises from deleting a leaf, so induction proves completeness. It checks exactly

$$1,1,2,4,9,20,48,115,286,719,1842$$

trees in orders 1 through 11, totaling 3,047. Each equality holds exactly in the four-coordinate representation $a+b\tau+\epsilon(c+d\tau)$. The size-twelve bush's normalized defect is

$$14+16\tau+\epsilon(1+7\tau)\ne0,$$

so the ordinary order is exactly eleven.

Reproduce:
```sh
sha256sum -c SHA256SUMS
python3 -B verify.py sdirk17-order11-nonunit-witness.json
```

This is an exact-arithmetic certificate, not a Lean-native proof. The original discovery specialized the rational circuit defining the [existing real-algebraic ERK17 construction](../erk11-seventeen-double-real/README.md) to $K$ and solved its common-diagonal first-order tangent equations over $K$. Discovery is not part of the trust base: the literal tableau itself is checked directly.

## Characteristic-zero rings

Let $E$ be the characteristic-zero field of algebraic coefficients of the [exact 17-stage explicit order-eleven tableau](../erk11-seventeen-double-real/README.md). Take the product ring $R=E\times D$. Its characteristic is zero and $11!$ is a unit. Pair the coefficients of the explicit tableau in $E$ with the above SDIRK tableau in $D$. Every rooted order equation holds coordinatewise in $R$. The common diagonal is $(0,\epsilon)\ne0$, again square zero; the grade-twelve defect is nonzero. This gives the asserted characteristic-zero ring example.

The product ring has distinct characteristic-zero and characteristic-17 components. In particular its common diagonal vanishes upon rationalization. This argument does **not** give a connected or local characteristic-zero ring, a $\mathbb Q$-algebra with nonzero diagonal, or a lift of the original real-algebraic tableau over characteristic-zero dual numbers.

## Lower-bound scope

The [existing lower-bound index](../../lower-bounds/README.md) uses a unit common SDIRK diagonal in its ring column. Those bounds are unchanged. If one weakens the meaning of strict to just nonzero, the optimal *uniform* stage lower bound at order eleven is 17 rather than 18: every order-eleven tableau over a nonzero commutative ring maps to one over a residue field, where a zero common diagonal gives the established ERK floor 17, and a nonzero diagonal is a unit and gives the established strict field floor 18. The example above realizes 17 in the arbitrary-ring class and the characteristic-zero-ring class, not necessarily over each ring in either class.
