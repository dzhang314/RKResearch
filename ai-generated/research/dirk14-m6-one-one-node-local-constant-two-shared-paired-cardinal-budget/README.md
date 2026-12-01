# Original real DIRK14 M6 (1,1), two shared roots: no common seven earlier regulars

**Exact scope.** In the original real ordinary lower triangular width-19 order-14 tableau with full E11 and M6 double gain, take the node-local constant-forward (1,1) cleanless shared-root chart with exactly two genuinely doubled proper labels. In either actual retained orientation at most **six** regular head classes can precede the first marked head. Equivalently, the later physical second occurrence of the two marks in either orientation must have at least five regular heads before it. This improves the single-cardinal count only when both labels are considered; it does not exclude the whole two-shared chart.

## 1. Use both genuine formal cardinals on an earlier actual hull

In the [exact menu](../dirk14-m6-one-one-node-local-constant-cleanless-menu/README.md) put D=J D₀ and P=J P₀, with J the monic quadratic of the two shared labels a,b, D₀ quartic and P₀ genuinely affine. The four missing roots d of D₀ have P₀(d)≠0. The two physical orientations act on the same fifteen true retained head representatives (raw 3 through 17, retaining the duplicate's earlier-forward representative). Use t for the clock variable in the genuine chosen bank, possibly t=1−c; this reflects all six fixed labels to the same fixed sextic D and changes no physical dependencies.

The [two-sided formal-cardinal budget](../dirk14-m6-one-one-node-local-constant-shared-formal-cardinal-regular-budget/README.md) pays, for each target r∈{a,b}, a concrete degree-eight-or-less nonzero polynomial

    F_r(t)=P₀(t) I_r(t)−D₀(t) U_r(t),
    I_r(t)=∫₀ᵗ P_r(v) dv,     deg U_r≤4,

with P_r the chosen-bank genuine degree-six cardinal. Its roots include every **actual** regular before that target's first appearance. This is the real forward grade-six lift and true reverse Fubini/d-compensated lift proved there, even if an earlier retained regular has numeric zero or the actual affine pole coincides with a marked support. There is no grade-eight error or use of two hypothetical clean stages.

If seven actual regular labels precede both targets, let H₇ be their monic hull. Their labels are distinct even if one is zero or one; none is a missing d. Each F_r is nonzero and divisible by H₇, so F_r=H₇ L_r with a nonzero affine-or-constant L_r. At each of the four missing d the true identities read

    H₇(d) L_a(d)=P₀(d) I_a(d),
    H₇(d) L_b(d)=P₀(d) I_b(d).

Eliminating the common actual factor gives I_a(d)L_b(d)−I_b(d)L_a(d)=0 there. This implies the four evaluation columns of I_a, t I_a, I_b, t I_b at the missing roots are dependent, since each L is at most affine and at least one coefficient is nonzero. No ratio of amplitudes or cancellation at a possibly active pole was used.

## 2. Fixed exact determinant and actual timing

The standard-library scan reconstructs the six simple fixed roots at each of 1237, 202751 and 202987. For all fifteen unordered pairs it verifies the four-by-four determinant in §1 nonzero by both a signed permutation expansion and Gaussian elimination. The primitives can be multiplied by their fixed nonzero normalizing constants r D′(r), reducing the input to ∫ x D(x)/(x−r); the quotient is reconstructed both as synthetic division and as the product of the five other factors. All input roots are integral at a place over any checked prime, with simple exhaustively rebuilt residues; a real zero determinant would reduce to zero in that scan. Thus in each orientation there are at most six regulars before its first of the two marks.

For the equivalent opposite count, the earlier of the two **second** occurrences in one genuine orientation is the later of the two **first** occurrences in the opposite one. The seven-common-earlier contradiction also yields a more specific useful statement if the two second occurrences have *no regular between them*: if just four regulars precede both second occurrences, all other seven regulars precede both first occurrences in the opposite order, impossible. In general, to turn the stated first-of-two bound around, note that the **later** of the two physical second occurrences is the first of the two marks in the opposite orientation. Since eleven regulars occur in total, it must have at least five prior regulars. No claim is made that this stronger five-prior bound holds for the earlier second occurrence when a regular lies between the two.

~~~sh
bash replay.sh
sha256sum -c SHA256SUMS
~~~

Standard-library Python only. No new native Lean theorem or unrestricted stage result is asserted.
