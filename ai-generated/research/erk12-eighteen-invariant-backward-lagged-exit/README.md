# A lagged backward Hermite debit excludes invariant \(W\) at real ERK12 width eighteen

**Application.** A strict real ordinary order-twelve width-eighteen
ERK tableau with \(f_6=7\) cannot have a clock-invariant
\(W=\operatorname{Ann}(E_6)\). This is independent of the number,
positions, and clocks of any zero output weights. In the exactly-two-
zero problem it removes the entire invariant-\(W\) alternative; the
noninvariant larger ghost-plane chart remains separate. The real
unrestricted lower bound is not changed by this result alone.

## 1. Lagged invariant-rank inequality

Use grade equal to rooted size minus one. In the ordinary backward
row space let \(Y=I-C\), and for \(j\ge1\) put
\[
                 \ell_j=bY^{j-1}A-\frac{bY^j}{j}.
\]
Let \(L_j\) be the actual backward space generated through grade \(j\).
We need exactly the standard properties: \(L_{j-1}\subset L_j\),
\(L_{j-1}A\subset L_j\), \(\ell_j\in L_j\), and \(L_j1=0\) in the
ordinary paid range \(j+1\le p\).
In fact the following argument applies to any actual row spaces
with these same properties. Write \(L_0=\{0\}\).

**Theorem.** Suppose \(n\ge1\), the tableau is strict and has ordinary
rooted order \(p\ge n+1\), and \(L_n\) is \(C\)-invariant. Over a
characteristic-zero field,
\[
       \dim L_n-\dim L_{n-1}\ \ge\ \left\lfloor n/2\right\rfloor .
\]
For \(n=1\) this is just nesting. For \(n\ge2\) write
\(r=\lfloor(n+1)/2\rfloor\), \(\epsilon=n\bmod2\), and deliberately
use the **small** target
\[
       U=L_n,\qquad
       Z=U+UA+
           \begin{cases}
              \{0\}&\epsilon=0,\\
              \mathbb K\ell_{n+1}&\epsilon=1.
           \end{cases}
\]
This is not the full annihilator one grade earlier. The map
\(U\to Z/U,\ u\mapsto uA+U\) kills \(L_{n-1}\), and the extra
scalar row has rank at most \(\epsilon\). Thus
\[
                   \dim(Z/U)\le\dim U-\dim L_{n-1}+\epsilon.   \tag{1}
\]
The reversed transpose is strict in reversed *physical* order, with
base column \(b\), reflected clock \(Y\), and no division by any
individual output weight. \(U\) is also \(Y\)-invariant, so projections
to a single numerical clock fibre (by finite diagonal interpolation)
preserve \(U\). Its rows kill constants. Its actual advances lie in
\(Z\) by definition. For every scalar input \(P\) of degree at most
\(2r-1\),
\[
            bP(Y)A-b(JP)(Y)\in Z
\]
because its monomial errors are exactly \(\ell_1,\ldots,\ell_{2r}\).
Here \(2r=n+\epsilon\); the top error needs to be added only for odd
\(n\). The ordinary scalar moments required by the Hermite theorem
are paid since \(2r\le n+1\le p\). Therefore the
[actual weighted outgoing Hermite theorem](../../lean/RKCert/ERKPrimitiveReverseGain.lean)
(RKCert.Paired.ReverseHull.outgoing_actual_paid) gives
\(\dim(Z/U)\ge r\). Combining this with (1) gives the claim
\(r-\epsilon=\lfloor n/2\rfloor\).

For clarity, the rank gain here really uses only the displayed small
target, not its clock closure or a full next row flag. The direct
detector proof is as follows. The ordinary moments give at least \(r\)
distinct **nonzero reflected clocks** whose pooled coefficient of \(b\)
is nonzero: otherwise their monic hull of degree at most \(r-1\) would
be in the nullspace of the nonsingular fixed \(Y\,dY\) moment Gram,
by testing it against \(Y P_{r-1}\). Each such fibre fails to match
the original \(b\)-column from \(U\), since all localized members
of \(U\) have zero mass. In reversed chronology take the row that
reveals the \(r\)-th distinct nonzero failed fibre; there may be
additional failed fibres with zero ordinary pool, and they count in
that chronology as well. Write \(a_1,\ldots,a_{r-1}\) for the
previously failed labels and \(a_*\) for this new one, and let
\(H=X\prod_{i<r}(X-a_i)\). Using the true local masks in \(U\),
match \(bH(Y)\) on all strict predecessors by one row from \(U\):
on old failed labels and at zero the target already vanishes,
and all other prefix fibres can be matched independently.
For all \(q\) of degree at most \(r-1\), multiply this same row
fibrewise by \(q\) (still in \(U\)). Advance the difference between
the weighted scalar \(Hq\) and that true lift. Subtract its weighted
scalar model \(J(Hq)\). The error lies in \(Z\), since
\(\deg(Hq)\le2r-1\), and on the entire measured physical prefix
it is the negative weighted primitive, by strictness.
If it belongs to \(U\), its primitive must vanish at
\(a_1,\ldots,a_{r-1},a_*\), else that failed fibre would be
matched through its reveal. The primitive already has a root
at zero, and its derivative is zero at \(0,a_1,\ldots,a_{r-1}\).
It thus has at least \(2r+1\) zeros with multiplicity but degree
at most \(2r\). It is zero, forcing \(q=0\). This gives the required
\(r\) independent classes in \(Z/U\), including repeated clocks.
Beyond characteristic zero, this linear-algebra proof also applies
over a field with the indicated ordinary grades and factorial units
(through \(p\) suffices); it uses no anisotropy or positivity.

## 2. The sharp grade-five application

For width eighteen and \(f_6=7\), ordinary anchored separation
gives \(\dim E_6=14\) and the standard genuine backward rank floor
gives \(L_5=W\) of dimension four. Strict growth with the lower
grade-four rank floor gives \(\dim L_4=3\). These equalities are
recorded in the [actual placement/rank ingress](../erk12-eighteen-two-ghost-placement/README.md#1-exact-two-ghost-ranks);
its initial sharp-backward rank argument uses only
\(\dim E_6=14\) and not the number of zeros. If \(W\) were invariant,
the preceding increment at \(n=5\) would need to be at least two,
but it is one. Equivalently the actual \(W+WA+\mathbb K\ell_6\)
would have rank at most six and at least seven. No ghost is removed,
and ordinary normalized reversal on the living coordinates is not
assumed.

The LaggedBudget.lean module verifies the parity and protected rank
arithmetic using the four stock module runtimes. The full rank theorem
above is written; the native weighted Hermite dependency is already
in the repository.
