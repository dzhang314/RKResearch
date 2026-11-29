# The order-eleven dual flag on the reviewed rooted-tree API

[DIRK11DualMomentFlag.lean](../../lean/RKCert/ReviewedNative/DIRK11DualMomentFlag.lean)
proves
\[
    \texttt{Data.hasOrder}:\quad
    \texttt{Data}\ A\ b\ g\ x\ o\;\longrightarrow\;
    \texttt{RKResearch.HasOrder}\ 11\ A\ b .
\]
This is an ordinary theorem over an arbitrary commutative ring and
finite stage index type, with the actual reviewed matrix, weight,
rooted-tree, and order definitions. In particular, no enumeration of a
separately defined forest syntax is substituted for the public API.

The band is zero before degree three; otherwise it imposes zero at the
origin $o$, the $\mathbf b\,\mathbf x^i$ moments for $i+d\le10$ and the
$\mathbf g\,\mathbf x^i$ moments for $i+d\le7$. The certificate supplies:

* an affine relation between the physical clock and the reverse
  variable, plus preservation of the zero origin by $A$;
* four-degree weighted adjoint formulas, and one-degree ghost adjoint
  formulas, stated as coefficient ranges (including the permitted
  exceptional origin term);
* vanishing on weighted support through grade five; grade-three
  vectors in the span of the dirty basis vector $\mathbf e$; and
  grade-four vectors in the span of $\mathbf e,\mathbf h$;
* $\mathbf g\mathbf e=0$, and the two actual membership tests
  $A\mathbf e\in D_4$, $A\mathbf h\in D_5$;
* the ten primitive memberships and eleven scalar quadratures.

The new module proves all required $A$ actions from these data, all
clock padding from the affine relation, all product inclusions from
support, and the final weighted silence. The existing denominator-free
[SufficientGradedFlags](../../lean/RKCert/ReviewedNative/SufficientGradedFlags.lean)
then supplies the complete Butcher-product induction and the public
`HasOrder` conclusion. The [characteristic-zero D360 proof](../dirk11-thirteen-k3-short-flag/REAL-ORDER11.md)
constructs these inputs mathematically. The exact clocks, number field,
interpolation identities and evaluations of the two basis columns have
**not** been assembled into a Lean instance of `Data`; this is a
native sufficient criterion rather than an end-to-end certified
degree-4320 literal.

## Replay

In a checkout with the repository's pinned Lean/Mathlib toolchain and
usual Lake dependencies:

    cd ai-generated/lean
    lake build RKCert.ReviewedNative.DIRK11DualMomentFlag

On matched Lean/Mathlib **4.34.1, 4.35.0, 4.36.0, and 4.37.0-rc1**, fresh focused checks compiled the two upstream RKResearch modules,
four existing native modules (including the sufficient flag induction),
and the new theorem. `#print axioms` reports only `propext`,
`Classical.choice` and `Quot.sound`. [Four-release receipt and exact source hash](verified.txt).
