# One special end: eliminating the other fourth clock on the original tableau

Suppose a lower triangular tableau over a characteristic-zero field has order at least eight, at most ten stages, a common nonzero diagonal $g$, and a nine-edge path of nonzero strict coefficients ending at a stage of nonzero output weight. Number the original stages from zero. The two initial shifts are $t=c_1-g$ and $u=1-g-c_8$. If either shift is $g$ or $2g$, then three two-site determinant equations have **one common finite solution**: the actual fourth abscissa from the opposite end. Their three pairwise resultants, formed without division, must vanish. No hypothesis on the other initial shift, on individual output weights or on the rank of a chosen pair of columns is needed.

The [Lean endpoint](../../lean/RKCert/ReviewedNative/SDIRK8SingleVerticalEliminants.lean) starts from those tableau hypotheses. It does not assume the determinant equations or the existence of a solution to the scalar equations. This establishes the physical implication; it does not itself exclude a single special end or prove the full eleven-stage lower bound.

## Why all three equations are affine in the same abscissa

Write $N=A-gI$ and $C=\operatorname{diag}(A\mathbf1)$. At a special forward end the two columns are $N\mathbf h$, where $\mathbf h$ is the existing grade-two accelerated head, and the cubic $\prod_{j=0}^2(C-(g+jt)I)\mathbf1$. At a regular forward end the two columns are $N\mathbf h$ and $(C-cI)\mathbf h$, where $c$ is the actual fourth abscissa. At the reverse end use the corresponding original rows, starting from $\mathbf b^\mathsf T$; the cubic in forward coordinates has the opposite sign from the local monic cubic. The [separate support lemmas](../../lean/RKCert/ReviewedNative/SDIRK8SingleVerticalCutSupport.lean) do not assume characteristic zero. Each scalar pairing is [paid by the original rooted-tree order conditions](../../lean/RKCert/ReviewedNative/SDIRK8HybridProbeReads.lean).

At the special end the fourth abscissa repeats one of the first three and is therefore a root of the cubic. The supports of the input and output pairs overlap only at the two central levels. Denote their pairings with $I,C,N$ by $B,K,T$, respectively. On these levels the strictly lower triangular part can contribute just one off-diagonal entry. Hence the [three physical equations](../../lean/RKCert/ReviewedNative/SDIRK8SingleVerticalPhysicalPencils.lean) are
$$
 \det T=0,\qquad [s]\det(B+sT)=0,\qquad [s]\det(K+sT)=0 .
$$
This does not require $B$ to be invertible. Express the regular end's abscissa $c$ in ordinary forward coordinates. Place that end in row position, transposing the arrays if needed. The first row is fixed. Each entry of the second row at $c$ equals its value at zero minus $c$ times the entry with that mark deleted. This follows [on the original signed and ordinary words](../../lean/RKCert/ReviewedNative/SDIRK8SingleVerticalErase.lean).

Let $E_i(c)$ be the three determinant expressions above. Linearity in that one row gives $E_i(c)=E_i(0)+c(E_i(1)-E_i(0))$. All three vanish at the very same physical fourth abscissa. Substituting it gives
$$
  (E_i(1)-E_i(0))E_j(0)-(E_j(1)-E_j(0))E_i(0)=0
$$
for every pair, even when one or both slopes vanish.

## Relation to the previously certified scalar sextics

The [rank calculation](../sdirk-eight-nine-chain-single-vertical-unique-parameters/README.md) uses the regular end's *local* abscissa $a$: in forward-special orientation $c=1-a$, and in rear-special orientation $c=a$. The exact comparison in this folder expands the original rooted words in both orientations for both special ratios. After switching ends, the strict and mass determinants are unchanged and the reverse clock determinant is the forward mass determinant minus the forward clock determinant. Reflect that last clock determinant back for the rear-special comparison. For each pair the resulting cross-product in $a$, with matrix entries scaled by $8!$, satisfies the polynomial identity
$$
 64\,\Delta_{ij}^{\mathrm{phys}}=g^{18}\,k_xg^{2x+2}v^3(v-1)^2(v-2)\,H_{ij}(g,v).
$$
Here $x\in\{1,2\}$ is the special ratio, $v$ is the opposite ratio, and $k_1=688128,\ k_2=462422016$. All six $H_{ij}$ are the immutable coefficients in the earlier rank calculation. This last comparison is an exact external calculation, not a native Lean proof of the sextic identities or of the scalar rank theorem.

## Reproducibility

In the canonical checkout, from this folder:

~~~sh
sha256sum -c SHA256SUMS
sha256sum -c SOURCE-SHA256SUMS
python3 -B crosswalk.py | diff -u crosswalk-exact.txt -
python3 -B replay.py plan --repo ../../../ | diff -u closure.txt -
python3 -B replay.py run --repo ../../../ --lean "$LEAN_BIN" \
  --mathlib-path "$MATHLIB_ONLY_LEAN_PATH" --build "$EMPTY_BUILD" | diff -u native-exact.txt -
~~~

The independent consumer prints ten named theorems. The native transcript is for Lean 4.36.0 with Mathlib; none of the new declarations or imported proofs uses anything beyond the standard axioms. The 1,507-source dependency plan pins source bytes, including the external consumer; 1,500 of these sources agree with the earlier simultaneous-vertical native audit. The generic arithmetic crosswalk uses only the Python standard library and checks the hashes of its two published inputs before use. No external solver result is imported as an axiom.
