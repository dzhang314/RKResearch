# Two singleton marks at each attained middle level

**Native theorem.** Work over a characteristic-zero field, with an order-eight lower-triangular Runge–Kutta tableau having at most ten stages, all diagonal entries equal to a nonzero \(g\), and no nine-edge strict dependency path ending at a nonzero output weight. For one and the same physical eight-edge spine, the following holds for every attainable doubled level \(m=3,4,5\). Write \(x=(c_1-g)/g,\ y=(1-g-c_7)/g\), where the subscripts label spine levels, not chronological row numbers. The two scalar polynomials \(M(g,x,y)\) and \(K_m(g,x,y)\) vanish. The singleton clock identities used to derive the second equation are also separate native endpoints. These are necessary equations, not existence or exclusion of a layout.

**Exact arithmetic and written corollary, separate from the native theorem.** At a fixed nonzero diagonal and a fixed attained middle level there are at most **54 distinct ordered pairs** \((x,y)\), not 54 tableaux or diagonals. This corollary uses the precise integer projections below; the resultant and determinant-multiplicity step are not claimed as Lean theorems in this packet.

## What the marks pay for

In order from input to output, the three middle slots correspond to spine levels 3, 4, 5. Leave the slot at \(m\) as a strict hop \(N=A-gI\). In the other two slots allow \(N\), a physical clock mark \(C=\mathrm{diag}(c_i)\), or deletion \(I\). Write \(W(U,V)\) for the resulting uncentered contraction of the original accelerated column and row, with \(U,V\) in the two singleton slots. The row is built from the literal weights \(b\), not a positive or normalized transpose. The two clocks are \(a,d\), in increasing height order. Both deleted one-hop words give \(D=W(I,N)=W(N,I)\). The true marked words with \(C-aI,C-dI\), individually and together, give
\[
 A=W(C,N)=aD,\qquad B=W(N,C)=dD,
\]
\[
 D^2W(C,C)-D\big(AW(I,C)+BW(C,I)\big)+ABW(I,I)=0.
\]
Thus no clock difference, diagonal polynomial, or shorter reading is divided out. In particular the formula remains valid if \(D=0\) at an outer placement. Only for attained \(m=4\) do we use the [separate central noncancellation proof](../sdirk-eight-depth-eight-central-original-noncancellation-native/README.md) to recover the actual two singleton clocks as \(A/D,B/D\). This does not constrain the two clocks on the doubled level to be different, and no individual interior weight is assumed nonzero.

An eleven-table scalar model uses the exact normalization \(40320\,W(w)=g^6 P_w(g,x,y)\). Each table \(P_w\) has degree at most seven in \(g\) and degree at most three in each ratio. The extra pure three-hop reading is zero, so \(M=P_{NNN}=0\). Replacing every read in the cleared equation by its integer table gives \(K_m=0\), because its terms are all cubic in the reads and \(g\ne0\). The native endpoint supplies the physical clock identities and both polynomial equations simultaneously for every attained \(m\); an interval with no attained middle level is not reduced here. The nine-edge path case is untouched.

## Why the fixed-diagonal count is 54

For each of the three genuine ordered slot choices, form the determinant \(P_m(g,X)=\mathrm{Res}_Y(M(g,X,Y),K_m(g,X,Y))\), padding its two input degrees in \(Y\) to 3 and 9. Their exact tridegrees in \((g,X,Y)\) are \((7,3,3)\) and \((17,9,9)\). Over the original integer coefficient ring the projection has bidegree \((90,54)\). Independent exact elimination at \(X=3\) and \(X=4\) gives the same two specialized determinants, each of degree 90 in \(g\), and their primitive gcd over the rationals is \(g^{18}\). Thus for **every** nonzero diagonal in a characteristic-zero field, at least one of these two section values is nonzero. The specialized *padded* determinant is therefore a nonzero polynomial of degree at most 54 in \(X\), including when either leading coefficient vanishes elsewhere.

For a fixed \(x\), the [nonzero opposing cubic](../sdirk-eight-depth-eight-cubic-opposite-head-fibres-native/README.md) gives at most three possible \(y\). If \(d\) distinct values \(y_1,\ldots,y_d\) satisfy both original equations, the evaluation rows \((1,y_i,\ldots,y_i^{11})\) lie in the left kernel of the specialized Sylvester matrix, with columns the shifted coefficient vectors of the two inputs. These rows are independent by their first \(d\) Vandermonde columns. Complete them to a constant invertible matrix and multiply the polynomial matrix on the left. The resulting first \(d\) rows each have every entry divisible by \(X-x\), hence the determinant is divisible by \((X-x)^d\). The distinct \(x\)'s contribute coprime powers, proving the total count. There is no root-separation, full-degree-at-a-physical-point, or transverse-intersection assumption.

## Replay

Set S to the canonical ai-generated/lean/RKCert/ReviewedNative directory. From this packet:
~~~
python3 -B generate.py --check "$S" | cmp - generation-exact.txt
python3 -B direct.py --sources "$S" | cmp - direct-exact.txt
python3 -B physical.py | cmp - physical-exact.txt
python3 -B replay.py plan --repo "$REPO" | cmp - closure.txt
python3 -B replay.py run --repo "$REPO" --lean "$LEAN436" --mathlib-path "$MATHLIB_ONLY_LEAN_PATH" --build "$NEW_EMPTY_DIR" > actual.txt
cmp actual.txt native-exact.txt
~~~
The generator uses SymPy and the four original shifted-word recurrences. The direct verifier reads all eleven complete native integer tables, independently constructs their divided-power integrals, then independently computes all three original resultants and their sections and gcds with python-flint. The standard-library physical regression covers 630 original sparse matrices including zero two-hop sums and identical doubled clocks, without suggesting these fixtures are order-eight methods. The fresh Lean 4.36.0 importer checks eleven endpoints, including the three separate physical clock theorems, with only standard axioms. The pinned historical warning and tactic hint are confined to predecessor sources.
