# Central depth-eight cancellation forces four true scalar reads to vanish

Work over a characteristic-zero field. Let A be lower triangular with common nonzero diagonal g, let b be the original output row, and suppose the ordinary tree order is at least eight, there are at most ten stages, and there is no original nine-edge dependency path ending at a nonzero output weight. Fix an admissible depth-eight cover with the extra row at level 4. Write j and k for the singleton spine rows at levels 3 and 5. For N=A−gI, let q=(N²)ₖⱼ. This is the **sum** of both actual two-hop products, not the presence of either path. No extra output-weight, sign, or clock-separation assumption is made.

1. The actual eight-hop mass bᵀN⁸1 is nonzero if and only if q is nonzero. The same equivalence holds for the actual two-hop sandwich WN²U using the previously proved nonzero accelerated coordinates Uⱼ and Wₖ.
2. If q=0, then bᵀN⁵U, WN⁵1, WN²U and WN³U all vanish. For the fourth equation the ordinary and signed supports, starting at 3 and ending at 5, are already too far apart after three hops, without the q hypothesis. For the first three, the middle factor is the literal q; for the eight-hop mass the two outer strict powers are products of nonzero singleton spine edges and the terminal output weight.
3. Put x=(c₁−g)/g and y=(1−g−c₇)/g, using spine-level rather than chronological row subscripts. The two fifths give L(g,x)=L(g,y)=0, with the primitive cubic L of [the one-ended proof](../sdirk-eight-depth-eight-one-ended-loss-impossible-native/README.md). The two true sandwiches give phi2(g,x+y,xy)=phi3(g,x+y,xy)=0. Together these are the native System at the original physical ratios. No elimination in x, y, or g is assumed here.

For precision each native phi is normalized by 40320 trace = g⁶ phi. Its symmetric coefficient polynomial is computed from the twice-head profiles and exact beta-integral matrix; the two-hop normalization is proved from the four ordinary model words inside Lean. The three-hop normalization uses the [existing genuine two-ended realization](../sdirk-eight-depth-eight-cubic-opposite-head-fibres-native/README.md). Neither a collapsed central clock nor a difference of clocks is inverted. In particular nothing here says that a central placement or a nine-edge path is impossible.

## Replay

With S the canonical ai-generated/lean/RKCert/ReviewedNative directory, run:
~~~
python3 -B generate.py --check "$S" | cmp - generation-exact.txt
python3 -B direct.py --sources "$S" | cmp - direct-exact.txt
python3 -B replay.py plan --repo "$REPO" | cmp - closure.txt
python3 -B replay.py run --repo "$REPO" --lean "$LEAN436" --mathlib-path "$MATHLIB_ONLY_LEAN_PATH" --build "$NEW_EMPTY_DIR" > actual.txt
cmp actual.txt native-exact.txt
~~~
The generator uses SymPy. The independent standard-library comparator parses the two literal symmetric native expressions, reconstructs the original rooted words on degree-complete grids and checks the actual signed contractions on sparse physical matrices including path cancellations. Those regression matrices need not have RK order eight. The native importer checks twelve theorems and only standard axioms. The inherited warning and tactic hint in the cold transcript are in pinned preceding sources, not in these modules.
