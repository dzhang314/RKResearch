# The primitive clock condition in the original tableau normalization

For a characteristic-zero lower triangular order-eight tableau of width at most ten, let `g` be the common nonzero diagonal and suppose a path of nine strict nonzero entries ends at a nonzero weight. Write `u=(c₁−g)/g` and `v=(1−g−c₈)/g` with stages numbered 0 through 9. Neither ratio is 0, 1 or 2 by the native [opening exclusion](../sdirk-eight-nine-edge-no-vertical-end/README.md) and the original nonzero first shifts. The ratios need not be different for the following identity.

Use the actual forward head and the signed reverse head; the local reverse clock operator is `I−C`. For each of the middle operators `I,C,N=A−gI`, pair two operators on each side: the strict operator, or the centered clock at the fourth stage on that side. Multiply each pairing by `8!`. Call the matrices `B,K,T`. The three scalars `det(T)`, the coefficient of `s` in `det(B+sT)`, and the coefficient of `s` in `det(K+sT)` vanish at the true fourth clocks. Each is of degree at most one in each clock. Order its four coefficients as `1,a,d,ad`. If `q₀,…,q₃` are the signed maximal minors of the resulting three-by-four matrix, set `P=q₀q₃−q₁q₂`. It vanishes without assuming full row rank: the minors are proportional to the true vector of monomials, or all four vanish. No stage weights are divided out.

Put `h=g⁴u³(u−1)²(u−2)v³(v−1)²(v−2)`, and let `S` denote the [archived primitive integer clock polynomial](../sdirk-eight-depth-nine-first-ratios-algebraically-dependent/README.md). The exact identity is

    4^12 P = g^72 × 168955354770571264 × h^3 × S(g,u,v).

Every factor used to conclude `S(g,u,v)=0` from the physical equation is nonzero. The diagonal and all six ratio differences in `h` are nonzero by the opening guards; the nonzero integers, including `8!`, are nonzero in characteristic zero. This requires no excluded quadratic defect, unequal-ratio, rank, or sign hypothesis.

The literal order-word recurrence here reconstructs the three matrices; a second implementation uses divided-power integration. The two routes agree coefficientwise after accounting for the factor `g³/2` at each head. All twelve bilinear coefficients are compared in the full polynomial ring, not at chosen field points. The final integer division gives the archived coefficient SHA-256 for all 12,559 nonzero terms, with degree 42 in `g` and degree 18 in each ratio.

**Proof levels:** the companion native modules prove the three original equations, their cofactor consequence and the factor guards. This packet establishes the exact full-polynomial identification by independently replayable arithmetic, not by a full native Lean coefficient audit. It does not assert any new stage-count bound.

From the canonical research folder of this packet, with Python and python-flint:

    python3 -B exact.py | cmp - full-exact.txt
    sha256sum -c INPUT-SHA256SUMS
