# Five marked interior heights are impossible at active depth seven

To exclude this layout, first use the original order-eight equations to force
the strict common diagonal to satisfy a particular degree-nine polynomial.
It then suffices to rule out all five marked clocks at every root of that
polynomial. The proof below does this over **every characteristic-zero
field**, including extensions in which it might a priori seem necessary
to search for the individual clock values.

The native endpoint is
`RKResearch.Certified.Graded.IntegralWord.LocalRead.not_five_marked`.
Let $g\ne0$, let $N=A-gI$, and suppose the actual tableau has order eight,
has at most ten stages and has no eight-edge $N$-walk ending at a nonzero
**individual** output weight. In a seven-edge cover of the ancestors of
the output, suppose that five of the six interior heights each have one
numerical abscissa, and four of those five heights each consist of just
one actual stage. These assumptions are contradictory. Lower triangularity
and a common diagonal make the walks exactly the strict increasing paths
of the tableau. The use of the more general cover formulation underneath
the result does not assume that the two rows at different heights have
different abscissae or nonzero weights.

### Why the arithmetic excludes every set of five clocks

1. Designate the missing mark and the extra mark (the one not assumed to
   be a singleton). The preceding
   [degree-nine reduction](../sdirk-eight-fifth-monochromatic-ninth-polynomial-native/)
   proves $d_9(g)=0$ for all 30 ordered choices. For clarity, a mark can
   kill a whole constant-clock height, whereas a one-dimensional cut
   requires an actual singleton. `actual_inputs` verifies each marked list
   and its cut separately. The 30 choices involve 228 uses of legitimate
   physical cuts and 29 distinct bilinear or trilinear covariance equations.
2. Each elimination step substitutes already established clock values as
   *homogeneous* pairs $(N(g),D)$, with $D$ an explicit integer. A new
   clock is the pair $(x,1)$. After multiplying by the denominators of
   its new readings, the resulting original multilinear form equals
   $P(g)\prod_j(D_jx_j-N_j(g))$ at each root of $d_9$. The empty product
   means 1. The identity is proved at the eight homogeneous basis triples
   and extended by multilinearity. Bilinear entries have a fixed dummy
   third axis, not a third physical row.
3. Each step also supplies an integer-polynomial identity
   $U P\equiv n\pmod{d_9}$ for a specific **nonzero integer** $n$.
   Thus $P(g)\ne0$ at every such root in a characteristic-zero field.
   Every purported solution of that covariance must obey at least one
   of its new linear factors; if none remain, there is no solution.
   There are 44 immediate contradictions, 67 one-factor rules and nine
   genuine two-factor rules. Both alternatives of every two-factor rule
   are followed. No invertibility of a variable clock difference, output
   weight, shared-clock pool, or guessed leading coefficient is assumed.
4. Twenty-two distinct proof trees cover the 30 designated placements.
   Their leaves are the local contradictions above. This is a statement
   about the actual clocks in the arbitrary coefficient field, not about
   their existence only inside a chosen number field. All five-singleton
   layouts are included by designating any one singleton as the extra
   mark. No conclusion for a layout with only four monochromatic
   interior heights, or for depth eight or nine, follows from this alone.

### Exact and native checks

From the packet directory in the canonical checkout:

```sh
sha256sum -c SOURCE-SHA256SUMS
sha256sum -c SHA256SUMS
python3 -B direct.py | diff -u direct-exact.txt -
python3 -B generate.py | diff -u generate-exact.txt -
python3 -B replay.py plan | diff -u closure.txt -
python3 -B replay.py run --lean "$LEAN" --mathlib-path "$MATHLIB_ONLY" --build "$EMPTY" | diff -u native-exact.txt -
```

The first two Python replays use python-flint. The direct replay parses
the actual local-rule sources and independently recomputes all 214
nontrivial homogeneous identities and all 120 pivot identities using
literal rooted-tree factorials, then checks every cut location. It also
replays the earlier affine-coordinate proof at all 462 nodes of the
36 five-mark variants. The generator instead starts with the archived
decision traces and recovers 49 Lean sources byte-for-byte in a fresh
temporary directory. Neither replay invokes Lean or substitutes for its
proof. The final command uses only an empty output directory and the
pinned Lean 4.36 Mathlib/package cache; no precompiled project artifacts
are accepted.
