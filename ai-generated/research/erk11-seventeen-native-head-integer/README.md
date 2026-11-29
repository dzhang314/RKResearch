# Exact integer-polynomial low head and decoder checks

These stock Lean modules give a complete finite replay for the denominator-cleared small head. The closed enumeration covers every ordered binary graft term (not a choice of asymmetric tree representatives): exactly 65 through size six and 23 through size five.

Adata is the cleared seven-stage incoming array after physically replacing row seven by the revised affine mixture. Its common clearing polynomial is D_A(w)=48(w-1); normalized profiles have clearing power D_A^(n-1) at rooted size n. Bdata is the actual two-column-mixed decoder's power coefficients, cleared by D_B(w)=48w²(w-1)(w-2)². The offset source L is also cleared by 48. An untrusted Python exact generator records only these integer inputs. Lean recomputes the profile columns and all identity checks from the inputs.

The verified identities are:

- E error is zero through size five and on every nonunary size-six expression, with actual E=2 e4 + e5 on the old head.
- The released physical seventh coordinate is scalar-exact below size six. At six its error, after the explicit degree-five profile clearing, is L(w) times the same E error.
- At every decoder power k=0,…,5 and every ordered child t of size n≤5, the integer-polynomial identity is
  240 n D_A times the cleared B_k read of the cleared physical profile
  = 240 D_B D_A^n [k=n] + n D_B L_k Eerror([t]) [n=5].
  The degree of the auxiliary [t] profile is exactly at most six. Thus no grade-seven input is used.

Compile the published stock "Endpoint" module, then "HeadTreeCover", "HeadNumData", and "HeadNumCode" under stock Lean 4.36.0. All eight finite arithmetic gates checked without axioms; the general tree coverage theorem takes only standard Lean axioms. The independent generator takes the exact mathematical construction's head.json (local sibling) and was replayed without numerical sampling. This is a stock integer-polynomial certificate. Binding its denominators and evaluations to the chosen real literal A and decoder is a separate native step, not assumed in these results.
