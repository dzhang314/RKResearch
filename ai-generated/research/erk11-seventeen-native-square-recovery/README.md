# Native real final-square recovery for the same 17-stage ERK11 witness

The [exact mathematical construction](../erk11-seventeen-double-real/README.md)
already produces an ordinary order-eleven scheme with seventeen stages.
This packet reconnects its last nonlinear scalar gate to the *same*
native real root and physical output. It does not introduce a second
root or a new fit.

## Exact native statements

- **RootSquareAdapter.lean.** The actual real evaluator at the unique
  narrow-box root has the checked semantics of the frozen kernel
  register program. The theorem ERK11Square.exactClearedSquare gives the
  fully interpreted cleared last numerator equal to zero at that root
  without hypotheses. The eighth residual is register 1303. This
  cannot be replaced by the value at the approximate dyadic center.
- **SquarePolynomialSemantic.lean.** All nine numerically internal
  leaves used in that numerator are bound to native polynomials,
  ordinary and first-Beta coefficient moments, and the literal
  cardinal numerator/denominator operands. The defining polynomial is
  formed from the **actual** register coefficients 106 through 111.
  The leaves include \(G(u)\), \(G(1)\), \(\ell_0G\), \(\ell_1G\),
  \(\ell_0 G^2\), \(k_u,k_e,I_u,I_e\). The last two are interpreted as
  \(\nu_{11}(X P)-y\nu_{10}(P)\) on the two ten-coefficient
  unnormalized cardinal lists. The proof is in terms of the existing
  trusted expression-reference semantics, not matching decimals.
- **SquarePhysicalAdapter.lean.** The theorem
  ERKPhysical.FinalQuadratic.native_square_of_poly_bindings
  proves \(b\cdot(\mathrm{endH})^2=0\) for the actual
  [physical A and b](../erk11-seventeen-native-physical-bound/README.md)
  given the finite scalar bindings named in its type. Here endH on
  the first sixteen rows is \(G(A1)\) except for the literal signed
  gap on the two repeated stages; on physical stage seventeen it is
  the actual negative old weighted mean divided by the actual last
  weight. The theorem endH_zero_mean checks that mean directly.
  The literal \(p_U,p_V\) split is tied to the two actual first-Beta
  entries, and every denominator used by the square cancellation is
  discharged by the existing kernel-checked interval guards. The
  physical moment proof uses the actual three exceptional coordinates
  and the actual zero of the eighth register, no independence of the
  two repeated stage profiles.

The remaining hypotheses of the physical square are exactly the two
physical repeated clock equalities with \(u\), the terminal clock
\(1\) (already proved in the [existing endpoint links](../erk11-seventeen-native-endpoint-links/README.md)
but left explicit to keep the new module smaller), the two ordinary
physical moments of \(G\) and \(G^2\), and the two cardinal weight
links for the actual paired pool and terminal. The raw polynomial
moments themselves have been identified here; the missing part is
their payout by the literal physical weights. This is **not** an
unconditional native \(bH^2\) theorem, a true size-five incoming mode
proof, or an end-to-end native HasOrder 11 claim.

## Verification

The [stock receipts](STOCK.md) describe the five algebraic and checked
reference modules, including the supported stock versions. The three
real modules above were independently compiled on the repository's
pinned Lean/Mathlib 4.36.0 (Mathlib commit
fc4f59e577feb1a4956671bc04ac18aaaf8cd842). All printed real assertions
use exactly propext, Classical.choice and Quot.sound. No native
decision oracle, untrusted inequality, or placeholder is used.

Build the prior ShortProgram, kernel root, real root/narrowing,
physical tableau, and actual adjoint from the archived **source** per
their READMEs. The polynomial semantics need CardCode, CardSemantic
and CardLaws from the existing endpoint-links packet. One can skip
its ten CardRef weight gates and its final PhysicalEndpoint in this
focused replay, since the already published terminal clock is
passed as a premise here. From this directory compile QuadraticClear,
SquareRegisters, SquareJoin, PhysicalSplit, SquarePolynomialCode,
RootSquareAdapter, SquarePolynomialSemantic and SquarePhysicalAdapter,
in that order, putting the output and the exact pinned dependencies
on LEAN_PATH. Check manifest.sha256. No binary proof object is
shipped.

