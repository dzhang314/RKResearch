# Stock recovery of the frozen real ERK11 final-square certificate

This additive packet restores the local scalar endgame at the same
literal root and tableau as the [17-stage construction](../erk11-seventeen-double-real/README.md).
It is not an independent fit, and it proves no new physical rooted
order without the remaining real bindings.

* QuadraticClear.lean clears the final square from an ordinary square
  baseline, the signed same-clock pair and the true endpoint
  replacement. No artificial ordinary weight or equality of the
  two doubled-stage profiles is introduced. Its ring identity is
  division-free; only the final cancellation asks for a true unit.
* SquareRegisters.lean decodes the published ShortProgram opcode and
  checks the exact eighth output address 1303. It proves the
  cleared residual formula using only a correct arithmetic
  interpretation of that frozen register graph.
* SquareJoin.lean takes a zero of that actual eighth output, the
  ordinary-live complement at the pair, the actual signed Beta
  split, the linear mean, two cardinal weight identities and the
  actual denominator unit. It obtains the final cleared square
  without appealing to an approximate root.
* PhysicalSplit.lean checks the literal p split at 4938 and 4939 and
  the actual three ordinary weight addresses 5597, 5601, 5621 against
  the existing extended physical program.
* SquarePolynomialCode.lean checks all nine omitted scalar references
  using the existing trusted Ref interface. In the fixed order
  \(G(u),G(1),\ell_0G,\ell_1G,\ell_0G^2,k_u,k_e,I_u,I_e\) they are
  exactly 1113, 1121, 137, 151, 1103, 1209, 1217, 1252, 1287.
  Each of those nine data checks has no axioms.

The first three modules were compiled independently with stock Lean
4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1. All five were also compiled in
one clean 4.36.0 stock pipeline against the published predecessor source
archives; the proof axioms are at most propext, Classical.choice and
Quot.sound. No pinned Mathlib slot was used for this packet. Only source
and exact receipts are intended for integration. This scope is the
arithmetic root/square implication, not native bH² for the actual real
tableau until the physical clocks and ordinary polynomial payout are
identified, and not native HasOrder 11.

For the stock source dependencies, extract ShortProgram.lean from
the short/ directory in the trusted root archive and PhysicalProgram.lean
from the physical bound archive. The final nine-code file also uses the
already reviewed stock CardCode and its RefCore/RefHints dependencies
from the native endpoint links. Use the same exact source versions for
all imported modules, and put their independently built oleans on
LEAN_PATH. The fuller real adapter separately uses the existing
Mathlib semantics, cardinal weights and the actual guarded root.

