# Literal affine y and x clones of the 17-stage real ERK11 tableau

For the actual matrix A over the chosen narrow-box root, this packet proves:

- The row added at each of the two new stages is its actual lifted cardinal readout applied to all old rows, plus the actual fitted coefficient times its previous null vector. "literalCloneRow" proves this on **all seventeen physical columns**. "literalCloneRead" consequently works on any vector, not just scalar powers.
- The degree-bounded abstract cardinal rule reproduces polynomials. Its divided leading-coefficient row annihilates every polynomial below the competing degree. The concrete eight/nine old cardinal roots are literal subsets of the ten previously proved distinct nodes.
- The arithmetic-circuit coefficients are these exact real cardinal readings. The physical lift gives one half to each repeated-u coordinate; on general vectors the compressed rule reads their average. This applies to a genuine ± leakage, not an assumed equality of physical derivatives.
- The first null row has the literal scaled barycentric entries and zero total mass. The second is literally e_x minus the previous actual cardinal row and also has zero total mass. Thus the actual new matrix clocks are x = v(125) = 1/2 and y = v(7). The theorem names are "ERKPhysical.ClockMesh.nativeX" and "nativeY"; the physical stage indices are 14 and 15 (zero-based).

These claims are structural clock/row identities only, not an ordinary order-eleven result or proof that the null rows kill every rooted profile. No assumptions on vanishing rooted profiles, polynomial moments of the final output, or rank are used.

Use repository Lean 4.36.0 / pinned Mathlib. Existing dependencies include "CloneClockCode", "DecoderSemantics", "LowSevenNative", "HighClockTaps", and the published "CardPayout" (with its stock "CardRef00" through "CardRef09"). Rebuild the seven module sources in this order:

1. "CloneRows"
2. "CloneAffinePolynomials"
3. "CloneScalarNodes"
4. "NativeLift"
5. "CloneLiftSums"
6. "NativeCloneTheta"
7. "NativeCloneClocks"

All seven compiled. The key theorem axiom reports contain only propext, Classical.choice, and Quot.sound. The older "CardGraph", "CardPayout", and "PhysicalEndpoint" were also independently rebuilt; their separately published theorem scope does not change in this packet.
