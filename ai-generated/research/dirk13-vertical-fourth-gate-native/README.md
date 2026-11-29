# Portable native fourth and fifth eliminants: third observation genuinely vertical

This is the parameter-specific native layer of the [arbitrary third-vertical
chronology](../dirk13-real-quadratic-third-vertical/README.md), building on
the [actual two-feature causal eliminator](../dirk13-signed-chronology-native/README.md).
It covers normalized first labels 1,t, then the first genuine vertical at u.
The local fourth/fifth clock numbers are not assumed to lie in the unit
interval or among Radau sites. It is NOT the complete 17-stage lower theorem.

**Fourth.** `VerticalFourthSquare.lean` exposes all eight original entries
of the local scalar/head interpolation after multiplying by the single
common denominator D=12(t−3)(3t−1)(u−1). Three small polynomial identities
factor the two sides separately. The entire cleared necessary fourth
scalar gate is identically

    432(t−3)²(3t−1)³(u−1)³ x²[(x−t)(x−1)]²(x−u)² θ(x)²,
    θ(x)=(t²−6t+1)x+2t(t+1).

The polynomial identity is proved in every commutative ring.
`proper_fourth_forced` shows that the actual three scalar/head equations
force θ(x)=0 under the explicit distinctness/nonzero chart guards; in
particular there is NO assumption that H≠0. The kernels of the degree
drops t=0,1/3,3, x=0, or the subsequent exceptional slope at a double
root are separate prior case lemmas, not suppressed divisions.

**Fifth.** The two actual paid null-feature gaps have a short new
representation. In `FifthCores.lean` the integer polynomials A,B,C,E
depend on t,z only. `fifthCore` proves

    A E+B C=9(t²−6t+1)(z−t)(z−1) θ(z)³.

`fifthCoreDerivative` proves the entire z derivative independently. With
the common nonzero specialized denominator 120(t−3)(3t−1)(u−1)
(t²−6t+1)(t²−4t+1), the four scaled true gaps are respectively

    2(t−3)(3t−1)(u−1)(t²−4t+1) z² A,
    −5(t−3)(u−1)²(t²−4t+1) z² B,
    −4(3t−1)(z−u) C,   −10(u−1)(z−u) E.

`VerticalFifthGate.lean` ties the resulting factorization back to the
original physical finite-matrix signed reads. It proves (i) any nonzero
scalar OR head observation at a fresh proper label must again satisfy
θ(z)=0; (ii) a new zero cannot carry a head when the earlier vertical
u is nonzero, despite the z² factor in the scalar determinant; (iii) an
old regular proper 1,t cannot acquire an independent direction, by the
full derivative at its simple root; and (iv) at a proper old pure
vertical a second scalar is excluded by the UNDIFFERENTIATED core
identity. The separate `mixed_fourth_from_ten`/`proper_plane_from_ten`
lemma excludes the repeated proper fourth site, and the given zero-clock
line handles an already represented zero. These arguments do not divide
by the scalar weight of a vertical. Explicit nonzero premises on
the displayed factors distinguish these statements from singular charts.

**Scope of source matching.** The two Lean levels take the listed
cleared interpolation entries as inputs, rather than assuming the
fourth/fifth determinant conclusions. `match-prefix.py` obtains all eight
fourth entries from the original causal recursion over Q(t,u,x) and matches
the exact numerators. `gen-fifth-core.py` extracts the four fifth entries
and their formal derivatives from the independent physically-paid
fourth-row routine (including its genuine double-slope payment). In
default mode it checks the existing native source; `--write` regenerates
only `FifthCores.lean`. The matching of the physical prefix to all
these coefficients, and the exceptional fourth-slope interpolation
proof, are still separate mathematical/exact symbolic proofs. The
unrestricted lower theorem is not claimed as an end-to-end Lean theorem.

Run both Python scripts with python-flint and SymPy and sibling source
packets available. For the native replays generate the two predecessor
olean files in a temporary directory D, as described in the signed
chronology packet. For each individual same stock toolchain with
LEAN_PATH=D, check VerticalFourthSquare.lean and FifthCores.lean with
`-j 1 -o D/Name.olean`, then check VerticalFifthGate.lean. The four
original stock-version transcripts contain no added axiom or sorry.
