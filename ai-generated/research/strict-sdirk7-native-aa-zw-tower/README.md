# Strict SDIRK7 A/A: literal scaled Z/W tower and local receipts

This packet implements the complete native exact/residue tower from a
guarded original `HasOrder 7` tableau to the local residue
arithmetic. It reconstructs and separately verifies compact exact
witnesses for every mod-101 component. The F-leading guard is also
bound to a native stock checker. The other local witness equalities
remain hypotheses of the native endpoint, rather than compiler axioms.

## Exact physical tower (degrees 1757, 30, 3)

The previous [normalized projection](../strict-sdirk7-native-aa-mod101-normalization/README.md)
supplies the degree-1757 monic relation for a scaled exact \(S\).
Now form the literal width-30 \(F(S,Z)\) and the literal width-three
\(Q(Z,S,W)\) over their preceding exact/residue pairs.

A family of related exact and residue coefficients has a single
integral denominator, the product of the individually related unit
denominators. This gives an integral polynomial \(p\) of degree at
most its prescribed width \(n\), whose evaluation at the actual root
is the common multiple of the literal field polynomial. One *residue*
leading inverse suffices to normalize its image. With \(L=p_n\),
the exact extension then uses the integral monic relation for the
scaled root \(Y=L X\). The unscaled actual root is the linked
fraction (scaled root / leader), not an integral-field premise.

The relative power basis in \(Y\) maps to the successive unscaled
residue powers times the units \(\bar L^i\). The two compatible
relative bases compose with the \(S\) basis on the literal product
index \((\mathrm{Fin}\,1757\times\mathrm{Fin}\,30)\times\mathrm{Fin}\,3\).
No characteristic-zero degree or surviving leader is added as a
physical hypothesis.

- `actual_guarded_AA_no_order_of_ZW_receipts` takes only the
  preceding explicit scalar replays and the two leading inverses and
  joint unit ideal in the **fixed** residue tower.
- `actual_guarded_AA_no_order_of_component_receipts` produces the
  same contradiction from the original `HasOrder 7` with the
  literal per-component residue identities instead of a global ideal
  premise. It retains the visible, eight-live A/A, nonexceptional
  near-tap and read guards and uses no reverse ordinary order.
  Its field universe is `Type`, including the reals.

## Exact local kernels and the global product

For each literal factor \(p_i\), put \(E_i=(\mathbb Z/101)[S]/(p_i)\).
The first inverse normalizes \(F\) in \(E_i\). Inside the **whole**
monic width-30 quotient, confirm
\[
   V_i H = Z-Z_*,\qquad Q_3 I_i=1.
\]
Here \(Z_*\) is the same literal root from the normalized projection.
The first identity makes the kernel of evaluation at \(Z_*\)
lie in \((H)\). The second makes the actual \(Q\) leader a unit
in the entire unreduced \(F\)-only algebra, not only at \(Z_*\).

Over that specialization the genuine width-three quotient uses the
literal \(Q\), normalized by the specialized \(I_i\). Verify
\[
  (4P_{\mathrm{bare}}+N)J_i=1
\]
there, with the same [chosen physical norm](../strict-sdirk7-native-aa-cleared-joint-norm/README.md)
and actual fourfold bare coefficients. No \(U/V\) extension or choice
of orientation is needed in the transfer. The specialization stays
surjective in the monic \(W\) quotient. Its kernel is still contained
in \((H)\), as follows by taking canonical monic remainders and
checking coefficientwise divisibility by the base factor.
These facts give the local ideal \((H,4P_{\mathrm{bare}}+N)=(1)\).

No constructed CRT inverse or field irreducibility theorem is assumed
in Lean. The kernel of each local projection at every monic stage
is contained in the principal ideal of the corresponding \(p_i(S)\).
In the quotient by a proposed global ideal, its local-unit condition
makes each \(p_i(S)\) a unit. Their literal product is zero, hence
the global ideal is the unit ideal. This first combines the \(F\)
leader, then the \(Q\) leader, then the final two-generator ideal.
The exact tower uses those global facts and does not reduce the unknown
tableau in characteristic zero.

## Stored arithmetic and trust boundary

`aa-zw-certificate.json` stores a compact witness for all 17 factors.
Values are ascending mod-101 coefficients with **two hexadecimal digits**
per coefficient. It records only one \(F\)-leader inverse, one
degree-less-than-30 \(H\) cofactor, the degree-less-than-30
\(Q\)-leader inverse, and the three coefficients of the specialized
cubic inverse per factor (229,153 bytes). There is no stored large
resultant or high-degree cofactor of \(F\). The FLINT verifier
uses the actual native F/H/Q/4Bare coefficient tables and complete
modular fold, then checks each supplied equality by remaindering,
with no Euclidean witness generation in verification mode. It
also checks the factor moduli and selected \(Z_*\) against the previously
frozen literal data. The degree-1012 component took about 6 seconds;
the stored-witness verification took about 13 seconds and 130 MiB.

The earlier case guards, exact S arithmetic and the local component
structures are all **explicit premises** of the native main theorem,
which has only `propext`, `Classical.choice` and `Quot.sound`.
`aaGlobalFLeader_of_replay` now binds the **literal coefficient 30**
to all 17 small residue inverses and the global unit proof, with just
one Boolean premise. The optional `aaGlobalFLeader_compiled` uses
precisely one named compiler leaf, `aaFLeadTableCompiled`. This is
separate from every structural theorem. The FLINT results for the
other local equalities are independent exact arithmetic evidence,
not Lean assumptions injected into a completed native theorem.
A native Boolean replay for the H cofactor, Q leader, and chosen-norm
cubic inverse identities remains open. No unconditional native stage
bound or zero-visibility result is asserted.

## Replay

From this directory, with Python 3, SymPy and python-flint 0.9:

```sh
sha256sum -c manifest.sha256
python3 -B check-tower-fibers.py .. --verify aa-zw-certificate.json \
  --verify-lean-lead SDIRKSevenAAZWLeadData.lean
```

The exact structural modules are in this order, with prior
`strict-sdirk7-native-aa-mod101-normalization`, `aa-hensel-strip` and
`aa-cleared-joint-norm` on `LEAN_PATH`:

1. `SDIRKSevenFractionalPolynomial`, `SDIRKSevenFractionalRootStage`
2. `SDIRKSevenAAZWResidueModel`, `SDIRKSevenAAZWActual`
3. `SDIRKSevenMonicFactorIdeals`, `SDIRKSevenAAZWComponent`,
   `SDIRKSevenAAZWFactorJoin`, `SDIRKSevenAAZWOfLocals`
4. Stock `SDIRKSevenAAZWLeadData`, `SDIRKSevenAAZWLeadProgram`,
   and optional `SDIRKSevenAAZWLeadCompiled`
5. `SDIRKSevenAAZWLeadSound` and optional `SDIRKSevenAAZWLeadLiftCompiled`.

The three stock modules passed on Lean 4.34.1, 4.35.0, 4.36.0, and
4.37.0-rc1. The intended Mathlib environment is Lean 4.36.0
(`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. A direct `lean -j1`
build with each module written to a separate output directory was used.
