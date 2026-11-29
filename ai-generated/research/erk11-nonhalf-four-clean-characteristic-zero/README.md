# The entire four-clean closure holds over characteristic-zero fields

This supplements, without altering, the
[complete real four-clean proof](../erk11-nonhalf-four-clean-real-exclusion/README.md).
Under its maximal all-live nonhalf endpoint hypotheses, the same
four-clean chart is empty over **every characteristic-zero field**.
The previous real priority was checked independently; this packet
extends the coefficient domain but does not further change the
scope of the chart or the global 17–18 stage interval.

## Complex algebraic check and transfer

The earlier proof excludes the pivot-zero cases by exact rational
polynomials before real isolation. In the remaining case the
necessary equations are \(L=E_F=E_B=0\) with \(D\ne0\),
and both coordinate projections have the same exact squarefree
support polynomial \(G\) of degree 43 over \(\mathbb Q\).
None of these deductions require order or positivity.

Rather than restrict to the eleven real roots of \(G\), test all
43 complex roots in both coordinates. Use the same exact factor
and root enclosure objects as in the real replay. Their enclosures
are guaranteed to isolate one root each and are pairwise disjoint.
For any one of the 1849 pairs:
- If the directed evaluation of \(L,E_F,E_B\) has a strictly signed
  real or imaginary part, the corresponding polynomial cannot vanish.
  This supplies 1806 exclusions, logged by grid entry.
- For the remaining 43 pairs, certify \(D=0\) exactly. At rational
  coordinates use direct evaluation. Otherwise the exact minimal
  factor of \(r_*\) divides \(\operatorname{Res}_y(D,S)\);
  the leading \(y\) coefficient of \(D(r_*,Y)\) is certified
  nonzero. Thus some finite complex ordinate must have \(D=S=0\).
  Its ordinate belongs to the 57 distinct certified complex roots
  of \(\operatorname{Res}_r(D,S)\). Directed exclusion of the other
  candidates gives a unique admissible ordinate with the same exact
  factor and cached root index as \(y_*\). Thus \(D(r_*,y_*)=0\),
  not just an interval containing zero.

Every characteristic-zero field contains \(\mathbb Q\).
Any original hypothetical \((r,y)\) satisfying the projections
lies in a finite algebraic extension \(\mathbb Q(r,y)\), which
embeds in \(\mathbb C\). Equations and nonzero guards are preserved.
The certified complex exclusion is therefore an exclusion over
the original field, including every ordered field.
Separately, the resulting *scalar polynomial gate* is impossible
over any nonzero commutative \(\mathbb Q\)-algebra with its guards
units: reduce modulo a maximal ideal. This last statement is
not a general ring transfer of the RK rank/physical support hypotheses.

## Replay

Run `python replay.py` with `python-flint==0.9.0` and assertions enabled,
with the prior real packet in its normal sibling directory.
The optional `--real-replay` argument points to that replay in a
different checkout. The 43-by-43 log labels \(L,F,B\) by the tested
polynomial, `r/i` by a strict real/imaginary part, and `+/-` by
its sign. `Dq` is an exact rational evaluation and `Dm` is an
exact unique factor/root match. No new Lean theorem or formalized
complex isolation is asserted; the scalar Lean files in the
preceding three packets still verify their stated algebraic cores.
