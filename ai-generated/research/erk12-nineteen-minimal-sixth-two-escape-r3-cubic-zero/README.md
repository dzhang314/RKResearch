# The cubic zero-constant fit is impossible in the ERK12 three-head two-escape case

**Result.** In the real strict width-nineteen ordinary
order-twelve two-escape geometry with \((f_5,f_6)=(5,6)\),
\(r=3\), and at least seven active \(\ell\)-labels,
a cubic whole-head fit \(G\) with \(G(0)=0\) is impossible,
in either actual grade-three entrance and for either true
\(L_5\) rank. Thus the remaining three-head fits
are cubic with **nonzero constant** and four or five
quiet living labels. The real stage interval stays
**19–21**.

Use true grade equal to rooted size minus one.
The [three-head classification and prior degree reduction](../erk12-nineteen-minimal-sixth-two-escape-r3-quadratic/README.md)
supply actual \(h,Ch\in F_4,\ C^2h\in F_5\),
a fit \(G\) on all actual \(\ell\)-active sites,
five effective quiet labels, and the exact ordinary
quadrature of \(G\,dX\) through degree eight
on its quiet living sites. The prior result
already excludes three quiet living labels.
Its genuine \(qA\) calculation gives
\(\int_y^1 G=0\) at the last physical quiet
living site of clock \(y\), by true
\(L_4=\ell P_3\). No second upper mark
or genuine accessory grade is used here.

Write \(G=XH\), with \(H\) exactly quadratic,
and normalize \(H\) monic when using scalar
conditions. Every quiet living clock is nonzero
because \(G\) is nonzero at each such site.

If all five effective quiet labels live,
there are no raw-only effective labels.
Use the [original quiet correction](../erk12-nineteen-minimal-sixth-two-escape-low-degree/README.md#1-the-genuine-quiet-correction-and-the-first-strict-primitive)
with multiplier \(M=1\).
It clears all actual quiet raw peers by one
column of actual \(U\subset F_5\), and its two
clock marks of the correction stay in \(U\).
The three inputs and the original scalar
models \(G,XG,X^2G\) are true through
grade five, by the separate genuine head marks.
At the first physical quiet living clock
\(x\ne0\), all three inputs have zero strict
predecessors and their grades at most six
give literal exact primitive reads.
They give the three oriented moments
of \(XH,X^2H,X^3H\), contrary to
\(\int_0^x XH^2>0\), valid by rescaling
even for negative \(x\).

Otherwise there are four quiet living
labels and a sole raw-only effective quiet
clock \(\eta\), which may be zero.
Use the same true correction with
\(M=X-\eta\) and its first mark.
These are genuinely through grade five
by \(Ch\in F_4,C^2h\in F_5\), and their
scalar degrees are four and five.
They have only actual quiet living
support and vanish on strict predecessors
of the first such row with clock \(x\ne0\).
The two actual left primitives are
\[
          \int_0^x X(X-\eta)H(X)\,dX=0,\qquad
          \int_0^x X^2(X-\eta)H(X)\,dX=0 .
\]
For \(S_4\) the living quiet hull, the genuine
quadrature tested against \(S_4P_4\)
shows \(H S_4\) belongs to the
\(X\,dX\) Jacobi \(J_5,J_6\) pencil.
It has actual degree six, has the distinct
actual \(x,y\) as roots omitted by \(H\),
and the genuine upper condition is
\[
                            \int_y^1 XH(X)\,dX=0 .
\]
Neither the raw clock nor the chronology
of its peers affects these formulas.

## Exact scalar reuse with a different original upper integrand

The two lower equations and the actual
\(H S_4\) model are exactly the
[older lower eliminant](../erk12-nineteen-minimal-sixth-r4-common-pole/FOUR-MISMATCH.md#2-exact-lower-elimination-with-all-denominator-guards)
with \(a=\eta/x\).
If \(y=1\), use its fixed \(J_6-J_5\) split
directly; \(x\ne1\) and neither \(x\) nor
1 is a root of \(H\).
For \(y\ne1\), the earlier irreducible
degree-eighty \(x\) field and local place
at \((29,22)\) apply **to the same lower
equations, before using the upper one**.
The original \(a\) is local by the verified
unit-minor monic lift and reduces to \(0\);
\(\Delta(a)\) stays a unit. The scaled
monic \(\widehat H\) reduces to
\(Z^2+18Z+12\) there, and the quotient
having root \(y/x\) is the original cubic
whose ascending residues are \([2,24,6,11]\).

The genuinely different upper primitive
now gives a root of
\[
        V_0(Z)=
          \frac{\int_Z^{1/x} t\widehat H(t)\,dt}{Z-1/x},
\]
after a nonzero \(x^4\) rescaling and
the guarded division \(y/x\ne1/x\).
This polynomial is locally integral since
\(x,\Delta(a)\), and the primitive denominators
are units. It has actual degree three with
lead \(-1/4\). Because \(a\) reduces to 0,
its finite reduction is **identical** to the
older upper test with integrand
\((t-a)\widehat H(t)\), not equal to it
in general before reduction.
Its ascending residues are \([9,24,22,7]\).
The two cubic degrees survive and the
resultant is \(19\bmod29\), hence is nonzero
in the original number field. They cannot
have a common root even in an extension.
This proves the claimed zero-constant exit
with no additional field or order assumption.

Run \(\texttt{python3 replay.py}\) for the
older lower receipt and the independent
transport of the distinct upper integrand.
[ZeroCubicUpperGate.lean](ZeroCubicUpperGate.lean)
checks the modular upper Bézout identity and
actual grade arithmetic on stock Lean.
