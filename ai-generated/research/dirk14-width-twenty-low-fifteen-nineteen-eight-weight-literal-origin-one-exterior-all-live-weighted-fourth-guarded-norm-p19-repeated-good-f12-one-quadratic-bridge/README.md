# The one same-triple quadratic bridge for repeated-good f12

This uses the [verified fixed-role receipt](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-repeated-good-f12-fixed-pairs/RECEIPT.md)
in the existing earlier-ghost, all-live, first-weighted-fourth real
DIRK14 width-20 chart. It tests **one** moving representative
and transports its two conjugate copies, not a moving-orbit scan.

The fixed receipt evaluated all twelve fixed roles and left only
\((r,u;\{a,b\})=(1,0;\{5,6\})\) on zero-based clock indices.
Its padded rank is four and its square-free finite gcd \(g\)
has degree two; both geometric points are guard-unit, with no
common infinity point. Thus its formal corank charge is two.
The new orbit is \((1,5;\{0,6\})\), \((1,6;\{0,5\})\).
It leaves the fourth clock and the unordered early triple
unchanged and only changes the distinguished third label.
The catalog of degree-twelve residue labels is verified in
the exact base. No degree-24 field context or quadratic root
is constructed.

## 1. Formal basis and exact divisibility test

Let \(k=\mathbb F_{19}[t]\) be the pinned degree-twelve parameter
field and let \(q_2(Y)=Y^2+A Y+B\) be the second irreducible
quadratic, for slots 5 and 6. In the free basis \(1,Y\) of
\(k[Y]/(q_2)\), set the moving distinguished clock \(u=Y\),
retain the old fixed clock of index 0 as \(a\), and set
\(b=-A-Y\). This represents both conjugate choices without
constructing their separate roots. The relative Frobenius
exchanges \(Y\) and \(-A-Y\); the conjugate has the same
projective equations transported by its field automorphism.

Reproduce the exact fixed survivor \(M,g\), pair rank, and
guard receipt. For the alternate role evaluate the same
original-diagonal \(M,F,G\) source at \(D=0,\ldots,7\);
reduce each expression by monic \(q_2\), and then interpolate
each basis coefficient in \(D\) up to its actual degree cap
(three for \(M,F\) and six for the polynomial guard \(G\)).
All remaining samples are independently checked. The only
scalar interpolation denominators are fixed nonzero differences
in \(\mathbb F_{19}\), not diagonal guards or clock defects.
The result for \(M\) must be exactly the old \(M\) with zero
\(Y\)-coefficient, by symmetry in the early triple.

Write the new first adjoint and guard as
\[
       F_0(D)+Y F_1(D),\qquad G_0(D)+Y G_1(D).
\]
The new pair has the **whole** known finite quadratic \(g\)
as a common divisor if and only if both monic remainders
\(F_0\bmod g\) and \(F_1\bmod g\) are zero. Indeed \(g\) already
divides \(M\), and polynomial division by this monic polynomial
commutes with the free \(1,Y\) projections. This condition
also holds for its conjugate moving role. The output records
both remainders exactly and the nominal padded common-infinity
flag just for this alternate pair. No partially tested role or
residue factor is excluded from a nonzero remainder.

## 2. Guard and exhaustive conclusion only if both projections pass

On the roots of \(g\), keep the actual alternate guard
projections and their conjugate product
\begin{equation}
       G_0^2-A G_0G_1+B G_1^2\bmod g.
\end{equation}
Coprimality of this norm with a factor of \(g\) proves both
conjugate evaluations are units there. A factor on which it
vanishes is left as a **possible guard zero on either
conjugate**; it is not claimed zero for both, and is not
discarded even from the guard diagnostic. No guard division
or guard-based exclusion occurs.

If \(g\) divides both projections, the common finite degree
is at least two in each of the two moving roles. Each such
pair costs at least two formal orders by Sylvester corank,
as does the fixed survivor. The exact order six of the residue norm at this good parameter
is then saturated:
\[
                        2+2+2=6 .
\]
Hence all other moving orbits are nonvanishing by the order
budget, and the two conjugate roles each have exactly this
finite gcd and no common infinity (another degree would
exceed six). Check the absence of common infinity explicitly
before recording this conclusion. There is no additional
guard premise for the rank charge. The formal multiplicities
are not 19-adic valuations. Even if the order budget is
saturated, the surviving finite diagonal possibilities
are not excluded here.

If either remainder is nonzero, no saturation is earned.
The bridge records the exact projections and guard and
keeps all 204 moving orbits open, including this targeted
orbit if the whole pair was not classified. A diagnostic
failure also leaves all support intact.

## 3. Separately bounded one-representative entry point

One proposed **12-second** process. Check the fixed receipt,
ground f12 type receipt, and actual two-cubic source against
their three exact manifests. Reuse the actual degree-twelve base,
with one fixed receipt replay and eight formal samples for the
one moving representative. No other moving formula, degree-24
context, jet, fifth condition, characteristic-zero lift, or
parameter exclusion is implemented. Preserve the exact raw/joined
supports (666/642) and both other-support complements (594/570)
through the pinned arrays and reconstruction; the selected mass
of 72 is unchanged in either branch. See the [exact bridge receipt](RECEIPT.md) for the single approved run.

~~~sh
sha256sum -c SHA256SUMS
bash bridge12.sh
~~~
