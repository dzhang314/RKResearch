# When a stationary invariant second adjoint gives an exact ERK12 quotient

**Result.** In real strict width nineteen and ordinary rooted
order twelve, assume \(f_5=5,f_6=6\), \(r=2,f_4=4\),
nonalignment with \(K=L_2\) clock-invariant and \(\dim L_5=5\).
In the blocked late-unit branch of the
[minimum invariant-adjoint reduction](../erk12-nineteen-minimal-sixth-invariant-adjoint/README.md),
suppose in addition \(KA\subseteq K\).
Then the tableau is impossible if the compressed \(W/K\)
has no nonzero localized row, or if it does and the actual
\(E_6\) reads are constant on the support of the unit part
of \(K\). The latter includes no unit part and includes
unit rank one supported on at most three coordinates.
Any remaining stationary case has unit rank one on four
coordinates, or unit rank two on four through six coordinates,
and nonconstant actual \(E_6\) reads on that support.
The nonstationary case is untouched. The global real interval
remains **19–21**.

Use grades equal to rooted sizes minus one,
\(W=\operatorname{Ann}(E_6)\), \(C\) the original clock
diagonal, and \(P_d\) the degree rooms. Let
\(\mathcal V=K^\perp\) on the original physical coordinates.
The [minimum invariant-adjoint proof](../erk12-nineteen-minimal-sixth-invariant-adjoint/README.md#2-exact-compressed-invariant-second-room-with-one-accessory-row)
gives actual rank two for \(K\), the exact invariant-room
reconstruction \(S\) from earliest independent original
coordinates, and a compressed row space
\[
                    W'=W/K=zP_2+\mathbb R s
\]
where \(z\) has at least six distinct active clocks. These
statements do not give \(\mathcal V\) any excess actual
rooted order. In the blocked branch the reconstructed late
unit column \(T_*=S e_i\) kills \(zP_2\), but not \(s\).

## 1. Local actual grade four fills the comparison except at one possible unit fibre

The true forward flags are \(F_5=U+wP_1,\ F_6=U+wP_2\)
with real rank-three invariant \(U\) and at least four
effective head labels modulo \(U\). If \(v\in F_4\), its
head coefficient in \(F_5\) has degree at most one, and
the coefficient of \(Cv\in F_5\) then forces the linear
term to be zero: compare on four effective labels.
Thus \(F_4\subseteq U+\mathbb Rw\), and equality follows
from \(f_4=4\). In particular \(U\) and a whole head are
genuinely through grade four.
On any actual clock fibre \(x\) the local projections of
\(E_4\) and \(E_6\) therefore coincide:
\[
                 M_x=\operatorname{span}(1,U_x,w_x).
\]
Each clock-power factor is a scalar in this local statement;
no arbitrary global clock projection of a rooted vector
has been paid to form these local images.

There is no nonzero row localized in \(zP_2\) or even
supported on two distinct clock fibres in that space:
a polynomial of degree at most two cannot vanish at the
at least four other active labels. Thus there is at most
one independent localized row in \(W'\), because two
could combine to remove their common accessory.
Any such row reads \(T_*\) nonzero, since it has a nonzero
\(s\) coefficient modulo \(zP_2\).
Consequently it must be localized at numerical clock one.

The annihilator of the original local projection \(M_x\)
is exactly the set of \(W\)-rows supported in that fibre.
Under the \(C\)-equivariant reconstruction \(S\) the quotient
of these local rows by the local part \(K_x\) is precisely the
corresponding localized part of \(W'\). To see the converse,
take a row of \(W\) representing a reduced localized read;
its components at the other clocks vanish on the respective
\(S\)-images, hence belong to the corresponding \(K\)-fibres.
Subtract them using clock-invariance of \(K\).
Therefore \(M_x=\mathcal V_x\) at every nonexceptional
numerical fibre. This is an assertion about the original
physical coordinates in the fibre, not merely its retained
representatives.

## 2. Product closure, or a single constant-on-support exception

On a nonexceptional fibre any \(u,v\in\mathcal V_x\) lift
separately to actual \(E_4\) vectors by §1.
Their numerical componentwise product has grade at most
eight, so is killed by \(K=L_2\), by \(2+8\le11\).
Thus \(\mathcal V_x\) is a componentwise subalgebra and
contains the constant. If this holds on every fibre then
\(\mathcal V\) is a componentwise algebra.
Even if it holds only off unit, it suffices for the order cap
that \(E_6\) have constant reads on \(S_1=\operatorname{supp}K_1\),
the union of supports of the original unit \(K\)-rows.

Indeed \(KA\subseteq K\) is exactly \(A\mathcal V\subseteq
\mathcal V\). Induct on rooted size to show every numerical
tree vector through grade eleven belongs to \(\mathcal V\).
The constant leaf does. At a node the numerical factors
\(A\Phi(t_j)\) belong to \(\mathcal V\) by the induction and
actual \(A\)-invariance. Off unit their entire pointwise
product belongs to the local algebra just proved.
On \(S_1\), every factor of true grade at most six is
constant by hypothesis. There is at most one factor of
grade greater than six since the total grade is at most
eleven. Thus the unit \(K\)-rows annihilate the product
as a constant times a single known \(\mathcal V\)-read
(or a constant). This also includes empty \(S_1\).
The use of constant reads does not assume \(\mathcal V_1\)
itself is an algebra.

Now restrict to the seventeen earliest independent actual
representatives of \(\mathcal V\), with projection \(\pi\)
and reconstruction \(S\) as above. The operator
\(A_*=\pi A S\) is strict: a copied coordinate of a source
representative is at or after that representative, so any
original strict tap into the retained receiver still comes
from an earlier representative. Also \(S\pi\mathbf1=\mathbf1\).
For every rooted tree of the covered grade, its reduced
numerical vector equals \(\pi\Phi(t)\) by induction:
\(S\pi\) is the identity on the actual inputs just proved,
and \(\pi\), being coordinate restriction, preserves products.
The actual comparison weights \(b_*=bS\) therefore give
\(b_*\pi\Phi(t)=b\Phi(t)\) for all order-twelve tests.
This *is* an actual seventeen-stage ordinary quotient,
unlike the general unproved order on \(\mathcal V\).
It contradicts the real width-eighteen floor.

## 3. The exceptional unit support bound

If the localized exception occurs and has nonempty \(S_1\),
put \(k=\dim K_1\in\{1,2\}\) and \(n=|S_1|\).
The actual local \(E_4\) projection to \(S_1\) has dimension
at least \(n-k-1\), since the full local image has codimension
\(k+1\) before restriction. This projection contains the
constant. Choose a generic real row in \(K_1\) with nonzero
entries at all of \(S_1\), possible by avoiding finitely many
proper hyperplanes. For that row \(r\), the symmetric
diagonal pairing \(\sum_{i\in S_1}r_i u_i v_i\)
vanishes on the local projection by the same paid grade-eight
product identity. A totally isotropic subspace for a
nondegenerate real diagonal form projects injectively
onto its positive and its negative coordinates. Its dimension
is thus at most \(\lfloor n/2\rfloor\), giving \(n\le2(k+1)\).
For \(k=1\) and \(n\le3\) this dimension is at most one,
so the actual projected \(E_4=E_6\) reads are constant.
For \(k=2\) and \(n\le3\) the same bound applies
(and rank two with the constant requires \(n\ge3\)).
This proves the remaining support census in the statement.
No sign condition is imposed on the original ordinary weights.

[InvariantSecondProductFold.lean](InvariantSecondProductFold.lean)
checks the rooted product budget, strict copying arithmetic,
and exceptional support count using stock Lean. The actual
rank and tableau transfer arguments are written.
