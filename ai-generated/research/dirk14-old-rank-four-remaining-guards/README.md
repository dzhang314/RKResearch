# Remaining old-side rank-four gates for a degree-five nine-old decoder

This is an old-bank obstruction, not a DIRK width lower bound.
Assume the real causal old bank has nine slots, a decoder
reproducing \(P_5\) and exact on actual rooted stages through
size six, and at least three literal integrated evaluation
copies including the origin. Write \(X=c\), \(J=\int_0^X\),
and \(h=AX^2-X^3/3\). Assume \(AX=X^2/2\) and \(F_6=hP_2\)
of rank three, where \(F_j\) is the actual deviation space.
The hypothesis tested here is \(\dim F_7\le4\).
The nine columns \(P_5+hP_2\) are a basis: the decoder
reproduces \(P_5\) and kills the three nuisance columns.
In particular two physical rows cannot have the same
pair \((X,h)\). We distinguish the genuinely different
three-dirty-label and monogenic four-dirty-label cases.

## Exactly three dirty labels

There are at least three distinct labels with \(h\ne0\)
by \(F_6=hP_2\) of rank three. First suppose there
are exactly three.

If two dirty rows share a label, their heights must differ
by feature visibility. Thus the true product \(h^2\in F_7\)
is not in \(hP_2\). The assumption on dimension forces
\(F_7=hP_2+\langle h^2\rangle\), so at **every** \(h=0\)
site the actual row integrates \(P_5\) and kills
\(hP_2\); these follow from their actual reads of
grades at most seven. On the square basis this makes
all these sites literal evaluated/primitive copies.

At any such first nonzero clean label \(y\), the actual
three marked equations \(A(X^j h)=0,\ j=0,1,2\), kill
the weighted height mass in each of the at-most-three
earlier dirty numerical groups by Vandermonde. Therefore
a proper group can have nonzero aggregate scalar
weight only if it has a nonflat repeat. There is at most
one such proper group. Indeed let \(M\) be the
distinct-label hull of the origin and the three dirty
labels, of degree at most four. For both rows of a
nonflat repeat at \(t\), \(A M=0\) because all their
donors are zeros of \(M\) (there is no nonzero clean
donor before the first nonzero clean). Its actual
scalar error is in \(F_6=hP_2\), so its value is
\(JM(t)+h T(t)\) with the same \(T(t)\) on both rows.
Unequal heights force \(JM(t)=0\). The primitive
already has a double zero at the origin; every such
nonzero \(t\) supplies another double zero since
\((JM)'(t)=M(t)=0\). Two would require degree at least
six, whereas \(\deg JM\le5\).

Thus the first nonzero clean row could only see
scalar sites \(0,t,y\), with at most one earlier
proper \(t\). Integrating \(X(y-X)(X-t)^2\) exactly is
impossible: all its sampled values vanish, but its
integral from \(0\) to \(y\ne0\) is nonzero by strict
positivity in the interval's interior, with orientation
accounted for by the sign of \(y\).

Now suppose no dirty label repeats. There are exactly
three dirty physical positions. An \(h=0\) site always
integrates \(P_4\) and kills \(h,Xh\), by \(F_6=hP_2\).
This does **not** assume it integrates \(P_5\) or
kills \(X^2h\). Call a nonzero such site nominally
clean until its literal integration is known.
The first nominally clean \(y\) must follow all three
dirty positions: with at most two, killing \(h,Xh\)
kills each tap and leaves exactness of \(X,X^2\)
impossible on the endpoints. Moreover its
\(\kappa_y=A(X^2h)_y\ne0\), or all three taps would
again vanish. In particular \(y\) is not a literal
integrated copy.

There must be a second nominally clean \(z\), since
the assumed copies include nonzero sites. It cannot
be an actual clean copy using only the origin, \(y\)
and itself: the dirty singleton taps would vanish,
and the same positive degree-four test forbids
integration. In fact even its nominal low laws fail
under the grade-four-rank hypothesis. The two marked
kills on the three singleton dirty inputs have
one-dimensional nullspace, hence the dirty taps in
the second row equal the corresponding first-row
taps multiplied by \(\lambda=\kappa_z/\kappa_y\).
The actual vectors \(A(X^2h)\) and \(D_5=AX^5-X^6/6\)
are in \(F_7\). The degree-six deviation space \(F_6\)
already has dimension three and vanishes on all
nominally clean sites. Thus their projection onto
these sites has rank at most one, and
\(D_5(z)=\lambda D_5(y)\).

Subtract \(\lambda\) times the actual \(y\) row
from the \(z\) row. The three dirty taps are now
zero, so the functional \(Jf(z)-\lambda Jf(y)\)
is supported on \(0,y,z\), **for every** \(f\in P_5\);
the last degree uses the actual \(D_5\) equation.
Take \(M_3=X(X-y)(X-z)\). The two tests \(M_3,XM_3\)
would give linear dependence between the respective
two integrated moment vectors up to \(y,z\).
They are independent. If the two labels lie on
the same side of zero, subtract the shorter interval
from the longer, and compare the two disjoint
segments thus obtained. If they lie on opposite
sides, the intervals already are disjoint. On each
segment \(M_3\) has a fixed strict interior sign;
its first moment divided by its nonzero mass is a
strict interior barycenter, so the two barycenters
differ. Orientation or reversed order only changes
signs or swaps the vectors. This rules out \(z\) and
completes the case of three dirty labels.

## At least four dirty labels

Then \(F_7=hP_3\) by four independent clock pads.
The exact local scalar/marked bounds are those in
the [earliest dirty-origin packet](../dirk14-old-rank-four-early-dirty-origin/README.md).
Dirty labels are distinct by \(h^2=h H_c\) and
feature visibility, where \(H_c\) is a cubic. All
zero-height rows are genuine integrated copies, by
the low laws. With no dirty origin the local
[regular seventh-row proof](../dirk14-regular-rank-four-old-obstruction/README.md)
uses only these low laws and feature visibility,
so it also applies to this nine-old feature size.
A dirty origin after exactly two proper dirties is
closed by the earliest packet, which has a genuine
six-row singular precursor. The remaining placements
of the dirty origin are treated below.

Use the notation of the
[ordinary fourth and fifth contact proof](../dirk14-nine-old-chronological-projection-cap/fifth-contact.md)
for the earlier low active interpolation,
not its scalar quadrature hypothesis. Before the
first nonzero clean there must be at least four
dirty positions (otherwise the three marked kills
annihilate every dirty tap). In particular if the
dirty origin has not appeared, the first three
proper labels are dirty. Let their heights be
interpolated by \(P\in P_3\) through the clean
origin, \(M_4\) their four-site hull, and
\(JP=PU+\beta M_4\). Define \(T_m=T(M_4)\) and
\(W=XU-[R_1-T(XP)]\). The true first three proper
reads give \((1+U') W=U^2-\beta T_m\).

If \(\beta=0\), \(P=aX^k\ne0,\ 1\le k\le3\),
by order and power comparison. The first two
adjusted marks propagate \(h=P\) up to any
nonzero departure before the dirty origin. At the
dirty origin itself \(A(X^2(h-P))=0\) because all
earlier differences vanish and the current clock
is zero. Since its height is nonzero, this gives
the missing adjusted \(R_2\) value at zero. Along
with the first three proper values, it determines
the third global adjusted law
\[
 A(X^j(h-P))=(h-P)X^{j+1}/(k+j+1)
                       \quad(j=0,1,2).
\]
Here \(X^j P\in P_5\). After the dirty origin a first
nonzero departure sees the dirty-origin surplus
in neither of the two padded inputs. Their self
comparisons would require \(X/(k+2)=X/(k+3)\)
at a nonzero \(X\). Thus no nonzero clean can occur.
This argument does not forbid departure at zero,
and explicitly accounts for it.

Assume henceforth \(\beta\ne0\). At a dirty origin
immediately after the first three proper dirties,
the hull reads give \(T_m(0)=0\), and the true
padded/unpadded \(h-P\) comparisons give \(W(0)=0\).
Thus \(U(0)=0\), which would make the derivative of
\(JP=PU+\beta M_4\) at zero impossible since
\(P(0)=0\) and \(M_4'(0)\ne0\).

If exactly four proper dirty labels precede the dirty
origin, the usual true fourth-contact divisions
have been paid with no zero dirty donor. Scale the
fourth proper clock to \(1\), write
\(U=u+\ell X\), and normalize the leading cubic
factor of \(P\) to one. The previous contact gives
\(\alpha=\beta/U(1)\ne0\), \(p=P+\alpha M_4\),
\(M=(X-1)M_4\), \(L_4=M/X\), \(q=X-\mu\),
\(\mu=1+1/\alpha\), \(F=q p-\alpha M\),
and \(G=JF\). Let \(C,B_1,\omega\) be the paid
fifth-contact quantities, where \(G=pC+M B_1\)
and \(\omega=\alpha C+q B_1\) is constant.

At the next dirty origin the actual two surplus
comparisons give \(V_q=h C-G=0\), also for a clock
repeated at zero: this conclusion uses
\(dV_q=0\) and \(d E_q=V_q\), not division by \(M\).
Since \(G(0)=0\), \(h\ne0\) forces \(C(0)=0\).
Differentiating the primitive division at zero
then yields \(B_1(0)=0\), because \(G'(0)=F(0)=0\)
and \(M'(0)\ne0\). Thus \(\omega=0\).

The paid fifth-contact identities now make \(F\)
a nonzero monomial. With \(\beta=1/4-\ell\) and
\(F=(X-\mu)P-M_4\), the equality
\(\beta F=(X/4-1/4)P-JP\) follows directly from
the primitive division and \(\alpha U(1)=\beta\).
The coefficient of \(X\) is nonzero since \(P\)
has a simple root at zero (\(M_4'(0)\ne0\)).
So the \(X^2,X^3\) coefficients vanish, forcing
\(P=X(X^2-3X+3)\).
The actual common dirty cubic is \(H_c=p-\alpha L_4\).
It is invertible modulo \(L_4\) by the four earlier
nonzero dirty heights. The ratios
\[
 S_1=\operatorname{rem}_{L_4}
             (J(XH_c)/H_c),\qquad
 T(M)=\operatorname{rem}_{L_4}(-JM/H_c)
\]
are determined by interpolation at these four
actual dirty labels; the quotients are implemented
by the modular inverse. In particular the first
is the adjusted ratio \(R_1-T(XH_c)\).
At the dirty origin the real marked input \(Xh\)
agrees with \(XH_c\) on all seen slots, including
both zero labels. The actual scalar input \(M\)
also vanishes there. Thus \(S_1(0)=T(M)(0)=0\).
The exact rational replay gives
\[
 S_1(0)=-u(4u+1)/(5(u+\ell)),\qquad
 T(M)(0)=2u(4\ell+24u+5)/(15(4\ell-1)).
\]
Here \(u=U(0)\ne0\) since \(M_4\) has simple origin,
and both denominators are live. These equations
force \(u=-1/4,\ \ell=1/4\), contradicting
\(\beta\ne0\).

Finally let the dirty origin be even later.
If \(\omega=0\), the same paid monomial relation
\(q h=F\) is propagated by the first two relevant
marks at any earlier nonzero departure. A fifth
proper label before the dirty origin cannot be
clean since \(F\) is a nonzero monomial. It is
therefore a new dirty label, as repeated dirty
features are impossible. Since
\(q H_c=F+\alpha\mu L_4\), the new dirty label
forces \(\mu=0\). The later dirty origin is then
invisible to \(q h-F\), so the two-mark
propagation continues over it and precludes
nonzero clean copies.

For \(\omega\ne0\), the usual fifth-contact
argument (including actual repeated clean reads)
forces the fifth nonzero row to be a genuine
clean repeat of the fourth dirty. The subsequent
regular seventh-row proof also excludes a dirty
origin in that position: both dirty gate
polynomials are obtained without dividing by
the proposed label \(t\). In particular the
origin-tap comparison in that proof is multiplied
by \(t\), and the identity remains valid at
\(t=0\), where its test polynomial vanishes at
the earlier origin as well. A new dirty origin
is distinct from all four dirty labels, so the
proved resultant gives the same contradiction.
Other seventh rows were already excluded there.
This exhausts the possible dirty-origin placements
under the stated old-bank hypotheses.

The remaining architecture must change a premise,
e.g. have a nonmonogenic grade-six old space or
use a different primitive/decoder budget. There
is no claim about arbitrary nine-stage old banks.

~~~sh
python replay.py | diff - replay.txt
sha256sum -c SHA256SUMS
~~~
