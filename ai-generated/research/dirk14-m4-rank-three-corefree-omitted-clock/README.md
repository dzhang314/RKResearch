# DIRK14 width 19, M₄ with f₅=3: the remaining core-free two-core clock is an omitted Lobatto root

Exact scoped reduction, **not** the exclusion of every remaining tableau.
Continue the real width-19 C(2), terminal-one, full-E₁₁ M₄ chart with
\(f_4=2,\ f_5=3,\ z=2,\ k=0\). By the
[anchored two-core gate](../dirk14-m4-rank-three-corefree-anchored-quartic/README.md),
the remaining head quartic \(P\) divides \(D\), up to nonzero scale,
and the additional forward core clock \(\tau\) is nonzero.
We force \(\tau\) to be one of the two omitted interior \(D\) roots.
In that pocket there is one true clean row at \(\tau\), its reverse
head \(q\) is nonzero there, and all \(q\)-active hidden rows of that
clock precede the clean row at the *other* omitted root \(a\), which
itself precedes the clean row at \(\tau\). The true reflected cubic
defect is proportional to \((c-\tau)q\), and the forward weighted
head lies in \((c-\tau)q\) times an affine polynomial.

## Notation and paid identities

Use original physical chronology, the left primitive \(J\) from zero,
and \(J_1 T(x)=\int_x^1 T\). In the anchored packet write
\(v=Ah=w+u\), \(u\in U_f\), \(v^2=wP(c)+u'\), \(u'\in U_f\), and
\(e_s=G(c)+u_s+wS(c)\), \(G+PS=0\). The pure head/core numerical band
\(F_7=U_f+wP_3(c)\) vanishes on every clean row, meaning \(w=0\) and
the entire local core is zero there. Every such numerical clock is in
\(\Lambda=\{0,1\}\cup\mathrm{roots}(D)\). The full numerical clock band
\(D_{12}=P_7(c)+U_f+wP_8(c)=\mathbb R^{19}\) implies that no two clean
physical rows share their clock. More generally the trace on any block
is spanned by the unit, \(w\), and the local part of \(U_f\).
The exact ordinary eight-node Lobatto rule on \(\Lambda\) has positive
weights \(\beta_\lambda\) and precision 13.

Set \(R=P(c)-v-\alpha h\) as in the anchored packet. If \(h\) is at
\(\tau\), take \(\alpha=0\); otherwise \(\alpha h\) clears its one
literal mask. Then \(R\) has genuine grade four and scalar model \(P\).
Away from \(\tau\) it is supported on clean rows and equals \(P(c)\)
there. Its localized contrast \(\Theta=(C-\tau)R\) has grade five,
model \(Q=(x-\tau)P\), and is entirely clean. At the terminal
\(Ae_s=0\): triangularity gives \(Ae_s=a_{ss}e_s\), and ordinary
reflected D(1) there gives \(a_{ss}=1-c_s=0\) because \(b_s\ne0\).

The reverse band is \(M_6=qP_4(c)\), \(M_7^0=qP_5(c)\), and \(q_s=0\).
If \(T\) is a true \(E_m\)-input with model \(T_0\), the actual reverse
primitive error is
\[
 (b\odot T)^\top A-(b\odot J_1 T_0(c))^\top\in M_{m+1}.
\]
Indeed, against any genuine \(g\in E_{12-m}\) with model \(g_0\),
both sides are the same paid integral by integration by parts:
\(\int_0^1 T_0 J g_0=\int_0^1 (J_1 T_0)g_0\). The residual vanishes
at the terminal because \(Ae_s=0\) and \(J_1 T_0(1)=0\). Thus for
\(m=5,6\) it vanishes at every individual \(q\)-zero row. On the support
of \(\Theta\) all those \(q\) entries are in fact zero: there are at most
three nonterminal active clean labels, and the three vectors
\(\Theta,C\Theta,C^2\Theta\) lie in \(E_7\), which \(q\) annihilates.
The terminal factor is already zero, and Vandermonde on the actual
unique clean rows gives the assertion. Likewise the known ordinary
moments of \(\Theta\) against the fixed (at most four) active
Lobatto labels prove that every \(\lambda\in\Lambda\) with
\(Q(\lambda)\ne0\) has a clean row with weight exactly \(\beta_\lambda\).
This uses only the genuine grade-five masks and polynomial tests of
degree at most three.

## Exclusion outside the two omitted interior roots

First suppose \(\tau\ne1\) and \(S(\tau)\ne0\). On the entire
\(\tau\) block the literal terminal identity and \(G+PS=0\) give
\(P(c)-w=u_s/S(\tau)\). Therefore the restriction of \(R\) to that
block is a vector in the localized \(U_f\). Subtract that vector to
obtain a genuine grade-six \(\Psi\) of model \(P\), supported only on
clean rows. Because the correction has clock \(\tau\), the exact
identity \((C-\tau)\Psi=\Theta\) gives true grade-six representatives
for both \(C\Psi=\Theta+\tau\Psi\) and \(C^2\Psi=C\Theta+\tau C\Psi\),
of models \(xP,x^2P\). There is a proper clean row with \(P\ne0\):
otherwise \(C\Theta\) is zero or a terminal coordinate in \(E_6\),
both impossible. Choose the first proper nonzero row of \(C\Psi\).
At it \(C\Psi\) and \(C^2\Psi\) were zero at all earlier rows.
Their primitives have true errors in \(F_7\), hence no clean error.
Eliminating the actual diagonal forces
\[
 \mathcal C(P,a):=J[x^2P](a)-aJ[xP](a)=0,
\]
at its interior clock \(a\) with \(P(a)\ne0\). This contradicts the
fixed quartic census below.

If \(\tau=1\), \(\Theta\) is supported on clean origin and the two
omitted roots, both of which occur by their paid positive masses.
Choose \(a\) at the last proper active row of \(\Theta\) in true
chronology. Then \((C-a)\Theta\) is zero there and at every later
row. The actual weighted reverse primitive of this true grade-six
input is zero at \(a\) by triangularity, and its scalar value there
is exact because \(q_a=0\) as above. Since \(b_a=\beta_a>0\), this
forces
\(\int_a^1(x-a)(x-1)P(x)\,dx=0\). Substituting \(y=1-x\) converts
this to the same \(\mathcal C\) at \(1-a\), with the reflected
quartic (the Legendre derivative root set is reflection invariant).
It is also impossible.

As \(S\) has exactly the roots zero and the two omitted proper roots
of \(D\), and zero is already excluded, \(\tau\) is one of those two.
Call the other \(a\). The contrast \(\Theta\) then has exactly the
three clean physical sites \(0,a,1\), all with \(q=0\).
All labels and clock comparisons below are in the original units.

## The surviving omitted-clock geometry

Write \(U_\tau\) for the localized forward core. For any localized
\(u_0\in U_f\), the actual product \(b\odot u_0\in M_6=qP_4\) is
supported only at its one clock. It vanishes: otherwise the
degree-four multiplier would have to vanish on at least six other
true \(q\)-support labels from the reverse band. Thus \(b\odot U_f=0\)
pointwise. Since \(bv\) is in \(M_4=qP_2\), the actual \(bw=qB_2(c)\)
for some polynomial \(B_2\) of degree at most two.

The genuine \(R\) has possible numerical support only in \(0,a,\tau,1\).
Using Lagrange polynomials of degree three on that list and the authenticated
ordinary moments, its local \(b\)-pair on the \(\tau\) block is
\(\beta_\tau P(\tau)\ne0\); its local \(q\)-pair is zero, since \(q\)
kills these true grade-seven multipliers of \(R\). At any \(b\)-active
coordinate the entire \(U_f\) is zero pointwise, so \(v=w\), and
\(v^2=wP+u'\) implies \(w=0\) or \(P(c)\) there. The contribution to
\(bR\) on \(\tau\) therefore comes only from a true clean row with
\(w=0\). It is unique, and its weight is exactly \(\beta_\tau\).
Denote its physical index by \(j_\tau\).

This clean row cannot have \(q_{j_\tau}=0\). If the entire
\(q\)-restriction to \(\tau\) is zero, \(bw=qB_2\) implies that every
live row there is clean. Each remaining row on \(\tau\), having
\(b_i=q_i=0\), is a literal \(U_f\) axis: indeed \(M_7^0=qP_5\) implies
\(e_i\in E_6+\mathbb R e_s\). Its grade-six scalar model is zero
by the anchor at the literal first row and the six
\(x(1-x)\) moments (the coordinate weight is zero); then the terminal
anchor removes the \(e_s\) summand. Thus \(e_i\in F_6\), and this
one-coordinate \(C\)-invariant space is in \(U_f\).
This shows \(R|_\tau-P(\tau)e_{j_\tau}\in U_\tau\).
If instead \(q|_\tau\ne0\) but \(q_{j_\tau}=0\), the rows \(b\)
and \(q\) are independent on the block. The full \(D_{12}\) trace
shows \(U_\tau\) has codimension at most two there. Since it is
annihilated by these two covectors, it is exactly their common
kernel. They both kill \(R|_\tau-P(\tau)e_{j_\tau}\) by the local
pairings above. In either case subtract this localized difference
from \(R\) as a genuine grade-six pure vector. The resulting
\(\Psi\) is entirely clean and still satisfies
\((C-\tau)\Psi=\Theta\), so the previous two-primitive quartic
contact contradiction applies, including if its first proper pivot
is at \(\tau\) itself. It follows that \(q_{j_\tau}\ne0\).

Consequently \(B_2(\tau)=0\), by \(bw=qB_2\) at \(j_\tau\).
All other physical rows at \(\tau\) then have \(b=0\).
The covectors \(b,q\) are independent there (their pairings
with \(R|_\tau\) differ), so \(U_\tau\) is exactly their common
kernel: zero clean value and zero hidden \(q\)-pair.
The head pool at this clock is nonzero as well. The local
\(qR=0\) gives \(q w=P(\tau)\,q\mathbf1\) on the block.
If \(q\mathbf1=0\) locally, \(q\) would kill its entire full
trace \(\mathbf1,w,U_\tau\), contrary to \(q_{j_\tau}\ne0\).

### Literal chronology

Let \(j_a\) be the clean row at the other omitted root.
The input \(C\Theta=aQ(a)e_{j_a}+Q(1)e_s\) is grade six.
Its actual primitive is exact on every clean row, and \(Ae_s=0\).
Thus
\[
 (Ae_{j_a})_{j_\tau}=J[xQ](\tau)/(aQ(a))\ne0
\]
by the same fixed contact \(\mathcal C(P,\tau)\), since
\(Q=(x-\tau)P\). Therefore \(j_a<j_\tau\).
If any \(q\)-active hidden row at \(\tau\) were later than \(j_a\),
one could choose a vector in \(U_\tau\) matching \(R\) at *all*
physical \(\tau\) rows before \(j_a\): copy those values, keep its
clean value zero, and use that one later active \(q\)-entry to
refund the local total \(q\)-pair. Subtract it from \(R\),
call the result \(\Psi\), and keep the exact relation
\((C-\tau)\Psi=\Theta\) and the same degree-six refunded
inputs \(C\Psi,C^2\Psi\). They vanish throughout the actual
prefix before \(j_a\), after the \(C\) factor at the origin, so at
\(j_a\) give \(\mathcal C(P,a)=0\), irrespective of later support.
This contradiction proves the stated strict chronology of every
\(q\)-active hidden row at \(\tau\). It does not constrain \(q\)-zero
hidden rows.

### The true reflected defect also has its root there

Write \(d=qL_1(c)\) with nonzero \(L_1\) affine or constant;
this is the actual generator of \(M_3=\operatorname{Ann}E_{10}\).
If \(L_1(\tau)\ne0\), the true products \(R\odot U_\tau\)
in \(E_{10}\) imply \(q(R\odot U_\tau)=0\) on the block.
By the just-proved local kernel description, \(R_i\) must have a
common value \(r\) on all \(q\)-active hidden coordinates.
Also \(R^2-PR\) restricts at \(\tau\) to \(u'-P(\tau)u\in U_\tau\):
here \(R=P-v\), since the single \(h\) correction is away from
\(\tau\) or was taken as zero. Thus both the local \(qR\) and
\(qR^2\) are zero. At the unique clean row \(R=P(\tau)\).
Subtract \(r\) times the first local equation from the second
to obtain \(q_{j_\tau}P(\tau)(P(\tau)-r)=0\). Hence \(r=P(\tau)\).
Then \(qR=0\) would make the entire local \(q\)-pool zero, already
ruled out. Therefore \(L_1(\tau)=0\), and \(d\) is proportional
to \((c-\tau)q\). The independent root \(B_2(\tau)=0\) also gives
the stated weighted forward head form, with an affine multiplier
allowed to be zero.

## Exact replay

The only new fixed scalar contact is \(\mathcal C(P,a)\) for
the 30 pairs with \(P\) a monic quartic divisor of \(D\) and \(a\)
one of its two omitted roots. At both split primes 1237 and 1361,
429 and the primitive denominators are units, and all six \(D\)
roots stay distinct. The contact has product 1036 and 1195,
respectively, with no zeros. This verifies a characteristic-zero
obstruction by reducing the fixed algebraic coefficients, not an
unknown tableau. The reverse checks are also replayed directly
and coincide with the reflection of this census.

    python3 -B replay.py
    lean -j1 OmittedClock.lean
    sha256sum -c SHA256SUMS

Python certifies the fixed finite scalar census; stock Lean verifies
the primitive diagonal elimination and the two-moment trace identity.
The stated real branch reduction and graded chronology are mathematical.
