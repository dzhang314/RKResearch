# The diffuse-D2 prefix at second clock twice the first: all real heights

This extends the [fixed-height moving diffuse prefix](../dirk14-eight-old-diffuse-d2-moving-fourth/README.md)
by freeing the **actual second height**, not refitting the
same rows. Keep the real restored eight-old/twelve-live-late
diffuse-\(D_2\) frame there, with distinct late labels,
first four proper rows outside the old overlap labels,
and the second proper reverse clock twice the first.
The true low actions cannot reach a separated fifth
proper row for **any real second height** in this clock
ratio. The result does not cover a changed first-to-second
clock ratio or a different adjoint geometry.

There are positive exact prefixes with genuinely changed
second height: for example \(q=1/2\) gives a guarded moving
member with third clock/height \(5,125/54\) and fourth
\(5/7,2125/21266\), all true lower matrix reads paid.
The earlier concrete scalar attachment remains separate;
no new literal complete tableau or bound is claimed.

## Exact real rationalization of the actual third read

Scale the first two proper clocks to \(1,2\).
The first proper row is the true trapezoid with \(h_1=1/6\).
If \(q=h_2\), its second row on \(0,1,2\) is exactly
\((1-d/2,d,1-d/2)\), \(d=4/3-q\), by \(D_0=D_1=0\)
and true \(D_2\). The proper off heights are nonzero
by the \(BP_7\) moment support and the unique origin,
so \(q\ne0\).
Then \(T_3(V)=3V/2\) from the actual two scalars and
\(R_0=V/2+(V-1)d(1-3q)/(6q)\) from the actual first
mark. At a third separated clock \(z\) and height \(h_z\),
its scalar row through degree three is uniquely the
cardinal row on \(0,1,2,z\). Its first marked equation,
after multiplication by \(72qz(z-1)\), is a quadratic
\(G(q,z,h_z)\) with leading term \(108q h_z^2\).
The exact numerator and all subsequent coefficients
are produced from those actual row formulas in replay.py.

The third discriminant is
\[
 4 z^2(z-1)^2(A^2 z^2+Bz+C^2),\quad
 A=18q^2-21q+8,\quad C=9q^2-18q+8,
\]
where \(B=-324q^4+1350q^3-1836q^2+912q-128\).
At any true real solution take its signed quadratic
square root divided by \(2z(z-1)\), and write that
root as \(C+mz\), possible since \(z\ne0\).
Then exactly \(z=(B-2Cm)/(m^2-A^2)\).
For a generic real \(q\) the denominator is nonzero:
otherwise \(B-2Cm=0\) gives
\[
 B^2-4A^2C^2=-288q(3q-4)^3(3q-2)^2(3q-1)=0.
\]
Thus this algebraic rationalization covers **every
real generic solution**, not merely rational test
points, without choosing a sign incorrectly.

## Fourth contact and genuine height (including polar)

After the three proper rows, let \(H_0\in P_3\)
interpolate their actual heights and zero at origin,
and \(C_4\) hull those four sites.
At a candidate \(v\) the true scalar action on \(P_4\)
is \(JP+h K(P)\), where \(J\) integrates from zero
and \(K(P)=[t^2]P+T_3[t^3]P+T_4[t^4]P\).
Here \(T_4,R_1\) come from actual interpolation at
the first three proper rows.
Put \(F=K(H_0)-R_0\), \(q_c=K(C_4)\),
\(E=JH_0\), and
\[
 b_0=J(tH_0)-vE,\qquad
 B_1=K(tH_0)-vK(H_0)-R_1+vR_0 .
\]
Then \(F\) is affine, \(q_c,B_1\in P_2\).
The actual three previous proper rows give
\(E+H_0F=k C_4,\ b_0+H_0B_1=L C_4,\ JC_4+H_0q_c=R C_4\)
with constant \(k\) and affine \(L,R\).

Integration by parts, as in the
[denominator-free contact square](../dirk14-eight-old-two-active-copies-distinct-cap/README.md),
gives
\[
 \alpha B_1=F^2-kq_c,\quad
 \alpha L=k(F-R),\quad
 kQ=(kB_1-FL)^2,\qquad \alpha=1-[v]F ,
\]
where \(C_4^2 Q\) is the actual eliminated first-mark
numerator after applying the linear second-minus-first
mark. The identity only uses \(q_c\in P_2\) and the
three live contacts, so it applies here although
\(q_c\) need not be affine.
Thus for \(k\ne0\) the true fourth contact must kill
\(e=kB_1-FL=e_1 v+e_2 v^2\).
Its true interpolation update at a separated \(w\) is
\(\theta=(h_w-H_0(w))/C_4(w)=-k/F(w)\).
For \(\alpha\ne0\), this follows from
\(F(w)R(w)=kq_c(w)\) and the two actual equations
\(L+\theta B_1=0\) and
\(k+\theta(F+R)+\theta^2q_c=0\) there.
They first imply \(F(w)\ne0\); if \(F(w)\ne R(w)\)
the linear test gives the update, otherwise the last
equation is \((k+\theta F(w))^2/k=0\).
For \(\alpha=0\) the identities give \(R=F\) and
\(q_c=F^2/k\), so the same actual square proves the
update. There is **no** division by an unguarded
linear height pivot at the candidate. The actual
fourth height is therefore \(H_0(w)-k C_4(w)/F(w)\).

For generic \(q,m\) put \(g=A^2-m^2\), \(U=3q-4\),
\(V=3q-2\), \(W=3q-1\), \(b_1=18q^2-39q+m+8\),
\(b_2=18q^2-27q+m+8\), \(d=18q^2-15q+m\),
\(r=15q-m-8\). The exact factorization gives
\[
 z=2UVb_1/g,\quad
 k=-UVWg/(972q^2d^2),\quad
 e_1=U^2V^2Wg b_1b_2/(174960r q^3d^3),\quad
 e_2=-UVWg\,P/(174960r q^3d^3).
\]
The explicit \(P\) is in replay.py.
Here \(d\ne0\) follows from \(z\ne2\), \(r\ne0\)
from the literal nonzero third height, and \(b_1\ne0\)
from \(z\ne0\).
If \(P=0=e_1\) then \(b_2=0\); but at \(b_2=0\)
the same exact \(P\) is \(-288 q^2(3q-2)^2\ne0\).
Thus any separated fourth has \(P\ne0\),
\(w=UVb_1b_2/P\), and its nonzero separated clock
and height guard \(b_2,F_0,M\), where
\(F_0\) is the exposed numerator factor of \(F(w)\)
and \(M\) the exposed numerator factor of actual
\(h_w\) in replay.py. The decoder and all interpolation
gaps used by these identities are guards of the
literal hypothesis, not extra parameter restrictions.

## True fifth determinant and exception audit

Use the actual fourth row to calibrate cubic \(T_5,R_2\).
For a new distinct \(v\), both true mark differences
with \(v^j\widehat A h\) for \(j=1,2\) subtracted are
linear in the unknown height. To read them on the six
available distinct donors, use \(H_*\in P_4\), the
actual previous height interpolant, and
\((t^j-v^j)H_*\). For \(j=2\), subtract its leading
multiple of the available degree-six hull; the input
values do not change and only the true \(P_5\) scalar
action is used. Their exact height determinant is
\[
  v^3(v-1)(v-2)(v-z)(v-w)^3\,f,\qquad
  f=-\frac{Wg P^3}{58320q^2 r d^3 F_0 M}.
\]
All factors of its prefactor are already earned
nonzero guards, so no separated fifth row exists.

The remaining second heights \(1/3,2/3,4/3\)
are replayed independently, not obtained by cancelling
a vanishing conic denominator.
Their third quadratics have respectively the two
height branches
\[
 (z/6,z^3/6),\quad
 (z^2/6,z^2(z+2)/18),\quad
 (z^3/6,z^2/6).
\]
On the monomial branch the first three heights are
\(\eta X^d\), \(d=1,2,3\), respectively.
The actual two marked calibrations give at any first
departure \(\widehat A\delta=v\delta/(d+1)\) and
\(\widehat A(X\delta)=v^2\delta/(d+2)\), with
\(\delta=h-\eta X^d\). At the unique origin there
is no departure, and at a proper site the one
own-coordinate cannot pay both different primitive
factors. Thus all heights remain monomial and the
true \(BP_7\) test reads the nonzero signed scalar
integral of \(\eta X^d B^2\), impossible.
This also treats \(q=1/3,z=-1\) on its other branch
where the two heights coincide.

For the actual nonmonomial branch in each case the
replay computes \(k,e_1,e_2,F(w),h_w,f\) directly.
At any zero fourth-coordinate denominator the prior
separated condition \(e_1\ne0\) except at an already
excluded collision prevents a fourth. At a height
denominator or numerator zero, the explicit guards
\(F(w)\ne0\) and \(h_w\ne0\) apply. The three resulting
\(f\) numerators are nonzero multiples of
\((z-1)^3(z+1)\), \((z^2-3)^3\), \((3z-8)^3\),
respectively: exactly the original collisions,
the already rejected monomial, or the already
guarded finite-\(w\) conditions.
This closes all real actual second heights for the
chosen second clock, but not all diffuse-\(D_2\)
constructions.

## Replay

With SymPy and python-flint, run python3 -B replay.py
and compare with expected.txt; verify SHA256SUMS.
The multivariate rational functions are exact
FLINT quotient arithmetic over \(\mathbb Q[q,m]\).
No numerical search or native pin is used.
