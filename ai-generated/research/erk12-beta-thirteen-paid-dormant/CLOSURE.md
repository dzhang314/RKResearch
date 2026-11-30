# Actual first Beta eleven is excluded for the thirteen-paid affine-family head

Fix physical rows 1 through 8 of [the affine family](README.md),
with any nonzero real scale \(e\). Suppose all thirteen scalar sites
\(1,8,9,\ldots,19\) are distinct, all have nonzero real \(p\) mass,
and the other physical masses (2 through 7) vanish. Suppose the
actual rooted derivatives through size four are honest at those
thirteen scalar sites. There is **no** such strict 19-stage tableau
with \(p\) true first Beta through eleven. The theorem imposes no
denominator, no size-six error model, no high-rank assumption, and
no choice of subsequent scalar clocks. The mass and head assumptions
are material.

Below, \(C\) is the actual clock multiplication operator,
\(\mathcal V_n\) the span of true normalized rooted vectors
through size \(n\), and \(I f(X)=\int_0^X f\).
The immutable four-family barycentric row \(\Theta\) kills
all of \(\mathcal V_{12}\), by actual primitive products.

## The forced size-five error pencil

The exact old physical through-four rank is five; adding nominal
degree-three coefficient columns raises it to six. For old-zero
vectors of shape coefficients through size four the nominal
polynomials are precisely the multiples of \(X(X-e)(X-e/2)\).
This is checked unscaled in [head13.py](head13.py) and scales
homogeneously. Its primitive is \(X^2(X-e)^2/4\).
At \(e\), the size-four-child error is nonzero (the \(t=3\) row)
but annihilates this old-zero relation. At the first new distinct
clock \(x\), the very same relation reads zero on the literal old
donors, so its primitive error is \(-x^2(x-e)^2/4\ne0\).
Therefore the active size-five error space \(E\), from the actual
size-four children, has dimension at least two.

The genuine one-child flat tests give
\(p C^j E=0\) through \(j=6\); the genuine two-child flat tests
give \(p C^j(uv)=0\) for \(u,v\in E\), \(j\le2\). Here the
two-child statements subtract the exact scalar and single-child
terms, as root products demand. Thus \(E+CE\) is a totally
isotropic space for the real form \(\langle u,v\rangle=p(uv)\),
orthogonal to the six-dimensional strictly positive scalar
space \(\mathbb R[X]_{\le5}\). The form on all thirteen scalar
sites is nondegenerate, because every mass is live. Its orthogonal
complement to that positive space has dimension seven, so any
totally isotropic subspace has dimension at most three. If \(E\)
were invariant under \(C\), the distinct scalar clocks would
supply an actual coordinate unit in \(E\) by Lagrange interpolation
in \(C\), contradicting \(p E=0\). Consequently
\(\dim E=2,\ \dim(E+CE)=3\), and there is \(h\ne0\) with
\[
 E=\langle h,Ch\rangle,\qquad
          p C^j h=0\ (j\le7),\qquad
          p C^j h^2=0\ (j\le4).                 \tag{1}
\]
To see the pencil, take a nonzero vector \(h\in E\) for which
\(Ch\in E\); proportionality would itself give a coordinate
unit. Also \(h(0)=0\) at the literal origin and \(h(e),h(x)\ne0\)
because the two actual early error reads are independent.

The exact old profile check supplies the **three separate
rough coordinate axes at 2,3,4** in \(\mathcal V_5\).
For clarity, the representative calculation imposes zero formal
nominal coefficients, and zero on the two actual error coefficient
columns for size-five unaries (zero for other shapes).
The columns used in that check are independent of the later
tableau up to invertible change of basis: the old-plus-nominal
size-four map has rank six, its through-three subspace rank four,
and both early genuine error reads kill the latter. They are
independent by the preceding relation, so always span the same two
functionals. The formal kernel used by the checker consequently
kills **all** active outputs in any proposed extension with (1).
Its old image consists exactly of the stated axes, not the fourth
rough direction.

## Test rows on the active size-nine projection

Let \(N\) be the nodal of the thirteen active sites. An active
functional annihilating powers through \(m\) has weights
\(U(c_i)/N'(c_i)\) with \(\deg U\le11-m\); this is the ordinary
barycentric coefficient identity and a dimension count.
Actual flats through nine include, in active projection,
\[
      \mathbb R[X]_{\le8},\qquad
            h\,\mathbb R[X]_{\le5},\qquad
            h^2\,\mathbb R[X]_{\le2}.              \tag{2}
\]
The \(h\) terms come by root leaf shifts of the two genuine
size-five modes; the \(h^2\) terms come by taking two actual
size-four children and subtracting lower pure and linear vectors.
These are genuine rooted spans, not invented point values.

For the rough family at clock \(e\), use parameter
\(u=(1-t)/(1-3)\), so \(u=1\) at the paid site.
Let \(\chi_1,\chi_2\) take the linear and quadratic coefficients
in \(u\) on the first three (rough) family values. This is
literal interpolation in their three distinct parameters, and
the reads are supported at the three rough equal clocks.
Every actual derivative through nine is at most quadratic in
\(u\) on the family. The restrictions of \(\Theta,\chi_2,\chi_1\)
to those three rough coordinates are independent: constants,
linear, and quadratic values on the first three determine the
value at \(u=1\), and the barycentric \(\Theta\) has a nonzero
coefficient there. In particular \(\Theta\) bounds the rough-only
dimension of \(\mathcal V_9\) by five, and \(\chi_2\) bounds it
by four through eight.

If \(\chi_i\) vanishes on the rough-only kernel at grade nine,
it descends to a row \(s_i\) on the active projection. When
the projection is full, it is an ordinary row on all thirteen
sites. Its reads on (2) are forced by the physical family:
\[
\begin{array}{c|ccc}
 &\mathbb R[X]_{\le8}& h f\ (\deg f\le5)&h^2 g\ (\deg g\le2)\\
s_1&0&h(e)f(e)&0\\
s_2&0&0&h(e)^2 g(e).
\end{array}                                               \tag{3}
\]
Indeed a small child primitive is constant on the family;
a large size-four child's primitive is its nominal value plus
the actual error at \(e\) times \(u\). The indicated
subtractions of pure/linear vectors therefore remove exactly
the constant/linear family terms. Multiplication by \(C\)
at the rough family is literally multiplication by \(e\).
This proves (3) without any assumption about nonflat roots.

A row \(s_i\) in (3) gives numerator polynomials
\(U_i,V_i,W_i\) of degrees at most \(3,6,9\):
\(s_i,\ s_i h,\ s_i h^2\), respectively, after subtraction
of the prescribed single evaluation at \(e\) when applicable.
At every active site other than \(e\),
\(V_i=U_i h\), \(W_i=U_i h^2\).
At \(e\) the only changed values are
\[
 V_1(e)=U_1(e)h(e)-h(e)N'(e),\qquad
 W_2(e)=U_2(e)h(e)^2-h(e)^2N'(e).                  \tag{4}
\]
This records where the two family carriers can differ.

## If the active size-nine projection is full

The rough-only rank is three, four or five. If it is five,
every pure late unit is an actual \(\mathcal V_9\) vector:
a preimage of its active unit has rough component in the
entire realized rough kernel of \(\Theta\), which can be
subtracted. The \(pA\) test on the final unit forces its clock
to one; the \(pA,pCA\) tests on the preceding unit then force
its clock to one too. Precisely, the true targets differ by
\(-p_i(1-c_i)^2/3\), whereas strictness makes the two column
reads equal when the only later receiver has clock one.
Both masses are live and the clocks are distinct, a contradiction.

Suppose the rough-only rank is four. Modulo the three initial
rough axes there is one actual rough-only line in the two
remaining family directions. Choose a nonzero combination
\(\chi=\lambda\chi_1+\mu\chi_2\) annihilating that line.
It descends to \(s\) on the full projection, with the
corresponding linear combination of the reads (3).
Neither a pure linear direction nor a pure quadratic direction
is assumed for the actual fourth rough vector.

For this carrier, \(\Omega=\chi-s\) and \(\Theta\) are
the two annihilators of actual \(\mathcal V_9\).
The row \(s\) is nonzero by (3) and not supported only at
\(e\) since it kills constants. Thus \(\Omega C\) does
not vanish on \(\mathcal V_9\): there its value is
\(-s(C-e)\) on the full active projection. The actual
\(\mathcal V_{10}\) is consequently the 18-dimensional
kernel of \(\Theta\). The true \(pA-pT_1(C)\) row is a
multiple of \(\Theta\) and is therefore literally zero on
all late columns, where \(T_1=(1-X)/2\).
This forces final \(c_{19}=1\); in particular \(e\ne1\).
The true \(pCA-pT_2(C)\) row, with
\(T_2=T_1-(1-X)^2/3\), is a combination of
\(\Theta,\Omega\). Its \(\Omega\) coefficient is nonzero by
the penultimate strict donor (there the two actual adjoints
agree, but the true targets differ). The final donor then
forces \(s_{19}=0\).

Let \(U,V,W\) be the carrier numerators just described,
and let \(h_e=h(e)\). Now \(U(1)=V(1)=W(1)=0\).
Set \(N_e=N/(X-e)\). The polynomial \(V^2-UW\) has
degree at most twelve and vanishes at the twelve sites
other than \(e\), so is a multiple of \(N_e\). At \(1\)
it has at least a double root; \(N_e\) has a simple root.
Hence
\[
                         V^2=UW.                            \tag{5}
\]
At \(e\), \(V=Uh_e-\lambda h_e N'(e)\) and
\(W=Uh_e^2-\mu h_e^2N'(e)\). If \(\lambda=0\) then
\(\mu\ne0\), (5) gives \(U(e)=0\) and \(W(e)\ne0\).
Therefore \(U\) has a double root at \(e\) (and one at
\(1\)), and \(h=P/(X-e)\) off \(e,1\) with \(\deg P\le4\).
The argument below excludes this effective pole.

If \(\lambda\ne0\), then \(U(e)\ne0\) by (5).
Factoring \(V/U=P/F\) in lowest terms, (5) gives
\(U=F^2 J,\ V=FJP,\ W=JP^2\), with \(\deg F\le1\).
The numerator \(U\) vanishes at \(1\); if \(F\) is
linear and its root is some other physical site, \(W=0\)
there forces \(J\) to have that root too, impossible
together with \(U(1)=0\) unless the physical pole is
itself at \(1\). Thus outside \(e,1\), \(Fh=P\);
any additional exceptional root would be a zero of
\(J\) distinct from \(1\), which cannot occur when
\(J\) is linear unless \(F(1)=0\). In that latter case
\(W(1)=0\) forces \(J(1)=0\), again leaving no other
exception. Use the \(p h\) moment against \(F(X)(X-e)(X-1)f\),
\(\deg f\le4\), to give
\(\ell_1[(X-e)(X-1)P f]=0\).
The polynomial \(P\) has degree at most four and
\(P(0)=0\) since the origin is not an exception.
Testing with \(f=(X-e)P/X\) gives a strictly negative
square under the weight \(X(1-X)\), a contradiction.
This also excludes the earlier effective pole case.
If \(F\) is constant in the \(\lambda\ne0\) case,
then \(h=P\) outside \(e\) and the at most three actual
zeros of \(U\), and \(W=UP^2\).
Since \(U(1)=0\) and \(U\ne0\), this gives \(\deg P\le4\).
Moreover \(h_e-P(e)=\lambda h_e N'(e)/U(e)\ne0\).
For every \(\deg f\le3\), the true moments (1) give
\(p h(h-P) f=0\). This is supported on at most four
distinct sites. Its interpolation coefficient at the
paid site \(e\) must be zero, contradicting
\(p_e h_e(h_e-P(e))\ne0\).

If instead the rough-only rank is three, both reads
in (3) descend. The polynomial \(U_1V_2-U_2V_1\),
of degree at most nine, vanishes at the twelve non-\(e\)
sites, so its value at \(e\) yields \(U_2(e)=0\).
Now \(V_2^2-U_2 W_2\) vanishes at all thirteen sites
and has degree at most twelve, so is identically zero.
By (4), \(W_2(e)\ne0\); the reduced denominator of
\(V_2/U_2\) is the single factor \(X-e\), drawn from
the double root of \(U_2\) at \(e\).
Write \(V_2/U_2=P/(X-e)\), with \(\deg P\le4\) from
\(W_2=JP^2,\ \deg W_2\le9\). The equality of ratios
forces \(U_1(e)=0\), and (4) gives \(V_1(e)\ne0\).
The polynomial \(V_1^2-U_1 W_1\) is therefore a
nonzero multiple of \(N_e\). At a common zero of
\(U_1,U_2\) off \(e\) all of \(U_1,V_1,W_1\)
vanish, giving an impossible double root of \(N_e\).
Thus \(h=P/(X-e)\) at every site except \(e\).
The true \(p h\) moment against \((X-e)^3 P\),
of degree at most seven, gives the strict positive
contradiction \(\ell_1((X-e)^2P^2)=0\).

## Deficient projection and polynomial contact cases

If the active projection of \(\mathcal V_9\) is
deficient, choose a nonzero actual annihilator \(s\).
It kills every vector in (2), so there are polynomials
\(U,V,W\) of degrees at most \(3,6,9\) with
\(V=Uh,\ W=Uh^2\) on all the sites, and \(V^2=UW\)
identically. In particular \(V\ne0\), since otherwise
\(h\) would be supported on at most three \(U\)-zero
sites, which (1) and live masses exclude. If
\(\deg U\le2\), then \(\deg V\le5\), and the \(p h\)
test with \(UV\) gives the impossible
\(\ell_1 V^2=0\). Thus \(U\) is cubic, and the reduced
form is \(U=F^2J,\ V=FJP,\ W=JP^2\), \(\deg F\le1\).
If \(F\) is linear, its physical root must also be a
root of \(J\) (since \(W=0\) at any actual \(U=0\)
site); there is at most one exceptional physical site.
With its nodal \(Q\) of degree at most one, the
\(p h\) test against \(F Q^2 P\), of degree at most
seven, yields the positive contradiction
\(\ell_1 Q^2P^2=0\).
It follows that \(F\) is constant.

For \(F\) constant and cubic \(U\), \(h=P\) except
at at most three zeros of \(U\), with \(\deg P\le3\).
Let \(D\) be the nodal on the genuine exceptions.
Testing \(p h\) with \(D^2P\) excludes up to two
exceptions (and also degrees at most one with three
exceptions) by a positive square. Thus there are
three genuine exceptions and \(\deg P=2\) or 3.
Since \(p h(h-P)f=0\) for every \(\deg f\le4\)
by (1), cardinal interpolation at the three
exceptions forces \(h=0\) there. Then
\(\ell_1(DP f)=0\) for \(\deg f\le4\) from (1),
and \(DP\) has a zero at \(0\). If \(\deg P=2\),
test with \(DP/X\) for a positive contradiction.
Otherwise degree-six \(DP\), normalized monic, is
the unique left-Radau nodal \(R\), by the positive
\(X(1-X)\) Gram. In particular none of the
contact clocks is one.

In this polynomial contact case, all three **pure**
contact units are actual \(\mathcal V_7\).
Indeed \(\mathcal V_6\) contains \(h\mathbb R[X]_{\le2}\)
in its active projection by the two actual modes
and leaf multiplication. Subtract \(P\) times those
polynomials (degree at most five) by pure bushes.
This obtains all three contact units in active
projection; the true first-three rough axes can be
subtracted from their preimages. What remains rough
has the common clock \(e\). Multiplying by \(C-e\)
produces a pure contact unit in \(\mathcal V_7\)
since no contact is \(e\).
For a deficient projection this implies that
\(\mathcal V_9\) projects exactly to degree-eight
polynomials on the ten noncontacts plus arbitrary
contact values. For the deficient projection, closure by \(C\)
forces the polynomials on noncontacts in actual
\(\mathcal V_8,\mathcal V_7\) to have degrees at
most seven and six: any higher polynomial would
give an independent higher degree after a leaf
addition on ten distinct clocks.

Take the latest contact \(c_s\). If seven or more
noncontacts precede it, \(A e_s\) is a polynomial
of degree at most seven on noncontacts, zero
at all earlier noncontacts. Eight or more
therefore contradict its nonzero genuine
\(p_s T_1(c_s)\). At exactly seven, its polynomial
is a multiple of the first seven noncontact
nodal. If \(a\) is the next noncontact clock,
the same true degree bound for \(A^2 e_s\)
forces \(A^2 e_s=\lambda(C-a)A e_s\).
The genuine first moments of \(A e_s\) are
those of \((p_s/(1-c_s))(1-t)dt\) on
\([c_s,1]\). Fubini and the next true adjoint
make the moment pair for \(A^2e_s\) equal to
that for \((C-c_s)A e_s\). Its moment determinant
is strictly nonzero since \(p_s\ne0,\ c_s\ne1\);
hence \(\lambda=1,a=c_s\), a collision.
So all contacts precede the seventh noncontact.

Finally take \(v\in\mathcal V_7\) with pure
noncontact polynomial equal to the first six
noncontact nodal and zero everywhere else.
It is actual by pure bushes, the pure contact
units and the three rough axes: the pure polynomial
already vanishes on the whole family at \(e\).
It is supported exactly on the last four
noncontacts, after all contacts. Strict degree
bounds force \(Av=k u,\ u=(C-a)v\), and
\(Au=l(C-b)u\), with \(a,b\) the first two of
the last four clocks. Use the true Beta adjoints
\(p C^j A f=pT_{j+1}(C)f\), where
\[
        T_{j+1}(X)=
        \frac{\int_X^1 (1-t)t^j\,dt}{1-X}.
\]
For \(m_j=p C^j v,\ P_j=p C^j u\) they give
four moments on \(v\) and three on \(u\). If \(k=0\),
\(m_0,\ldots,m_4\) are equal, impossible on four
distinct live sites by differencing and Vandermonde
unless all those sites are clock one. Otherwise
adjoint integration by parts gives
\(((1+k)l-k)P_{j+1}=((1+k)lb-ka)P_j\)
for \(j=0,1,2\). The two coefficients cannot both
vanish as \(a\ne b\). A zero first moment or zero
left coefficient gives three zero moments of \(pu\),
impossible on three live distinct sites. Otherwise
\(P_j=P_0 t^j\). If \(t=1\), again the three moment
differences imply every surviving site is clock
one. If \(t\ne1\), the actual two density moments
have ratio \((1+2t)/3\) rather than the required
geometric ratio \(t\). This is impossible.
