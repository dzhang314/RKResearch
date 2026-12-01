# Complementary regular-pilot obstruction for the F11/R4 seven-site splice

This completes the **guarded regular movable-pilot family** based on
the standard F9 real head and one later contrast, with count
\(11+8+7-4-2=20\). It complements the
[truthful single-sensor packet](../erk12-twenty-f11-r4-single-sensor-radau/README.md).
The old reverse bank here is still arbitrary among four-row strict
banks with an actual quadratic word decoder and on-mesh clocks.
Both forward endpoint folds are literal, so their scalar columns do
not transmit. The result is scoped to this forward construction and
does not exclude other dense-six forward banks or arbitrary ERK12
methods of width 20.

## Exact forward rank on all guard strata

Keep the standard \(F_9,D_4,b_F\) of the single-sensor packet.
Append arbitrary guarded real pilot clocks
\(a,b\notin\{0,1,m\}\), \(m=1/2\), \(a\ne b\), with strict rows
\[
 A_{10}=I_aD_4,\qquad A_{11}=I_bD_4+s(E_{10}-E_aD_4)
\]
for any real \(s\). Their derivative evaluations are true through
size six because the contrast is zero through size five. Assume
\(a+b\ne1\), precisely the nonsingularity guard for the decoder
\(D_5\) given by the point reads \(0,1,m,a,b\) and the old true
mean \(b_F\). It pays every actual derivative input through size six.
This allows exterior pilot clocks; it does not cover alternative
decoders at a degenerate pilot configuration.

Let \(N=X(X-1)(X-m)(X-a)(X-b)\). The exact two old nonunary
size-seven source tests from the single-sensor replay span \(N\mathcal
P_1\); they stay true at these five actual reads because their children
have size at most five. The size-eight bush also vanishes at all
five decoder reads and is monic of degree seven, so together the
three safe sources span \(N\mathcal P_2\).

On the three midpoint/pilot sites \(m,a,b\), the source from the
unary parent of a genuine size-six discrepancy \(h\) on \(F_9\) has
the evaluations
\[
 (I_m h,\ I_a h,\ I_b h-s h(a)).
\]
For its nonunary parent with one added sibling leaf the corresponding
three source evaluations are this coordinate vector multiplied by
\((m,a,b)\). These are genuine size-seven and nonunary size-eight
sources. The original \(F_9\) size-six discrepancy space has actual
rank two, with basis \(h_0,h_1\) from the companion. The \(m,a\)
submatrix of these two unary evaluation rows is invertible,
since \(I_x h_0=X^2(X-1)^2/2\) at \(x=m,a\), and the ratio
\(I_xh_1/I_xh_0=1-(8/3)X(1-X)\) distinguishes them.
All source polynomials in question have zero endpoints: even the
nonunary size-eight trees have children of size at most six and
the genuine old output at 1 pays them.

If the third evaluation \(I_bh-s h(a)\) is nonzero on this
two-dimensional space, the unary vectors and their clock
products span all three evaluation coordinates. Otherwise a
two-dimensional span would be invariant under the diagonal matrix
with pairwise distinct entries \(m,a,b\), hence be a coordinate
plane (its coordinate projections are polynomials in that matrix).
The invertible first two evaluations force this plane to have
zero third coordinate, a contradiction. Including the safe
\(N\mathcal P_2\) directions, the actual combined size-seven and
nonunary size-eight source span is thus \(X(X-1)\mathcal P_5\).

If the third evaluation is identically zero, the same reasoning
shows the span is \(X(X-1)(X-b)\mathcal P_4\). This happens exactly
when \(A_{11}\) is genuinely truthful through size seven:
\(s=I_bh_0/h_0(a)\) and \(b(1-b)=3a(1-a)/2\).
If \(b\) is one of the five interior scalar sites we are in the
companion Radau obstruction. If it is not, the latter
five-dimensional polynomial space has independent evaluations
on all five scalar interiors (multiply the usual degree-four
interpolants by \(X(X-1)(X-b)\), nonzero there).
The former six-dimensional space also has independent evaluations
there. Thus every remaining guarded case has **five independent
actual scalar evaluations** of the combined source span.

## The true cubic reverse span prevents a second receiver

The genuine order-eleven/ twelve contextual tests are obtained by
attaching three reverse operations above the unary parent of a
size-seven or a nonunary size-eight source. Later ancestors have
shorter words (at most two through this budget); a nonunary size-eight
source has no size-seven child; no tree of size at most twelve can
have two error children of size at least seven. The original scalar
values through length three are true since \(D_R\) reproduces the
actual words through length two. Weighted transpose, signed-copy
cancellation and scalar Fubini therefore give
\(\sum_i\lambda_i\rho(x_i)\delta_i(f)=0\) for the genuine old
length-three excess space \(V\). The five independent evaluations
force \(\delta_i(f)=0\) separately at every scalar interior.

Let \(y\) be the first nonendpoint reverse clock. No effective
earlier observer exists because the scalar endpoints do not
transmit. This requires \(I_y V=0\).
On the old four raw coordinates let \(c=L\mathbf1\),
\(C=\operatorname{diag}(c)\), \(e=Lc-c^2/2\).
The true quadratic decoder is an isomorphism on the three model
powers, kills \(e\ne0\), and has kernel exactly \(\langle e\rangle\).
In particular the columns \(1,c,c^2,e\) span all four coordinates;
the decoder's evaluation at zero is the actual first row, since
this agrees on those four columns. Thus every length-three
discrepancy belongs to \(Y\mathcal P_2\), and the pure third
clock-power discrepancy is monic of degree three.

In fact \(\dim V\ge2\). If it were one, both \(D_R(Ce)\) and
\(D_R(Le)\) would be zero: these are nominal-zero discrepancies
of degree at most two from actual length-three words, and the
only nonzero line would be monic cubic. Then \(Ce,Le\) would be
multiples of \(e\), with \(Le=0\) by strict nilpotence. The first
nonzero clock must be at raw 2 (otherwise row two literally
duplicates the origin and loses lower word rank), so \(e_2\ne0\)
and \((Le)_3=0\) forces \(L_{32}=0\). At raw 3, either its
clock is 0 or \(c_2\), making it a literal duplicate, or it is
a different nonzero clock with \(e_3=-c_3^2/2\ne0\), contradicting
\(Ce\in\langle e\rangle\). This covers repeated clock cases and
does not assume a special old output.

Because \(I_y\) is nonzero on \(Y\mathcal P_2\) for \(y\ne0\),
the necessary \(I_y V=0\) now fixes the whole span exactly:
\[
            V=\{f\in Y\mathcal P_2:I_y f=0\}.
\]
At the second nonendpoint scalar clock \(z\), the only possible
effective primitive correction is a tap into the first scalar
observation at \(y\). But the genuine polynomial in \(V\)
\[
 f(Y)=Y(Y-y)(Y-y/2)
 \quad\text{satisfies}\quad f(y)=0,\qquad
          I_z f=z^2(z-y)^2/4\ne0 .
\]
The displayed primitive is positive at every real \(z\ne0,y\).
No correction at this column can pay that direction, contradicting
the true rooted tests. This completes all guarded regular
movable-pilot cases when combined with the separate on-mesh
truthful-pilot Radau proof.

Run `python3 -B verify.py && sha256sum -c MANIFEST.sha256`.
The replay cold-runs the literal forward and Radau companion,
checks the two actual pilot-observation ratios and exact
defect-polynomial identities, and checks the resulting second
primitive square. Mathematical direction and rank implications
are as given above; no fitting or numerical rank enters.
