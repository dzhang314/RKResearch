# The rational inverse-head Möbius map

Scope: the regular non-origin single-pair chart
\((0,a,b,c,c,d,e,f,g,h,R)\) from the
[inverse host-pencil proof](../erk10-fifteen-nonorigin-inverse/README.md).
All the actual head score and chronology hypotheses of that chart
are retained. None of these results settles the general rational
15-stage problem.

## Every actual rational tableau in this chart pays the first head pivot

Use \(\tau=de,\ s=a+b,\ p=ab,\ D(c)\) and \(P_\tau\) as in the
inverse proof. For a homogeneous quartic argument let \(K_1(Q)\)
be the linear direction polynomial there and define
\[
                       J_i=[Y^0]K_1(Y^iP_\tau),\quad 0\le i\le2 .
\]
The true constant condition is \(pJ_0-sJ_1+J_2=0\).
Exact symbolic rational moment arithmetic gives
\[
 J_2=\frac c2 J_1,\qquad
 J_1=\tau L(c,f),\qquad J_0=-\frac c2 L(c,f)+\tau M(c,f).
\]
In particular the two polynomials \(L,M\) are independent of
\(\tau\). Their rational coefficient denominators are nonzero when
\(c\ne0\). The exact \(f\)-resultant of their reduced numerators is
\[
                       450c^4\,V_c(0)^2 L_4(c)^2\,N_9(c),
\]
where \(L_4(c)=42c^4-84c^3+56c^2-14c+1\) and
\[
\begin{split}
 N_9(c)={}&84000c^9-330960c^8+569100c^7-559702c^6\\
 &+346392c^5-139725c^4+36720c^3-6072c^2+576c-24 .
\end{split}
\]
The three nontrivial factors are projectively rootless modulo
\(2,5,11\), respectively. Thus \(J_0,J_1\) cannot simultaneously
vanish at a rational guarded \(c,f,\tau\).
If \(J_1=0\) then \(pJ_0=0\), impossible for a true chart
with \(p\ne0\). Consequently the head pair has the exact Möbius law
\[
  a+b=\frac c2+\rho\,ab,\qquad \rho=J_0/J_1 ,
\]
and the ordered-head inverse is
\[
                b=\frac{J_1(a-c/2)}{J_0a-J_1}.
\]
The denominator cannot vanish on an actual tableau: the equation
would force \(a=c/2\), and then the actual paid head-ratio polynomial
\(N/N(0)=1-(c^2-cs+2p)Y/(cp)\) would vanish at \(b\).
That contradicts the nonzero ordinary score at \(b\) and
the relation \(w_b=N(b)u_b/(b^2(b-c))\).
The ordered head formula also excludes \(b=c/2\) itself.
The computation does not assert that every rational pin is compatible
or that the remaining affine-cofactor condition is automatic.

## At \(c=1/2\), the prescribed-host pivot cannot vanish

This conclusion holds for regular spectra over
\(\mathbb Q_3\) and hence over \(\mathbb Q\).
In this specialization put \(A=12f^2-15f+1\);
\(J_1=\tau A/2\) is nonzero. Indeed for a 3-adically
integral \(f\), \(A\equiv1\pmod3\); for a pole the quadratic
coefficient has valuation one and its term uniquely dominates.

Define \(G_0=(K_1(Y^2P_\tau)-K_1(YP_\tau)/4)/Y\) and
\(G_1=(J_1 K_1(P_\tau)-J_0K_1(YP_\tau))/Y\), both polynomials
of degree at most two. The host condition is
\[
                         J_1 G_0(R)+p G_1(R)=0 .
\]
An actual singular host solve would require both \(G_0(R)=0\)
and \(G_1(R)=0\). With \(e=(2-4d)/(4-7d)\), the replay factors their
exact resultant as
\[
 \frac{15\tau}{32768(4-7d)^4}
   (6f^3+3f^2-12f-1)(30f^3-42f^2+15f-1)
   J_{\rm deg}\,M_1(d,f)M_2(d,f),
\]
where
\[
\begin{split}
 J_{\rm deg}
   &=\tau(240f^2-315f+25)-24f^2+30f-2,\\
 M_1(d,f)&=(4-7d)^4 M_2(e,f),\\
 M_2(d,f)&=A_d f^2+B_d f+C_d,\\
 A_d&=3(150d^4-300d^3+203d^2-53d+4),\\
 B_d&=-15(2d-1)^2(9d^2-9d+1),\\
 C_d&=30d^4-60d^3+42d^2-12d+1.
\end{split}
\]
Here \(\tau\ne0\) and \(4-7d\ne0\) are true inner guards.
The two cubic factors are 3-adic units for integral \(f\);
for a pole their leading terms have valuation \(1+3v_3(f)\),
strictly below the other terms. The factor \(J_{\rm deg}=0\)
would give \(J_0=4J_1\) and turn the true head condition into
\(4J_1(a-1/4)(b-1/4)=0\), which the actual head clocks forbid.

Finally \(M_2\) has no \(\mathbb Q_3\) zero:
- If \(d\) is integral then \(v_3(A_d)=1,\ v_3(B_d)\ge1,\ v_3(C_d)=0\).
  The first follows by checking the quadratic \(2d^2+d+1\)
  modulo 3. For integral \(f\) the constant uniquely dominates;
  for a pole the quadratic term uniquely dominates.
- If \(d\) has a pole set \(u=1/d\) and divide by \(d^4\).
  The three reversed coefficients have valuations \(2,\ge3,1\),
  respectively: modulo \(27\) the first is 18 and the second is
  zero, and modulo 9 the third is 3, for \(u\equiv0\bmod3\).
  Again the constant dominates for integral \(f\) and the
  quadratic term dominates for a pole.

The same applies to \(M_1\) after exchanging \(d,e\).
Thus \(G_1(R)\ne0\) on any actual solution in this centered
slice. This closes a formerly optional inverse pivot, not the
remaining rational cofactor equation.

## Exact midpoint reflection cannot complete

The real in-step tower has head clocks numerically close to
\(1-e,1-d\), but imposing that symmetry at \(c=1/2\) is impossible
even over \(\mathbb Q_3\) in the regular chart.
Substituting \(s=2-(d+e)\), \(p=(1-d)(1-e)\) into the
constant head condition gives, up to a nonzero constant,
\[
 1200 f^2\tau^2-840 f^2\tau+48 f^2
 -1545 f\tau^2+1080 f\tau-60f+115\tau^2-80\tau+4=0 .
\]
A root requires its \(f\)-discriminant to be a square, even if
the leading \(f\)-quadratic coefficient vanishes. This
discriminant is \(3D_f\), where
\[
 D_f=611675\tau^4-855600\tau^3+347240\tau^2-33600\tau+944.
\]
The actual inner square \(49\tau^2-36\tau+4\) restricts the
primitive projective \(\tau\) to classes \(0,\infty\) modulo 3:
if both coordinates are units its homogenization is
\(1+1=2\pmod3\). At either surviving class the homogenized
\(D_f\) is \(2\pmod3\), making the required square have
valuation one. Both projective poles and possible degree drops
are thus accounted for.

## A constructive, rational in-step precursor and a Q13 local guide

There is a genuine exact way to pay both rational inner/head
splittings and the host-root equation without a bounded anchor scan.
It starts at \(c=1/2,\ f=22/39,\ \tau=0,\ p=0\), where
\[
 G_0(Y)=\frac{(4Y-1)(30Yf^2-30Yf-12f^2+15f-1)}{32}.
\]
The discriminant of \(G_0\) pulled back along
\(\tau=d(c-d)/(1+\omega d)\), after multiplying by the
squared denominator, is a quartic in \(d\) with known rational
points at \(d=0,c\). Intersecting with an exact quadratic
chord through three rational points, counting tangency with
multiplicity, gives a fourth rational point. Composing the
chord through fixed points \(A,B\) with the chord tangent at
\(A\) is a rational translation; exact replay uses it once to give
\[
  d=898439421503/1206713224318,\qquad
  e=1180331237376/1462223053249 .
\]
Its two \(p=0\) host roots are rational. The equation
\(p(R)=-J_1G_0(R)/G_1(R)\) then presents the head discriminant
as a rational square denominator times another quartic, with
rational base points at these two host roots. Two further
quadratic-chord translations on this head quartic give an
exact rational \((R,a,b)\) with
\[
 0.452<R<0.453,\quad 0.093<a<0.094,\quad 0.371<b<0.372 .
\]
All six displayed spectrum entries and \(f\) are in step
and the late quadratic has two distinct real in-step roots.
The exact fixture and its rational replay are included.
The remaining cofactor is **nonzero** and the late square
is **not rational** there. This is a partial point of the
reduced system, not a tableau, and not a new stage bound.

At the same fixed \(c=1/2,\ f=22/39\), an independent necessary
scalar test uses the normalized \(C,\mathscr H,\mathscr T,\mathscr I\)
of the inverse proof. The complete canonical projective
cells modulo \(13,13^2,13^3\) have counts \(1,1,7\).
Thus a rational solution in this exact fixed fibre must have
\(R\equiv129,\ \tau\equiv118\pmod{169}\), with both integral.
At \(R=119/466\), the surviving cell
\((R,\tau)\equiv(467,1301)\pmod{2197}\) has
\[
 C_\tau\equiv11\pmod{13},\qquad
 (C,\mathscr H,\mathscr T,\mathscr I)
       \equiv(0,1521,1258,4)\pmod{2197}.
\]
The simple zero lifts by Hensel. The three square tests
hold on the resulting 13-adic root, since their valuations
are \(2,0,0\) with square units \(9,10,4\), respectively.
This establishes a local scalar branch for the four tests.
It does not turn a 13-adic root into a rational one and
does not itself claim a full physical tableau at these fixed
anchors.

## Replay

From this directory, after the inverse packet is installed:

    S=../erk10-fifteen-split-fixed-q-spectrum
    P=../erk10-fifteen-nonorigin-inverse
    python3 -B head-exact.py "$S" "$P" | diff -u head-exact.txt -
    python3 -B in-step-precursor.py "$S" "$P" | diff -u in-step-precursor.json -
    python3 -B central-scalar.py "$S" "$P" | diff -u central-scalar.txt -

From the overlay or repository root:

    lean --threads=1 ai-generated/lean/RKCert/ReviewedNative/ERK10HeadMobiusScalars.lean

The core module checks the projective rootlessness, both
modal valuation gates and the literal smooth 13-adic scalar
cell. It was checked on 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1.
Symbolic resultants, rational-chord transformations,
the valuation and Hensel arguments, and their use in the
actual stage chart are mathematical/replayed rather than
native end-to-end results.
