# The two double-root lifts cannot both occur among the first three proper debuts

Use the normalized real width-twenty DIRK14 seven-pair chart
\((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\), with eight ordinary
physical weights and the literal first class weighted. Work at
a place above 19 with integral parameter
\(\bar\theta^2+14\bar\theta+8=0\), as in the
[collision factorization](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-quadratic-transitive/README.md).
In this residue the proper hull has one double nonzero
root and five nonzero simple roots.

**Theorem.** The two actual lifts of the double root cannot
both be among the first three proper debuts. Together with the
[fourth/fifth](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-quadratic-double-fourth-fifth/README.md),
[first-three/fifth](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-quadratic-double-first-three-fifth/README.md),
and [first-three/fourth](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-quadratic-double-first-three-fourth/README.md)
results, this excludes precisely the placements with **both
actual double-root lifts among the first five proper debuts**.
It requires no Galois group condition. It does not exclude
tuples using one or neither lift, other residues, or the
unrestricted real DIRK14 range \(20\)–\(21\).

## 1. Integrally calibrate the first three

Let \(s,b=s+\epsilon\) be the two matched actual labels and
\(t\) the remaining first-three label. The fourth and fifth
are \(d,e\). In this proof \(b\) denotes a clock, not a
weight vector. The actual \(\epsilon\ne0\) has positive
valuation. Its residue root \(\bar s\) is nonzero by the
pinned factorization, and the reductions of \(s,t,d,e,0\)
are distinct. Thus all their distinct differences are
valuation units. Extend the valuation to the actual
coefficients as in the parent finite-spectrum proof.
Write \(\nu\) for it and use \(\nu(0)=+\infty\).

Rescale the actual head by a least-valuation coordinate of
\[
            \lambda=h_s/\epsilon^2,\qquad
            \gamma=(h_b-h_s)/\epsilon^3,\qquad u=h_t .
\tag{1}
\]
After this scaling these three coordinates are integral and
one is a unit. At least two actual first heads are nonzero,
so the triple in (1) was not zero. No assertion about a
raw head being a unit is used.

On scalar polynomials
\(p=x(x-s)(x-b)(x-t)Q,\ \deg Q\le2\), use the three
functionals \(\mathcal Jp(s),\mathcal Jp(t)\), and
\((\mathcal Jp(b)-\mathcal Jp(s))/\epsilon^3\).
In the last integral put \(x=s+\epsilon y\). The two
factors \(x-s,x-b\) and the integration differential
supply the three required powers of \(\epsilon\), before
specialization. Its reduced value is
\(-s(s-t)Q(s)/6\).
If all three residue functionals vanish, the primitive
has roots of multiplicities at least \(2,4,2\) at
\(0,s,t\). Its degree is at most seven, so it is zero.
This proves that the change-of-basis determinant is a unit,
with no additional assumptions on clock positions.
Let \(A,T,D\) be the scalar basis dual to these three
functionals.

The three genuine calibrated probes are
\[
 \phi=\epsilon^2\lambda A+uT+\gamma D,\qquad
 \psi=s\epsilon^2\lambda A+tuT+(b\gamma+\lambda)D,
\]
and \(p_0+h\) with the usual first-three marked
interpolation. They have scalar discrepancies with
multipliers \(1,x,0\), as in the parent. This also
holds if one first head is dead: the primitive value
at that row is zero, which is the true early-dead
mask cut, and the two remaining live rows determine
the affine multipliers. No completion occurs before
the fourth, and the same fourth and fifth equations
therefore hold for all the head cases.

Let \(M\) have primitive
\[
 {\cal J}M(x)=
       -\frac{x^2(x-s)^2(x-b)^2(x-t)}
                    {t^2(t-s)^2(t-b)^2}.
\]
There is an exact integral polynomial \(R_*\) with
\[
         p_0=(\lambda+\epsilon\gamma/2)D+uM+\epsilon^2R_* .
\tag{2}
\]
Here is the integrality argument. For a primitive of
degree at most seven, in addition to value/derivative
at \(0,t\), use value and derivative at \(s\), the
derivative difference divided by \(\epsilon\), and
\[
 \frac{Q_*(b)-Q_*(s)-\epsilon Q_*'(s)
                -\tfrac{\epsilon}{2}(Q_*'(b)-Q_*'(s))}
                {\epsilon^3}.
\]
The latter is polynomial in integral coefficients
and reduces to \(-Q_*'''(s)/12\).
The reduced Hermite-coordinate map is invertible by
the same multiplicities \(2,4,2\).
For the primitive of the left side of (2) after
subtracting its first two terms, the four coordinates
at the matched labels are exactly
\(0,-\epsilon^2\lambda,-\epsilon^2\gamma,0\);
the other four are zero. This proves (2) without
assuming a raw head difference has any starting
valuation. In residue \({\cal J}R_*\) has double
zeros at \(0,t\) and jets \(0,-\lambda,-\gamma,0\)
at \(s\). The replay uses the degree-three Taylor
polynomial after dividing these jets by \(x^2(x-t)^2\).
The three residue primitives of \(A,T,D\) are likewise
ordinary Hermite polynomials; in particular
\[
          {\cal J}D(x)=-\frac{2x^2(x-s)^3(x-t)^2}
                                     {s^2(s-t)^2}.
\]
These descriptions explain all basis denominators.
In what follows identical letters at a residue test
mean the reduced quantities.

## 2. Fourth pivot and a single fifth row difference

The genuine fourth equations use \(H=h_d\),
\(F=\phi(d)\), \(L=\chi(d)\), \(I=\mathcal J\chi(d)\),
where \(\chi=\psi-d\phi\).
The monic fourth quadratic
\[
          (\mathcal J\phi(d)-H)(p_0(d)+H)-F\mathcal Jp_0(d)=0
\]
first makes \(H\) integral. Use
\(\eta=h_e\).
In the fifth determinants subtract the \(s\) row
from the \(b\) row and divide by \(\epsilon\).
Both head parts at \(s,b\) now carry \(\epsilon^2\);
after that factor their residues are
\[
         (\lambda,s\lambda,s^2\lambda),\quad
         (\gamma,s\gamma+\lambda,s^2\gamma+2s\lambda).
\tag{3}
\]
The second row's \(v\)-entry is \(v'(s)\).
Its scalar primitive tail is zero in residue, because
the scalar test has roots at both \(s,b\).
For the two marked tests the tail before a possible
common head normalization reduces to the corresponding
derivative of the marked primitive. The full mark
itself is obtained by ordinary interpolation at
\(0,s,t,d,e\), then correcting at \(b\) by the
exact divided difference, as in the
[fourth/fifth proof](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-quadratic-double-fourth-fifth/README.md#2-confluent-scalar-and-marked-rows).
Its derivative cardinal denominator at \(s\) is a unit.
Thus every use of the marked interpolation is integral
in the indicated normalized heads, independent of
an assumed residue rank of the tableau.

We record exact decompositions that control the
fourth and fifth scales. For any polynomial \(q\)
write \(q^\perp=q-q(d)D/D(d)\).
The replay checks \(D(d)\) is a unit in all roles.
If \(L\) is a unit, normalize \(L=1\), take
\(\Xi=\phi-F\chi,\ m=p_0-Y\chi,\ Y=p_0(d)+H\),
and set \(w(x)=1-F(x-d),\ y(x)=Y(x-d)\).
In a fourth pivot with \(k=\psi(d)/\phi(d)\) and
\(Y=(p_0(d)+H)/\phi(d)\), use instead
\(\Xi=\psi-k\phi,\ m=p_0-Y\phi,\ w(x)=x-k,\ y(x)=Y\).
When the fourth diagonal has a pole, the same two
ratios are earned from the actual nonzero numerators
\(U_4=\mathcal J\phi(d)-H,\ V_4=\mathcal J\psi(d)-dH,\ 
Y_4=\mathcal Jp_0(d)\) by the parent identities;
\(k=V_4/U_4,\ Y=Y_4/U_4\) and \(U_4\) is a unit there.
In either chart, cancelling the \(D\) coefficient
from the values at \(d\) gives
\[
 \begin{aligned}
 \Xi&=\epsilon^2\lambda w(s) A^\perp+u w(t)T^\perp,\\
 m&=\epsilon^2(R_*-y(s)\lambda A)^\perp
                  +u(M-y(t)T)^\perp-H D/D(d),\\
 {\cal J}\Xi(d)&=H w(d),\qquad {\cal J}m(d)=-H y(d).
 \end{aligned}
\tag{4}
\]
This works with the actual \(\chi=\psi-d\phi\), not
with a divided difference of two scalar definitions.
For a completed pair use parameters \((f,g)=(F,dF+1)\)
in the first chart and \((1,k)\) in the second; all
rank, diagonal and marked feedback equations are the
parent ones with the difference row (3).
Write
\[
 A_D=\frac{\mathcal JD(d)}{D(d)},\quad
 B_T=\mathcal J T^\perp(d),\quad B_M=\mathcal JM^\perp(d).
\]
In each tested residue \(B_T,\ A_D-(d-s)\), and
\(B_M-(d-s)B_T\) are nonzero.

## 3. Both \(u,H\) above the \(\epsilon^2\) scale

Here and below a head is above this scale precisely
when its valuation is strictly less than \(2\nu(\epsilon)\).
Suppose this holds for both \(u,H\).
In the first scalar determinant the coefficient of
\(\eta\) divided by \(uH\) has unit residue: the two
tail rows in (3) give a nonzero multiple of
\(v'(s)\mathcal JP(s)\), and the three other distinct
clocks supply a unit Vandermonde. The constant term
divided by \(uH\) is \(O(\epsilon^2)\).
Terms missing either \(u\) or \(H\) are of higher
valuation by the two strict inequalities.
Thus \(\eta/\epsilon^2\) is integral.
Divide the scalar and full-mark determinants and their
cofactor by \(\epsilon^2 u H\).
The surviving head terms choose \(t,d\) and one of
the other three rows, so in the normalized determinant
the \(t,d\) heads may be set to one. The first scalar
line determines \(\eta/\epsilon^2\) at a unit constant
slope. The second is a linear equation in \(\lambda,\gamma\).
For a completion the first-four rank minor divided by
\(uH\) also gives \((ft-g)(fd-g)=0\); no mark
division is used to get that equation.

The regular completed branch has unit ideal.
The regular no-completion bank, including the
fourth equation, has exactly one residue possibility
after imposing the scalar line: \(u=H=0\) **in residue**,
with \(\lambda,\gamma\) nonzero. This does not
contradict the two strict valuation inequalities.
Instead divide both polynomials in (4) by the
actual \(u\). The terms \(\epsilon^2/u\) drop out
and the limits are
\[
 \Xi/u\to w(t)T^\perp,\quad
 H/u\to \mathcal J(w(t)T^\perp)(d),\quad
 m/u\to(M-y(t)T)^\perp-(H/u)D/D(d).
\]
Use \(\mathcal Jm(d)=0\) and the no-completion
fifth diagonal eliminant divided by \(u^2\).
The terms involving \(\eta/u\) vanish.
At least one of these two reduced equations fails at
the unique residue point in every role. This removes
the small-residue point without promoting \(u\) to a unit.

### Dispatch for the nonunit fourth

If \(\delta_d\) has a pole, the reduced equations
give \(F=L=p_0(d)+H=0\).
The checked cross product of the \(F,L\) rows
gives a line with \(u,H\) both units; the pivot
\(U_4\) is a unit as above.
This point is excluded by the same two-medium banks.

If \(\delta_d\) is integral and \(L\) nonunit,
then \(\bar L=\bar I=0\).
In residue \(\chi\) lies in the span of \(D,T\).
Their values and primitives at \(d\) are independent
because \(D(d)\) and \(B_T\) are units.
Consequently \(u=0\) and \(\lambda=(d-s)\gamma\)
in residue, with \(\gamma\ne0\). Now \(F\) is a unit;
normalize \(F=1\).
The fourth quadratic then has the two distinct
residue roots \(H=0,\ A_D-(d-s)\).
At either point \(k=d\) in residue, and \(Y=d-s+H\).
If both heads are above the scale, the same normalized
fifth banks exclude both points.
At \(H=0\) in residue the last mark equation of (4)
gives
\[
       H(Y-A_D)+u(B_M-Y B_T)+O(\epsilon^2)=0.
\]
The two coefficients have unit residues. Thus if
one of \(u,H\) is above the scale so is the other.
The alternatives not yet treated are both small,
or the other singular point with \(H\) a unit and
\(u\) small. These are exactly the next cases.

## 4. Both \(u,H\) at or below the scale

Here \(U=u/\epsilon^2,\ B=H/\epsilon^2\) are integral.
Scale the first-five heads by \(\epsilon^{-2}\),
using (3) at the first two labels. In the polynomial
fifth equations put the variable \(\eta_*=\eta/\epsilon^2\).
The actual normalized marked polynomial has these head
values and derivative \(-\gamma\) at \(s\) in residue.
Divide \(\Xi,m\) by \(\epsilon^2\) in (4).
Their integral reductions follow from (2) using the
coefficientwise linear polynomial \(R_*\).

In the regular chart the remaining free coordinates
are \(F,U\): \(Y=1+F(d-s)\),
\(\gamma=F/D(d),\ \lambda=Y/D(d)\).
The first scalar primitive in (4) determines
\(B=\mathcal J(\Xi/\epsilon^2)(d)\).
The second gives the fourth residual on this plane.
Use the full scalar and marked fifth banks.
Scaling the three head columns and the full mark
column by their common \(\epsilon^2\) is an exact
polynomial operation in the variable \(\eta_*\).
For the appended completion head row, first multiply
that row by \(\epsilon^2\), so the same common
column normalization leaves the old homogeneous row.
Thus no integrality of \(\eta_*\) is presumed here:
the homogeneous scalar eliminants are exact even
at its poles. Both regular ideals are unit.

In the nonunit chart only the singular \(H=0\)
residue is possible. Set \(F=1,\ k=d,\ Y=d-s\)
there. The normalized primitive equation
\(\mathcal J(\Xi/\epsilon^2)(d)=B(d-k)\) fixes
\(U\) by the unit coefficient \((t-d)B_T\).
The normalized marked equation fixes \(B\), with
unit coefficient \(Y-A_D\).
The same full scalar and marked banks at this point
have unit univariate gcd, in either completion case.

## 5. Just one of \(u,H\) above the scale

In the regular chart, (4) gives
\(H=\epsilon^2\lambda w(s)\mathcal J A^\perp(d)+u w(t)B_T\).
Thus \(u\) small implies \(H\) small.
The only mixed regular case is \(u\) above the
scale and \(H=\epsilon^2 B\).
In this case \(uw(t)/\epsilon^2\) is integral,
and \(\bar F(t-d)=1\).
Divide the marked equation of (4) by \(u\)
to get \(Y=B_M/((t-d)B_T)\) in residue.
The first-head normalization and \(F,Y\) then give
\[
 \lambda=(t-s)\gamma,\quad F=\gamma D(d)+uT(d),\quad
 Y=(t-s)\gamma D(d)+u M(d).
\]
The checked coefficient \(M(d)-(t-s)T(d)\) is a unit,
so these fix the reduced first triple, with \(u\)
a unit in the tested roles. For the scaled fifth
rank bank use
\[
 \frac{u w(t)}{\epsilon^2}
 =\frac{B-\lambda w(s)\mathcal J A^\perp(d)}{B_T}.
\tag{5}
\]
This is the exact reduction of the scalar term
associated with the single larger physical head.

In the nonunit chart only the singular nonzero-\(H\)
point can be mixed. There \(H\) is a unit and
\(u=\epsilon^2 U\), while \(k=d,\ Y=A_D\) in
residue. Equation (4) gives the integral quantity
\(H(d-k)/\epsilon^2=\mathcal J(\Xi/\epsilon^2)(d)\).
Use it in place of (5), now on the \(d\) row.

For either mixed case divide scalar line slopes
by \(\epsilon^2\) times the one larger head and
their constants by \(\epsilon^4\) times that head,
by selecting head rows in (3).
A pole of \(\eta/\epsilon^2\) would force both
reduced slopes to vanish; their unit gcd excludes it.
The full-mark determinants and first-four feedback
cofactor are divided by \(\epsilon^4\) times that
larger head. The fifth diagonal expression is
divided by \(\epsilon^2\), using \(\Xi/\epsilon^2\)
and the unreduced-scale mark \(m\); the residue is
\[
       \mathcal J(\Xi/\epsilon^2)(e)m(e)
       -(\Xi/\epsilon^2)(e)\mathcal Jm(e)
       -(\eta/\epsilon^2) w(e)m(e).
\]
Thus the exact feedback is divided by \(\epsilon^6\)
times the larger head. For a completion both head
columns of the rank-three bank are divisible by
\(\epsilon^2\): this is clear at the small heads
and follows from (5) or its singular counterpart at
the larger head. Divide those columns before taking
the residue. Together with the two marks, these rank
minors and the scaled feedback give a unit gcd in
the single remaining fourth-scale parameter.
For no completion the two marks and scaled
diagonal banks already give a unit gcd.
No completed-pair clock is assumed to stay distinct
from the medium clock in residue.

## 6. Census and residual scope

The replay chooses \(t,d,e\) as distinct labels
from the five simple roots, hence sixty assignments.
The scalar and marked equations remain compatible
with either orientation of the actual matched labels.
The fourth classification and the comparison of
the valuations to \(2\nu(\epsilon)\) exhaust the
possibilities, including a literally zero head.
The standard residue-fibre and direct Buchberger
modes also use separate univariate gcd computations.

The reductions above **use two physically selected
rows** with the matched residues. If one or neither
lift occurs among the five, the row difference (3)
is not a row of the tested matrix; neither it nor its
compensated prefix can be inferred from these cases.
A distinct next route is to use full-grid scalar tap
identities or a later physical row, and to take a
Hermite divided difference only in the unused scalar
interpolation data while retaining its true access
chronology. This is not part of the present theorem.

This is a written local case proof with exact residue
arithmetic, not a Lean-native or unrestricted bound.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
