# Sparse weak means: nonproportional physical defects

This companion uses the fixed real three-port design and the five
paid word rows (1) of the [main chart](sdirk16-ap-spacing.md).
Keep the sealed head, protected isolation, exact feed and redirects,
weighted adjoint, six distinct live clocks with nonzero pooled weights
and fresh shares, and three distinct old rows preceding the fresh rows.

**Theorem.** Suppose \(M\mathbf g=0\), with old values
\((1/2,0,0)\), and write \(\mathbf h=L\mathbf g\).
If \(M\mathbf h\ne0\) and \(M\mathbf d=\alpha M\mathbf h\), but
\(\mathbf d-\alpha\mathbf h\notin\mathbb R\mathbf g\), then the paid
word rows cannot hold. This excludes the indicated fixed-head chart,
not an unrestricted sixteen-stage strict SDIRK method. The
[proportional physical-defect case](SDIRK16-WEAK-MEAN-DEPENDENT.md)
is separate.

## The missing label and its exact transport law

Subtract a multiple of \(\mathbf g\) from
\(\mathbf d-\alpha\mathbf h\) to make its first old value zero;
call the resulting vector \(\mathbf k\). Its mean is zero and it
is determined by its old values, because the fresh shares are
nonzero. If both later old values of \(\mathbf k\) were nonzero,
\(\mathbf g,\mathbf k,X\mathbf k\) would clear all old coordinates
with zero mean. Applying this clearance to \(\mathbf h,X\mathbf h\)
would put their means in the same one-dimensional old-null
zero-model space. This is impossible: a nonzero vector whose first
clock mark is proportional to it has singleton support at distinct
clocks, and the nonzero pooled weights cannot kill it.

Thus \(\mathbf k\) is supported at one of the two later old labels,
denoted \(C\). Denote the other by \(c\). The four zero-model vectors
\(\mathbf g,\mathbf k,\mathbf h,X\mathbf h\) are independent:
the first two have distinct singleton old supports and zero means,
and the last two have independent means by the same singleton
argument. They span the zero-model space through length four. Its old
projection has rank three even without a decoder: apply the reverse
commutator of the main chart to the first three clock monomials.
Its invertible leading old block and the three distinct old clocks
give rank three, so \(h_c\ne0\).
Define
\begin{equation}
 \boldsymbol\kappa\coloneqq M\mathbf h/h_c,\quad
 \rho\coloneqq\kappa_c,\quad
 \mathbf F(K)\coloneqq EK-\boldsymbol\kappa K(c),\quad
 \mathbf Z\coloneqq(X-c)\boldsymbol\kappa .
 \tag{1}
\end{equation}
On the zero-model space the mean at \(c\) is \(\rho\) times
the old coordinate at \(c\). These rows also agree on clock
polynomials if \(\rho=1\); together the two spaces span all
physical inputs, contradicting the nonzero fresh share. Thus
\(\rho\ne1\). The old-null zero-model means are exactly
\(\mathbb R\mathbf Z\): the \(c\) old value determines the
combination of \(\mathbf h,X\mathbf h\), and \(\mathbf g,\mathbf k\)
clear the other two old values.

An old-null representative of a cubic or lower polynomial \(K\)
is obtained by clearing old values with
\(\mathbf g,\mathbf k,\mathbf h\), all of length at most three.
Its mean is \(\mathbf F(K)\). Applying \(L\), then subtracting and
clearing the polynomial \(JK\), gives an old-null zero-model vector
of length at most four. Consequently
\begin{equation}
 S\mathbf F(K)-\mathbf F(JK)\in\mathbb R\mathbf Z
 \qquad(K\in\mathcal P_3).
 \tag{2}
\end{equation}
This is a paid transport identity, not a model identity assumed
on length-five inputs. Denote the first two live labels by \(y,z\),
and write \(\mu_x(K)=(JK)(x)-K(x)\). The first row has
\(\kappa_y\ne0\), since otherwise \(\mu_y(1)=\mu_y(X)=0\).
When \(y\ne c\), eliminating the line parameter between its first
two rows gives
\begin{equation}
 \mu_z=\frac{\kappa_z(z-c)}{\kappa_y(y-c)}\mu_y
  -\frac{\kappa_z(z-y)}{y-c}\mu_c
  +s\bigl(\operatorname{ev}_y-\kappa_y\operatorname{ev}_c\bigr),
 \tag{3}
\end{equation}
where \(s\) is the strict second-row tap.

There is also an exact source without a line error. With
\(Q=(X-c)(X-C)\), the length-two old-null input
\(Q(\mathbf x)-2Q(1)\mathbf g\) has mean \(EQ\).
Its primitive minus the literal clock polynomial \(JQ\) is
\(\mathbf d-(c+C)\mathbf g-2Q(1)\mathbf h\).
Its old \(c\)-value is \(-JQ(c)\), and its mean is
\((\alpha-2Q(1))M\mathbf h\). Thus
\begin{equation}
 SEQ-EJQ=-\boldsymbol\kappa JQ(c),\qquad
 JQ(c)=c^2(3C-c)/6 .
 \tag{4}
\end{equation}
The old-null commutator sends this source into the line (1).
Its grouped operator \(XS-SX-S^2\) is lower triangular with
diagonal \(-1\); its first value on \(EQ\) is \(-Q(y)\).
Since \(Z_y=(y-c)\kappa_y\ne0\), the first label cannot be \(C\).

## Exclude the early missing label and zero response

If \(c\) is first, (2) on \(1,X\) is impossible at that
coordinate. If nonzero \(c\) is second after \(y\), take
\(K=(X-c)(X-y)^2\): its two evaluations vanish but its
integral to \(c\) is nonzero by sign. If \(c=0\) is in the first
four positions, interpolate on at most three earlier nonzero
nodes using \(K=Xp\), \(\deg p\le2\). This forces all strict
taps of the live zero row to vanish; \(K=1\) then contradicts
\(\rho\ne1\).

For nonzero \(c\) third, (2) is cubic quadrature at \(c\)
on \(y,z,c\). Its cubic nodal integral gives
\(6yz-2c(y+z)+c^2=0\). In the normalized variable \(r=y/c\),
this gives \(z/c=(2r-1)/(6r-2)\).
If \(y=0\), \(z=c/2\) and (3) restricted to
\(X(X-c),X^2(X-c)\) is inconsistent: the difference after
subtracting \(c/2\) times the first evaluation from the second
is \(c^4/64\) at \(z\) and zero at \(c\). If \(z=0\), the
same nodal relation gives \(y=c/2\). Simpson quadrature shows
that the coefficient of \(\mu_y\) in \(-\operatorname{ev}_0\)
is zero in the cubic basis of (3); then \(\kappa_z=0\) and
(3) contradicts independence of the three evaluations.
In the remaining normalized basis, the \(\mu_y\)
Cramer numerator is
\(-c^2(r-1)(2r-1)^2(4r-1)^3/[384(3r-1)^3]\), nonzero
by the preceding cases and clock distinctness. The Cramer compatibility
polynomial and the quadrature normalization
give bidegrees \((2,8),(1,7)\) in \((c,r)\). Their saturated
resultant in \(c\) has degree 12 and the remaining branch
covers four real \(r\)-intervals, all giving \(c<0\).
That forces \(c=b\), since \(a=2\pm\sqrt2\).
Scalar completion, affine mean recovery below, and the
fourth-row identity on \((X-c)(X-y)(X-z)\) reject all 24
continuations. Thus \(c\) is in live slots 4–6 only.

To exclude \(JQ(c)=0\) in those slots, use (4) with zero
right side. If \(c=0\), \(C=a\): the first row gives
\(y^2-(3+3a/2)y+3a=0\) and (3) on \(X,X^2,X^3\) gives
\(z^2-(y+4)z+2y=0\). On \(X(X-y)\) it fixes the ratio
\(\kappa_z/\kappa_y=y\mu_z(X(X-y))/(z\mu_y(X(X-y)))\).
If \(c=3C\ne0\), then \(c=a\) or \(c=3a\);
the first row gives \(y^2-(c+3)y+c=0\) and the cubic
compatibility of (3) has a fifth-degree payload in \(z\).
At \(c=a,\ y=4-c\) it reduces exactly to
\(-16(2z^3-18z^2+33z-5)\) in the replay normalization.
In both cases compare the first and third rows of (2) on
\(K=(X-c)(X-y)(X-z)\), which gives the tap-free scalar test
\[
 (y-c)\kappa_y\mu_u(K)-(u-c)\kappa_u\mu_y(K)
             +\kappa_y\kappa_u(u-y)\mu_c(K)=0 .
\]
Scalar completion and the mean formula below yield 24
and 66 guarded evaluations, all separated. At \(c=0\) the
condition is homogeneous and only the ratio is used.

## The common endpoint data

Let \(B_6\) be the complete monic live hull and
\(\mathcal M\) the sealed normalized head moment functional.
Scalar precision is \(\sum q_i K(x_i)=\mathcal M(K)\)
through degree six. Five distinct prescribed clocks with hull
\(B_5\) determine the sixth as \(\mathcal M(XB_5)/\mathcal M(B_5)\);
the denominator is the nonzero cardinal numerator of that
sixth clock. Put
\begin{equation}
 D_i\coloneqq\mathcal M(B_6/(X-x_i))=q_i B_6'(x_i).
 \tag{5}
\end{equation}
The first four weighted moments of \(\boldsymbol\kappa\)
vanish, by the clock marks on \(\mathbf h,X\mathbf h\).
Cardinal interpolation gives \(D_i\kappa_i=\pi(x_i)\)
for an affine polynomial \(\pi\). Two known values of
\(\boldsymbol\kappa\) determine \(\pi\).

For terminal \(T\), the model \(R_T\in\mathcal P_4\) of the
old-null mean \(\mathbf e_T/q_T\) is determined by
\(\mathcal M(X^jR_T)=T^j\), \(j=0,1,2\), and
\(\mathcal M(X^j JR_T)=T^j\), \(j=0,1\).
The common five-row matrix is invertible in the sealed
replay; \(R_T\) is quadratic in \(T\). At the missing
label the line (1) vanishes, so \(R_T(c)=0\) if and only
if \(T\ne c\). At \(y,z\) the terminal mean is zero.
Eliminate the multiple of \(\mathbf Z\) using
\(\mathbf F(R_T)+\lambda\mathbf Z\). For \(T=c\) this gives
\[
 (y-c)\kappa_y R_c(z)
 -\kappa_z\bigl((y-z)\kappa_y R_c(c)+(z-c)R_c(y)\bigr)=0.
\]
For \(T\ne c\), the two quadratic polynomials in \(T\),
\[
 R_T(c),\qquad (z-c)\kappa_z R_T(y)-(y-c)\kappa_y R_T(z),
\]
must have a common root. Their padded resultant is the
nonmissing terminal gate. In addition, if \(T=c\), its own
coordinate imposes
\[
 (D_c-\pi(c))R_c(c)-B_6'(c)=0 .
\]
These are the same two-entry and own-coordinate terminal tests
throughout the proof.

## The smaller anchored projections

Assume henceforth \(JQ(c)\ne0\). For \(y=0\), restrict
(3) to \(X,X^2,X^3\). Its determinant gives
\(z^2-(c+4)z+2c=0\). Coordinates in
\((\mu_c,\operatorname{ev}_c,\operatorname{ev}_0)\), together
with \(\kappa_y=-6C/[c(3C-c)]\) from (4), give the second
quadratic in \(z\) in the replay, affine in \(C\).
If \(c=a\) recover \(C\) by that affine equation; if \(C=a\)
use the saturated degree-four projection in \(c\).
All eight early pairs fail both terminal gates.

For \(y\ne0\), use Cramer numerators \(N_i\), indexed from zero,
for replacing the rows of
\((\mu_y,\mu_c,\operatorname{ev}_y,\operatorname{ev}_c)\)
by \(\mu_z\). Its determinant is \(-c^2y^2(y-c)^4/24\).
With \(u=6\mu_y(Q)\), \(d=c^2(3C-c)\), and
\(\Delta=c^2(y-c)^2(z-y)(z-c)/24\), define
\begin{equation}
 G\coloneqq\bigl[N_0u(z-y)+N_1(z-c)d\bigr]/\Delta,\qquad
 H\coloneqq\bigl[N_3d+N_2u\bigr]/\Delta .
 \tag{6}
\end{equation}
The source fixes \(\kappa_y=u/d\), and (3) gives \(G=H=0\);
both quotients are polynomials. At \(y=1\) they are affine
in \(C\), of \(z\)-degrees three and two. The two choices
\(c=a\) or \(C=a\) reduce to degree-five and saturated degree-six
projections respectively. All fourteen pairs fail the two
terminal gates. Thus the first live clock is fresh and nonzero.

If \(c=b,\ C=a\) and \(z=1\) or \(C\), the polynomials (6)
are two quadratics in \(c\). In their resultant in \(c\),
remove \(y^4\), the quadratic \(y^2-(3C+3)y+3C\), and,
for \(z=C\), \((y+2C-6)^2\). The linear combination that
cancels \(c^2\) forces \(c=3C\) on the quadratic factor and
\(c=y\) on the other factor. The respective linear coefficients
have nonzero norms in the old quadratic field, so neither
division loses a valid frame. The resulting degree-six/five
projections give ten pairs, all failing both terminal gates.

## Terminal-anchored projections

Still with \(y\ne0\), (3) gives the polynomials
\begin{equation}
 \begin{split}
 P_5&\coloneqq
 \frac{-576[N_0N_3(z-y)-N_1N_2(z-c)]}
 {c^2y^2(y-c)^3(z-c)^2(y-z)^2},\\
 p_0&\coloneqq-24N_0/[c^2(y-c)(z-c)],\qquad
 p_1\coloneqq24N_1/[y^2(y-c)(y-z)] .
 \end{split}
 \tag{7}
\end{equation}
Then \(P_5=0\),
\(\kappa_z=-p_1/[c^2(y-c)^2]\), and
\(\kappa_z/\kappa_y=p_0/[y^2(y-c)^2]\); there is no
division by a Cramer numerator. In terms of these polynomials
the terminal gates, after the indicated exact divisions, are
the quadratics in \(z\)
\begin{equation}
 \begin{split}
 F_{\mathrm m}&\coloneqq
 \frac{c^2y^2(y-c)^3R_c(z)+(y-z)y^2p_1R_c(c)
                     -c^2(z-c)p_0R_c(y)}
 {(z-y)(z-c)(y-c)},\\
 F_{\mathrm n}&\coloneqq
 \frac{p_0 H_T(y)-y^2(y-c)^2H_T(z)}{z-y},
 \qquad H_T=R_T/(X-c)\quad(T\ne c).
 \end{split}
 \tag{8}
\end{equation}
When \(c,T\) are fixed, the \((5,2)\) resultant in \(z\)
of \(P_5\) and either applicable quadratic has degree at
most 24 in \(y\). The leading coefficients in \(y\) are
\(BD\) for \(P_5/y^3\) and a nonzero multiple of \(B\) for
\(F/y^4\), where \(B=z^2-(c+3)z+c\) and
\(D=z^2+(2c-6)z-2c+8\). Thus both quadratic roots stay
bounded at infinity with \(B(z)=O(1/y)\), giving the bound
\(5\cdot4+2\cdot2\) by the resultant product formula.
At \(y=0,c\), truncated division by the quadratic gives
zero remainders through orders one and three, respectively.
Its multiplication norm yields the universal factor
\(y^4(y-c)^8\). The exact residual arithmetic is over the
generic coefficient field and is checked before specialization.
This leaves degree at most 12.

For missing \(c=a\), \(T=c\) or one of the two enclosed roots
of \(R_T(c)\) for each old \(a\). The six projected covers give
34 pairs. Recover the other old clock by
\[
 C=\frac{\mu_y(X(X-c))+c^3\kappa_y/6}
         {\mu_y(X-c)+c^2\kappa_y/2}
\]
from (4), and complete the scalar frame. Twenty purported
nonmissing terminal clocks are absent from their frames.
The fourteen missing-terminal cases fail the own-coordinate
normalization by more than \(16\).

For missing \(c=b,\ C=a\) and nonmissing old terminal \(T=1\)
or \(C\), the quartic \(R_T(c)\) has four enclosed real
roots in each case. Use the same degree-twelve \(F_{\mathrm n}\)
projection and check the two source-calibrated coefficients of (3).
They separate in \(32,32,32,30\) early fibers for the four
ordered choices. These cuts leave both first two clocks fresh
and terminal either \(c\) or genuinely fresh.

## Both first clocks fresh: one shared four-row determinant

Use \(G,H\) from (6) and the shared projection
\[
 R=\operatorname{Res}_z(G,H)/[y^4(y-c)^4].
\]
For a third quadratic gate \(F\), the four cubic coefficient
rows \(H,zH,G,F\) have zero determinant at a common \(z\),
even if leading coefficients drop. No leading row coefficient
is divided out. For \(T=c\) take \(F=F_{\mathrm m}\) and divide
this determinant by \(y^4(y-c)^4\) to obtain \(W\).
For a genuinely fresh terminal label, write
\(B_4=(X-c)(X-C)(X-1)(X-y)\),
\(b_0=\mathcal M((X-z)B_4)\), \(b_1=\mathcal M(X(X-z)B_4)\).
Because all other live clocks are prescribed, \(T=b_1/b_0\)
and \(b_0\) is a nonzero cardinal numerator.
Writing \(R_T(X)=U_0(X)+TU_1(X)+T^2U_2(X)\), the third
quadratic is \(F=U_0(c)b_0^2+U_1(c)b_0b_1+U_2(c)b_1^2\).
Divide the same four-row determinant by \(y^2(y-c)^2\)
to obtain \(W\) in this case. All polynomial divisions are exact.

Project in \(c\) using \(\operatorname{Res}_y(R,W)\).
The coefficient of \(c^6\) in \(R\) has degree eight in
\(y\) and is divisible by \(A^2\), with quotient coprime
to \(A=y^2-(2C+2)y+2C\); the \(c^5\) coefficient is
divisible by \(A\). The leading \(y\)-coefficient has
\(c\)-degree four. As \(|c|\) grows there are four bounded
\(y\)-roots at distance \(O(|c|^{-1})\) from the two roots
of \(A\), four other bounded roots and at most two
escaping at \(O(|c|)\). The first rate follows by dividing
the local quadratic equation by the distance squared if
that distance were larger than order \(|c|^{-1}\); the
last follows by scaling \(y\) by \(c\).

For the missing terminal, the \(c^8,c^7\) coefficients of
\(W\) are divisible by \(A^2,A\), and its total degree
is at most 13. The three groups of roots contribute
\(O(c^6),O(c^8),O(c^{13})\) per root. The resultant degree
is at most \(4\cdot6+4\cdot6+4\cdot8+2\cdot13=106\).
For the fresh terminal, the three divided cofactors have
\(y\)-degree at most 7, \(c\)-degree at most 4, total
degree at most 9, and their \(c^4\)-coefficients are
divisible by \(A\). Pairing with the scalar quadratic gives
bounds \(O(c^9),O(c^{10}),O(c^{17})\) and degree at most
\(4\cdot9+4\cdot9+4\cdot10+2\cdot17=146\).

Both resultants have \((c-3C)^{30}\). At \(c=3C\), the
polynomials \(G,H\) coefficientwise have the factor
\(B=y^2-(3C+3)y+3C\), and \(R\) is a nonzero multiple of
\(B^5\). Near each simple root of \(B\), the Sylvester
determinant and the four coefficient rows give joint
vanishing orders at least five and three respectively.
The ten \(y\)-roots of \(R\) stay within \(O(|c-3C|)\)
of the two roots, so each \(W\)-evaluation contributes
order at least three.

The other guarded factors are as follows. Here
\(U=y^2-(3C+6)y/2+3C\); the monic local factors are those of
\(R(c_0,y)\) and the listed orders are their norm contributions.

| \(c_0\) | Missing terminal: factor and order | Fresh terminal: factor and order |
| --- | --- | --- |
| \(0\) | \(U^2\), 16 | \(U^2\), 8; \(y^2\), 2 |
| \(C\) | \((y+C-4)^2\), 3 | \((y+C-4)^2\), 3 |
| \(4-C\) | \((y-C)^3\), 6 | \((y-C)^3\), 6 |

For each entry, lift the monic factor and its coprime cofactor
modulo the required power of \(c-c_0\), correcting coefficients
by the inverse of the cofactor modulo the initial monic factor.
The multiplication norm of the remainder of \(W\) vanishes
to the listed order in the truncated ring. This is an exact
polynomial identity before terminal specialization. In the fresh
case the three divided cofactors times the monomials of the local
quotient span the possible remainders, and column elimination
using pivots of least valuation gives at most the local-degree
number of generators. Compute the norm on a generic combination
of those columns. The two coprime initial factors at zero lift
simultaneously so their orders add. Multiplicativity of padded
resultants gives the factors without an assumption on a specialized
global leading coefficient.

The forbidden \(c=0,3C,C\) are excluded by nonzero response or
distinctness. If \(c=4-C\), the old third tap from the second
row vanishes and \(d_b/h_b=2/3=d_a/h_a\); this forces the
adjusted old difference at \(a\) to vanish, contradicting the
missing-\(b\) hypothesis. Thus the saturated degrees are 51
and 97.

For the missing terminal, interpolate at 52 half-integer nodes
with the same sealed head sharpened to radius \(2^{-1400}\).
The full real-line cover and original three equations leave
22 and 14 \((c,y,z)\)-intervals. Recover \(z\) from a
separated leading coefficient of \(H,F_{\mathrm m}\), or \(G\).
Every terminal own-coordinate residual is separated by more
than \(2^{-22}\). For the fresh terminal, interpolate at
98 half-integers with verified radius \(2^{-1500}\). The cover
and the three original equations leave 46 and 36 intervals.
Their terminal two-entry residuals remain nonzero after
substituting \(T=b_1/b_0\) and clearing \(b_0^2\).
All 82 magnitudes are bounded below by \(2^{-8}\).
No tapped matrix reconstruction or third-row enumeration is
needed in either exit.

## Reproduction and scope

Run [the complete Python replay](sdirk16-weak-mean-nonproportional-replay.py)
with assertions enabled and SymPy installed. The sibling scripts
share the existing sealed [three-port provider](sdirk16-triple-port.py);
no root packet, moment file, or coefficient data is duplicated.
The final interval counts, not root-existence claims, are:

| Check | Exact replay count |
| --- | ---: |
| Missing clock third, fourth-row rejection | 24 |
| Zero-response checks at zero/nonzero missing clock | 24 / 66 |
| First live zero / first live one | 8 / 14 |
| Fixed missing old second: absent terminal / own-coordinate rejection | 20 / 14 |
| Missing old third, second live old | 10 |
| Missing old third, terminal nonmissing old | 32 / 32 / 32 / 30 |
| Both first clocks fresh, terminal missing: \(c,y,z\) covers | (24,24,22) / (16,16,14) |
| Both first clocks fresh, terminal fresh: \(c,y,z\) covers | (51,51,46) / (41,41,36) |

These cases exhaust this sparse nonproportional singleton chart.
They do not close the distinct proportional chart outside its
proved placements, the other one-mean regimes, or widths and
chronologies outside the stated design. The unrestricted real
strict SDIRK10 interval remains 15–17. These are written
arguments and exact arithmetic replays, not new Lean theorems.
