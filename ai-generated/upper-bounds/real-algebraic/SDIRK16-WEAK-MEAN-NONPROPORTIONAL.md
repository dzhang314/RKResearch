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

## Exactly one missing old defect: literal second-old zero

**Result.** Keep the real ordinary-order-ten width-sixteen causal six-group three-port chart, with its sealed protected seven-row head, actual feed and redirects, weighted adjoint, old-before-fresh primitive, three distinct old labels, and six distinct live groups off the protected hull with nonzero pooled masses and fresh shares. Suppose \(M\mathbf g=0\) and the literal old values satisfy \(g_2=0,\ g_3\ne0\). This chart is impossible. The converse one-missing orientation \(g_2\ne0,\ g_3=0\) is handled by the separate anchored and terminal arguments below. There is no new unrestricted stage bound.

### The one-label transport without a sparse source

Write \(\mathbf h=L\mathbf g\). The earlier decoder-free theorem already excludes \(M\mathbf h=0\) together with \(M\mathbf g=0\) in this causal chart. The two vectors \(\mathbf g,X\mathbf g\) are independent in the mean kernel through length four, since their two nonzero old clock coordinates have distinct labels. The usual paid zero-model space \(W_4\) has dimension four and old projection rank three. The first four marked moments of \(M\mathbf h\) vanish; since pooled weights are nonzero, this nonzero mean has at least five support sites and its first two clock marks form three independent vectors with it. In particular \(M\mathbf h,XM\mathbf h\) form a basis of \(MW_4\), and
\(W_4=\langle\mathbf g,X\mathbf g,\mathbf h,X\mathbf h\rangle\).
This also forces \(M\mathbf d=\alpha M\mathbf h\): if it had a nonzero \(XM\mathbf h\) coefficient, marking \(\mathbf d\) would place \(X^2M\mathbf h\) in that two-dimensional mean space.

Put \(c=a\), the missing label. Old rank three gives \(h_c\ne0\), and \(c=2\pm\sqrt2\) by the literal second old \(g\) value. Set \(\kappa=M\mathbf h/h_c\). Clearing any cubic old values by the length-three vectors \(\mathbf g,X\mathbf g,\mathbf h\) gives the old-null means \(F(K)=EK-\kappa K(c)\); the old-null zero-model line is \((X-c)\kappa\). In particular \(1-\kappa_c\ne0\): equality of the mean row and literal old read at \(c\) on \(W_4\) would extend to the five clock powers, contrary to the nonzero corresponding fresh share. With \(S\) the actual normalized fresh reverse block, one primitive gives the same paid comparison as (2) of the sparse nonproportional proof,
\[
 S F(K)-F(JK)\in \mathbb R (X-c)\kappa,\qquad \deg K\le3 .
\]
This argument uses no claim that the old quadratic defect is supported just at \(1\), and does not substitute the sparse length-two source for the actual one.

Let \(y,z\) be the first two live clocks and \(\mu_x(K)=JK(x)-K(x)\). The early-label exclusion from this same comparator applies: \(c\) cannot be first or second, nor third for \(c>0\) by the pure cubic compatibility and real third-label quadrature cover in the nonproportional proof, before it uses an old-site completion. Also \(\kappa_y\ne0\). Eliminating the line parameter from the two actual first rows gives the same (3),
\[
 \mu_z=
 \frac{\kappa_z(z-c)}{\kappa_y(y-c)}\mu_y
 -\frac{\kappa_z(z-y)}{y-c}\mu_c
 +s_0(\operatorname{ev}_y-\kappa_y\operatorname{ev}_c).
\]
The first four moments of \(\kappa\) give \(D_x\kappa_x=\pi(x)\), affine, where \(D_x=\mathcal M(B_6/(X-x))=q_xB'_6(x)\). Scalar precision through degree six is unchanged.

### Degenerate first/second rows

If \(y=0\), write \(\mu_z=u\mu_c+v\operatorname{ev}_c+w\operatorname{ev}_0\). On \(X,X^2\) the determinant of the first two rows is \(c^4/6\), and the equation on \(X^3\) gives \(z^2-(c+4)z+2c=0\) after excluding \(z=0,c\). Then \(\kappa_z=cu/z\) and \(w\kappa_y=-v+u(z-c)/z\). Reducing these expressions on the quadratic gives
\[
 \kappa_z=((c-2)z-2c)/c^2,\qquad
 \kappa_y=-2((c+1)z-2c)/(c^2-2c+(4-c)z).
\]
The two strict real terminal gates of the existing singleton proof reject all twelve \((c,z,T)\) checks, with unit denominators as checked.

If \(y\ne0\) but \(\kappa_z=0\), then \(\mu_z\) is in the span of \(\operatorname{ev}_y,\operatorname{ev}_c\). In particular \(z\ne0\) and \(\mu_z\) vanishes on \(Q_0=(X-y)(X-c)\) and \(XQ_0\). Writing \(Q_0=X^2-uX+v\), subtraction gives \(v=(2uz-z^2)/6\), and the remaining equation gives \(u=z(z-5)/(z-4)\), with \(z=4\) impossible. The equation \(Q_0(c)=0\) becomes
\[
 z^2(z-6)-6cz(z-5)+6c^2(z-4)=0 .
\]
At the actual second clock both the terminal model's correction terms vanish, so \(R_T(z)=0\). The three real cubic root boxes for each \(c\) and all terminal choices give eighteen strict cuts. The exact interval replay carries out these two tests with the same sealed moments, not a new old-source computation.

### Regular pair projection and terminal-specific completion

For \(y\ne0,\ \kappa_z\ne0\), reuse the pure cubic \(P_5\) and the two quadratic terminal rows of the existing fixed-missing proof: they use just (3) and the terminal mean, not the later sparse-source recovery of the other old label. For \(T=c\) the terminal row is \(F_{\rm m}\); otherwise \(R_T(c)=0\) gives the other two possible \(T\)'s and the terminal row is \(F_{\rm n}\) formed with \(R_T/(X-c)\). The provider's exact padded projection and degree-twelve saturated cover give 34 first-clock intervals and 34 retained second-clock boxes. Its usual Cramer formulas recover both \(\kappa_y,\kappa_z\) with the checked denominators; no model \(Q=(X-c)(X-C)\) is imposed.

If \(T\ne c\), the five clocks \(y,z,c,1,T\) are separated in these twenty boxes. The sixth is \(\mathcal M(X B_5)/\mathcal M(B_5)\), since the actual hull integrates to zero. Thus the actual third can be either of the two outside entries besides \(y,z,T\); \(c\) is excluded by the pure early-label result. No assignment of the remaining literal old clock is needed.

If \(T=c\), the four known clocks are \(y,z,1,c\), and write the live hull as their monic hull times \(X^2+u_1X+u_0\). Use the exact scalar hull moment and the actual distinguished terminal own equation
\[
 \mathcal M(B_6)=0,\qquad (D_c-\pi(c))R_c(c)-B'_6(c)=0 .
\]
Both are linear in \(u_0,u_1\): \(D_x\) and \(B_6'(c)\) are linear in the unknown quadratic, and \(\pi\) is interpolated from \(\kappa_yD_y,\kappa_zD_z\). The two-by-two pivots separate for all fourteen boxes; both real roots of the resulting monic quadratic are enclosed with positive discriminant and all site differences separated. Here the actual third is 1 or either of those two roots.

In each case take \(K=(X-c)(X-y)(X-z)\). Its first two actual means are zero, leaving no free strict tap in the third comparison. With the reconstructed \(\pi\) and \(\kappa_u=\pi(u)/D_u\), each candidate third \(u\) must satisfy
\[
 (y-c)\kappa_y\mu_u(K)-(u-c)\kappa_u\mu_y(K)
       +\kappa_y\kappa_u(u-y)\mu_c(K)=0 .
\]
The exact checks reject all forty and forty-two respective chronological choices. The grounded margins for the four cut classes are greater than \(2^5,2^{-2},2^{-7},2^{-26}\), respectively. This uses no forward or reverse row rearrangement and no assumption that a box of a necessary condition is physically realizable.

After the one-label transport, the proof uses only the fixed numerical identity \(c^2-4c+2=0\), its resulting positivity, and the literal live clock \(1\); it also applies if the unique missing label is the literal third old clock with that numerical identity. Variable \(c=b\) is not covered by that numerical argument; the following section covers its anchored placements. The replay reuses the existing fixed-missing provider's sealed moment and quadratic-resultant code; its own checks differ only in the zero-first, zero-second-mean and hull-completion steps above.

Run [the exactly-one-missing old-second replay](sdirk16-weak-mean-one-missing-old-second.py) with assertions enabled. Existing replay entry points are unchanged.

## Exactly one missing old defect: anchored literal third-old zero

**Scope.** Retain the real ordinary-order-ten width-sixteen fixed-head causal six-group chart, with the exact protected head, feed, redirects and weighted adjoint, distinct old labels and live groups, and nonzero pooled masses and fresh shares. Here \(M\mathbf g=0,\ g_2\ne0,\ g_3=0\). Let \(c=b\) be the unique missing old label. This supplement excludes the following anchors in that chart, not a general \(c=b\) configuration.

| Anchor | Exact finite checks |
|---|---|
| Missing \(c\) actually third | four existing calibrated early boxes and 12 actual fourth checks |
| Literal \(c=0\) | five terminal-own cuts at \(T=c\); four absent-terminal cuts otherwise |
| First live \(y=0\) | seven terminal-own cuts at \(T=c\); ten absent-terminal cuts otherwise |
| Literal terminal \(T=1\) | four exact old root boxes, 32 regular early lifts and 64 actual third cuts; 8/12 zero-first/zero-second-mean cuts |
| First live \(y=1\) | 9 zero-second-mean cuts; full old degrees 34/62 with regular residue fields \(2,7,13\) and \(1,1,4,7,33\) |

These anchors may overlap. They leave nonzero \(c\) in slots 4–6, \(y\notin\{0,1\}\), and \(T\ne1\). The numerical \(c^2-4c+2=0\) subcase is already covered by the fixed-missing-clock proof. The remaining cases are narrowed by the source and second-response results below.

### The actual old-source recovery

Use the one-label transport of the preceding single-missing proof. The paid dimension and support argument applies unchanged when \(c\) is the third old rather than the second: \(M L\mathbf g=0\) is already excluded, and otherwise \(W_4=\langle\mathbf g,X\mathbf g,\mathbf h,X\mathbf h\rangle,\ M\mathbf d=\alpha M\mathbf h\), \(\mathbf h=L\mathbf g\). Clearing cubic models gives \(F(K)=EK-\kappa K(c)\), old-null line \((X-c)\kappa\), and its paid primitive comparison. Here \(D_x\kappa_x=\pi(x)\) is affine. The same actual first-two comparison (3), pure cubic \(P_5\), terminal rows and fixed-\((c,T)\) degree-twelve projection apply.

Let \(P_g\) interpolate the three literal old \(g\)-values. The physical length-two source \(P_g(X)-\mathbf g\) is old-null. The defect of its primitive from the model \(JP_g\) is \(p_1\mathbf g+p_2\mathbf d-\mathbf h\), where \(p_i=[X^i]P_g\). On this three-vector space the mean is the old value at \(c\) times \(\kappa\); this old residual is \(-JP_g(c)\). Therefore \(S EP_g-EJP_g=-\kappa JP_g(c)\). In particular if \(U(K)=\mu_y K-\kappa_y JK(c)\), then \(U(P_g)=0\).

Write
\[
 P_g(X)=\frac{X-c}{2(1-c)}+A(X-c)(X-1).
\]
Set \(u=U(X-c), v=U((X-c)(X-1))\). Since the literal old second defect is \(P_g(a)=2a-1-a^2/2\) and \(a\ne1\), substitution gives
\[
 a=\frac{(2-3c)v-cu}{(1-c)v-u}. \tag{1}
\]
Every replay using (1) checks its actual divisor. In particular this is not the sparse identification of a second source root with the other old label.

### Degree-six hull completions and actual later reads

Scalar quadrature supplies the sixth live clock from a hull on five distinct prescribed clocks, \(u_6=\mathcal M(XB_5)/\mathcal M(B_5)\); the known cardinal guard is checked in the lift. If \(T=c\) and only four distinct clocks are known, the scalar hull moment and the true terminal own read
\[
 (D_c-\pi(c))R_c(c)-B'_6(c)=0
\]
are linear in the two coefficients of the missing monic quadratic. The frame is reconstructed only when the two-by-two pivot is separated. For an actual next outside clock \(w\), take the cubic vanishing at \(y,z,c\); its earlier means are zero, including the actual third \(c\) when \(w\) is fourth. The difference with the first primitive row gives the genuine test
\[
 (y-c)\kappa_y\mu_w(K)-(w-c)\kappa_w\mu_y(K)
       +\kappa_y\kappa_w(w-y)\mu_c(K)=0,\qquad K=(X-y)(X-z)(X-c).
 \tag{2}
\]
No intervening tap is dropped on a nonzero input.

**Missing third.** The pure third-label projection, before any sparse old-site completion, has the four certified early boxes from the nonproportional proof. They give \(c,y,z,\kappa_y,\kappa_z\). Equation (1) gives \(a\), completing the sixth clock with known \(y,z,c,1,a\). Test (2) on each of the three actual fourth choices.

**Terminal one.** The four roots of \(R_1(c)=0\) are complete, separated from 0 and 1. With this terminal fixed, reuse the pure fixed-\((c,T)\) degree-twelve projection, as well as the zero-first and zero-second-mean checks. The old-source recovery replaces the sparse recovery in all 32 regular lifts. The sixth clock is forced from \(y,z,c,1,a\). Since third \(c\) is already covered, the two possible third outside clocks are \(a\) and the completed sixth; both fail (2) in every frame. The inherited projection and case counts do not treat any root box as a physical existence certificate.

### The two zero anchors

**Literal \(c=0\).** Pure cubic quadrature excludes this distinguished clock in the first four slots; in particular \(y,z\ne0\). Test (3) on \(X,X^2,X^3\) and then on \(1\). This gives
\[
 y=\frac{z(z-4)}{z-2},\quad
 \kappa_y=-\frac{2z}{(z-3)(z-2)^2},\quad
 \kappa_z=-\frac{2(z-6)}{(z-4)^2(z-3)}.
\]
The distinctness and nonzero-mean guards exclude \(z=0,2,4\); at \(z=3\) the constant-row recovery would have zero coefficient and nonzero right side \(4/(z-4)^2\), so this value is also impossible. Equation (1) simplifies to
\[
 a=\frac{2z^4-25z^3+92z^2-96z+24}{(z^2-8z+4)(z^2-6z+6)} .
\]
With \(Y=z(z-4), L=z-2\), the terminal equation for \(T=0\) is the cleared equation
\[
 (z-6)(z-3)\,R_0^{[4]}(Y,L)
 -z(z-4)^3(z-2)(z-3)R_0(z)+4z(z-2)(z-6)R_0(0)=0 .
\]
Here \(P^{[d]}\) denotes the homogeneous evaluation at pad \(d\). For \(T\ne0\) require \(R_T(0)=0\), write \(H=R_T/X\), and use
\((z-6)H^{[3]}(Y,L)-z(z-4)^2(z-2)H(z)=0\).
The displayed degrees are bounded by nine and six: in each case the two highest-degree terms cancel. The exact real cover and old recovery produce the five own-coordinate and four absent-terminal cuts in the ledger.

**Literal \(y=0\), nonzero \(c\).** The same zero-first recovery now gives \(c=Y/L\) with \(Y=z(z-4), L=z-2\),
\[
 \kappa_y=-\frac{(z-3)(z-2)^2}{2z},\quad
 \kappa_z=\frac{(z-6)(z-2)^2}{z(z-4)^2},\quad
 a=\frac{(z-2)(3z^5-47z^4+268z^3-650z^2+588z-168)}
 {(z^2-6z+6)(z^4-13z^3+58z^2-96z+56)} .
\]
Again \(z=0,2,3,4\) is forbidden by distinctness, the structural quadratic, or \(\kappa_y\ne0\). For \(T=c\), put \(R^\ast=L^2R_{Y/L}\), coefficientwise. The normalized terminal equation is
\[
 L[z(z-4)^3(z-3)R^\ast(z)-4z(z-6)R^\ast(0)]
 -(z-6)(z-3)(R^\ast)^{[4]}(Y,L)=0 ,
\]
of degree at most 13 by its leading cancellation. For \(T\ne c\) use the two \(T\)-quadratics
\[
 R_T^{[4]}(Y,L)=0,\qquad 4(z-6)R_T(0)-(z-4)^3(z-3)R_T(z)=0 .
\]
Their padded resultant has degree at most 28. Indeed as \(z\) grows, \(c=Y/L=z+O(1)\) and both \(T\)-roots of the first equation stay bounded by its leading quartic-clock coefficient. On those roots the coefficients of \(R_T/(X-c)\) are \(O(1/z)\) by \(R_T(c)=0\), so \(R_T(z)=(z-c)(R_T/(X-c))(z)=O(z^2)\). The product bound is \(2\cdot8+2\cdot6=28\). At each of \(z=0,4\) the two quadratic rows are proportional to the same \(R_T(0)\); the padded matrix has corank at least two, giving exact factors \(z^2(z-4)^2\). Their actual zeros are forbidden, and only this exact factor is removed. The real degree-24 cover yields ten nonmatching terminals; the degree-13 missing-terminal cover yields seven strict terminal-own cuts.

### Literal first \(y=1\)

For \(\kappa_z=0\), \(\mu_z\) lies in \(\langle\operatorname{ev}_1,\operatorname{ev}_c\rangle\). Its values on \((X-1)(X-c),X(X-1)(X-c)\) give
\(z^3-12z^2+36z-24=0\) and \(c=(z^2-6z+4)/(z-4)\), with the nonzero guards already paid by the same two equations. The terminal model must vanish at \(z\), whether \(T=c\) or \(R_T(c)=0\); the three real \(z\)-boxes against these terminal choices give nine cuts.

Otherwise use the regular pure polynomials \(P_5,F_{\rm m},F_{\rm n}\) at \(y=1\). For \(T=c\), the padded \(z\)-resultant has old degree bounded by 34: the top \(c^3\) coefficient of \(P_5\) is \((z^2-4z+1)(z^2-4z+6)\), and the top \(c^6\) coefficient of \(F_{\rm m}\), after inserting \(R_c\), is a nonzero multiple of \(z^2-4z+1\). Both quadratic roots approach these simple roots at rate \(O(1/c)\). The two evaluations are therefore \(O(c^2)\), giving \(5\cdot6+2\cdot2=34\). At \(c=0\), the first two coefficients of the formal remainder on division by \(F_{\rm m}\) vanish with generic quartic model coefficients, checked before inserting \(R_c\). In the same normalization \(F_{\rm m}(1,0,z)=r_0(z^2-5z+2)\), and the actual \(R_0(0)\) is nonzero. This earns \(c^4\); the already audited \((y-c)^8\) factor gives \((c-1)^8\).

For \(T\ne c\), first take the padded \(z\)-resultant, then the padded \(T\)-resultant with \(R_T(c)\). At \(c\)-infinity the two \(T\)-roots remain bounded and all four coefficients of \(R_T/(X-c)\) are \(O(1/c)\), using \(R_T(c)=0\). Thus the \(z\)-quadratic \(F_{\rm n}\) has coefficients \(O(c)\) there. The inner products are \(O(c^{2\cdot3+5})\); the outer leading factor has degree \(4\cdot10\). This proves cap 62. The universal \((y-c)^8\) inner factor appears to power 16 in the outer determinant by homogeneity of the two-quadratic-first operand.

The norms attain the two caps with respective sealed residues \(361,143\). The first Cramer comparator \(p_0(1,c,z)\) has old degree two. Remove only the exact forbidden factors above. The regular residue fields have degrees \(2,7,13\) or \(1,1,4,7,33\). All required leading coefficients are units. In the first case the \(z\)-gcd is linear. In the second case the known monic \(P_5(z)\) and \(R_T(c)\) give a ten-dimensional product quotient, and the ideal of \(F_{\rm n}\) has rank nine. Normalizing the annihilator at the constant monomial recovers the single **common** \((z,T)\) residue, not two potentially incompatible separate projections. Both Cramer scales and the source recovery divisor in (1) are units on all eight fields. If \(T=c\), the scalar/terminal-own two-row system gives the unknown monic quadratic, with no real-root assumption: (2) at \(a\) separates and the normalized numerator of (2) has gcd one with that quadratic for either possible other actual third. If \(T\ne c\), the scalar completion gives both third outside candidates and each cut separates.

Run [the anchored old-third replay](sdirk16-weak-mean-one-missing-old-third-anchored.py) with assertions enabled. The fixed-old-second projector supplies its optional physical completion and enclosure depth; its default invocation and outputs are unchanged. These exact arithmetic tests do not close the residual generic slots or change the unrestricted real stage interval.

## Single missing third old defect: source pivot and paid chronological reductions

Keep the guarded fixed-head chart and \(c=b\) as in the preceding section. Here \(c,y\ne0,\ y\ne1\), and \(c,y,z\) are distinct. The actual source pivot is nonzero away from the already excluded numerical \(c^2-4c+2=0\) case. The second mean \(\kappa_z\), actual second strict tap and paid third constant cannot vanish in the stated residual scope. For the remaining early frames the actual third clock outside \(c,y,z\) has a nonzero quadratic gate, and when \(c\) is actually fourth, the third clock is determined by two homogeneous affine rows. The latter are necessary reductions only; they do not exclude the remaining regular arrangements.

### The source recovery divisor cannot vanish

Use \(J K(X)=\int_0^X K(t)\,dt\), \(\mu_x(K)=JK(x)-K(x)\), and \(k=\kappa_y\). Let \(U(K)=\mu_y(K)-kJK(c)\), \(u=U(X-c)\), \(v=U((X-c)(X-1))\). A rank drop \(u=v=0\) gives
\[
3v+(3-c)u=(y-c)[y^2-(c+3)y+c]=0.
\]
Thus \(c=y(y-3)/(y-1)\) and \(k=(y-4)(y-1)^2/[y(y-3)^2]\). The physical guards make \(y, y-1,y-3,y-4\) nonzero. Put \(Q=(X-y)(X-c)\), \(m=\mu_c(Q)=y^4(y-3)^2/[3(y-1)^3]\), \(L(c)=1,L(y)=k\) with \(L\) affine. Since \(Q\) belongs to the span of the two source polynomials, \(\mu_y(Q)=k\mu_c(Q)\). The actual second comparison (3) on \(Q\) then gives \(\kappa_z=\mu_z(Q)/m\) without any nonzero-second assumption.

Take \(K=XQ+3m L/4\), whose actual first mean is zero as well. Substituting the displayed \(c,k\) gives the exact identities
\[
\frac{(X-c)\mu_y(K)/k-(X-y)\mu_c(K)}{(y-c)m}
    =\frac{6X+y+c-6}{8},\qquad
\mu_X(K)-\frac{6X+y+c-6}{8}\mu_X(Q)=-\frac34(X-y)(X-c).
\]
These follow by expanding the affine polynomial on the left of the first identity, then using \(y^2-(c+3)y+c=0\) and the displayed \(m\) in the second. In particular, after the quartic and cubic terms cancel the residual has the two specified roots and quadratic coefficient \(-3/4\). At \(X=z\), the strict tap in (3) is zero on this input and its other terms force the residual to vanish. Distinctness contradicts this. This proves \(u,v\) cannot vanish together.

The anchored actual old-source equation \(U(P_g)=0\) implies \(v=0\Rightarrow u=0\). Therefore \(v\ne0\). With \(L_*=(1-c)v-u\), \(N_*=(2-3c)v-cu\), that same equation and the physical old \(g_a\) give \(a L_*=N_*\). If \(L_*=0\), then \(N_*=(c^2-4c+2)v\), so this is precisely the previously excluded numerical missing-clock case. Thus the Cramer recovery \(a=N_*/L_*\) is valid throughout the residual scope.

### Zero response at the actual second clock

If \(\kappa_z=0\), (3) makes \(\mu_z\) a multiple of \(\operatorname{ev}_y-k\operatorname{ev}_c\). It vanishes on \((X-y)(X-c)\) and its first mark. As \(yc\ne0\), \(z=0\) is impossible. If \(U_2=y+c,\ V_2=yc\), the two equalities give
\[
V_2=\frac{2U_2z-z^2}{6},\qquad U_2(z-4)=z(z-5).
\]
The second identity excludes \(z=4\). Thus \(y,c\) are the two distinct roots of the quadratic
\[
Q_z(X)=6(z-4)X^2-6z(z-5)X+z^2(z-6).
\]
Its discriminant is \(12z^2[(z-5)^2+2]\). The coefficients of \(\operatorname{ev}_y,\operatorname{ev}_c\) in \(\mu_z\) are determined on \(1,X\); their ratio gives
\[
k=-\frac{y(z-1)-(z^2/2-z)}{z^2/2-z-c(z-1)}.
\]
The divisor is the \(\operatorname{ev}_y\) coefficient times \(y-c\); the coefficient is the actual strict tap and cannot vanish since \(\mu_z\ne0\).

For either terminal \(T\), the true unit mean vanishes at \(z\) where both corrections vanish, so \(R_T(z)=0\). If \(T=c\) project by the padded \(X\)-resultant of \(Q_z(X)\) and \(R_X(z)\), where \(R_X(z)\) is quadratic in the terminal parameter \(X\). If \(T\ne c\) also \(R_T(c)=0\). Put
\[
D_T(X;z)=\frac{R_T(X)-R_T(z)}{X-z},\quad
H(z,T)=\operatorname{Res}_{X,[2,3]}(Q_z,D_T),\quad
N(z)=\operatorname{Res}_{T,[2,4]}(R_T(z),H(z,T)).
\]
Because \(z\ne c\), the divided terminal row keeps all physical roots. Both determinants are padded with the displayed degrees, so specialization cannot delete any actual common finite root even when leading coefficients drop.

The first old projection has degree at most **14**: the two \(Q_z\)-roots are \(O(z)\) at infinity, each \(R_X(z)\) at a root is \(O(z^6)\), and the leading \(Q_z\) contributes its square, of degree two. In the second, \([T^2X^4]R_T(X)\ne0\) by the sealed-model test. The two roots in \(T\) of \(R_T(z)\) stay bounded at infinity; on these roots \([X^4]R_T(X)=O(z^{-1})\). Both \(Q_z\)-roots divided by \(z\) tend to \((1\pm1/\sqrt3)/2\), neither one. Thus each \(D_T\) evaluation is \(O(z^2)\), including its true \(X-z\) divisor, giving \(H=O(z^7)\) there. The two evaluations and the fourth power of \([T^2]R_T(z)\) give the bound **30**. These arguments apply with multiplicities over the complex field, and hence bound the polynomial degrees. The code evaluates the inner norm via exact pseudo-reduction by the nonzero sampled \(6(z-4)\), avoiding any division in the determinant's physical retention argument.

The exact old projections attain degrees 14 and 30. Their outward real covers have 14 boxes each. Both possible labelings of the two \(Q_z\) roots are tested, including both roots of the terminal quadratic in the nonmatching case. All participating leading coefficients and distinctness guards separate in their actual lifts. The 14 own-terminal and 14 nonmatching candidate triples are lifted by \(a=N_*/L_*\) and scalar completion on the five distinct clocks \(y,z,c,1,a\). For \(T=c\) reject the true own equation \((D_c-\pi(c))R_c(c)-B'_6(c)=0\). For \(T\ne c\) reject \(T\) from every one of the six reconstructed clock positions. These are the same anchored completion checks, with strict floors \(2^{-3}\) and \(2^{-6}\). Run the same [anchored replay](sdirk16-weak-mean-one-missing-old-third-anchored.py) with `--zero-second-response`. Its default is unchanged.

### Nonzero quadratic for the actual third clock

By the paid transport (2) its true row, after subtracting the unit diagonal, is \([(S-I)F(K)]_x=\mu_x(K)-\kappa_x h_K(x)\); the first row fixes the observer used below.

Define \(Q=(X-c)(X-y)(X-z)\) and the unique quadratic-or-lower \(P\) with \(P(c)=1,\ P(y)=\kappa_y,\ P(z)=\kappa_z\). The two inputs \(Q,P\) are a basis of the cubic model kernel of the first two genuine means; the kernel dimension is two because evaluation at \(y,z,c\) is independent. For each \(K\) the first row fixes the affine observer
\[
h_K(X)=\mu_c(K)+(X-c)\frac{\mu_y(K)/\kappa_y-\mu_c(K)}{y-c}.
\]
Set \(h_0=h_Q,\ h_1=h_P\). At \(y,z\), \((S-I)F(Q)\) and \((S-I)F(P)\) vanish by chronology. At \(c\) use \(h_K(c)=\mu_c(K)\). Thus the following are exact polynomial divisions:
\[
\mu Q-h_0P=QC,\qquad \mu P-h_1P=QB,\qquad
C=X/4+\nu,\quad B\text{ constant}.
\]
Writing \(\sigma=c+y+z\), \(p_2=[X^2]P\), and \(\alpha_i=[X]h_i\), the coefficients are \(\nu=-1-\sigma/12-p_2\alpha_0\) and \(B=p_2(1/3-\alpha_1)\).
At the actual third row the first two inputs vanish, hence
\[
 C(w)+I h_0(w)=B+I h_1(w)=0,\quad
 I=(P(w)-\kappa_w)/Q(w).
\]
Since \(Q(w)\ne0\), this gives \(W=C h_1-B h_0=0\) at \(w\), including any zero row without a division by \(h_0(w),h_1(w)\).

To see \(W\not\equiv0\), first \(h_0\ne0\): otherwise \(JQ\) has distinct double roots \(y,c\) and root \(0\), impossible for its degree four. If \(W\equiv0\), then \(\mu Q\,h_1=\mu P\,h_0\). As \(\mu Q\) has degree four, \(\mu P\) is nonzero of degree at most three, and \(h_0,h_1\) are affine, this forces \(h_1\) a nonzero constant, \(h_0\) of degree one, and \(P\) of degree two. Write \(\mu Q=L\mu P\) with nonconstant affine \(L\). The characteristic-zero factorial functional \(\Phi(X^j)=j!\) satisfies
\[
\Phi(\mu K)=0,\quad \Phi(X\mu K)=\Phi(K),\quad
\Phi(X^2\mu K)=2\Phi(XK)+2\Phi(K).
\]
Apply the first two identities to \(\mu Q=L\mu P\) to get \(\Phi(P)=0\). Constancy of \(h_1\) also gives \(JP-(1+h_1)P=BQ\) where \(B=p_2/3\ne0\). Applying \(\Phi\) gives \(\Phi(Q)=0\). Now apply \(\Phi(X\,\cdot)\) to \(\mu Q=L\mu P\), obtaining \(\Phi(XP)=0\). The two factorial moments force \(P\) proportional to \(V=X^2-4X+2\). The relation for \(JP\) and the affine divisibility of \(\mu Q\) would force \(\mu(JV)\) to be an affine multiple of \(\mu V\). But \(\mu(JV)(0)=0,\ \mu V(0)=-2\); the constant multiplier is zero. Leading coefficients force the multiplier \(X/4\), and the \(X^3\)-coefficients disagree, respectively \(-1,-3/4\). This proves the nonidentity without sampling or the sealed moments.

### Actual missing label fourth: a homogeneous rational third clock

In the same physical chart, assume \(c\) is the **actual fourth** live clock. At the actual third \(w\) the cubic \(P-IQ\) has zero means at all preceding live sites, including \(w\). Its fourth comparison at \(c\) gives \((1-\kappa_c)(\mu_c(P)-I\mu_c(Q))=0\). Because the physical old-label share pays \(1-\kappa_c\ne0\), write \(m_i=h_i(c)\), so \(m_0 I=m_1\).

If \(m_0=0\), then \(m_1=0\). In this case \(\mu_c\) annihilates the entire two-dimensional cubic kernel \(\langle Q,P\rangle\). Consequently it factors through the two genuine evaluations \(F(K)_y,F(K)_z\). Equivalently, \(J_c\) has a cubic-exact quadrature on \(y,z,c\) with \(\kappa_y W_y+\kappa_z W_z+W_c=1\). These are exactly the old pure missing-third calibrations (not their chronology), together with the same actual first-two equation. The audited anchored early provider covers them by its four boxes. Recover the literal old \(a\) by the same old-source equation and complete the sixth clock. At the actual third \(w\in\{1,a,\text{sixth completed label}\}\), the input \(Q\) kills the first two genuine means, so the actual comparison is the same as the 12 anchored cuts, which also covered those same next-outside choices when \(c\) was third. That calculation only used the extra fact \(F(Q)_c=0\) for that chronology. Thus the true fourth orientation has no \(m_0=0\) branch, with no new arithmetic.

In the remaining case \(m_0\ne0\), the actual third is on the two homogeneous affine rows
\[
 m_0 C(w)+m_1h_0(w)=0,\qquad m_0 B+m_1h_1(w)=0.
\]
They cannot both be zero polynomials: eliminating \(m_1\) would force \(W\equiv0\). If they have a common finite root then at least one has a nonzero slope, so the actual third clock is a single rational function in the early-frame scalars. In coordinates \(w-c\), the slope/intercept rows are
\[
(m_0/4+m_1\alpha_0,\ m_0(C(c)+m_1)),\qquad
(m_1\alpha_1,\ m_0B+m_1^2).
\]
Their two-by-two determinant is a necessary scalar equation involving only \(c,y,z,\kappa_y,\kappa_z\), with no unknown third tap and no clock-root choice. Here \(T\ne c\) automatically. The terminal model consequently gives \(R_T(c)=0\), and, on off-terminal clocks other than \(c\), the quotient \(R_T(X)/(X-c)\) is a **nonzero** common multiple of their \(\kappa_x\): its correction coefficient cannot vanish since otherwise the degree-four nonzero \(R_T\) would vanish at all five off-terminal sites. This allows a further comparison on the uniquely recovered third clock without dividing by its response. In the particular physical chronology \(y,z,w\notin\{1,a,c\}\) and \(T\ne1\), the last two clocks are exactly \(1,a\) and the terminal is \(T=a\); plug this literal \(T\) into the same shared equations.

### The actual second strict tap is nonzero

Let \(\mu K=JK-K\) and \(\Phi(X^j)=j!\) on all real polynomials. The map \(\mu:\mathcal P_3\to\mathcal P_4\) increases degree by one on nonzero polynomials and \(\Phi(\mu X^j)=0\). It follows by dimension that its image is precisely \(\ker(\Phi|_{\mathcal P_4})\). The paid actual second equation at \(s_0=0\) reads
\[
\mu_z=A\mu_y+B\mu_c,\qquad
A=\frac{\kappa_z(z-c)}{\kappa_y(y-c)},\quad
B=-\frac{\kappa_z(z-y)}{y-c}.
\]
Thus \(\operatorname{ev}_z-A\operatorname{ev}_y-B\operatorname{ev}_c\) on \(\mathcal P_4\) is a multiple \(\lambda\Phi\). This functional is nonzero by independence of the three distinct evaluations already on quadratics, so \(\lambda\ne0\). In particular the three sites with weights
\[
 W_y=-A/\lambda,\quad W_z=1/\lambda,\quad W_c=-B/\lambda
\]
integrate \(\Phi\) exactly through degree four. If \(\ell_x\) is their quadratic Lagrange polynomial, \(W_x=\Phi(\ell_x^2)>0\), by the exact representation \(\Phi(f)=\int_0^\infty e^{-u}f(u)\,du\). Equivalently one can use the positive definite factorial moment matrix of size three, with leading minors \(1,1,4\). No physical weight positivity is asserted. For \(Q=(X-c)(X-y)(X-z)\) put \(d_x=W_xQ'(x)=\Phi(Q/(X-x))\); each is nonzero. From the displayed actual ratios and the literal differences in \(Q'\),
\[
  d_c/d_z=\kappa_z,\qquad d_y/d_z=\kappa_z/\kappa_y,
  \qquad \kappa_y=d_c/d_y .
\]

Here the exact source is the quadratic \(P_g\) interpolating the three **actual** old \(g\)-values:
\[
 P_g(X)=\frac{X-c}{2(1-c)}+\alpha(X-c)(X-1).
\]
The literal input \(P_g(X)-\mathbf g\) is old-null of length two. Its grouped mean is \(EP_g\); its actual primitive minus the model literal \(JP_g(X)\) is \(p_1\mathbf g+p_2\mathbf d-\mathbf h\), where \(p_j=[X^j]P_g,\ \mathbf h=L\mathbf g\). On this paid space the mean is the old read at \(c\) times \(\boldsymbol\kappa\), and its old read is \(-JP_g(c)\) by old-before-fresh. Therefore the first row gives \(\mu_y(P_g)=\kappa_y JP_g(c)=\kappa_y\mu_c(P_g)\). The actual second equation above then gives \(\mu_z(P_g)=\kappa_z\mu_c(P_g)\) since \(A\kappa_y+B=\kappa_z\).

It follows that \(d_x\mu_x(P_g)\) is a single constant for all \(x=c,y,z\). The degree-four quadrature is paid for \(X\mu(P_g)\), so
\[
 \Phi(X\mu P_g)=\sum_{x=c,y,z} W_x x\,\mu_x(P_g)
   =\mathrm{constant}\ \sum_{x=c,y,z}\frac{x}{Q'(x)}=0 .
\]
The last sum is the leading-coefficient interpolation identity for \(X\) on a cubic hull, not an assumed physical cancellation. But \(\Phi(X\mu K)=\Phi(K)\) on all monomials, and \(\Phi(P_g)=1/2+\alpha\). Thus \(\alpha=-1/2\). The two quadratics \(P_g\) and \(2X-1-X^2/2\) have the same leading coefficient and agree at \(1,a\) by the actual first and second old rows. They coincide, and \(P_g(c)=0\) forces \(c^2-4c+2=0\), the already excluded fixed-numerical missing clock. This uses no new coefficient replay.

### The paid third constant is nonzero in every late placement

When the unique missing group is in an actual live slot 4–6, the preceding cubic pair cannot have \(B=0\) in \(\mu P=h_1P+B Q\). This excludes only the degenerate third-polynomial branch.

Write \(Q=(X-c)(X-y)(X-z)=X^3-sX^2+pX-r\). If \(B=0\) then \(JP=(1+h_1)P\). For \(d=\deg P\in\{0,1,2\}\), leading degrees give \(1+h_1=(X-u)/(d+1)\). Differentiating gives \((X-u)P'=dP\); with \(JP(0)=0,\ P(c)=1\), one obtains \(u=0\), \(P=(X/c)^d,\ h_1=X/(d+1)-1\).

Use the actual identity \(JQ-(1+C)Q=h_0P\).
* For \(d=0\), its \(X^3\) and \(X^2\) coefficients imply \(1+C=X/4-s/12\) and \(3p=s^2\), impossible for three distinct real clocks.
* For \(d=2\), \(z\ne0\) since \(P(z)=\kappa_z\ne0\); hence \(r\ne0\). The constant gives \(1+C=X/4\). The \(X\)-coefficient \(-3r/4\) on the left is then impossible because \(h_0P\) is divisible by \(X^2\).
* For \(d=1\), repeat the constant comparison, then the \(X^3\)-coefficient gives \(s=0\) since \(h_0P\) has degree at most two. For \(K=(X-y)(X-c)\) the actual first mean is zero. The second comparison makes \(\mu K-P h_K\) vanish at \(y,z\), and it vanishes at \(c\) by \(P(c)=1\) and \(h_K(c)=\mu_c(K)\). Its degree-three leading coefficient is \(1/3\), so it equals \(Q/3\). The constant \(-yc=-cyz/3\) forces \(z=3\), hence \(y=-c-3\).

In this last case \(C=X/4-1,\ h_1=X/2-1\). Missing \(c\) is late, so the actual third clock \(w\) differs from \(c,y,z\) and the paid comparison is \(C(w)+Ih_0(w)=0,\ I h_1(w)=0\) with \(I=(P(w)-\kappa_w)/Q(w)\). Either \(I=0\) forces \(w=4\), or \(h_1(w)=0\) forces \(w=2\). No assumption on the actual fourth clock was made.

**The two terminal projections.**

At \(y,z\), the true terminal unit has zero mean and the physical responses are \(P(y)=y/c,\ P(z)=z/c\). Thus
\[
c R_T(X)-X R_T(c)+\lambda X(X-c)
\]
vanishes at \(c,y,z\), for the same terminal correction coefficient \(\lambda\). Write \(r_j(T)=[X^j]R_T\). Since \(s=0\), dividing by \(Q\) gives quotient \(c(r_4(T)X+r_3(T))\) by comparing degrees four and three. At \(X=0\) this forces
\[
 E(c,T)=r_0(T)-3c(c+3)r_3(T)=0.
\]
If \(T=c\), this is degree at most four in \(c\). If \(T\ne c\), the actual \(c\)-read gives \(R_T(c)=0\). Subtract \(E\) and divide by the proved nonzero \(c\), obtaining the second row
\[
 F(c,T)=r_1(T)+c r_2(T)+(c^2+3c+9)r_3(T)+c^3 r_4(T)=0.
\]
Both rows are quadratic in \(T\); their padded resultant has degree at most \(2\cdot2+2\cdot3=10\) in \(c\), keeping all actual roots through any fibre degree drop. The replay verifies both projections attain their caps and isolates their complete real covers: four and ten boxes, respectively. For the latter, both terminal quadratic lifts are checked and the simultaneous row retained, with their actual leading coefficients and separations guarded.

At each retained \(c,T\) use the genuine old-source rule with \((y,z,k)=(-c-3,3,y/c)\) to recover \(a\). Check both \(w=2,4\). In every box \((y,z,w,c,1,a)\) are six distinct required live clocks, so the scalar hull is exactly known. Its degree-six moment must vanish regardless of later orientation. All eight matching and twenty nonmatching scalar tests separate strictly, by more than \(4\) and \(2\) respectively. No \(B=0\) frame survives in a late slot.

Run the [shared anchored replay](sdirk16-weak-mean-one-missing-old-third-anchored.py) with `--zero-third-constant`. The degree and cuts are \(4/4/8\) and \(10/10/20\) (degree/boxes/cuts); existing default and `--zero-second-response` are unchanged.

## Residual late missing-third chart: finite old clocks and one literal terminal exclusion

**Two scoped results.** Keep the guarded fixed-head zero-mean chart with only the literal third old defect missing, \(c=b\). In the residual scope \(c\ne0,\ y\notin\{0,1\},\ T\ne1,\ c^2-4c+2\ne0,\ \kappa_y\kappa_z\ne0\), the later missing-group placements permit only finitely many \(c\); this first assertion does not enumerate or exclude their exceptional fibres. In the distinct subcase with the actual terminal at \(c\) and the actual penultimate label \(1\), no residual frame exists. Both results use the earlier one-label transport and the real ordinary-order-ten architecture, not an unrestricted stage argument.

### The already paid early projections

Use the established one-label transport, pure quintic \(P_5(z)\), and quadratic terminal rows \(F_{\rm m}\) when \(T=c\), \(F_{\rm n}\) when \(T\ne c\), of the fixed-missing provider. In the latter case \(R_T(c)=0\) and \(F_{\rm n}\) inserts the synthetic cubic quotient \(R_T(X)/(X-c)\); its coefficients are polynomial in \(c,T\), with no normalization by a leading quartic coefficient. The two quadratics are padded in \(z\), so degree drops in a physical fibre do not remove actual common finite roots.

The shared actual first-clock projection is the polynomial
\[
Y(c,T,y)=\operatorname{Res}_{z,[5,2]}(P_5,F_\star)/(y^4(y-c)^8),\qquad
\deg_y Y\le12.
\]
The tracked formal saturation is checked before any sealed or old specialization, by exact local polynomial division to orders two and four at \(y=0,c\); each \(F_\star\) has two generic roots. The local quadratic norm has twice the remainder order, with no simple-root requirement at either finite centre. As the removed divisors are monic in \(y\), the identity is coefficientwise and still holds after substituting \(T=c\) or reducing by \(R_T(c)=0\). To recall the degree bound, the generic highest \(y\)-parts (powers 3 and 4) have common \(z\)-quadratic \(z^2-(c+3)z+c\), with simple roots generically. The two \(F_\star\)-roots are bounded and approach those simple roots at rate \(O(1/y)\), making both \(P_5\)-evaluations \(O(y^2)\). The padded resultant has degree at most \(5\cdot4+2\cdot2=24\) before removing the displayed 12 powers. This bound is an identity in the generic polynomial coefficients, hence cannot increase at specialization. The physical factors \(y,y-c\) are nonzero, so \(Y=0\) is necessary.

### A true terminal polynomial, including old reuse

Write the two usual early Cramer polynomials as \(p_0,p_1\) (the same signs as in the fixed-missing provider). Use
\[
 d=c^2p_0(y-c)^2,\qquad n_y=-y^2p_1(y-c)^2,\qquad n_z=-p_0p_1 .
\]
The actual ratios are \(\kappa_j=n_j/d\) for \(j=y,z\); \(p_0,p_1\ne0\) by the actual nonzero \(\kappa_z\) and first-two Cramer equations. Recover \(a=N/L\) by the established actual old-source pivot, using
\[
\begin{split}
u^\ast&=d\mu_y(X-c)+n_y c^2/2,\\
v^\ast&=d\mu_y((X-c)(X-1))-n_y c^2(3-c)/6,\\
L&=(1-c)v^\ast-u^\ast,\qquad N=(2-3c)v^\ast-cu^\ast .
\end{split}
\]
Thus \(L\ne0\) in the residual scope. Introduce the scaled hulls
\[
 B_5^\ast=(X-y)(X-z)(X-c)(X-1)(L X-N),\quad
 \lambda=\mathcal M(B_5^\ast),\quad \eta=\mathcal M(XB_5^\ast),\quad
 B_6^\ast=B_5^\ast(\lambda X-\eta).
\]
When the five prescribed clocks are distinct, the true sixth is \(\eta/\lambda\) (the denominator is a nonzero mass numerator). Thus if \(T\ne c\) the actual terminal polynomial is \(V=B_6^\ast(T)=0\), which permits any of the six possible labels, old or non-old. If \(T=c\), use \(D_j^\ast=\mathcal M(B_6^\ast/(X-j))\) for \(j=y,z,c\), exact polynomial quotients, and the true normalized own-coordinate test
\[
 V=\left[d(z-y)D_c^\ast-n_y(z-c)D_y^\ast-n_z(c-y)D_z^\ast\right]R_c(c)
       -d(z-y)(B_6^\ast)'(c)=0 .
\]
Its scale follows from \(D_j\kappa_j=\pi(j)\) affine and \(B_6^\ast=\lambda L B_6\) on the physical distinct-frame branch.

Do **not** assume the actual first or second live clock avoids the other old label \(a\) (or second avoids \(1\)). Instead use the single polynomial relation
\[
 J=(z-1)(Ly-N)(Lz-N)V=0 .
\]
When these collision factors vanish the relation remains true; when they do not, the five known labels \(y,z,c,1,a\) are distinct by all other actual guards, so the proof of \(V=0\) applies. Thus the argument *must also check the collision factors at the sampled roots*, rather than dropping a physical reused-clock subcase.

### Exact monic specialization and finite old set

Use the tracked legal coefficient place \(1019\) of the established sealed head field \(K\), with the scalar moment-model determinant a unit. Localize the polynomial base in \(c\) at the corresponding maximal ideal \(c=2\) over this place. Explicitly one may take \(A=\mathcal O[c]_{(\mathfrak p,c-2)}\), where \(\mathcal O\) is the place's valuation ring in \(K\), with residue \(\mathbb F_{1019}\). All rational constants and model coefficients used in the defining equations are defined there. The following gives a finite free algebra over \(A\) **before** imposing the last two necessary equations.

1. In the matching branch \(T=c\) use the base directly. In the nonmatching branch adjoin \(T\) by \(R_T(c)=0\), made monic using its \(T^2\) coefficient, which is a unit by the residue 852. Its two exact residue roots are \(895,328\).
2. Adjoin \(y\) by \(Y\) made monic. Its degree is 12 and leading coefficients reduce to \(27,328,33\) respectively in the matching and two nonmatching residue components. Thus the leading coefficient is a unit even in the unsplit terminal algebra: a map of multiplication which is invertible modulo the maximal ideal of a local base is invertible on a finite free algebra.
3. Adjoin \(z\) by \(P_5\) made monic. Its fifth-degree leading coefficient is coprime to the sampled degree-twelve \(Y\) in each component, so it is a unit in the new \(y\)-algebra by the same argument. There is no degree-drop escape at the generic point; reductions in these successive monic algebras include every relevant residue root.

Quotient the resulting finite \(A\)-module further by \(F_\star=0,\ J=0\). The sample proof of its zero residue module is exhaustive: the three sampled \(Y\)'s have factor degrees \((1,2,3,6),(1,2,4,5),(1,1,4,6)\), all simple. Over each of these twelve literal residue fields the common \(z\) divisor is a single monic linear, and its exact \(J\) is nonzero. The replay evaluates the already-cleared \(V\) and every old-reuse factor, verifying the Cramer and source units, all reconstructed differences, and the scalar completion unit. No candidate with a zero reduction of a required guard is skipped; a zero would fail the certificate rather than justify a generic discard.

By Nakayama the entire localized quotient module is zero. Extension to \(K(c)\) then gives the unit ideal in each branch. The monic normalizations only inverted units in the successive finite algebras (each inverse being represented by a polynomial in its adjoining variables), so this is also the unit ideal generated by the original necessary polynomial relations over \(K(c)\). Clear only denominators in the base parameter \(c\) from such an ideal relation. This yields a nonzero polynomial in \(K[c]\) that every actual residual solution must annihilate. Take the product for the two branches. This proves finiteness of the old-clock exceptional set without ever computing that polynomial, assuming any fraction root is integral without proof, or claiming its exceptional real fibres are empty.

### Literal terminal \(c\), penultimate \(1\): two paid endpoint columns

Use the shared factorial functional \(\Phi(X^j)=j!\) and \(D f=f'+f''+f'''+f''''\) on polynomials of degree at most four. Let \(s_0\ne0\) be the actual second strict tap and write \(k=\kappa_y\). Define
\[
\nu=\operatorname{ev}_z-\frac{\kappa_z(z-c)}{k(y-c)}\operatorname{ev}_y
            +\frac{\kappa_z(z-y)}{y-c}\operatorname{ev}_c,\qquad
\mathscr L=\nu/s_0=\eta\Phi+D(\cdot)(y)-kD(\cdot)(c),\quad \eta=\nu(1)/s_0 .
\]
The last equality follows from \(\mu Df=f-\Phi(f)\) and the actual second comparison on the cubic \(Df\). For \(Q=(X-y)(X-z)(X-c)\), put \(b_x=\mathscr L(Q/(X-x))\) at its three roots. Direct comparison of the three coefficients of \(\nu\) gives \(b_c=\kappa_z b_z=k b_y\). If a paid endpoint model \(G\) has zero first two grouped means, its actual old-null response \(F(G)+\lambda Z\) shows that \(b_xG(x)=b_c[G(c)-\lambda(x-c)]\) at \(x=c,y,z\), including \(x=c\) trivially. Hence \(\mathscr L(G)=0\) by interpolation of an affine polynomial on three distinct sites.

Use the normalized terminal model \(R=R_c\). The normalized penultimate model is \(R_1+\beta V_c\), where \(V_c\) has zero first three ordinary moments and primitive moments \(1,c\) in the same sealed five-row bank. Indeed, the strict primitive of the actual penultimate unit is supported only at the terminal. The penultimate mean vanishes at \(c\), so \(R_1(c)+\beta V_c(c)=0\) by the nonzero \(1-\kappa_c\) read. Thus the polynomial
\[
P=V_c(c)R_1-R_1(c)V_c
\]
is the actual penultimate model scaled by \(V_c(c)\). This is a polynomial identity even if that scale vanishes; no division by it is made. Both \(\mathscr L(R)=0\) and \(\mathscr L(P)=0\) are paid.

Put \(r=(DR)(c),\ t=(DP)(c),\ f=\Phi(R),\ g=\Phi(P)\) and use polynomial divided differences in \(y,c\):
\[
\Delta=f t-g r,\quad K=f(DP)[y,c]-g(DR)[y,c],\quad
e=r(DP)[y,c]-t(DR)[y,c].
\]
The two endpoint rows give \((k-1)\Delta=(y-c)K\), \(\eta\Delta=(y-c)e\). If \(\Delta=0\), actual \(y\ne c\) immediately gives \(K=0\). Otherwise the scaled paid observation is
\[
\ell(F)=\frac{\Delta}{y-c}\mathscr L(F)=e\Phi(F)+\Delta(DF)[y,c]-K(DF)(c).
\]
Let \(Q_2=(X-y)(X-c)\), \(A_i=\ell(X^i Q_2)\) for \(i=0,1,2\), \(L=\Delta+K(X-c)\), and \(L_i=\ell(X^i L)\) for \(i=0,1\). Then the actual comparison pays
\[
H=A_0 A_2-A_1^2=0,\qquad E=A_0L_1-A_1 L_0=0.
\]
Indeed \(A_i=z^i A_0\) by support, \(A_0=(\Delta/(y-c))(z-y)(z-c)/s_0\ne0\), and \(\ell((X-z)L)=0\) is the cleared identity \(b_c=k b_y\). Explicitly
\[
L_0=e(\Delta+(1-c)K)-K^2,\qquad
L_1=e(\Delta+(2-c)K)+\Delta K-(c+2)K^2 .
\]

### The explicit old polynomial and exact cap

With the coefficients of \(R,P\) temporarily frozen as constants, put \(\omega=f(DP)(y)-g(DR)(y)=\Delta+(y-c)K\); here \(\omega\) is independent of \(c\) and \(\Delta\) independent of \(y\). The rewritten observation
\[
 \ell(F)=e\Phi(F)+\frac{\Delta(DF)(y)-\omega(DF)(c)}{y-c}
\]
shows that \(A_i\) have degrees at most 3 in each clock parameter, \(e,K\) at most 2 each, and \(\Delta\) of old degree at most 3. Also \(\Delta+(a-c)K=\omega+(a-y)K\) for constants \(a\), so \(L_i\) have degree at most 4 in each. At highest \(y\)-degree, let \(e_2,K_2\) be the \(y^2\) coefficients of \(e,K\). Then \(A_0,A_1\) have \(y^3\) coefficients \(a_0=(c-1)e_2+K_2\), \(a_1=(c-2)e_2+(c+2)K_2\); the \(y^4\) coefficients of \(L_0,L_1\) are exactly \(-K_2a_0,-K_2a_1\). Thus both \(H,E\) have \(y\)-degree at most 6.

For the old cap, the exact identity
\[
 c^2 L+cK Q_2+K XQ_2=c^2\omega+K X^2(X-y)
\]
gives
\[
 c^2 E+K H
 = A_0\,\ell(c^2\omega X+K X^3(X-y))-A_1\,\ell(c^2\omega+K X^2(X-y)).
\]
For an input of degree at most four independent of \(c\), \(\ell\) has old degree at most 2. The displayed right side therefore has old degree at most 7 with the models frozen. After restoring their coefficients, \(R\) has old coefficient degree at most 2, \(P\) at most 5. The observation and \(K,\Delta\) are bilinear in the two models. This makes \(H,E\) have old degrees at most 20 and 27, respectively; moreover the \(c^{27}\) coefficient of \(E\) is minus the product of the \(c^9\) coefficient of \(K\) and the \(c^{20}\) coefficient of \(H\). That leading \(K\)-coefficient, from a cubic divided difference at its highest old power, is independent of \(y\). After replacing \(c\) by \(1/u\) and scaling the two rows by \(u^{20},u^{27}\), eliminate the leading \(E\) by adding a constant multiple of \(H\) in each of its six Sylvester rows. All six become divisible by \(u\). Thus the padded old resultant \(\operatorname{Res}_{y,[6,6]}(H,E)\) has degree at most \(6(20+27)-6=276\), also at leading-degree specializations.

It has the exact known factor \(\Delta^{12}\). At each prime of \(\Delta\), \(f=\Phi(R)\) and the \(y^2\) coefficient of \(K\) are units. This is certified by their coprimality with \(\Delta\) at the legal head residue, where \(\Delta\) keeps its full degree 10. Write \(I=(\Delta,K)\) in the corresponding prime localization; the identity \(f e-r K=-\Delta(DR)[y,c]\) gives \(A_i\in I,\ L_i\in I^2\), hence \(H\in I^2,E\in I^3\). Normalize \(K\) to a monic quadratic in \(y\). In **both input row blocks** replace the monomial multipliers by \(y^{j\bmod2} K^{\lfloor j/2\rfloor}\), and express the output coefficient columns in that same degree-truncated monic basis. These unitriangular changes preserve the determinant. Now the row heights are \(2+\lfloor j/2\rfloor\) and \(3+\lfloor j/2\rfloor\). The [common monic-factor lemma](SDIRK16-MASKED-ONE-TWO-NEW-STARTS.md#exact-local-factors-and-restored-old-fibres) for size two and powers \(2,3\) assigns 12 powers of \(\Delta\) in total. Equivalently the first \(2v\) columns at level \(v\) pay at least \(2[v-(v-2)_+-(v-3)_+]\), summed over \(1\le v\le5\); entries counted at several levels have exactly the required higher ideal power. Consequently the true \(\Delta\ne0\) old roots lie in
\[
 U(c)=\operatorname{Res}_{y,[6,6]}(H,E)/\Delta^{12},\qquad \deg U\le156 .
\]
No value with \(\Delta=0\) is discarded: that separate branch retains \(K=0\).

### Full modular retention, including both degree drops

Use the established sealed coefficient-field place at \(1019\) and the exact moment rows. The samples attain degree 10 for \(\Delta\), degree 276 (leading residue 246) for the raw old determinant, and the full degree 156 (leading 125) for \(U\). The exact division retains coefficients integral at this place by the unit leading coefficient of \(\Delta\). Thus **every** actual old root reduces finitely over this place: each old polynomial is made monic by its unit lead. The proof is algebraic over the head field; roots lift into an algebraic closure of the completed coefficient field, and at every subsequent lift at least one necessary polynomial is monic by a unit, admitting no hidden continuation at infinity.

* **\(\Delta=0\).** Its complete residue degrees are \(1,2,7\). The nonzero \(K\) lead makes every required \(y\) integral. Use the actual shared \(Y_{12}(c,c,y)\) from \(P_5,F_{\rm m}\) with its universal \(y^4(y-c)^8\) saturation. Exact interpolation of this degree-at-most-twelve row in each of the three residue fields gives \(\gcd(K,Y_{12})=1\). No actual \(y\) survives this special pivot branch.
* **Main old polynomial.** Its ten residue factors are simple of degrees \(1,3,4,6,9,19,20,28,29,37\). In the two degrees \(1,19\), both padded \(y\) leaders of \(H,E\) lose degree. The old pure \(Y_{12}\) instead has a unit \(y^{12}\) coefficient, so every actual \(y\) still reduces finitely, and \(\gcd(H,E)=1\) rules it out. The first-row lead check is exact: at \(1/y=0\), the two unscaled leading \(z\)-rows are \(B_\infty C_\infty\) and \(b B_\infty\) with \(b=4c^2[X^4]R_c\); let \(P_1,F_1\) be the next coefficients in \(1/y\). Then \( [y^{12}]Y_{12}=b^3\operatorname{Res}_z(B_\infty,bP_1-C_\infty F_1)\). This follows by evaluating the first jet on the two generic simple \(B_\infty\)-roots, and is a polynomial identity and hence valid on the residue specializations. The replay checks \(b\ne0\) and the gcd of the two \(z\)-polynomials is one.
* **Second-clock pivot restores.** In degrees \(3,37\), both \(y\) leaders are units and the common \(y\) divisor is monic linear, but \(A_0=A_1=0\) in reduction. Restore the original \(P_5,F_{\rm m}\) at that \(y\). The \(P_5\) fifth-degree lead is a unit even though \(F_{\rm m}\) loses its quadratic lead; their exact common divisor is one, so no physical \(z\) can lift. No reduced division by \(A_0\) is made there.
* **Literal terminal own cuts.** In the six degrees \(4,6,9,20,28,29\) the common \(y\) divisor is monic linear and the \(y\) leads are units. Then \(A_0\) is a unit and \(z=A_1/A_0\). The paid \(k=1+(y-c)K/\Delta\) and \(\kappa_z=\ell((X-y)(X-z))/A_0\) are reconstructed at these values. Recover the literal old \(a\) by the actual \(P_g\) pivot, complete from the distinct five labels \(y,z,c,1,a\) by scalar precision, and evaluate
\[
 (D_c-\pi(c))R_c(c)-B_6'(c),
 \qquad
 \pi(c)=\frac{\kappa_y D_y(z-c)+\kappa_z D_z(c-y)}{z-y}.
\]
Every needed source/clock/scalar divisor and difference is a unit on these residue lifts, and the actual terminal-own value is nonzero in each field. This excludes all six without a guess at the middle chronology.

Thus every old algebraic residue is accounted for in this pairing, with no scanning of the real line and no inference from a single numerical \(c\). The proof is separate from the general finite-old theorem and draws no conclusion about those other exceptional fibres.

Run the [shared late missing-third replay](sdirk16-weak-mean-late-missing-old-clock.py) with assertions enabled. Its default is the finite-old specialization (three first-clock norm families, twelve cleared cuts); `--terminal-c-penultimate-one` runs the explicit literal-chronology exclusion. Both reuse the existing sealed residue and symbolic fixed-missing providers. The anchored replay and its historical modes are unchanged. No other penultimate is eliminated by the literal check.

## Residual late missing-third chart: the literal second clock cannot be one

**Result.** In the guarded real fixed-head causal six-group width-sixteen strict ordinary-order-ten construction with \(M\mathbf g=0\) and unique missing literal third old defect \(c=b\), the actual second live clock cannot equal the old label \(1\). Use the already paid residual guards \(c\ne0,\ c^2-4c+2\ne0,\ y\notin\{0,1\}\), late \(c\) in slots 4–6 and nonzero \(\kappa_y,\kappa_z\). Earlier anchors cover those omitted inputs. Both \(T=c\) and \(T\ne c\) are treated, with no assumption about the penultimate group. This does not swap the two early chronological rows and is not an unrestricted bound.

### Literal second row and shallow old projections

Set \(z=1\) in the paid pure quintic and the two terminal rows of the fixed-missing provider. The pure input is \(-6P_3\), where
\[
 P_3=y^3+(2c-3)y^2+(2c^2+6c)y+c^2(c-3).
\]
Use \(\operatorname{Res}_{y,[3,4]}(-6P_3,F_{\rm m})\) if \(T=c\). Otherwise use the corresponding norm of \(F_{\rm n}\) with the true synthetic cubic quotient \(R_T/(X-c)\), followed by the padded \(T\)-resultant against \(R_T(c)\), with pads \(2,6\). These two projections contain all physical fibres by common finite-root retention. The leading coefficient of \(P_3\) in \(y\) is one.

For the first old-degree cap, as \(c\) goes to infinity all three \(P_3\)-roots have \(u=y/c\) tending to the distinct roots of \((u+1)(u^2+u+1)\), at \(O(1/c)\) in the scaled coordinate. With \(R_c\) inserted the highest possible \(c^8\)-part of \(F_{\rm m}(c,cu,1)\) is proportional to \(u^2(1+u+u^2)\), from the \(r_4\) terms \(-8c^4 y^2-8c^3 y^3-8c^2y^4\) times \(r_4=[X^4]R_c\). Thus the three evaluations contribute orders at most \(8,7,7\), giving **22**. For the nonmatching projection the quadratic roots in \(T\) stay bounded as \(c\) grows: \([T^2 X^4]R_T(X)\) is nonzero by the sealed model. On these roots every coefficient of \(R_T/(X-c)\) is \(O(1/c)\), working up from the constant coefficient and using \(R_T(c)=0\). The formal \(F_{\rm n}(c,y,1)\) has total degree at most four in \(c,y\) before substituting those cubic-model coefficients. This gives order at most three at each \(y\)-root and order at most nine for each inner norm at a \(T\)-root. The sixth power of the leading coefficient of \(R_T(c)\) contributes at most degree 24, so the outer cap is **42**. These growth proofs are for polynomials with padded determinants, not assumptions on individual finite leading coefficients (and hold with complex roots counted with multiplicity).

### Exact forbidden factors and physical retention

At \(c=0\), the \(P_3\)-roots are a simple one at \(y=3\) and two at zero. With \(y=c+v\),
\[
 P_3=v^3+(5c-3)v^2+9c^2v+6c^3.
\]
Thus the two branches at zero satisfy \(v=O(c^{3/2})\) (e.g. the lowest-order term would be unique if \(v\) had smaller order). The degree-two part of \(F_{\rm m}(c,y,1)\) in \(c,y\) is exactly \(-3r_0(y-c)^2\), where \(r_0\) is the formal quartic-model constant term, so each gives order at least three. The simple branch \(y=3-4c+O(c^2)\) gives order at least two: at \(c=0\) the row is \(r_0 y^2(y-3)\), and its \(c\)-derivative at \(y=3\) is \(36r_0\), canceling the moving-root derivative. This earns \(c^8\). For \(F_{\rm n}\) the formal constant at \((c,y)=(0,0)\) is zero, so the two near-zero roots each give order at least one, hence \(c^2\) in the inner norm. Homogeneity in the padded degree-two \(T\)-resultant gives \(c^4\) in the outer.

At \(c=3\), the pure row is \(y(y^2+3y+36)\); its root at zero is simple and moves by \(y=-(c-3)/4+O((c-3)^2)\). The formal linear parts of \(F_{\rm m}\) and \(F_{\rm n}\) there are respectively \(r_0(9(c-3)+36y)\) and \(h_0(3(c-3)+12y)\), with \(h_0\) the cubic-model constant term. They both vanish to order at least two along that root, so the factors are \((c-3)^2\) and \((c-3)^4\) respectively, the latter after the outer norm. These local identities hold before inserting the model coefficients. The actual real \(c=3\) is impossible: the quadratic has discriminant \(-135\) and \(y=0\) is already excluded. Literal \(c=0\) is anchored elsewhere. Thus the exact removed factors are \(c^8(c-3)^2\) and \(c^4(c-3)^4\); the remaining caps are respectively \(12,34\).

### Integral ordered lifts and genuine third comparison

At the legal sealed-head place 1019 the two raw old polys attain \(22,42\) with leaders \(397,337\). The deflated old polys therefore have unit leading coefficients and all actual old roots reduce finitely. Their complete simple residue factors have degrees \((1,2,2,3,4)\) and \((1,1,1,6,7,18)\) respectively. In the nonmatching case the actual \(R_T(c)\) has unit quadratic lead in every field; its gcd with the inner norm is monic linear. In both cases \(P_3\) is monic and retains every ordered first-clock lift, with the common \(y\) gcd again monic linear. All needed nonzero guards for recovering the actual first two responses by Cramer, and \(a\) by the exact old source, are separately checked in these fields. In particular the relevant five or four prescribed labels used below are already distinct in residue, so there is no old-coordinate reuse deleted silently.

Use \(Q=(X-y)(X-1)(X-c)\). On its old-null input the first two grouped means vanish, so at the **actual third** clock \(w\) the true scalar identity is
\[
 (y-c)\kappa_y\,\mu_w(Q) D_w
  -(w-c)\pi(w)\,\mu_y(Q)+\kappa_y(w-y)\pi(w)\,\mu_c(Q)=0,
 \qquad
 \pi(w)=\frac{\kappa_yD_y(1-w)+\kappa_zD_z(w-y)}{1-y}.
\]
This is a multiplied version of the paid transport, not a higher-word or assumed inactive-row comparison.

* If \(T\ne c\), the five known labels \(y,1,c,a,T\) give the sixth by the true scalar completion \(\mathcal M(XB_5)/\mathcal M(B_5)\), whose denominator is a unit in the lift. The only third choices are \(a\) and the completed clock (because \(c\) is later, and \(T\) is terminal). Both third tests are nonzero in every one of the six residue fields.
* If \(T=c\), compose the known four-node hull \(B_4\) on \(y,1,c,a\) with a monic unknown quadratic \(U(X)=X^2+v X+u\). The scalar hull moment and \((D_c-\pi(c))R_c(c)=B_4'(c)U(c)\) are two linear rows in \(u,v\) and have a unit pivot in every one of the five fields. This makes the two residual clock roots integral. Possible third \(a\) is cut directly; for either root \(w\) of \(U\), the true cardinal numerator is \(\mathcal M(B_4(X)(X+w+v))\). Substitute this affine polynomial in the third test and take its gcd with \(U\); it is one in each field. This also covers a coincident or multiple residual reduction and does not assert its real feasibility.

Every projected residue branch is thus excluded. These are finite projections with complete residue lifting through their true monic equations, not cuts at sampled real old clocks. There is no broader fixed-head or unrestricted claim.

Run the [shared late missing-third replay](sdirk16-weak-mean-late-missing-old-clock.py) with `--literal-second-one`. The matching/nonmatching old degree/retained-degree results are \(22/12\) and \(42/34\), with all five and six residue fields cut respectively. The default and `--terminal-c-penultimate-one` outputs are unchanged.

## Residual late missing-third chart: the actual fourth slot is impossible

**Result.** Keep the real strict ordinary-order-ten causal six-group width-sixteen sealed-head chart, with exact feed, protected ports, redirects, weighted adjoint, three distinct old rows before the fresh rows, and nonzero pooled masses and shares. Let the grouped defect mean vanish, with only the literal third old defect missing: \(M\mathbf g=0,\ g_2\ne0,\ g_3=0,\ c=b\). There is no residual frame with \(c\) in the **actual fourth live slot**. Use the inherited guards \(c,y\ne0,\ y,z\ne1,\ T\ne1,\ c^2-4c+2\ne0,\ \kappa_y\kappa_z\ne0\), the actual one-label transport and the paid first-two pure quintic. The necessary anchors and the zero second-response case were excluded above. Thus in the order \(y,z,w,c,\tau,T\), terminal \(T\ne c\), and literal old \(1\) is either \(w\) or \(\tau\). We do not exclude \(c\) fifth or terminal, other heads/chronologies, or unrestricted width sixteen. The projection does not divide by a strict tap, a terminal leading coefficient in an untested physical fibre, or the literal old-source pivot.

### The two-dimensional endpoint subspace is paid

Use \(J=\int_0^X,\ \mu=J-I\), the sealed scalar functional \(\mathcal M\) through degree six, and the actual grouped primitive \(S\). Let
\[
 Q_3=(X-y)(X-z)(X-w),\quad B_4=(X-c)Q_3,\quad
 H=\frac{R_T(X)-R_T(c)}{X-c}.
\]
The known old-null terminal model \(R_T\) has its five moments \((1,T,T^2,1,T)\) with the last two taken after \(J\). At \(c\) the one-label correction vanishes and the actual \(1-\kappa_c\) is nonzero, so \(R_T(c)=0\). On the five off-terminal clocks its model and correction give \(R_T(x)=-\lambda (x-c)\kappa_x\) for a single \(\lambda\). If \(\lambda=0\), the nonzero quartic-or-lower \(R_T\) would vanish on all five, impossible since \(\mathcal M R_T=1\). In particular \(H(x)=-\lambda\kappa_x\) at \(y,z,w\), and \(H(y)\ne0\) by the actual first response. This proves \(U=\operatorname{span}(H,Q_3)\) is two-dimensional.

Define the paid left functional on polynomials of degree at most four by
\[
 \Lambda(F)=\mathcal M((X-T)\mu F).
\]
It vanishes at \(R_T=(X-c)H\) by the terminal moment data. It also vanishes at \(B_4\). Indeed the literal length-four polynomial \(B_4\) is already zero at old \(c\). Clear its other two old values with the true zero-mean \(\mathbf g,X\mathbf g\), independent on old \(1,a\) since their clocks are distinct and both defects nonzero there. Its actual old-null mean is \(E B_4\), supported only at \(\tau,T\). The strict part of the actual \(S\) can only send this support to \(T\). The [true length-four paid left row](SDIRK16-FIVE-ROW-BANK-ROOTED-EQUIVALENCE.md#full-reverse-bank-and-its-paid-cone) with mark \(X-T\) therefore gives \(\mathcal M((X-T)J B_4)=\mathcal M((X-T)B_4)\). No unused tap or endpoint response is assumed zero. Thus
\[
                         \Lambda((X-c)U)=0. \tag{1}
\]

### The actual cubic read determines the cofactor test

There is a unique cubic-or-lower \(K\) with \(K(c)=1\) and \(K(x)=\kappa_x\) at \(y,z,w\), since the four nodes are distinct. The preceding terminal relation gives \(K\in U\). Its true old-null representative \(F(K)=EK-\kappa K(c)\) vanishes on those first three live rows. The paid cubic primitive transport says
\[
 [(S-I)F(K)]_x=\mu K(x)-\kappa_x h_K(x),
 \qquad h_K\ \text{affine},\quad h_K(c)=\mu K(c).
\]
The left side is zero in the first four rows by actual chronology. At \(c\) this gives \((1-\kappa_c)\mu K(c)=0\). Hence \(h_K(X)=\theta(X-c)\). At \(y,z,w\) use the specified values of \(K\), so \(\mu K-\theta(X-c)K\) vanishes at all four sites, including \(c\). It has degree at most four and is a multiple of \(B_4\), including a possible zero multiple. Consequently \(\mu K\in(X-c)U\).

Form the \(3\times4\) matrix of the functionals
\[
 (\mu F)(c),\qquad \Lambda((X-c)F),\qquad \Lambda(\mu F)
\]
on \(1,X,X^2,X^3\). These are three actual vanishing rows on \(K\), by (1) and the fourth read. Let \(K_*\) be its signed cofactor polynomial and \(G_*=\mu K_* /(X-c)\). The quotient is a polynomial identity in the symbolic old and terminal clocks, since the first row annihilates the cofactors; neither a leading coefficient nor a specialized rank is inverted. If the row rank is three, \(K_*\) is proportional to the paid nonzero \(K\), and \(H,K_*,G_*\in U\). If the rank drops, \(K_*=G_*=0\), so the same four vanishing minors \(W_j\) of these three coefficient rows still hold.

For the distinct physical branch \(\tau=1\), also use
\[
 S_1(F)=\mathcal M((X-T)(X-1)(X-c)F).
\]
It annihilates \(H\) by the ordinary moments of \(R_T\), and \(Q_3\) by the actual six-clock hull moment. Thus \(J_0=S_1(K_*)=0,\ J_1=S_1(G_*)=0\). This entails no assumption about \(w\), and still retains a zero cofactor.

### Exact old caps and all ordered residue lifts

From the formulas the \(T\)-pads of the four \(W_j\) and two \(J_j\) are \(6,6,6,6,3,3\). Take their padded \(T\)-resultants against \(R_T(c)\) at degree two. For the old caps, as complex \(c\) tends to infinity both \(T\)-roots of \(R_T(c)\) remain bounded, since the sealed \([T^2 X^4]R_T(X)\) is nonzero. Along either root \(H=R_T/(X-c)\) is coefficientwise \(O(c^{-1})\) by the ascending coefficient recurrence of this exact quotient. The cofactor input rows have coefficientwise bounds \(O(c^4),O(c),O(1)\), so \(K_*=O(c^5)\). The same ascending quotient recurrence gives \(G_*=O(c^4)\) from its exact division. This bounds each minor by \(O(c^8)\) and the two \(J_j\) by \(O(c^6),O(c^5)\). The padded leading-coefficient contributions give the old caps
\[
 6\cdot4+2\cdot8=40\quad\text{(four times)},\qquad
 3\cdot4+2\cdot6=24,\quad 3\cdot4+2\cdot5=22 .
\]
The product arguments use complex roots with multiplicity and bound polynomials; they do not specialize away actual degree drops.

At the legal sealed head place 1019, all six attain these caps with leaders \(597,49,972,789,695,94\). All integral coefficients come from the existing sealed \(R_T,\mathcal M\) and rational primitive divisions. In particular the degree-forty rows have unit leaders, so every actual \(c\) reduces finitely. The gcd of their four residues has degree 34. The two additional \(\tau=1\) rows make the gcd one, excluding that branch without any \(T\)- or rank-pivot assumption.

For \(w=1\), the complete simple residue factor degrees of that degree-34 gcd are \(1,2,3,4,24\). On each field \(R_T(c)\) has unit quadratic lead, and its gcd with all four reduced \(W_j\) is monic linear. The actual terminal is integral and has the recovered residue. The residue \(H,K_*\) are independent in all five fields, paying both cofactor rank three and the two-dimensional span of the actual \(U\) before reconstructing a hull. In particular neither a zero cofactor nor an \(H\)-collinear cofactor can be an untested true lift. In \(U\) the actual cubic \(Q_3\) vanishes at 1, so it is proportional to
\[
                      H(1)K_*-K_*(1)H .
\]
The latter's cubic coefficient is a unit on every field, so it is nonzero, fixes the required line with \(Q_3(1)=0\), and makes the true monic \(Q_3\) integral. Divide by \(X-1\) to get the monic early quadratic \(X^2+u X+v\). Both actual early clocks are integral, and the ordered lift uses \(z=-u-y\) with no root choice or symmetry claim. Its gcd with the genuine first-two pure quintic \(P_5(c,y,-u-y)\) is one in every field. No physical frame remains. Multiple or coincident first-clock reductions would also have been retained by the monic gcd test.

This is a short full old result for the fourth placement only, not an assertion about the other exceptional old-clock fibres.

Run the [shared late missing-third replay](sdirk16-weak-mean-late-missing-old-clock.py) with `--literal-missing-fourth`. This gives the six exact old-cap and leading-residue checks, joint gcd one for the literal penultimate-one order, and all five ordered early cuts for literal third one. The three previous options retain their exact stdout.

## Residual late missing-third chart: the actual fifth slot is impossible

**Result.** Keep the same sealed strict ordinary-order-ten real width-sixteen zero-mean chart and the paid residual guards above, with the unique missing literal third old defect \(c=b\). Assume \(c\) is the actual fifth live clock, in the order \(y,z,w,v,c,T\). In particular \(T\ne c\). The earlier anchors exclude literal old \(1\) at \(y,z,T\), so it is either \(w\) or \(v\). A common paid cubic first removes one proportional branch uniformly for any actual fifth order. Two different finite projections then exclude \(v=1\) and \(w=1\). No result about the case \(T=c\) or an unrestricted bound follows.

### Paid endpoint functionals and the cubic proportional branch

Write \(J=\int_0^X,\ \mu=J-I\), and \(\mathcal M\) for the sealed scalar functional through degree six. Define
\[
 \Psi(F)=\mathcal M((X-T)(X-c)F),\qquad
 \Lambda(F)=\mathcal M((X-T)\mu F),\qquad
 H=(R_T(X)-R_T(c))/(X-c),\qquad Q_3=(X-y)(X-z)(X-w).
\]
The true terminal model satisfies \(R_T(c)=0\) since \(c\) is not terminal and \(1-\kappa_c\ne0\). Its actual response off the terminal is \(R_T(x)=-\lambda(x-c)\kappa_x\) for one nonzero \(\lambda\). A zero \(\lambda\) would make the nonzero \(R_T\) vanish on five distinct clocks. Thus at the first four clocks \(\kappa_x=\zeta H(x)\) with \(\zeta=-1/\lambda\ne0\).

Let \(K\) be the unique cubic-or-lower with \(K(c)=1\) and \(K(x)=\kappa_x\) at the first three clocks. Then \(K=\zeta H+dQ_3\) for some scalar \(d\), and the true old-null cubic input \(F(K)=EK-\kappa K(c)\) vanishes on those first three grouped reads. Its strict primitive has actual grouped mean \((S-I)F(K)\), so it vanishes on the first **four** reads and is supported on \(c,T\). Its model is \(\mu K\) of length at most four. The paid ordinary mark \((X-T)(X-c)\) annihilates that support. The paid primitive mark \(X-T\) kills the only potential later strict tap, from \(c\) to \(T\). Thus, using the actual length-four five-row bank,
\[
                    \Psi(\mu K)=0,\qquad \Lambda(\mu K)=0. \tag{1}
\]
Both assertions concern the strict primitive of a paid input, not an additional primitive of unpaid grade.

If \(d=0\), \(K\) is a nonzero multiple of \(H\). In (1) take \(H\) instead. \(\Psi(\mu H)\) and \(\Lambda(\mu H)\) have terminal pads three. Along the roots of \(R_T(c)=0\) as complex \(c\) grows, \(T\) stays bounded by the nonzero \([T^2 X^4]R_T(X)\); then \(H=O(1/c)\) coefficientwise by ascending exact division. The identity
\[
 \mu((X-c)H)=(X-c)\mu H-J^2H
\]
and \(\Lambda(R_T)=0\) give \(\Psi(\mu H)=\mathcal M((X-T)J^2H)\) on the terminal relation. The latter and \(\Lambda(\mu H)\) are both \(O(1/c)\). The two padded old resultants against \(R_T(c)\) have caps \(3\cdot4-2=10\), attained exactly with unit residue leaders \(578,578\) at the sealed place 1019. Their gcd is one there. Both polynomials are integral at the place and a unit full old leader retains every physical old root; thus \(d=0\) is impossible, irrespective of the middle order. This does not assume any nonzero tap or an extra endpoint row.

### Literal fourth \(v=1\)

For \(d\ne0\) the actual cubic transport gives \([(S-I)F(K)]_x=\mu_x K-\kappa_x h_K(x)\) with \(h_K\) affine and \(h_K(c)=\mu_c K\). At the first four sites the actual strict primitive just proved zero yields
\[
           \mu K-\zeta Hh_K=\omega(X-v)Q_3
\]
for a scalar \(\omega\), by four distinct roots and the degree-four cap. At \(c\), use \(1-\zeta H(c)=dQ_3(c)\) and \(Q_3(c)\ne0\). This gives \(\omega(c-v)=d\,\mu_c K\). Rewrite the identity with \(dQ_3=K-\zeta H\):
\[
 \mu K=(\omega/d)(X-v)K+\zeta H\bigl(h_K-(\omega/d)(X-v)\bigr).
\]
The final affine bracket vanishes at \(c\); hence
\[
                       \mu K\in \operatorname{span}(R_T,(X-v)K).
                       \tag{2}
\]
No division by \(\omega,\mu_c K\), or an early response at \(w,v\) is made.

For \(v=1\) the true scalar hull moment gives \(\Psi((X-1)Q_3)=0\), and the terminal ordinary moments give \(\Psi((X-1)H)=\mathcal M((X-T)(X-1)R_T)=0\). Therefore \(\Psi((X-1)K)=0\). Form the signed cofactor cubic \(K_*\) of the three functionals \(\Psi(\mu F),\Lambda(\mu F),\Psi((X-1)F)\) on the first four monomials. If this matrix has rank three then \(K_*\) scales the paid \(K\). Otherwise \(K_*=0\). In either case (2) makes the necessary rank of the three coefficient rows \([R_T,\mu K_*,(X-1)K_*]\) at most two. In particular the two minors on degree columns \((0,1,2)\) and \((0,2,3)\) vanish, with all cofactor-rank losses retained.

The three functional rows have \(T\)-degree at most one each, and growth \(O(c),O(1),O(c)\) on the terminal roots with bounded \(T\). Thus \(K_*\) has \(T\)-degree at most three and coefficientwise growth \(O(c^2)\). Each selected minor has \(T\)-pad eight and growth \(O(c^4)\) along those two roots, including multiple roots. The padded \(T\)-resultants against the quadratic \(R_T(c)\) therefore have old cap \(8\cdot4+2\cdot4=40\). The exact residue projections at 1019 attain that cap with leading residues \(942,661\); their gcd is one. So every possible old root must reduce finitely but would have to annihilate two coprime residue polynomials. This proves the \(v=1\) exclusion without any finite \(T\)-root reconstruction or a division by a possibly zero specialized rank. In both branches all degree arguments bound padded characteristic-zero polynomials, and the exact residue calculations certify the full degree rather than presuming unchanged projection size.

### Literal third one: the divided terminal model

For \(w=1\), actual \(d\ne0\) gives
\[
 \Psi(K)=d\Psi(Q_3)
        =d\,q_v(v-T)(v-c)Q_3(v)\ne0,\qquad
 v=\Psi(XK)/\Psi(K).
\]
Here \(\Psi(H)=\Psi(XH)=0\) by the ordinary terminal moments, and the scalar quadrature on the six-clock hull gives the displayed weighted evaluations. The formula for \(v\) is used only in characteristic zero; no corresponding reduced divisor is required. Put \(G_K=(\Psi(K)X-\Psi(XK))K\). The same actual fourth identity (2), valid for any \(v\), gives
\[
                         \mu K\in\operatorname{span}(R_T,G_K). \tag{3}
\]
The scalar multiple connecting \(G_K\) to \((X-v)K\) is the true nonzero \(\Psi(K)\). The identities are homogeneous under rescaling \(K\).

Let \(\Phi(X^j)=j!\), and let \({\cal D}F=F'+F''+F'''+F''''\) on quartic-or-lower polynomials; \(\mu{\cal D}F=F-\Phi(F)\). Thus \({\cal D}\) is the exact inverse of \(\mu:\mathcal P_3\to\ker(\Phi|_{\mathcal P_4})\). The primitive support pays \(\Psi(\mu K)=\Lambda(\mu K)=0\). Their common kernel in \(\mathcal P_4\) is
\[
 \operatorname{span}(R_T,\widetilde R,V_T),\qquad
 \widetilde R=\frac{R_c-R_T}{c-T}
             =R^{[1]}+(c+T)R^{[2]},
\]
where \(R^{[i]}=[T^i]R_T\) and \(V_T\) has earlier five moments \((0,0,0,1,T)\) including the two primitive rows. Indeed \(\Psi,\Lambda\) are independent in the sealed five-row basis, with unique coefficients on the ordinary quadratic mark and the primitive linear mark. The displayed models are killed by both and independent: their ordinary zeroth and first moments detect \(R_T,\widetilde R\), and the primitive zeroth then detects \(V_T\). This also proves independence in every legal residue, even if the reduced \(c,T\) coincide. The formula for \(\widetilde R\) is polynomial; only the actual \(c\ne T\) interpretation uses division.

Write \(f=\Phi(R_T),g=\Phi(\widetilde R),h=\Phi(V_T)\). If \(f\ne0\) then the coefficient of \(\widetilde R\) in \(\mu K\) is nonzero. Otherwise \(\mathcal M((X-T)\mu K)=0\) and the actual supported strict primitive has zero weighted coefficient at \(c\), hence is purely terminal. Its unique model is a multiple of \(R_T\), impossible because \(\mu K\ne0\) and \(\Phi(\mu K)=0\). Rescale \(K\) projectively and put
\[
 A={\cal D}(f\widetilde R-gR_T),\quad B={\cal D}(fV_T-hR_T),
 \qquad K_0=A+sB.
\]
The true \(K\) is proportional to this \(K_0\) for some finite actual \(s\). Define \(G=(\Psi(K_0)X-\Psi(XK_0))K_0\). Neither \(\mu K_0\) nor \(G\) is proportional to \(R_T\) in (3) since \(f\ne0\); the coefficient of \(G\) is nonzero. Therefore the actual necessities are
\[
 W=\Lambda(G)=0,\qquad
 E=\mathcal M(\mu G)-s\mathcal M((X-T)G)=0 .
\]
For the second, the two rows \(\mathcal M(\mu\,\cdot)\), \(\mathcal M((X-T)\,\cdot)\) kill \(R_T\) and have values \((sf,f)\) on \(\mu K_0\). Taking the determinant against their \(G\) values and dividing the actual nonzero \(f\) gives the row. The polynomial identity \(\Psi(G)=0\) also holds before using any necessity.

### Padded bounds that retain all finite old roots

Take \(N(T,c)=\operatorname{Res}_{s,[2,3]}(W,E)\) and the old polynomial \(\operatorname{Res}_{T,[2,28]}(R_T(c),N)\). The \(s\)-pads follow directly from the formulas. For \(T\)-infinity with \(c\) fixed, \(A\) has \(T\)-degree at most one: the \(T^3\) and \(T^2\) terms cancel in \(f\widetilde R-gR_T\) by the divided terminal formula. \(B\) has \(T\)-degree at most three. Substitute \(s=u/T^2\); then \(K_0=O(T)\), \(G=O(T^3)\), \(W=O(T^4)\). Add \(W/T\) to \(E\) over the Laurent coefficient field, which preserves the padded determinant (the other polynomial has degree at most two):
\[
 E+W/T=T^{-1}\mathcal M(X\mu G)-s\mathcal M((X-T)G)=O(T^2).
\]
The substitution scales the resultant by \(T^{-12}\), giving \(\deg_T N\le3\cdot4+2\cdot2+12=28\).

As complex \(c\) tends to infinity on the two \(T\)-roots of \(R_T(c)\), \(T\) is bounded by the nonzero sealed top coefficient \([T^2X^4]R_T\). Here \(A=O(c)\) and \(B=O(1)\). Set \(s=cu\); then \(K_0=O(c)\), \(G=O(c^3)\), and \(\Psi(G)=0\) implies \(\mathcal M((X-T)G)=\mathcal M(X(X-T)G)/c=O(c^2)\). Both projected rows are \(O(c^3)\) coefficientwise in \(u\). The substitution scales the inner determinant by \(c^6\), hence \(N=O(c^9)\) along those terminal roots. The old cap is \(28\cdot4+2\cdot9=130\), attained at the legal head place 1019 with leader 19. This also preserves degree-drop fibres: padded determinants retain every common finite root, and the full unit old leader makes *all actual old roots* integral. No symbolic giant eliminant or forbidden old factor removal is needed.

### Complete projective residue restores and ordered pure cuts

Also project the actual \(f=0\) branch by the padded norm of \(f(T)\) against \(R_T(c)\). Its old cap eight is attained with leader 133. Its simple factor degrees are \(1,1,2,4\). The degree-130 residue has precisely the four degree-\((1,1,2,4)\) restores (multiplicity four) and eight regular factors of degrees \(1,1,3,3,6,7,8,69\) (simple). Multiplicity does not affect completeness. All terminal quadratic leaders are units and all common terminal divisors are linear. Thus every \(T\) is integral and its residue is known. The \(f=0\) residue fields of the degree-130 norm are exactly among the small-degree fields, with the same unique \(T\), so the following restore is needed only once. In particular a nonzero true \(f\) is not discarded when its residue is zero.

For a restore field, \(\bar h=\Phi(\bar V_T)\ne0\). The reduced \(K\)-plane has basis given by \({\cal D}\bar R_T\) and \({\cal D}(\bar h\,\overline{\widetilde R}-\bar g\,\bar V_T)\). Use projective coordinates: a place can be extended to the field of the actual coordinates, using a Gauss valuation on a transcendence basis if needed, then an algebraic extension. Normalize any nonzero \(K\) by a coefficient of minimal valuation. Its reduced \(\mu K\) is nonzero, since \(\mu\) still raises degree on cubics at 1019. If \(\overline{\mu K}\) is proportional to \(\bar R_T\), the reduced cubic is proportional to \({\cal D}\bar R_T\). If not, the rank relation (3) still specializes: \(\overline{G_K}\) is in the span of those two independent reduced columns. It is killed by \(\Phi,\Lambda\). The necessary homogeneous binary quadratics are explicitly
\[
 \Psi(K)\Phi(XK)-\Psi(XK)\Phi(K),\qquad
 \Psi(K)\Lambda(XK)-\Psi(XK)\Lambda(K).
\]
On all four restore fields the two quadratics have no common finite root and not both leading coefficients vanish, so no projective infinity root survives either. This reasoning never divides by a reduced \(\Psi(K)\). The remaining proportional-to-\({\cal D}\bar R_T\) case is cut by the pure ordered test below.

On all eight regular fields both model rows are evaluated at the recovered \(T\), with \(f\) a unit. At least one padded \(s\)-leader is a unit; the common divisor is monic linear. This makes the actual rescaled \(K_0\) integral with known residue. On these eight fields and on the four proportional restore fields, \(H(1)\) is a unit and the cubic coefficient of
\[
                         H(1)K-K(1)H
\]
is a unit in the selected normalization. Since \(w=1\) and \(K=\zeta H+dQ_3\) with \(d\ne0\), this is the true cubic hull projectively. Its monic normalization is integral. Divide by \(X-1\) to get the monic \(X^2+uX+v_0\), where the actual first two clocks satisfy \(z=-u-y\). Its gcd with \(P_5(c,y,-u-y)\) is one on all twelve fields. The cut excludes either order even under coalescent residue roots; it does not use a numerical square root or a clock symmetry.

Run the [same shared replay](sdirk16-weak-mean-late-missing-old-clock.py) with `--literal-missing-fifth-fourth-one` for the common proportional guard and literal fourth one, or `--literal-missing-fifth-third-one` for literal third one and its full projective restores. Both use the same sealed model and formal first-two projection. The four previous replay modes have exact stdout parity.

## Residual terminal missing-third chart: the zero-correction branch

**Result.** Retain the guarded real strict ordinary-order-ten width-sixteen causal six-group sealed head, exact feed, protected isolation, redirects, weighted adjoint, distinct old rows before fresh rows, nonzero pooled weights and fresh shares, and the zero-mean unique missing literal third old defect \(c=b\). Keep the residual paid one-label transport and actual terminal \(T=c\). If \(y,z,w\) are the actual first three live clocks, the branch \(\eta=0\) defined below is impossible for every order of the other clocks. This is the separate zero-\(\eta\) exclusion. The nonzero-\(\eta\) orders, including the common-factor case, are covered below.

### A paid terminal divisor

Use \(J=\int_0^X,\ \mu=J-I,\ \Lambda_c(F)=\mathcal M((X-c)\mu F)\). Let \(R=R_c\) be the true normalized terminal quartic model. At its own clock its read is \((1-\kappa_c)R(c)=1/q_c\), so \(R(c)\ne0\). The true group unit vanishes off the terminal and has correction proportional to \((X-c)\kappa\). Thus an actual affine polynomial \(D\), with \(D(c)=R(c)\), satisfies \(R(x)=D(x)\kappa_x\) at every off-terminal label \(x\). This uses no division at any off-terminal label.

Let \(Q_3=(X-y)(X-z)(X-w)\) and let \(K\) be the cubic-or-lower with \(K(c)=1\) and \(K(x)=\kappa_x\) at those three distinct sites. The four known zeros give an exact polynomial identity
\[
                       D K-R=\eta(X-c)Q_3.
\]
The strict primitive of its true old-null cubic input is supported only at the last two sites because the first three inputs are zero. Its model is \(\mu K\) through length four. The paid left row with mark \(X-c\) sees the unit diagonal and no strict contribution on this support: the only possible strict destination is \(c\). Hence \(\Lambda_c(\mu K)=0\). This does not assume the actual fourth input of \(K\) vanishes.

Suppose \(\eta=0\), so \(DK=R\). If \(D\) is constant, \(R\) has degree at most three and \(K=R/R(c)\). Thus \([X^4]R=0\) and \(\Lambda_c(\mu R_{\le3})=0\), using the cubic truncation only so the observation stays within degree six of \(\mathcal M\). These old polynomials are coprime in the legal sealed residue at 1019, and the quadratic quartic-leader row attains its unit full old degree. There is no constant \(D\) in this branch.

For nonconstant \(D\), its root \(r\ne c\) satisfies \(R(r)=0\), and
\[
 U(X;r)=\frac{R(X)-R(r)}{X-r},\qquad
 K=\frac{c-r}{R(c)}U,\qquad \Lambda_c(\mu U)=0 .
\]
Use the padded \(r\)-resultant of \(R(r),\Lambda_c(\mu U)\) at degrees \(4,3\). Their coefficient old degrees are at most \(2,3\), so the old cap is \(3\cdot2+4\cdot3=18\). It is attained with unit leader 42 at 1019, making every actual old \(c\) integral. Both polynomials and the resultant use only the established sealed model with rational primitive denominators.

### All finite and reciprocal lifts

The complete old residue factors have degrees and multiplicities \((1,1),(1,1),(2,4),(8,1)\). On the degree-two field both padded \(r\)-leaders vanish, but the two finite \(r\)-polynomials are coprime. If \(r\) reduces to infinity, the exact identity
\[
                (1-X/r)R(c)K=(1-c/r)R(X)
\]
shows coefficientwise that \(R(c)K\) is integral and reduces to \(\bar R\). Indeed solve its coefficients from the constant upward, using the unit constant term on the left. Since the \(r^4\) leader vanishes in this residue, \(\bar R\) has degree at most three. The true \(\Lambda_c(\mu(R(c)K))=0\) therefore requires the same truncated cubic row as in the constant-\(D\) test. That row is nonzero modulo this degree-two factor of the quartic-leader polynomial. This reciprocal restore makes no division by a potentially vanishing reduced \(R(c)\).

On the three other fields the actual \(r\) is integral by the unit quartic lead and its common divisor is linear. Both \(R(c)\) and \(c-r\) are units, so \(K\) has its recovered residue above. Use the already paid pure quintic \(P_5\), terminal \(F_{\rm m}\), and exact universally saturated first-clock projection
\[
 Y_{12}(y)=\operatorname{Res}_{z,[5,2]}(P_5,F_{\rm m})/[y^4(y-c)^8].
\]
Exact interpolation of this degree-at-most-12 projection certifies its unit top coefficient on all three fields. Thus the actual \(y\) also reduces finitely. The real first-two Cramer ratio gives the additional cleared row \(c^2 p_0 K(y)+y^2p_1=0\), since the actual \(\kappa_y=K(y)\). Its padded \(z\)-resultant against \(F_{\rm m}\) uses pads \(3,2\). Its degree in \(y\) is at most \(2\cdot5+3\cdot4=22\), from the true degrees of \(p_0,p_1,F_{\rm m}\) and the cubic \(K\). Interpolation on 23 exact nodes therefore computes the full polynomial, not a point test. Its gcd with \(Y_{12}\) is one in each field, so no actual ordered first pair remains. No reduced \(p_0\) or second-clock pivot is inverted.

Run the [shared late missing-third replay](sdirk16-weak-mean-late-missing-old-clock.py) with `--terminal-c-zero-eta`. The old pad and lead are 18/42, with finite \(r\) fields \(1,1,8\) and a reciprocal restore of degree two. The previous modes retain their exact outputs; this uses the same padded determinant as the matching-terminal/penultimate-one mode.

## Residual terminal missing-third chart: three literal old scalar fibres

**Result.** Keep the guarded real strict ordinary-order-ten causal six-group width-sixteen sealed-head chart, with the actual unique literal third old defect \(c=b\) missing, \(M\mathbf g=0\), and terminal \(T=c\). Use the established residual anchors and one-label transport. None of
\[
                    V_c(c)=0,\qquad \Phi(R_c)=0,\qquad R_c(1)=0
\]
is possible. Here \(\Phi(X^j)=j!\) and \(R_T,V_T\) are the published sealed five-moment models. This old-fibre result makes no assumption about the order of literal 1 after the first two, the penultimate clock, the affine terminal correction determinant, or whether that affine polynomial shares a root with \(R_c\). It is independent of both regular terminal placements and does not close arbitrary remaining common-factor terminal cases. In particular a nonconstant affine terminal correction whose root is literal 1 and also a root of \(R_c\) is excluded here.

### A monic first-clock field and a second clock without a leading-degree assumption

The literal old polynomials above have degrees at most \(5,2,2\), respectively, immediately from the coefficients of \(V_T,R_T\). At the legal sealed place 1019 they attain these degrees, giving unit old leaders. Their complete simple residue factor degrees are \((1,1,3),(1,1),(1,1)\). Thus every actual old parameter entering this proof has a finite reduction in one of seven fields, with no identification of a reduced and actual old abscissa.

Use the previously paid pure \(P_5(c,y,z)\), matching \(F_{\rm m}(c,y,z)\), and universally saturated projection
\[
 Y(y)=\operatorname{Res}_{z,[5,2]}(P_5,F_{\rm m})/(y^4(y-c)^8).
\]
The exact monic-factor saturation is already proved, and \(\deg_y Y\le12\). On every field thirteen exact nodes give its whole coefficient vector, with a unit \(y^{12}\) coefficient. Hence the actual first \(y\) is integral. Pseudo-divide \(P_5\) by \(F_{\rm m}\) in \(z\), with padded degrees \(5,2\). If \(A\) is the quadratic coefficient of \(F_{\rm m}\), the polynomial identity is \(A^4P_5=S F_{\rm m}+B_1 z+B_0\). Its reduction is computed in the monic quotient by \(Y\). In every field \(B_1\) is coprime to \(Y\). Consequently the actual second \(z=-B_0/B_1\) is integral and this graph recovers its residue on **every** first-clock component. This does not invert the quadratic \(F_{\rm m}\) leader, nor does it presume squarefree first-clock factors or guess a second-root choice.

### The existing cleared terminal row suffices

Use the same Cramer and old-source polynomials \(d,n_y,n_z,L,N\) and scaled hulls as in the existing finite-old theorem:
\[
 B_5^*=(X-y)(X-z)(X-c)(X-1)(LX-N),\qquad
 \lambda=\mathcal M(B_5^*),\quad \nu=\mathcal M(XB_5^*),\quad
 B_6^*=B_5^*(\lambda X-\nu).
\]
The physical ratios are \(\kappa_j=n_j/d\) for \(j=y,z\) and \(a=N/L\), with the actual nonzero Cramer and source guards already paid. The true own-coordinate cut, multiplied without dividing its reconstructed scale, is
\[
 V=\bigl[d(z-y)D_c^*-n_y(z-c)D_y^*-n_z(c-y)D_z^*\bigr]R_c(c)
            -d(z-y)(B_6^*)'(c),\qquad
 D_j^*=\mathcal M(B_6^*/(X-j)).
\]
Here the quotients are by exact displayed linear factors; no resultant denominator is used. If the five proposed sites \(y,z,c,1,a\) are distinct, the scalar rule recovers the sixth from \(\nu/\lambda\) and the actual terminal read gives \(V=0\), by the same cardinal comparison as the earlier theorem. If there is old-label reuse, we do not assert that normalization is still valid. Instead the common necessary polynomial is
\[
                          J=(z-1)(Ly-N)(Lz-N)V=0.
\]
Those factors retain every possible relevant reuse regardless of whether or not it was already anchored away. This remains an actual polynomial necessity even when \(L\), \(d\), a scalar completion numerator, or a Cramer numerator has **zero reduction**.

Evaluate this \(J\) only in the monic \(Y\)-quotient using the recovered graph. In all seven fields \(\gcd(J,Y)=1\), giving the contradiction. This is stronger than a list of successful nonzero-pivot lifts; in fact the two \(\Phi(R_c)\) fields include reduced roots where the old-source pivot is zero. No branch is lost at that reduction. These are bounded joint polynomial tests, not tests at selected real endpoints.

Run the [shared late missing-third replay](sdirk16-weak-mean-late-missing-old-clock.py) with `--terminal-c-old-poles`. It uses the existing homogeneous terminal cut and the same head and first-two providers, and checks all seven residue fields. All previous modes retain their exact outputs.

## Residual terminal missing-third chart: the regular nonzero-correction orders

**Result.** In the same guarded real strict ordinary-order-ten width-sixteen causal six-group sealed head, keep \(M\mathbf g=0\), only the literal third old defect \(c=b\) missing, and actual terminal \(T=c\). Let \(y,z,w,v,\tau,c\) be the actual order. The earlier anchors exclude literal \(1\) at \(y,z,\tau\), so either \(w=1\) or \(v=1\). The two exact projections below exclude both orders when \(\eta\ne0\) and \(V_c(c)\Phi(R_c)\ne0\), including when the actual affine \(D\) shares a root with \(R_c\). The quantities \(D,\eta\) are those from the terminal zero-correction proof above. There is no unrestricted bound.

### The true rank relation and actual cofactor model

Write \(R=R_c\), \(\Phi(X^j)=j!\), \({\cal D}F=F'+F''+F'''+F''''\), \(\mu=J-I\) so that \(\mu{\cal D}F=F-\Phi(F)\) on \(\mathcal P_4\). As in the separate terminal analysis, the actual terminal read gives \(R(c)\ne0\) and the true off-terminal relation \(R(x)=D(x)\kappa_x\) for one affine polynomial \(D\) with \(D(c)=R(c)\). The unique cubic-or-lower \(K\) takes value one at \(c\) and equals \(\kappa\) on the first three clocks \(y,z,w\). For \(Q_3=(X-y)(X-z)(X-w)\), the four zeros give
\[
 D K-R=\eta(X-c)Q_3 .
\]
The actual strict primitive of \(F(K)\) vanishes at the first **four** clocks (the first three inputs vanish), and the paid primitive comparison is \([(S-I)F(K)]_x=\mu_x K-\kappa_x h_K(x)\) with \(h_K\) affine and \(h_K(c)=\mu_c K\). Multiplying the genuine first-four equalities by \(D(x)\), and using the extra equality at \(c\), yields a degree-at-most-five polynomial with five zeros:
\[
 D\mu K-Rh_K=\omega(X-c)(X-v)Q_3.
\]
The multiplication never divides by a response. Eliminating \(Q_3\) and setting \(\beta_0=\omega/\eta\) and \(L_0=h_K-\beta_0(X-v)\) gives
\[
 D(\mu K-\beta_0(X-v)K)=R L_0 .
\]
If \(D\) is nonconstant and coprime to \(R\), it divides \(L_0\). If \(D\) is constant, \(\eta\ne0\) forces \(\deg R=4\) in the first identity, so degree comparison makes \(L_0\) constant.

The same conclusion holds for a common factor. Let \(r\) be the root of the nonconstant \(D\), and suppose \(D\mid R\). Then \(H=R/D\) is a cubic-or-lower polynomial, \(H(c)=1\), and \(H(x)=\kappa_x\) at every off-terminal clock except possibly \(r\). If \(r\notin\{y,z,w\}\), or if \(H(r)=\kappa_r\) there, then \(K=H\) by interpolation and \(\eta=0\). Thus \(r\) is one of the first three actual live clocks and its response differs from \(H(r)\).

On \(\mathcal P_4\) let \(\Psi(F)=\mathcal M((X-c)(X-\tau)F)\). The terminal moments give \(\Psi(R)=0\), and the actual support of the strict primitive on \(\tau,c\) gives \(\Psi(\mu K)=0\). The scalar quadrature through degree six and the four paid zero moments of \(\kappa\) also give
\[
 \begin{aligned}
 \Psi((X-v)K)
 &=\sum_x q_x (x-c)(x-\tau)(x-v)\kappa_x=0,\\
 \Psi(H)
 &=q_r(r-c)(r-\tau)\bigl(H(r)-\kappa_r\bigr)\ne0.
 \end{aligned}
\]
The first line uses \(K=\kappa\) on the first three clocks and the zeros of the three marks on the other clocks. The second subtracts a zero quadratic moment of \(\kappa\), leaving only the active difference at \(r\); here \(q_r\ne0\) and \(r\notin\{c,\tau\}\). Therefore cancellation of \(D\) in the polynomial identity gives \(0=\Psi(HL_0)=L_0(r)\Psi(H)\), since \((X-r)H\) is proportional to \(R\). Hence \(L_0(r)=0\), so \(D\mid L_0\) without any root simplicity or leading-degree assumption.

In every case the quotient \(L_0/D\) is constant. Thus
\[
                    \mu K\in\operatorname{span}(R,(X-v)K). \tag{1}
\]
Here \(\mu K\ne0\); \(\Phi(\mu K)=0\) and \(\Phi(R)\ne0\) show the coefficient of \((X-v)K\) in (1) is nonzero.

The paid primitive functional \(\Lambda(F)=\mathcal M((X-c)\mu F)\) kills \(R\) by the terminal moments and kills \(\mu K\) because \(c\) is the only possible strict destination from the support \(\{\tau,c\}\). Thus \(\Psi,\Lambda\) both kill \((X-v)K\), valid for the two physical orders and with no further restriction on \(D\).

The normalized penultimate model lies in \(R_\tau+\beta V_c\). It must vanish at \(c\) by its true group read and \(1-\kappa_c\ne0\). Thus for \(v_c=V_c(c)\ne0\) it equals \(P/v_c\) with
\[
 P=v_cR_\tau-R_\tau(c)V_c .
\]
The strict primitive model \(\mu K\) lies in \(\operatorname{span}(R,P)\), with a nonzero penultimate component since \(\Phi(R)\ne0\). The two endpoint models are independent by their ordinary normalized moments at distinct \(\tau,c\). Thus \(K\) scales the explicit polynomial
\[
   K_*={\cal D}\,[\,\Phi(R) P-\Phi(P)R\,].
\]
No scalar interpolation by an assumed weighted tap is used.

### Literal fourth one: two small exact projections and named factors

Let \(C=(X-1)K_*\), \(Q_0=\Psi(C)\), \(Q_1=\Lambda(C)\), and \(W\) the minor on coefficient columns \(0,2,3\) of the rows \(R,\mu K_*,C\). The true equations give all three zero. \(R,V_c\) have old coefficient degrees at most two and one, \(P\) at most five, \(K_*\) at most seven. The \(\tau\)-pads are \(3,2,4\) for \(Q_0,Q_1,W\), with old degree caps \(8,8,16\). Thus the padded \(\tau\)-resultants of \(Q_1\) against \(Q_0\), and against \(W\), have old caps \(40,64\), respectively.

The common divisor \(A\,v_c^2 f^2\), with \(A=R(c)\), \(f=\Phi(R)\), is exact in characteristic zero. The three old factors have degrees \(6,5,2\), each squarefree and pairwise coprime by full-degree legal 1019 tests. At a prime of \(A\), set \(\tau=c\): then \(P=v_cR\), so \(K_*=0\) gives a common finite root of each determinant, paying one factor. At a prime of \(v_c\) the reduced \(K_*\) is a polynomial multiple of the quadratic \(R_\tau(c)\). All three necessary rows therefore have that common factor in \(\tau\). At a prime of \(f\) the reduced \(K_*\) equals \(-\Phi(P){\cal D}R\), giving the same property for the quadratic \(\Phi(P)\). Their quadratic leaders are units at the corresponding primes, certified by coprime legal residues with full-leading old \(v_c,f\). Hence in each of the last two cases the padded Sylvester row span has corank at least two, giving two powers of its old prime. These divisibilities depend neither on \(\tau\)'s physical label nor on a coincidence of residue clocks.

In the actual scope \(A v_c f\ne0\), so removing this exact divisor retains every physical old root. The two raw caps are attained at 1019 with leaders \(222,133\); the quotients attain old degrees \(20,44\), with leaders \(365,159\). Their residue gcd is one, ruling out any shared actual root: their coefficients are integral by exact division by the unit-leading divisor, and either unit full leader forces a finite old reduction. No exceptional old residue field was dropped on the basis of overlap with a forbidden number.

### Literal third one: the true rank pencil and ordered lift

For \(\Gamma(F)=\mathcal M(\mu F)\) and \(B(F)=\mathcal M((X-c)F)\), define
\[
 \Psi(F)=\mathcal M((X-c)(X-\tau)F),\quad
 L(F)=\mathcal M((X-c)\mu F),\quad
 U(F)=v_c\mathcal M((\tau-X)\mu F)+s_c B(F).
\]
The first two annihilate \(R,P\) as the same actual endpoint support rows. For the last, \(U+v_c L=(\tau-c)v_c\Gamma+s_c B\). This kills \(R\) since \(\Gamma(R)=B(R)=0\), and kills \(P\) since \(\Gamma(P)=-s_c\), \(B(P)=(\tau-c)v_c\). Thus all three rows on the two columns \(K_*,XK_*\) annihilate \((-v,1)\). Denote their \(2\times2\) minors by \(W_0,W_1,W_2\) in order \(\Psi\wedge L,\Psi\wedge U,L\wedge U\). This rank test has no pivot in the actual unknown \(v\).

### Exact old factors and retained old caps

The bidegree caps in \((\tau,c)\) for the minors are respectively \((5,16),(6,20),(6,20)\). Indeed \(K_*\) has caps \((2,7)\), the \(\Psi\) and \(L\) entries have old cap eight and the \(U\) entries cap twelve. For the \(\tau\)-cap of \(W_1\), with \(B_i=B(X^iK_*)\), the potentially highest term of the wedge between \((B_1-\tau B_0,B_2-\tau B_1)\) and \(s_c(B_0,B_1)\) cancels exactly. The remaining \(v_c\)-part of the \(U\)-row has \(\tau\)-cap three. Therefore the padded resultant of \(W_0\) against either \(W_1\) or \(W_2\), in \(\tau\) at pads \(5,6\), has old cap \(6\cdot16+5\cdot20=196\).

Each contains the exact old factor \(A^6 v_c^{12} f^8\). The old factors are pairwise coprime and simple of degrees \(6,5,2\), with full-degree and quadratic centre guards certified at the legal sealed place 1019. Here is the local calculation at their primes, using the [monic-factor resultant lemma](SDIRK16-MASKED-ONE-TWO-NEW-STARTS.md#exact-local-factors-and-restored-old-fibres): if polynomials belong to \((\pi,Q)^m,(\pi,Q)^n\) over the old prime and the local \(Q\) is monic of degree \(d\) (with sufficient padded degrees \(dm,dn\)), the resultant pays at least \(dmn\) powers of \(\pi\). The same estimate follows by summing at the simple local centres.

* At an \(A\)-prime set \(I=(A,\tau-c)\). \(K_*\in I\), since \(K_*(\tau=c)=-A{\cal D}(fV_c-\Phi(V_c)R)\). Moreover \(s_c\in I\), so \(U+v_c L\) evaluated at the \(K_*\) columns belongs to \(I^2\) by the displayed formula. Thus \(W_0\in I^2\), \(W_1+v_c W_0,W_2\in I^3\). Adding the multiple of lower-degree \(W_0\) leaves its padded resultant with \(W_1\) unchanged. The one centre pays six.
* At a \(v_c\)-prime, \(K_*\in I=(v_c,R_\tau(c))\) by the formula for \(P\). Both prefactors of \(U\) belong to \(I\), so \(W_0\in I^2,\ W_1,W_2\in I^3\). The common quadratic \(R_\tau(c)\) has unit lead and simple residue roots, paying twelve.
* At an \(f\)-prime, \(K_*\in I=(f,\Phi(P))\). Every row is linear in this input, so all three minors belong to \(I^2\). The quadratic \(\Phi(P)\) has unit lead and simple residue roots, paying eight.

These exact divisions take place before any arithmetic lift. No physical old \(A v_c f\) is zero in this scope. At 1019 the raw caps 196 attain leads \(913,291\); the quotients attain 84 with leads \(1005,596\). Thus all actual old roots reduce finitely and the joint degree-56 residue gcd is complete (two simple factors of degrees 11 and 45).

### Ordered early read at the literal third clock

In both fields a padded \(\tau\)-leader among the three true minors is a unit and the common divisor in \(\tau\) is linear. Hence the actual \(\tau\) is integral with the recovered residue. Write \(k_c=K_*(c)\), \(k_1=K_*(1)\); both and \(R(1),R(c)\) are units on those two lifts. In the actual chart \(D(1)K(1)=R(1)\) because \(w=1\) is among the first three actual reads. This remains true in the common-factor case, and \(D\) is recovered without dividing the polynomial:
\[
 D_*(X)=(1-c)A k_1+(X-c)(R(1)k_c-Ak_1)=(1-c)k_1D(X).
\]
Consequently
\[
 \frac{D_* K_*-(1-c)k_1 k_c R}{(X-c)(X-1)}
                = (1-c)k_1 k_c\,\eta (X-y)(X-z)
\]
is exact. The quotient is formed monically, first at \(c\) then at 1; its quadratic leader is a unit on both fields. This makes the actual monic early hull \(X^2+bX+a\) integral. Its gcd with the true first-two pure \(P_5(c,y,-b-y)\) is one on both fields. Both chronological orders and any coincident reductions are kept by the monic gcd test. No tap, orientation guess, or residue collision filter is used.

Run the [same shared replay](sdirk16-weak-mean-late-missing-old-clock.py) with `--terminal-c-fourth-one-regular` or `--terminal-c-third-one-regular`. The historical selector names are unchanged: both verify the same sealed moment rows, cubic pencil and ordered lifts. No new replay is needed for the common-factor step.

### Scope ledger for the causal six-group head

**Theorem.** A real strict SDIRK tableau of ordinary order ten cannot have sixteen stages in this sealed causal six-group design. Keep the designated protected seven-row head, actual feed and redirects, protected isolation, weighted adjoint, three old rows preceding all fresh rows in the unit reverse primitive, and six distinct live groups off the protected hull with nonzero pooled masses and fresh shares. The old clocks \(1,a,b\) are pairwise distinct among those groups, and literal clocks agree within each group. No numerical ordering of the clocks, prescribed decoder, invertible old frame, or link between the old and live chronologies is assumed.

* The [nonzero grouped mean](SDIRK16-THIRD-OLD-KERNEL.md#completion-of-the-fixed-head-nonzero-mean-chart) is already excluded, with or without a paid short kernel.
* If \(M\mathbf g=0\), the [decoder-free theorem](sdirk16-ap-spacing.md#a-formulation-without-prescribing-a-decoder) excludes \(ML\mathbf g=0\) and reduces the all-nonzero old defects to it. When both later old defects vanish and \(ML\mathbf g\ne0\), the [independent-mean proof](sdirk16-ap-spacing.md#exclusion-of-the-final-both-missing-placements) applies unless \(M\mathbf d=\alpha ML\mathbf g\). In that case the [actual-proportional](SDIRK16-WEAK-MEAN-DEPENDENT.md#reproduce-the-complete-both-missing-last-exclusion) and [nonproportional](#reproduction-and-scope) proofs separate whether \(\mathbf d-\alpha L\mathbf g\) lies in \(\mathbb R\mathbf g\), exhausting the sparse alternatives.
* The [literal second-old zero](#exactly-one-missing-old-defect-literal-second-old-zero) is excluded separately. When only the third old defect is missing, the [early anchors](#exactly-one-missing-old-defect-anchored-literal-third-old-zero) and the actual fourth and fifth exclusions force \(T=c=b\). The literal-one exclusions at the first, second and penultimate groups leave \(w=1\) or \(v=1\). The zero-correction and old-pole exits pay the remaining guards, and the two nonzero-correction projections above cover every affine \(D\) by (1). Finiteness of the old parameter alone is not used as a census.

These conclusions apply to one protected head and its stated causal architecture, not to other heads, interleaved old and fresh reverse rows, repeated or zero-mass live groups, or unrestricted width sixteen. The real strict SDIRK10 interval remains **15–17**. The final common-factor step is analytic and uses the existing exact replay unchanged; this is not a new Lean theorem.
