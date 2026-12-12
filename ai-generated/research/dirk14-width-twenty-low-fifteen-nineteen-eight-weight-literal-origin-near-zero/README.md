# No rank-five weighted literal-origin tableau at residue \(6\) of seventeen

In the normalized real width-twenty DIRK14 seven-pair chart with ranks
\((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\), suppose there are eight
physical ordinary weights and the literal first class is weighted.
Write the seven nonzero weighted clocks as the roots of
\(W_\theta=J_7+\theta J_6\), as in the
[one-parameter chronology](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-parametric-chronology/README.md).
There is **no tableau in this chart** if \(\theta\) is integral at a
place above \(17\) and reduces to \(6\). There is no assumption
on the Galois group or the degree of the parameter field.

In particular a rational parameter in this chart must give a
reducible proper hull and must have projective residue \(-1\) or
\(\infty\) at \(17\). The other two residues are not excluded by
this result, and the unrestricted real stage-count interval is
unchanged.

## 1. Actual stage roles and integral interpolation

At residue \(6\) the normalized proper polynomial reduces to a
square-free product of \(x\) and an irreducible sextic. The
[all-role residue screen](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-rational-reducibility/README.md)
already excludes every tuple of five that omits the lift of zero.
Here \(\rho\) is the unique actual proper root reducing to zero.
It is nonzero and has positive valuation; all other proper roles
are units, with pairwise unit differences. We treat every possible
placement of \(\rho\) among the actual first five labels.

The scalar-band columns \(\mathcal JP,\mathcal J(xP)\), first-fourth
equations and regular single-completion conditions are the ones in
the [finite-spectrum proof](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-finite-parameter-spectrum/README.md)
and its [all-role extension](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-rational-reducibility/README.md#2-one-true-completed-pair-masked-or-unmasked).
Every time the proper role \(\rho\) occurs in a determinant, its
row can be multiplied by \(1/\rho\) **before** reduction. On that row
\(v_\rho/\rho=J_6(\rho)\) reduces to \(7\). The primitive columns for
\(P=x\prod_{r\text{ first five}}(x-r)\) and \(xP\), divided by \(\rho\)
on that row, reduce to zero. Indeed substitution of \(x=\rho z\)
exhibits a factor \(\rho^3\) in \(\mathcal JP(\rho)\).
No statement about order conditions for a reduced tableau is used.

For the full fifth mark let \(\ell_r\) be the cardinal on the nodes
\(0\) and the five proper labels. For the small node use the
polynomial \(\rho\ell_\rho\); its reduction is
\[
                 x\prod_{r\ne\rho}\frac{x-r}{-r}.
\tag{1}
\]
Thus the coefficient of this cardinal in the scaled mark is the
same head coordinate \(h_\rho/\rho\) used on the scaled row.
All other cardinals are integral, including when two omitted
factors coalesce at zero. Every adapted cardinal still vanishes
at zero, so the divided primitive of either full mark on the small
row reduces to zero when the new head coordinates are treated
as polynomial variables. This is a coefficient identity; it
does not assume the unknown fifth head is integral.

For the first-three Hermite primitives, write \(c_r\) for the
cardinal on zero and the first three proper nodes, and \(f_r,m_r\)
for the derivatives of
\(c_r^2(1+2c_r'(r)(r-x))\) and \(c_r^2(r-x)\).
This is the same calibration as in the finite-spectrum proof.
When one of the first three nodes is \(\rho\), the polynomials
\(\rho^3f_\rho,\rho^2m_\rho\) are integral. In particular
with \(\bar w(x)=x(x-t)(x-u)/(tu)\) on setting the small first
label to zero, their reductions are \((-2x\bar w^2)'\) and
\((-x\bar w^2)'\). This follows directly from
\(c_\rho=\rho^{-1}w\) and
\(c_\rho'(\rho)=\rho^{-1}+(\rho-t)^{-1}+(\rho-u)^{-1}\).
All primitive denominators used below are units at seventeen.

## 2. One of the first three heads is zero

Name the dead label \(t\) and the two live labels \(a,u\), in
either order. Use arbitrary homogeneous live head coordinates
\(h_a,h_u\), rather than setting \(h_a=1\). In the
[early-dead calibration](../dirk14-width-twenty-low-fifteen-nineteen-five-clock-gauss-first-three-live/README.md#3-the-first-three-calibration),
the quantities \(U_\phi,U_\psi\) have endpoint values
\(h_u\mathcal J\phi(a),h_a\mathcal J\phi(u)\), and the analogous
ones for \(\psi\). Set \(p_0=h_am_a+h_um_u\). The same exact
fourth equations give
\[
  h_dD=h_ah_uN,\qquad
  R_4\coloneqq X(p_0(d)D+h_ah_uN)-\mathcal Jp_0(d)D^2=0 .
\tag{2}
\]
The factors of the scalar fifth determinants are especially useful.
Expand along their first three columns after multiplying the
fourth row by \(D\). The fifth slope has the factor \(h_ah_u\),
and its residual is the sum of the three terms with head rows
\((a,u,e),(a,d,e),(u,d,e)\), times \(D,h_aN,h_uN\), respectively.
The fifth constant has the factor \((h_ah_u)^2\); its residual
uses head rows \((a,u,d)\) and an extra \(N\).
Each cofactor is the signed Vandermonde of the three specified
clocks times the two-column determinant of the \(v\) and
primitive entries on the remaining rows. This description also
shows the indicated factors after known row scalings.
Eliminating the fifth head and cancelling \((h_ah_u)^3\)
gives a homogeneous degree-one equation in the two live
heads. The true heads are nonzero, so cancelling this factor is
valid before reduction.

* If \(\rho=t\), divide both scalar probes by \(\ell_0=\mathcal J G(t)\),
  where \(G=x(x-a)(x-t)(x-u)\). Under \(x=\rho z\),
  \(\ell_0/\rho^3\) reduces to \(-au/6\), a unit. The ratios
  \(\ell_1/\ell_0,\ell_2/\ell_0\) vanish in residue, so the
  new scalar probes reduce to \(xG,x^2G\). Both marked basis
  terms are integral. Scale the dead row by \(1/\rho\) in
  the fifth determinants.
* If \(\rho=e\), the fourth unchanged coefficients are integral.
  Scale the fifth row by \(1/\rho\) and use its head coordinate
  \(h_e/\rho\). The linear elimination does not divide by that
  coordinate.
* If a live label is small, name it \(a=\rho\) and use
  \(h_a=\rho^2 A\), \(h_u=U\). The fourth \(p_0\) is integral
  by the scaled Hermite formula. The two affine primitives
  \(U_\phi,U_\psi\) have a factor \(\rho^2\) because
  \(\mathcal J\phi(\rho),\mathcal J\psi(\rho)\) have a factor
  \(\rho^3\). Use \(D/\rho^2,X/\rho^2\) in (2), substituting
  \(h_d(D/\rho^2)=AUN\). In the fifth determinants the normalized
  small head is \(\rho A\). After cancelling the live heads
  \(A,U\), the constant residual has an extra factor \(\rho\).
  Cancel that known factor in the eliminated equation. In the
  reduced slope only the \((u,d,e)\) term survives.
* If \(\rho=d\), use the more precise fourth cancellation below.

In each of the first three cases, the scaled fourth cubic and
fifth linear equation have no common projective root in residue,
as checked by the replay. Normalize the pair of adapted live
heads by an entry of least valuation, allowing either residue
coordinate to vanish. The projective check therefore applies
even if the earlier affine head parameter was nonintegral.

### The small fourth label with one dead head

For \(f=\phi,\psi,p_0\), write \(f=x(f_0+xf_1+\cdots)\).
At \(d=\rho\) put \(D_1=D/\rho\), \(X_1=X/\rho^2\) and
\(N_1=N/\rho^4\). The last ratio is integral because the
linear terms in \(\phi,\psi\) give the same factor \(1/2\)
in both primitives. More precisely,
\[
 \overline{N_1}=(\phi_1\psi_0-\psi_1\phi_0)/6,\qquad
 X_2\coloneqq (X_1-D_1/2)/\rho,\qquad
 \overline{X_2}=(\psi_1U_\phi-\phi_1U_\psi)/6 .
\tag{3}
\]
With \(M=p_0(\rho)/\rho\) and
\(M_1=(M/2-\mathcal Jp_0(\rho)/\rho^2)/\rho\),
the exact fourth equation after division by \(\rho^5\)
is
\[
                  D_1(MX_2+D_1M_1)+\rho X_1 h_ah_uN_1=0 .
\tag{4}
\]
In the fifth determinants multiply the \(d\)-row by \(D_1\)
and divide it by \(\rho\); its head entry is now
\(h_ah_u\rho^2N_1\). The same cofactor expansion gives the
fifth equation
\[
                       N_1\bigl(D_1 A_1+\rho^2 N_1 B_1\bigr)=0 .
\tag{5}
\]
Here \(A_1\) is the cross-product of the two
\((a,u,e)\) slope cofactors with the two constant cofactors,
and \(B_1\) uses \(h_a,h_u\) times the other two slope
cofactors, with the same signs. Both are integral. The
replay verifies \(\overline{N_1}\ne0\) and \(\overline{A_1}\ne0\).
Substituting \(D_1=-\rho^2N_1B_1/A_1\) in (4) permits an
exact division by \(\rho^2\). Its reduction, together with
\(\bar D_1=0\), implies
\[
        \overline{X_2}\bigl(\overline{A_1}h_ah_u-
                          \overline{B_1}\,p_{0,0}\bigr)=0 ,
\tag{6}
\]
where \(p_{0,0}=\overline{p_0'(0)}\). The two homogeneous
equations have no common projective root. This uses one more
exact division only after (5) has paid its power of \(\rho\).

## 3. The first three heads are all nonzero

The same fifth algebra is used in each case, after the fourth
valuation or the change of scale specified below. For a regular
configuration with no completion, the two compensated full
marks have zero actual output through the fifth, so their
determinants may be added to the no-completion conditions.
For a completion, the paired diagonal and feedback conditions
apply to either physical pair type. Eliminate the fifth
head against both scalar linear equations by homogeneous
substitution. Neither that head nor the clock of the completion
is presumed integral unless an explicit identity below makes
the clock integral.

### Small fifth

The original fourth valuation uses only unit clock differences
and the scalar fifth determinants, updated by dividing their
small row by \(\rho\); it earns \(L=1\).
Put \(\widehat\eta=h_e/\rho\). For each scalar polynomial in
the grade-six fifth equations, use its value at \(e\) divided
by \(\rho\), and likewise its primitive divided by \(\rho\).
These reduce to the polynomial's derivative at zero and to
zero, respectively. The extra fifth tap in the marked equation
is divided by \(\rho\), and the full marked determinant, with
its small row divided by \(\rho\), uses the same scaled tap.
Thus eliminating the fifth diagonal and this tap gives exactly
the rescaled fifth equations used in the replay. Formula (1)
handles the fifth card, and the earlier proper rows of both
marked columns use the resulting scaled coefficient
\(\widehat\eta\). Both regular fifth ideals have empty residue
varieties.

### Small fourth

Normalize the first three heads by one of least valuation.
For \(d=\rho\), use the integral quantities
\[
 \begin{aligned}
 F_1&=\phi(d)/\rho,& L_1&=\chi(d)/\rho,& p_1&=p_0(d)/\rho,\\
 F_2&=\bigl(\mathcal J\phi(d)/\rho^2-F_1/2\bigr)/\rho,&
 L_2&=\bigl(\mathcal J\chi(d)/\rho^2-L_1/2\bigr)/\rho,&
 p_2&=\bigl(\mathcal Jp_0(d)/\rho^2-p_1/2\bigr)/\rho .
 \end{aligned}
\tag{7}
\]
They reduce to first derivatives and negative second
derivatives divided by \(12\), respectively. Set
\(H_0=h_d/\rho\) and \(\mu=\delta_d-\rho/2\).
The true fourth equations have a monic-up-to-sign eliminated
quadratic for \(H_0\), using \(F_1,L_1,p_1\).
Hence \(H_0\) is integral, and the equations imply
\[
 \begin{aligned}
   \mu F_1&=\rho^2 F_2-H_0, &\qquad \mu L_1&=\rho^2L_2,\\
   \mu(p_1+H_0-\rho F_1/2)&=\rho^2(p_2-\rho F_2/2).
 \end{aligned}
\tag{8}
\]

If \(\nu(\mu)<2\nu(\rho)\), (8) gives
\(\bar L_1=0,\ \bar H_0=-\bar p_1\).
The case \(\bar F_1=0\) fixes a projective three-head line
and fails the scalar fifth test. Otherwise \(F_1\) is a unit.
Pivot now with
\[
 \sigma_*=\psi(d)/\phi(d)=d+L_1/F_1,\qquad
 Y_*=(p_0(d)+h_d)/\phi(d)=(p_1+H_0)/F_1 .
\tag{9}
\]
They both reduce to zero. Use the scalar
\(\psi-\sigma_*\phi\) and the mark \(p_0-Y_*\phi+h\).
Their affine head multipliers are \(x-\sigma_*\) and
\(-Y_*\). Any true completion is at \(\sigma_*\);
by the same physical pair difference its diagonal is \(Y_*\).
The two regular-style completion banks thus reduce at
\(\sigma_*=Y_*=0\) after the scalar elimination of the
fifth head. In the no-completion case use the same pivot
and both original marks. The check excludes the whole
projective line \(\bar L_1=0,\bar H_0=-\bar p_1\) with these
banks. It never divides by the reduced fifth head.

If \(\nu(\mu)\ge2\nu(\rho)\), then \(\bar H_0=0\).
A residue zero of \(L_1\) would also force a residue zero
of \(L_2\); this is another fixed projective head line
excluded by the scalar fifth test. Thus \(L_1\) is a unit.
Set \(L_1=1\). Then
\(\mu/\rho^2=L_2\), \(H_0/\rho^2=F_2-L_2F_1\),
and the leading fourth marked equation is
\(\overline{L_2p_1-p_2}=0\).
Use \(\Xi=\phi-F_1\chi\) and
\(\widetilde p=p_0-(p_1+H_0)\chi\).
These have the same regular fifth equations with
\(F_1,p_1+H_0\) in place of \(F,Y\).
The small fourth row uses \(H_0\), which is zero in
this residue case. Both fifth ideals are empty.

### Small first-three label

Name the small label \(\rho\) first in the Hermite list;
no physical reorder is made. Use the adapted head
\(A=h_\rho/\rho^3\), and normalize by a least entry of
\((A,h_t,h_u)\). Then all coefficients of \(\phi,\psi,p_0\)
are integral. The small row of the scalar and mark
determinants has head \(h_\rho/\rho\), hence residue zero.
The old fourth pole and singular checks yield \(L=1\)
with these adapted first-head coordinates.
The regular residue ideals now force
\(\bar h_t=\bar h_u=0\) rather than being empty.
This forces a second scale, not a dead actual head.

Let \(k=(2c_\rho'(\rho))^{-1}\) and \(\pi=p_0-k\phi\).
The formula for \(c_\rho'\) gives \(k/\rho\) integral
with reduction \(1/2\). The exact Hermite identity
\(f_\rho=(c_\rho^2)'+2c_\rho'(\rho)m_\rho\) implies
\[
      \pi=-k h_\rho(c_\rho^2)'
             +h_t(m_t-kf_t)+h_u(m_u-kf_u).
\tag{10}
\]
Choose \(\zeta\) of least valuation among
\(\rho^2,h_t,h_u\); all have positive valuation and
one of their ratios to \(\zeta\) is a unit.
Put \(\gamma=\psi-\rho\phi\). Its coefficients are
linear in \(h_t,h_u\). In \(L=1\), the true scalar
fourth equations give
\[
   h_d=\gamma(d)\mathcal J\phi(d)-F\mathcal J\gamma(d),
        \qquad \Xi=\gamma(d)\phi-F\gamma .
\tag{11}
\]
Thus \(\pi/\zeta,\Xi/\zeta,h_d/\zeta\) are integral.
Also
\(\widetilde p=\pi-(\pi(d)+h_d)\chi+k\Xi\).
The true marked fourth equation, after removing the
same scalar term, is
\[
                  I(\pi(d)+h_d)-\mathcal J\pi(d)-k h_d=0 .
\tag{12}
\]
After division by \(\zeta\), (12) is a linear residue
relation in \(\rho^2/\zeta,h_t/\zeta,h_u/\zeta\).
The coefficient of \(\rho^2/\zeta\) is a unit in every
role, verified by the replay; the corresponding term
of \(\pi/\zeta\) is
\(-(\bar A/2)(\bar w^2)'\cdot\overline{\rho^2/\zeta}\)
by (10).
Solve this linear relation. The other two reduced
coordinates cannot both vanish.

In the rescaled fifth equations use the physical head
\(\mathbf h/\zeta\), and continue to divide the small
row by \(\rho\). That row now has head
\(A\rho^2/\zeta\), and the small card (1) pairs with
this head. The regular fifth scalar and marked inputs
use \(\Xi/\zeta,\widetilde p/\zeta\); their multipliers are
still \(W(x)=1-F(x-d)\) and \(-Y(x-d)\).
Here \(\bar F=-1/d\), \(\bar Y=0\),
and \(W(e)\) reduces to \(e/d\).
Any completion has \(\bar\sigma=0\) and zero residue
diagonal. The replay excludes both fifth banks on
the complete projective line in the two surviving
head coordinates from (12).
All changes of scale were made on the exact
tableau equations before reduction.

## Replay

There are \(900\) early-dead and \(300\) all-live
usable residue role tuples with the small root included.
As in the parent all-role certificate, the live first labels
can be named in either order in the early-dead case, and the
first three labels are permutable in the all-live case.
Frobenius orbits cover every resulting role. These are exact
finite tests with all projective charts, not sample numerical
tableaux. The standard mode uses affine gcds and the
pinned residue fibre elimination; the direct mode uses
multiplication in a univariate quotient and Buchberger
relations. For the pure-line guard it verifies a power of
each of the two other head coordinates belongs to the ideal.
Both modes test the point at infinity for each projective
head line. The certificate does not claim a Lean-native
proof or a new unrestricted stage bound.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
