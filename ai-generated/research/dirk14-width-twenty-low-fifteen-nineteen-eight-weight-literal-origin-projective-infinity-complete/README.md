# No weighted literal-origin tableau at the projective infinity residue

Consider the normalized real width-twenty DIRK14 seven-pair chart of
ranks \((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\), with eight physical
ordinary weights and the literal first class weighted. Let
\(W_\theta=J_7+\theta J_6\) be the proper weighted hull.
There is no tableau in this chart at a place above \(17\) where
\(\theta\) is nonintegral. No Galois condition is needed.

The new claim here is that the unique nonintegral proper root
cannot occur among the first three distinct nonzero base-live
debuts. The two early-dead configurations and the all-live
configuration are separate below. The join with the other
placements is at the end. Affine residue \(-1\) and the
unrestricted real \(20\)–\(21\) stage bound are unchanged.

## 1. Actual stage roles

Let \(R\) be the unique nonintegral proper root and
\(\epsilon\coloneqq 1/R\). The other six proper labels have distinct
nonzero \(J_6\) residues, by the
[projective seventeen reduction](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-projective-seventeen/README.md).
If \(R\) is one of the first three labels, there are exactly
four finite labels among the first five. Let
\[
 Q(x)\coloneqq x\prod_{r\text{ finite first-five label}}(x-r),
          \qquad P_0\coloneqq(1-\epsilon x)Q,\qquad
          P_1\coloneqq xP_0 .
\tag{1}
\]
These are the same genuine grade-eight scalar probes as in the
[finite-spectrum argument](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-finite-parameter-spectrum/README.md).
Use \(v_r=rJ_7(r)\) by common nonzero scaling.
Multiply the physical \(R\)-row by \(R^{-8}\) in these five-row
determinants. The normalized \(v\) entry reduces to
\(\operatorname{lc}(J_7)\), and both scalar primitive entries
there reduce to zero. No actual first occurrence is permuted;
only the names of the first-three labels are changed where
the equations are symmetric.

Throughout, a valuation unit means an integral scalar with
nonzero residue. Every denominator from the fixed finite labels
is a unit at seventeen. The mask inclusions, chronology
through the fourth, and the interpretation of the fifth tap
are from the original characteristic-zero tableau.

## 2. One first-three head dead

Use \(a,t,u\) for the two live and one dead labels, with \(t\)
the dead one. Write \(U_\phi,U_\psi\) for the two affine
multipliers in the early-dead equations, with values
\(h_u\mathcal J\phi(a), h_a\mathcal J\phi(u)\) in the
\(\phi\) case and similarly for \(\psi\).
The marked polynomial is \(p_0=h_am_a+h_um_u\).
The exact fourth identities are
\[
 h_dD=h_ah_uN,\qquad
 X(p_0(d)D+h_ah_uN)-\mathcal Jp_0(d)D^2=0 .
\tag{2}
\]
This uses the genuine mask cut \(\mathcal J p(t)=0\),
as in the
[early-dead calibration](../dirk14-width-twenty-low-fifteen-nineteen-five-clock-gauss-first-three-live/README.md#3-the-first-three-calibration).

### The far head is dead

Suppose \(t=R\), and put
\(G=x(1-\epsilon x)(x-a)(x-u)\) and
\(\ell_j=\mathcal J(x^jG)(R)\).
Then \(\ell_j/R^{4+j}\) has residue \(1/[(4+j)(5+j)]\).
Thus the exact two probes
\[
       G(1-(\ell_0/\ell_2)x^2),\qquad
       \frac{2G}{3\epsilon}
                   \big[(\ell_0/\ell_1)x-(\ell_0/\ell_2)x^2\big]
\tag{3}
\]
both obey the cut and reduce to \(\bar G,x\bar G\).
The finite Hermite cardinal primitives reduce to those
on \(0,a,u\). The fourth equation (2) is now integral
in the two live heads, and the scalar fifth determinant
has a dead far row with the sole residue entry \(v_R/R^8\)
in the fourth column. As usual, multiply the fourth row by
\(D\), eliminate the fifth head, and remove the common
nonzero factor of the two live heads. The resulting
homogeneous fourth cubic and fifth linear equation have
no common projective residue root. This treats any
valuation of the usual affine head ratio.

### The far head is live

Name it \(a=R\); then \(t,u,d,e\) are all finite.
Write \(w=x(x-t)(x-u)\), \(G=(1-\epsilon x)w\), and
\(\ell_j=\mathcal J(x^jG)(t)\). Use \(\phi=G(\ell_0x-\ell_1)\)
and \(\psi=G(\ell_0x^2-\ell_2)\).
The replay verifies \(\bar\ell_0\ne0\).
Choose \(h_a=R^5 A,\ h_u=U\), and normalize \(A,U\)
by an entry of least valuation. Then \(D_0=D/R^5\),
\(X_0=X/R^5\), \(N\), and \(p_0\) are integral:
at \(R\), the primitives \(\mathcal J\phi,\mathcal J\psi\)
have degrees at most five and six in \(R\) with bounded
normalized values, and the finite endpoint denominator in
each affine multiplier is \(u-R\).
In particular \(h_dD_0=AUN\). The scaled far head
row is \(\epsilon A(\epsilon^2,\epsilon,1)\).
Multiplying the fourth row by \(D_0\) and expanding the
head columns of the scalar fifth determinants, the three
slope terms after removing \(AU\) have factors
\(\epsilon D_0,\epsilon AN,UN\), from head roles
\((a,u,e),(a,d,e),(u,d,e)\).
Their constants have the common factor
\(\epsilon A^2U^2N\) from \((a,u,d)\).
Cancelling the known factors in the cross-product gives
\[
              UN C_0+\epsilon(D_0 C_1+AN C_2)=0 .
\tag{4}
\]
The \(C_i\) are the indicated cofactor cross-products.
The test verifies \(\bar N\) and \(\bar C_0\) are units.
Thus \(\bar U=0\), \(A\) is a unit, and after setting \(A=1\)
we have \(U=\epsilon Z\) with \(Z\) integral and
\[
             \bar Z=-(\bar D_0\bar C_1+\bar N\bar C_2)/
                               (\bar N\bar C_0).
\tag{5}
\]

The additional fourth cancellation is exact.
Put \(K=(1-\epsilon t)(1-\epsilon u)\).
The Hermite cardinal at \(R\) is \(c_R=\epsilon^3w/K\);
therefore \(R^5m_R=K^{-2}[(1-\epsilon x)(w^2)]'\).
Define
\[
 \begin{aligned}
 M_c&\coloneqq K^{-2}
    \bigl[G\cdot2w'-\epsilon G\,\mathcal J(w^2)(t)/\ell_0\bigr],\\
 M_1&\coloneqq K^{-2}
    \bigl[-w^2+G\,\mathcal J(w^2)(t)/\ell_0\bigr].
 \end{aligned}
\tag{6}
\]
Then \(R^5m_R=M_c+\epsilon M_1\) exactly.
The primitive of \(R^5m_R\) is zero at \(t,u\).
It follows directly that \(\mathcal J M_c(t)=0\).
In addition \(M_c\) is a multiple of \(G\) with multiplier
of degree at most two, so \(M_c\) is in the true
\(\phi,\psi\) span. Thus
\[
 X_0 M_c(d)-D_0\mathcal J M_c(d)=-N\,U_{M_c}(d)/R^5 .
\tag{7}
\]
Since \(\mathcal J M_c(u)=-\epsilon\mathcal J M_1(u)\)
and \(\mathcal J M_c(R)/R^6\) tends to \(1/7\) in residue,
\[
    \overline{U_{M_c}(d)/(R^5\epsilon)}
              =-\bar Z(u-d)/7-\mathcal J\bar M_1(u).
\tag{8}
\]
Substitute \(p_0=M_c+\epsilon(M_1+Z m_u)\) in the
normalized fourth equation, use (7), and cancel
\(\epsilon\). With \(P=M_1+Z m_u\), its residue is
\[
 \bar D_0\bigl[-\bar N\,\overline{U_{M_c}(d)/(R^5\epsilon)}
                  +\bar X_0\bar P(d)-\bar D_0\mathcal J\bar P(d)\bigr]
                       +\bar X_0\bar Z\bar N=0 .
\tag{9}
\]
The arithmetic contradicts (9) for the forced value (5).
The zero leading term is removed by (6) and (7) on
the actual tableau, not divided out merely because
it was seen to vanish modulo \(17\).

## 3. All three first heads live

Name the far one \(R\) and the other two \(t,u\).
Use the same \(w,K,c_R\) as above and \(h_R=R^5A\).
Normalize by an entry of least valuation in
\((A,h_t,h_u)\). The far contributions to \(\phi,\psi,p_0\)
are integral, with respective limits
\(0,\,7A(w^2)',\,A(w^2)'\).
Indeed \(R c_R'(R)\) tends to \(3\), and the finite
cardinals limit to those on \(0,t,u\).
The far head row initially has zero residue.
The original pole and singular fourth valuation tests,
using the scaled scalar fifth determinants, now earn \(L=1\).
The two regular fifth banks do not have empty residue
varieties at this first scale. They force
\(\bar h_t=\bar h_u=0\), which is a pure adapted
far-head direction in residue, not a claim that
either actual head is dead.

### The second common scale

There is an exact Hermite identity
\[
     R f_R=(1+2R c_R'(R))m_R+(x c_R^2)' .
\tag{10}
\]
Put \(k=(1+2R c_R'(R))^{-1}\); it is a unit reducing to
\(1/7\). Define \(\pi=p_0-k\psi\) and
\(\gamma=\phi-\epsilon\psi\). All the far contribution
to \(\gamma\) cancels, and
\[
    \pi=-k h_R(x c_R^2)'
                +\sum_{r=t,u}h_r(m_r-krf_r).
\tag{11}
\]
Choose \(\zeta\) of least valuation among
\(\epsilon,h_t,h_u\). They all have positive valuation,
and one of \(\epsilon/\zeta,h_t/\zeta,h_u/\zeta\)
is a unit. This retains all valuation ties.
With \(G=\psi(d)=1+dF\), the exact regular equations give
\[
 \begin{aligned}
 h_d&=G\mathcal J\gamma(d)-\gamma(d)\mathcal J\psi(d),\\
 \Xi&=G\gamma-\gamma(d)\psi,\\
 \widetilde p&=\pi-(\pi(d)+h_d)\chi+kd\,\Xi,\\
 I(\pi(d)+h_d)-\mathcal J\pi(d)-kd\,h_d&=0 .
 \end{aligned}
\tag{12}
\]
In particular \(\pi/\zeta,\Xi/\zeta,h_d/\zeta\) are integral.
At the pure direction, \(\bar\psi=\bar\chi=\psi_*=7A_0(w^2)'\)
with \(\psi_*(d)=1\); \(A_0\) is the residue of \(A\).
The coefficient of \(\overline{\epsilon/\zeta}\) in
\(\overline{\pi/\zeta}\) is
\(-A_0(xw^2)'/7\) by (11).
Divide the last equation in (12) by \(\zeta\).
It is a linear equation in the three residue ratios,
and the checks earn a unit coefficient of
\(\overline{\epsilon/\zeta}\).
Solving the relation in residue does not assert that this
ratio vanishes, or that one of the finite heads has smaller
valuation than \(\epsilon\). It also proves the other two
ratios cannot both have zero residue, by the least-valuation
choice. Thus their complete projective line must be tested.

### The rescaled fifth conditions

Use \(\mathbf h/\zeta,\ \Xi/\zeta,\ \widetilde p/\zeta\) in
the fifth bands. The far row of the head part now reduces
to \((0,0,A_0\overline{\epsilon/\zeta})\).
Let \(p_F\) be the mark using only the four finite cardinals
but the scaled actual heads. For each \(k'=0,1\) add
the scalar column from
\(h_R x^{k'} P_0/(\zeta Q(R))\) to the full mark primitive.
The resulting scalar polynomial is
\[
               x^{k'}p_F
                        -\frac{h_R}{\zeta RQ(R)}x^{k'+1}Q .
\tag{13}
\]
The far coefficient of the second term tends to
\(A_0\overline{\epsilon/\zeta}\); the scaled far primitive
entries for the two marks are \(0\) and
\(-A_0\overline{\epsilon/\zeta}/8\).
The added scalar probes have exact zero outputs through
the fifth. At a completed pair their head multipliers
also vanish by taking the same physical pair difference.
Thus the marked and appended diagonal equations still
apply to (13), as in the
[dual pair calculation](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-rational-reducibility/README.md#2-one-true-completed-pair-masked-or-unmasked).

Here \(F\) tends to zero, \(W(e)\) tends to \(1\),
and \(Y\) tends to \(1/7\).
With a completion, \(F\sigma=dF+1\) and the actual
diagonal is \(Y/F\).
This completion can be at the earlier far clock \(R\):
its first raw is already in the prefix. No step requires
its later raw to be masked. In particular the scalar
multipliers for \(P_0,P_1\) vanish at that pair because
these scalar compensated inputs are zero there too.
After clearing its appended row by \(F^2\), its residue
is \((0,0,1,0,0)\) for the first mark and
\((0,0,1,0,-1/7)\) for the second.
The two scalar rank columns on the far row tend to
zero after the same normalization: the second, for
example, has the factor
\(A(\epsilon/\zeta)[F-\epsilon(dF+1)]\).
The fifth itself is finite, so the actual feedback
identity uses the same tap in both rescaled marks
without any extra far-row factor on the fifth.
The exact projective replay excludes both regular
fifth banks, including all such potential completions.

## 4. Join and replay

If \(R\) is omitted from the first five labels, the
[all-role residue theorem](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-rational-reducibility/README.md)
excludes every resulting ordered tuple of five finite
proper roles. If \(R\) appears among the first three,
§§2–3 exclude it without regard to its physical position
there. If it is fourth or fifth, use respectively the
[far-fourth](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-far-fourth/README.md)
or [far-fifth](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-far-fifth/README.md)
proof. These cases exhaust the entire projective infinity
residue. Together with the [near-zero residue theorem](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-near-zero/README.md)
and the other affine tests this leaves only affine
\(-1\) at \(17\) for rational parameters in this chart.
The surviving rational proper hull must still be reducible.
No conclusion at affine \(-1\) is drawn here.

The exact arithmetic checks the \(180\) dead-far early
roles, \(360\) live-far early-dead roles, and \(180\)
all-live roles, using only their stated label symmetries
and residue Frobenius. The standard mode uses residue
fibres and affine gcds. The direct mode uses Buchberger
reductions, including powers of both finite head
coordinates for the first pure-line deduction, and
univariate quotient multiplication for projective
checks. Both test infinity in the head-ratio charts.
This is a written proof with exact arithmetic, not
a Lean-native or unrestricted stage-count result.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
