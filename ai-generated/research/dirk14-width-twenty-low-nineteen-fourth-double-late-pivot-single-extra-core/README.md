# Exact coverage of the single extra core raw in the late-pivot chart

**Scope.** Work in the exact real width-twenty order-fourteen tuple
\((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\)
with literal terminal \(c_s\ne1\), rank-three invariant \(U\subset M_4\),
two distinct proper core
clocks \(p,s_*\), true \(q=D_2=q_p+q_{s_*}\), and
\(K=M_3=\operatorname{span}(q_p,q_{s_*})\).
Here \(p\) is the clock of the actual extra \(U/K\) pivot \(j\);
\(i_a<j<i_b\) are the outside-first late-pivot witnesses, as in
[the actual late-pivot proof](../dirk14-width-twenty-low-nineteen-fourth-double-two-proper-core-outside-first-late-pivot/README.md).
The reflected clocks \(a,b\) of the first two proper retained scalar
witnesses satisfy \(a\notin\{p,s_*\}\) and \(b\ne p,a\).
The [six-row cap](../dirk14-width-twenty-low-nineteen-fourth-double-second-witness-six-physical/README.md)
leaves the two earlier \(K\) pivots, \(i_a,j,i_b\), and at most one
extra core-clock raw. No case of an early \(j<i_a\) is included.

| Extra raw through \(i_b\) | Genuine restriction or exclusion |
| --- | --- |
| None | Five physical rows. The true \(j\to i_b\) reflected tap is nonzero; no exclusion. |
| At \(s_*\) | The two peer raws before \(i_b\) form a zero-pool invariant \(E_{10}\)-equal pair. They fold if an outside same-clock raw precedes their later forward member, in particular when \(b=s_*\). A survivor has \(b\ne s_*\) and exactly those two raws on the entire peer fibre. |
| At \(p\), before \(j\) | The two pre-\(j\) raws form a zero-pool invariant \(E_9\)-equal pair. Stage \(j\) is an earlier-forward anchor. The case folds if their weighted difference lies in \(K\) (equivalently \(q_{p,j}=0\)), or if \(j\) has the same actual cubic. Otherwise it is retained. |
| At \(p\), after \(j\) | The pure line is the explicit triple kernel below. If its last intermediate scalar entry is zero the \(\{p\text{-pivot},\text{extra}\}\) invariant pair has the stated anchor tests. At \(f_5=4\) the line is an indicator; the support options and triple guard are below. At \(f_5=3\) with nonzero last intermediate entry no indicator is assumed. |

Except for the indicated peer fold, both \(b=s_*\) and \(b\) outside
the core remain open under these tests in the applicable rows. This is not a complete
exclusion of even the late-pivot chart.

## 1. The extra induces an actual invariant pure line

Use reflected indices for all physical names \(j,i_a,i_b,k,r\).
Write \(k\) for the \(K\)-pivot at \(p\), \(r\) for the extra raw
when there is one, and \(u\) for the local \(U/K\) component of the
intermediate scalar vector, lifted by zero \(K\)-pivot reinsertion
back into \(U_p\). In particular \(u_k=0,\ u_j=y\ne0\).
The two nonzero local \(K\) ratios \(\lambda_p,\lambda_{s_*}\)
are fixed by the true pre-\(i_a\) reads. Through \(i_b\) the
original \(p\)-weight restriction is
\[
                 v|_p=\lambda_p q_p|_p+u|_p.
\tag{1}
\]
Indeed \(b\ne p\), and the entire full-quotient \(p\) scalar is
zero on this prefix; the intermediate scalar there equals the
\(U/K\) omission. This equality is on the stated prefix, not
on later original \(p\)-rows. On the peer raws strictly before
\(i_b\), \(v=\lambda_{s_*}q_{s_*}\) for the same reason.

If the extra exists, the pure prefix space \(Z_{i_b}\subset F_6\)
has rank one by the physical dimension formula. It is both
\(A\)- and \(C\)-invariant. The line is clock-local.
A local vector \(z\) on this line has \(v\odot z\in U\) on its
clock: the true \(6+7\) pairing puts this vector in \(M_6\),
and the at least four effective heads make every clock-local
\(M_6\) member belong to \(U\). Also
\[
                        v^{\mathsf T} z = v^{\mathsf T}z^{\odot2}=0
\tag{2}
\]
by the literal grades six and twelve. In particular a local pure
line on two raw coordinates with nonzero weights and restricted
annihilator proportional to those weights requires opposite
weights and is the indicator line of the pair.

If the extra is at the peer clock, its two pre-\(i_b\) peer
raws are both nonzero-weight: on them \(U\) has the single
\(q_{s_*}\) line and the original head is zero, so a zero
\(q_{s_*}\) coordinate there would be an unsupported axis.
Even if \(b=s_*\), the peer component of \(Z_{i_b}\) has
zero entry at the actual \(i_b\), since that head is the
only peer head through this prefix, and its
\(E_7\) pairing is isolated by a polynomial vanishing at \(a\).
Thus the line is the two-raw indicator by (2). Its actual
weighted indicator is a nonzero difference supported on those
two raws and spans the global \(U_{s_*}=\mathbb Rq_{s_*}\).
In particular the pair agrees through the true \(E_{10}\).
The invariant-class fold in §2 applies to every earlier-forward
outside same-clock anchor. If none exists, any other peer raw
would have to follow both in forward order, hence precede them
in this reverse prefix. With \(b\ne s_*\) it would have neither
an original head nor a \(U_{s_*}\) component, impossible. This
pays the entire-fibre survivor statement.

If the extra is at \(p\) strictly before \(j\), the two pre-\(j\)
\(p\)-raws are similarly nonzero-weight: \(u=0\) there, and an
absent \(q_p\) entry would leave no head or core support. Their
orthogonal two-raw line belongs to \(Z_{i_b}\), and is an indicator
by (2). Let \(d\) be its actual weighted indicator. The original
\(d\in U_p\) is a nonzero difference, so the pair agrees through
\(E_9\). Its exact expansion in the original core (with indicator height one) is
\[
                         d=\lambda_p q_p-
                              \frac{\lambda_p q_{p,j}}{y}u ,
\tag{3}
\]
as determined by the two \(p\)-pivot evaluations \(k,j\) on \(U_p\).
Thus \(d\in K\) iff \(q_{p,j}=0\). Stage \(j\) has the common
clock and is strictly earlier in forward order than both members
of this pair. The exact tests in §2 pay the claimed folds.

If the extra is at \(p\) after \(j\), the three \(p\) raws in
reflected order are \(k,j,r\). Up to nonzero common factor the
pure line on them is
\[
             (q_{p,j}u_r-q_{p,r}y,\quad -q_{p,k}u_r,\quad q_{p,k}y).
\tag{4}
\]
Indeed it kills \(q_p,u\), and has a nonzero third coordinate.
If \(u_r=0\), the two participating raws \(k,r\) have nonzero
weights, since they are proportional to their supported \(q_p\)
entries. Equation (2) gives an invariant \(E_9\)-equal pair,
and the forward \(j\) is earlier than the later member \(k\).
The same tests apply with this actual anchor.

At \(f_5=4\), saturation of the genuine backward
\(F_5\subset Z_{\rm max}+w\mathcal P_{3-\dim Z_{\rm max}}\)
band puts \(Z_{i_b}\subset Z_{\rm max}\subset F_5\), since the cap
has dimension at most four and \(f_5=4\).
For any nonzero \(z\) of (4), \(q_p^{\mathsf T}z^{\odot2}=0\)
uses \(z^{\odot2}\in E_{10}\) and \(q_p\in K\). Equation (2)
and (1) then give \(u^{\mathsf T}z^{\odot2}=0\).
Hence \(z^{\odot2}\) belongs to the same prefix line, so \(z\)
is a scalar indicator. The support contains \(r\) and cannot be
singleton, by the no-unsupported-axis result. Thus it is the pair
\(\{k,r\}\), the pair \(\{j,r\}\), or the whole triple.

In this fifth-rank-four argument, the
[true local trace equality \(E_5|_p=E_9|_p\)](../dirk14-width-twenty-low-nineteen-fourth-double-terminal-core-fold/README.md#1-the-original-clock-trace-and-the-automatic-cubic-condition)
also gives \(q_p\odot z\in U_p\): the grade-\((5,5)\) test
annihilates \(E_5\) and hence the equal local \(E_9\) trace.
For a \(\{j,r\}\) pair its weighted difference already puts it
in a true \(E_9\) class if \(v_j\ne0\); if \(v_j=0\), then
\(q_{p,j}=-y/\lambda_p\ne0\), so \(q_p\odot z\) does so
instead. In the full triple, \(q_p\odot z\) and \(v\odot z\)
are independent, with two-by-two minor \(q_{p,k}y\)
up to the common indicator scale. Hence \(U_p\) is the full
sum-zero space on those three raws, and they agree through \(E_9\).
Writing \(v\odot g|_p=\gamma_p q_p\) for the true cubic
\(g=A c^{\odot2}-c^{\odot3}/3\) (the \(3+10\) pairing puts
\(v\odot g\) in \(K\)), their common cubic value times the
weight vector equals \(\gamma_p q_p\) there. Independence
forces both scalars to vanish. In particular the triple requires
\(\gamma_p=0\). None of the \(F_5\) saturation or trace replacement
in this paragraph is used at \(f_5=3\).

## 2. Exactly when the invariant indicator folds

Use forward indices in this paragraph. For a pair \(I=\{i,h\}\),
\(i<h\), with genuine \(A\)-invariant indicator and zero ordinary
pool, suppose \(\ell\notin I\) is at the same clock and \(\ell<h\).
Use the [actual invariant-class fold, §2](../dirk14-width-twenty-low-nineteen-ranktwo-late-inactive-physical-fold/README.md#2-folding-the-invariant-class):
keep the outside rows, drop \(i\), and put
\(T(x)_h=x_\ell+x_h-x_i\). Its kernel is precisely the invariant
indicator, \(T\mathbf1=\mathbf1\), the induced \(\bar A T=T A\)
is lower triangular with the retained clocks, and adjusted
\(\bar b\) satisfies \(T^{\mathsf T}\bar b=b\). Causality uses
the actual \(\ell<h\), not just numerical clock coincidence.

For an \(E_{10}\)-equal pair, the smallest possible differing
positive factor of a rooted product has grade eleven. Through
total grade thirteen the remaining factors sum to at most two,
so their actual values are the same on \(i,h,\ell\), using the
common clock and true \(C(2)\). Hence exact product covariance
and the width-nineteen contradiction follow as in that proof.

The same fold with an \(E_9\)-equal pair is valid if the actual
anchor also matches its cubic \(g\). Now the smallest differing
factor has grade ten, and at most one factor can differ.
Its complement has total grade at most three: grade zero is
the unit; positive partitions are \(1\), \(2\), \(1+1\),
\(3\), \(2+1\), or \(1+1+1\). The true \(E_1,E_2\) profiles
are scalar at that clock by \(C(2)\), and the only non-scalar
part of \(E_3\) is \(g\), now common on all three rows.
In the product covariance calculation, if no factor has an
in-pair difference each synthetic factor is its exact anchor
value. If one does, multiply its exact in-pair difference by
the common low factors; this gives exactly the difference of
the original products plus the anchor product. Unary advances
intertwine already, and \(T^{\mathsf T}\bar b=b\) pays the complete
weighted output for every rooted grade through thirteen.
Thus this is an actual order-fourteen fold, not only a scalar
calculation or a new assumed anchor.

## 3. A normalized true read at the actual second witness

For completeness the no-extra and one-extra layouts share an exact
\(i_b\) read. Use the actual \(K\)-quotient and the notation
\(c(P)=\lambda_p P(p)-\lambda_{s_*}P(s_*)\), \(H=\pi_KNq_p\)
from the late-pivot proof. Set
\[
 P_2=(x-a)(x-p),\quad
 m=\frac{J(xP_2)(a)}{JP_2(a)}
   =\frac{a(2p-a)}{2(3p-a)},\quad P_m=(x-m)P_2,\quad
 F=J[(x-b)P_2](b).
\]
All no-weighted-zero assumptions through \(i_b\) are now earned
by the physical prefix theorem's input. The two core ratios and
\(a\ne3p,3s_*\) are paid at \(i_a\). The actual cubic law there
and \(JP_m(a)=0\) give \(\kappa=c(P_m)\) in the old notation.
Consequently the cubic discrepancy on \(P_m\) is a multiple
of the local \(u\); its actual \(j\)-read fixes the multiple
to \(-JP_m(p)\). This is a globally defined discrepancy law,
although the equality \(u=v^K\) on its clock was used only on
the physical prefix.

The zero prefix for \((x-b)P_2\) now gives exactly
\[
 (b-m)c(P_2)H_b/v_b^K=-F,\qquad
 F=\frac{b^2[-b^2+2(a+p)b-6ap]}{12}.
\tag{5}
\]
If \(b=m\), this would give \(F(m)=0\).
Clearing \(4(3p-a)^2\) in the bracket at \(m\) gives
\(-3a(4p-a)^3\). Since \(a,m\ne0\) in this subcase,
one would have \(p=a/4\), which gives \(m=a\), forbidden because \(b\ne a\).
Thus \(b\ne m\), and \(F\ne0\) by the paid nonzero \(c(P_2),H_b,v_b^K\).
Since \(P_m\) vanishes on the strict prefix and \(u_b=0\),
the true diagonal at \(i_b\) is \(JP_m(b)/P_m(b)\).

Let \(T_p\) be the intermediate aggregate weighted tap from
\(p\)-rows strictly before \(i_b\) into its actual row.
With \(L=(x-a)(x-b)\), the exact quadratic law reads
\((p-a)(p-b)T_p/v_b^K=JL(b)-(H_b/v_b^K)c(L)\).
The calibrated ratio at \(a\) gives
\(c(L)/c(P_2)=(a-3b)/(a-3p)\). Substituting (5) and
\(JL(b)=b^2(3a-b)/6\) yields
\[
             \frac{T_p}{v_b^K}
               =\frac{b^2(b-a)^3}
                       {4(a-3p)(b-m)(p-a)(p-b)}\ne0 .
\tag{6}
\]
Here the cleared bracket is the identity
\[
 2(3a-b)(a-3p)(b-m)
 +(a-3b)(-b^2+2(a+p)b-6ap)=3(b-a)^3 .
\]
Every division is by a paid nonzero guard. If \(j\) is the
only live intermediate \(p\)-raw before \(i_b\) (no extra,
peer extra, pre-\(j\) \(p\)-extra, or post-\(j\) \(p\)-extra
with \(u_r=0\)), then \(T_p=N_{b j}y\).
The correction from an earlier deleted \(K\) pivot, even
when \(b=s_*\), cannot read its later coordinate \(j\).
Thus \(N_{bj}\ne0\) is an actual individual reflected tap.
Otherwise (6) is only an aggregate, and no individual
\(j\)-tap is inferred. Likewise the now-unique raw \(a\)
makes the earlier \(a\to j\) formula an individual actual
tap, nonzero unless \(p=3s_*\). No sign of these entries
or of any diagonal is asserted.

This is a written proof with no arithmetic scan or Lean execution.
