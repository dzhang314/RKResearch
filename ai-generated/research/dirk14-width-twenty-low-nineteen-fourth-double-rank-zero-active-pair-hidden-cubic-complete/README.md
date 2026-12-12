# The strict active pole pair cannot hide the cubic

**Scoped theorem.** No real ordinary lower triangular twenty-stage
order-fourteen tableau with original ranks
\[
 (e_6,\ldots,e_{12})=(12,14,15,16,18,19,20),\qquad
                          \dim U=0,\quad f_5=4
\]
has a strict-support cyclic head \(\xi\) with two actual raws
at the affine pole of its \(M_2\) generator and \(g|_R=0\),
where \(R=\operatorname{supp}\xi,\ g=Ac^{\odot2}-c^{\odot3}/3\).
Grade is rooted size minus one, \(M_j=\operatorname{Ann}E_{13-j}\),
and \(U\) is the maximal clock-invariant subspace of \(M_4\).
The visible cubic, another local pole size, or a different
rank tuple is not addressed.

## 1. Paid flags and the exact degree-six profiles

The
[hidden-cubic mask reduction](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-active-pair-hidden-cubic-mask-one/README.md)
gives \(F_4=K_0\), the actual rank-two span of zero-weight
exterior axes excluding the literal first. Its only
remaining allocations are two weighted exterior rows
and the literal first unweighted exterior, or three
weighted exterior rows with no such initial ghost.
Write \(a_i\) for these actual weighted exterior
clean clocks. In particular \(f_4=2\), the maximal
forward invariant subspace of \(F_6\) is exactly \(K_0\)
by its cap two, and the true single-exit bands and
backward cap give
\[
     F_5=K_0+w\mathcal P_1(C),\quad
     F_6=K_0+w\mathcal P_2(C),\quad
     F_7=K_0+w\mathcal P_3(C).
\tag{1}
\]
Indeed \(F_6,F_7\) have ranks five and six, and the
degree-one backward cap for \(F_5\) has precisely
rank four here. Take \(w\) orthogonal to \(K_0\)
so the actual coordinate masks have been cleared.

At the actual pole \(\rho\), the
[strict-pole ingress](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-equal-support-and-strict-pole-ingress/README.md)
gives the true two-raw local variation, and every
off-pole cyclic label is a singleton. For \(f\in F_5\)
write \(P_f\in\mathcal P_5\) for its genuine value
trace off the pole and \(Q_f=(x-\rho)P_f\).
The whole physical contrast gives the exact identity
\[
        \int_0^1 Q_f p=\sum_{\rm clean}b_iQ_f(a_i)p(a_i),
                          \qquad \deg p\le7.
\tag{2}
\]
Indeed \(b\odot f=\xi T_f(C)\in M_5\), \(\deg T_f\le4\),
so \(bQ_f-\xi(C-\rho)T_f\) is zero on \(R\),
including on the pole. The signed moment degree is
at most twelve and the ordinary one at most thirteen.
A kernel profile for \(Q_f\) has support on the actual
\(K_0\) axes and the pole: weighted exterior \(F_5\)
values and the literal first are zero. Subtracting
\(K_0\) isolates a genuine clock-local pure vector,
so the kernel is in the maximal invariant \(K_0\).
It is consequently exactly \(K_0\). The \(Q_f\)
space has rank two and equals \(Q_w\mathcal P_1\)
by (1), with \(Q_w\ne0\).

We identify \(Q_w\) up to nonzero scale. The ordinary
degree-six reproducing kernel is \(K_6\);
(2) expresses \(Q_f\) as a sum of the kernels at
the actual weighted clean clocks, with amplitudes
\(b_iQ_f(a_i)\). Testing with \(L_7\) gives the
amplitude constraint \(\sum b_iQ_f(a_i)L_7(a_i)=0\).
The clean axes really lie in \(E_7\) and the
true \(F_7\) vanishes at them. Thus the clean
reciprocity in
[the old profile proof, §1](../dirk14-width-twenty-deficient-twelfth-low-nonplateau-complete/README.md#1-the-exact-profiles-available-at-the-weighted-clean-rows)
has its exact premises; in particular all cleans
are Gauss or all are non-Gauss. In the latter case
they lie on \(M=x(H-\lambda L_7)\), \(H=(L_6+L_7)/x\),
with the common ratio \(L_6/L_7=\lambda x-1\).
Let \(S\) denote the monic hull of the clean clocks.

* With **two cleans and the literal unweighted
  exterior zero**, the two-dimensional amplitude
  space would be cut below rank two unless both
  cleans are Gauss. Their two Gauss cardinal
  kernels span \((L_7/S)\mathcal P_1\).
* With **three Gauss cleans and no initial ghost**,
  the literal first belongs to \(R\), since no
  Gauss clean has clock zero. Thus \(Q_f(0)=0\),
  automatically if \(\rho=0\), and otherwise by
  the true first pure value. The three Gauss
  kernels span \((L_7/S)\mathcal P_2\) and
  \(L_7(0)/S(0)\ne0\), so the paid rank-two face
  is exactly \((x L_7/S)\mathcal P_1\).
* With **three non-Gauss cleans and no initial
  ghost**, all their \(L_7\) reads are nonzero.
  The rank-two face fills the one amplitude
  hyperplane from \(L_7\). The two-clean kernel
  difference from Christoffel–Darboux is a
  nonzero multiple of
  \(M/[(x-a_i)(x-a_j)]\): write
  \[
       \frac{K_6(x,a_i)}{L_7(a_i)}
          =-\frac72\left(\frac{M(x)}{x-a_i}
                                    +\lambda L_7(x)\right)
  \]
  and subtract. With three distinct cleans
  these differences span \((M/S)\mathcal P_1\).

In each case call the common polynomial \(G\)
(\(L_7/S,\ xL_7/S,\ M/S\), respectively).
Both \(Q_w\) and \(xQ_w\) belong to \(G\mathcal P_1\),
so \(Q_w\) is proportional to \(G\). It is
nonzero at **every clean**. In the Gauss cases
this is just simple roots and the indicated
proper factors. For the non-Gauss case,
\(H\) alternates sign at the seven \(L_7\) roots
since \(H=L_6/x\) there. Thus \(H-\lambda L_7\)
has six distinct interlacing simple roots,
and for \(\lambda\ne0\) a single remaining
simple real root; the signs and degree also
exclude a repeated root in those intervals.
Every proper clean root of \(M\) is therefore
simple. If the literal origin is weighted clean,
then \(K_6(0,0)=49\) and the origin scalar axis
model has \(L_7\) coefficient \(49b_0-1\).
Its common ratio gives
\(\lambda=2/(7b_0)-14\), so
\(M'(0)=H(0)+\lambda=2/(7b_0)\ne0\).
Thus a clean origin is a simple root as well.
The required exact simple factors all cancel
once, with \(G(a_i)\ne0\).

## 2. The actual head and the unequal-repeat calibration

Since \(Q_w=(x-\rho)P_w\), \(\rho\) is not
a clean clock. Any off-pole repeat is a
weighted clean of head zero and its unique
cyclic peer of head \(P_w(a_i)\ne0\).
At the two-raw pole the head values are
unequal, not necessarily one zero: otherwise
(1) would make all of \(F_5\), and then all
of \(E_5\), equal there, contradicting the
actual rank-one local degree-five variation.
These are the only possible proper repeats.

The literal first zero has \(w=0\), and there
is at most one other retained zero. If the
literal first is the unweighted exterior
zero, \(G=L_7/S\) is nonzero at zero, so
\(\rho\ne0\) and any cyclic zero has live head.
If the literal first is the weighted clean
zero, the simple \(M\)-root argument gives
\(G(0)\ne0\), and the same conclusion holds
for any cyclic peer. Otherwise the literal
first is cyclic; its only possible zero
peer is the two-raw pole at \(\rho=0\),
and its unequal head is live. Thus the
extra zero, if any, always has nonzero head.

Delete only the \(K_0\) pure coordinate
axes as a linear principal projection, with
retained numerical operator \(T\) and head
\(w\). The literal first is retained, and at
least five distinct nonzero proper clocks
remain. No smaller full-order tableau is
asserted. A scalar polynomial's omitted input
lies in \(K_0=F_4\), so its actual advance
lies in \(F_5\); the marked inputs have no
omitted entries. Thus (1) gives the exact laws
\[
 \begin{array}{ll}
 Tp-Jp\in w\mathcal P_1 & (p(0)=0,\ \deg p\le4),\\
 Tp-Jp\in w\mathcal P_2 & (p(0)=0,\ \deg p\le5),\\
 Tp-Jp\in w\mathcal P_3 & (p(0)=0,\ \deg p\le6),\\
 Tw,\ T(Cw)\in w\mathcal P_2,\qquad
              T(C^2w)\in w\mathcal P_3 .&
 \end{array}
\tag{3}
\]
They are the actual multigrade laws of the
[coefficient-free fifth-debut proof, §§2–3](../dirk14-width-twenty-full-twelfth-low-eighteen-cyclic-complete/README.md#3-elementary-obstruction-through-the-fifth-debut).

## 3. Why the fifth-debut proof permits the dirty pole pair

We verify the one extension to that signed proof:
a completed proper repeat need only have two unequal
heads, not specifically a clean head and a dirty head.
All anchored prefix discrepancy fits and kernel dimension
counts of that proof use a repeat to force the affine,
quadratic or cubic head multiplier to vanish at its
clock. This follows from its two unequal head values
and the equal scalar model at the two raws, regardless of
whether either head is zero. In the matched input
\(P-wQ\) the exact condition is likewise \(Q(r)=0\)
and the resulting \(P(r)=0\) on the whole repeated
fibre. There are at most two raws per clock here,
and the extra origin has the original live-head property.

The only point before the fifth where the older text uses
the *zero* head of a proper copy is the possible dead
fourth with no extra origin. The same conclusion follows
without that assumption. The first three proper heads
are live by the same independent prefix primitive
values, and at most one proper repeat can be completed
before the fourth by the same multiplier rank count.
If the fourth has head zero, its three true marked laws
in (3) give zero head-weighted tap sums at each of the
three proper earlier clock labels, by the Vandermonde.
Thus every singleton earlier proper clock has zero tap,
since its head is live. At the sole possible repeated
proper label \(r\), the unmarked scalar tap **sum**
can be nonzero even with two live heads, but it is just
one numerical read at \(r\). The fourth diagonal has
already been paid zero by the quadratic commutator
on the three distinct live donor clocks, exactly as
in the old proof. If no proper repeat remains, the
input \(x\) contradicts exact primitive evaluation at
this dead fourth. If a proper repeat at \(r\) remains,
\(x(x-r)^2\) kills the whole raw fibre and all available
inputs while its primitive at the nonzero fourth clock
\(d\) equals \(d^2\int_0^1 y(dy-r)^2\,dy>0\).
So a dead fourth still requires an earlier extra
live origin.

The original commutator now pays the fifth diagonal,
and its matched strict-prefix kernel excludes every
proper repeat before the fifth and a dead fourth.
That rank/kernel argument uses only the unequal
repeat fits already verified. Once proper repeats
are gone, the two remaining origin-interposition
arguments of the cited proof use just (3), the
first four distinct live heads, and the literal
extra-origin tap relations. They no longer use
any hypothesis about the heads of a proper repeat.
Thus the same fifth-debut contradiction follows
in all cases. No finite role calculation has
been inserted into this transfer.

This eliminates the actual hidden-cubic active
pair after the complete exterior-mask split.
The visible-cubic parameter restriction is
unaffected; no unrestricted lower bound changes.
