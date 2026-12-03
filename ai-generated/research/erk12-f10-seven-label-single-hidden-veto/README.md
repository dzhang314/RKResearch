# The single true hidden line also excludes seven-label F10 tails

For the [four-contact, two-mean F10 architecture](../erk12-f10-four-contact-two-means),
a nine-row raw compensated suffix with ordinary order 12 cannot have
exactly seven distinct noncontact clocks. Together with the
[eight-label](../erk12-f10-eight-label-two-mean-veto) and
[nine-label](../erk12-f10-nine-distinct-ideal-veto) results, this
leaves at most six noncontact labels for these nine raw slots.
This is not an unrestricted 19-stage nonexistence result.

The preceding [actual filtration proof](../erk12-f10-seven-label-true-filtration)
includes both ghosts, one ghost plus one pair, two pairs, and a
triple, with all chronological placements, exterior labels,
and arbitrary signed or zero actual masses. It shows that only
one true hidden grade-two line can remain, and this note rules
out that exact remaining case.

## 1. A strict projected baseline, not an invariant quotient

As in the filtration, \(M\) is the actual strict raw transpose,
\(C\) is multiplication by the reflected physical clock \(T=1-X\),
\(\lambda\) is the raw ordinary column and \(U\) groups on seven
noncontact clocks. The four retained contacts include primal
zero. The scalar rule is exact through degree 11. The literal
filtration gives
\[
 \begin{split}
 &M\lambda=C\lambda,\qquad
 \Delta=MC\lambda-C^2\lambda/2\ne0,\quad U\Delta=0,\\
 &h=M\Delta,\quad Uh\ne0,\qquad
 MC^2\lambda-C^3\lambda/3=\alpha h+\tfrac23\Delta,\\
 &\delta_w=p_w(C)h+c_w\Delta,\quad
 \deg p_w\le |w|-3\quad(3\le |w|\le5).
 \end{split}                                                     \tag{1}
\]
These equations use the units in which the one nonzero clock
on the support of \(\Delta\) is 1. That clock is the first
actual nonzero weighted clock; call its physical coordinate
\(A\). The true first reads give
\(\Delta_A=-\lambda_A/2\ne0\), \(h_A=0\).
The pooled \(h\) cofactor \(q_3\) is nonzero and has degree
at most one in physical or rescaled time.

Delete only coordinate \(A\), using the projection
\[
        (\pi v)_i=v_i-\frac{\Delta_i}{\Delta_A}v_A
                      \qquad (i\ne A).
\]
Let \(J\) insert a zero at \(A\). This is not an invariant
quotient by \(\Delta\), because \(M\Delta=h\) may be nonzero
after projection. Instead use the strict **baseline**
\(\widetilde M=\pi M J\). It is strict in the retained order:
columns before the pivot can change only farther down,
while columns at later stages have zero entry at the pivot.
The mark commutes with \(J,\pi\), since every changed
coordinate has the pivot's clock. We write tildes for
projections and the retained clock mark.

The exact decomposition is
\[
 C^j\lambda=J\widetilde C^j\widetilde\lambda-2\Delta
        \quad(j\ge0),\qquad C^j h=J\widetilde C^j\widetilde h.
\]
It follows from \(\lambda_A/\Delta_A=-2\),
\(C\Delta=\Delta\), and \(h_A=0\).
Thus (1), and the exact degree-four/five word bounds for
\(MC^3\lambda-C^4\lambda/4,\ Mh,\ MCh\), give on all
retained rows
\[
\begin{array}{ll}
 \widetilde M\widetilde C\widetilde\lambda
    =\widetilde C^2\widetilde\lambda/2+2\widetilde h,
 &\widetilde M\widetilde C^2\widetilde\lambda
    =\widetilde C^3\widetilde\lambda/3+(\alpha+2)\widetilde h,\\
 \widetilde M\widetilde C^3\widetilde\lambda
    =\widetilde C^4\widetilde\lambda/4+\widehat F(\widetilde C)\widetilde h,
 &\widetilde M\widetilde h=\widehat K(\widetilde C)\widetilde h,\\
 \widetilde M\widetilde C\widetilde h
    =\widehat H(\widetilde C)\widetilde h .
\end{array}                                                       \tag{2}
\]
Here \(\widehat F,\widehat K\) are affine and \(\widehat
H\) is quadratic or lower. No arbitrary pure interpolation
replaces any of these actual word reads. A test against
\(M h\) or \(M C h\) is centered because \(h=M\Delta\)
already has zero continuous model. The scalar-group map
is unchanged by this projection, since \(U\Delta=0\);
to pool a projected column, use \(U J\).

## 2. Early strict normalized receipts

Call a retained row rough when \(\widetilde h_i\ne0\).
Before the first rough row, any nonzero-clock retained
ordinary weight must be zero: use the first strict equation
of (2), inducting over the preceding zero primary rows.
The first rough clock \(y\) is nonzero, since otherwise
that same equation would have a nonzero \(2\widetilde h_i\)
on a history of zero marked weights. Normalize \(Y=T/y\)
in the current units, rescale the baseline by \(1/y\), and
write \(r=(y^2/2)\widetilde\lambda/\widetilde h\) on rough
rows. Conjugate the baseline by the true primary
\(\widetilde h\), denoting its action on rough histories
by \(\mathcal L\). At the first rough row the pure inputs
in (2) impose \(r_1=-2\) and \(\alpha+2=4y/3\).
The true rough equations, whenever earlier nonrough
nonzero-clock ordinary weights are zero, are then
\[
 \begin{array}{lll}
 \mathcal L(Yr)=Y^2r/2+1,&
 \mathcal L(Y^2r)=Y^3r/3+2/3,&
 \mathcal L(Y^3r)=Y^4r/4+F(Y),\\
 \mathcal L1=k(Y-1),&
 \mathcal LY=H(Y),&
 \deg F\le1,\quad\deg H\le2 .
 \end{array}                                                     \tag{3}
\]
Here the intercept of \(k(Y-1)\) uses the first rough
row's zero earlier primary. A nonrough zero clock has
all the needed marked ordinary inputs equal to zero,
even with nonzero ordinary weight.

We justify the early history used with (3). The true
last two equations in (2), at any nonrough receiver,
kill its summed \(\widetilde h\)-weighted taps on at
most two distinct earlier rough clock values. If ratios
agree within each of those values, its earlier marked
ordinary sums are zero. Its nonzero-clock mass is then
zero by the first equation of (2). At a rough repeat of
a previous clock, compare its normalized row to the
earlier receiver padded strictly by zeros. The true reads
on \(1,Y\) have the same values there. At at most two
distinct earlier rough clocks these two constraints force
identical summed taps. The \(Yr\) equation gives identical
\(r\) at a nonzero repeat. Starting with the first rough
row and alternating these two arguments is an induction;
in particular it does not assume that two raw physical
rows at the same clock are equal. All the equations used
before the third different rough clock have only these
one or two genuine donor directions.

The second distinct rough clock \(s\) cannot be zero:
on the only earlier rough label \(1\), the first two
features \(Yr,Y^2r\) agree, but the zero receiver targets
would be \(1,2/3\). At \(s\), these same two true equations
and \(\mathcal L1\) give
\[
         r_s=-\frac{2}{s^2(3-2s)},\qquad k=\frac1{3-2s}.
\]
The undivided identity \(s^2(3-2s)r_s=-2\) supplies
\(s\ne3/2\). This is a ratio against a nonzero primary,
not division by ordinary mass. The real distinctness
guards also give \(s\ne0,1\).
The calibrated affine polynomial is
\[
                  F(Y)=-\frac{sY-3s-Y+4}{2(2s-3)} .
\]

There is a third distinct rough clock: because the pooled
\(q_3\) has at most one root, it is nonzero at at least
six of the seven distinct noncontact clocks. Projection
preserves those pools. In fact there are at least five
distinct rough nonzero clocks.

## 3. Regular and singular finishes

If \(s\ne1/2\), the two exact first sender features
\((1,Yr)\) at \(1,s\) have determinant
\[
           -\frac{2(s-1)(2s-1)}{s(3-2s)}\ne0 .
\]
For the next rough label \(t\), solve those two
original equations on the two actual older donors.
The remaining \(Y^2r,Y^3r\) remainders are affine in
\(r_t\). Their homogeneous determinant is
\[
            -\frac{t^2(s-t)^2(t-1)}
                         {2(2s-3)(2s-1)} .
\]
It fails at every new nonzero clock. At \(t=0\) the first
remaining original remainder is
\(2s/[3(2s-3)]\ne0\), so rough zero is not an escape.

If \(s=1/2\), the first two rough rows have \(Yr=-2\)
and \(k=1/2\); also \(F(Y)=(5-Y)/8\). A third distinct
rough receiver at zero would have taps \(a,b\) on
\(1,1/2\). Its true \(\mathcal L1,\mathcal L(Y^2r)\)
give \(a+b=-1/2,\ a+b/2=-1/3\).
The resulting \(\mathcal L(Y^3r)\) is \(1/2\), not
\(F(0)=5/8\). Until any rough zero, the first and fourth
equations of (3) propagate \(Yr=-2\) at all nonzero
rough rows, since their earlier \(Yr\) feature is a fixed
multiple of the primary. A nonrough nonzero clock during
this induction is dead by its true \(MC\lambda\) and
\(Mh\) equations. The first three nonzero rough clocks
therefore force \(H(Y)=(Y^2-1)/3\), from
\(\mathcal L(Y^2r)=-2\mathcal LY\) and (3). This identity
propagates the same law \(Yr=-2\) after any later rough
zero, because \(Y^2r=-2Y\) holds on all rough rows of
the history including zero. A nonrough nonzero clock is
still dead then: on the previous history the actual
marked ordinary column \(\widetilde C^2\widetilde\lambda\)
is a common constant times \(\widetilde C\widetilde h\),
and the true \(MCh\) and second pure equation of (2)
give zero weight there. This simultaneous induction
includes arbitrary repeat positions and signs.

Return to the physical reflected clock \(T\). The
propagated law, multiplied by an extra \(T\), is
\[
        (U\lambda)_i u_i^2=\kappa\,u_i(Uh)_i
\]
at all groups, including zero, for one nonzero constant.
Let \(p(T)=K_4(1-T)/(1-T)\), a polynomial of degree
three because primal zero is a contact. The exact scalar
rule applied to \(K_4(1-T)T^2p(T)\) must give zero:
its contact terms vanish, and its noncontact sum is
\[
 \kappa\sum_i \frac{u_i q_3(u_i)p(u_i)}{N'(u_i)}=0
\]
by leading interpolation, since the numerator has
degree at most \(1+1+3=5\) at seven labels.
But the polynomial is \((1-T)T^2p(T)^2\), whose
continuous integral on \([0,1]\) is strictly positive.
Its degree is only nine. This rejects the singular
branch even with a late rough origin and an affine
primary cofactor.

## Replay

With Python 3 and SymPy run:

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log

The checker pins the previous actual filtration, checks the
strict projected baseline and exact clock powers with a signed
non-invariant example, derives the two-donor equations and
zero-clock coefficients, and checks the cardinal cutoff and
positive polynomial identity. This is a written exact proof
with arithmetic replays, not a Lean statement.
