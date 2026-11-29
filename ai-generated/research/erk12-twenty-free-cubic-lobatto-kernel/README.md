# No free cubic reverse bank with independent quadratic defects in the seven-node 20-stage splice

This excludes a broad **circulating one-pilot** attempt to save a stage
from the proven [21-stage real ERK12 method](../erk12-twenty-one-real/README.md).
The eight-site scalar mesh is replaced by the seven Lobatto sites.
The midpoint is an independent transmitting pilot; only the two
endpoint scalar rows are folded into the forward bank. **The six reverse
rows are otherwise free**, not from the old RK4-output family.
The proof allows every possible repeat of their scalar clocks.
It is not a global width-20 lower bound.

## Chart and actual excess

Use the unchanged nine forward rows and quartic decoder of the
21-stage witness, and a strict six-row reverse bank \(R\), with
all reverse clocks on the seven-node scalar mesh for the prescribed
signed-copy alignments. The scalar stage rows are \(I_yD_R\) plus
arbitrary strict chronological scalar innovations.
Both endpoints do not transmit, as required for their forward
merges; the midpoint may transmit. Thus the intended width is
\(9+6+7-2=20\).
Seven distinct live scalar sites including both endpoints, exact
through degree eleven, are necessarily the Lobatto rule: the
monic factor of degree five after deleting the two endpoints
is orthogonal through degree four for the positive density
\(Y(1-Y)\).

Let \(C\) denote coordinatewise multiplication by the old clock
vector \(c=R\mathbf{1}\) and use powers of \(c\) componentwise.
Set \(d=Rc-c^2/2\). Assume \(D_R\) decodes every old word
in \(C,R\) through length three to its nominal polynomial in
\(Y\), and that \(d,Cd\) are independent.
They are genuine nominal-zero directions at lengths two and
three, hence they span the kernel of the cubic decoder.
In particular the actual six columns
\([\mathbf{1},c,c^2,c^3,d,Cd]\) form a basis.
Two rows at the same clock must have unequal defects \(d_i\),
and no clock can occur three times.
An unused degree-three decoder or a dependent \(d,Cd\) stratum
is **not** covered by this result.

The old length-four decoder discrepancies span
\[
 V=\langle N_4,Q_4,R_4,S_4\rangle,\quad
 N_4=Y^4-D_R(c^4),\quad
 (Q_4,R_4,S_4)=D_R(c^2d, R(Cd), Rc^3-c^4/4).
\]
Indeed, a length-three state of nominal \(uY^3\) has the
actual form \(u c^3+(\alpha+\beta c)d\).
Applying \(C\) or \(R\) and decoding gives the listed space,
since \(D_R(Rd)=0\). Conversely the pure clock word and
the descendants of the genuine length-three difference \(Cd\)
give \(N_4,Q_4,R_4\), and the difference between the primitive
of \(Y^3\) and \(Y^4/4\) gives \(S_4\).
Signs of the three nominal-zero discrepancies are immaterial.
All these polynomials vanish at zero, and \(N_4\) is monic of
degree four.

The joint length-four and clock-prefixed-length-five excess
space is exactly \(V+YV\). For an old word vector
\(v=p(c)+(\alpha+\beta c)d\), one has the actual identity
\[
 D_R(Cv)=Yp-p_3N_4+\beta Q_4,\qquad p=D_R(v),
\]
where \(p_3\) is the cubic coefficient. On a length-four
word with nominal \(w\), the discrepancy after multiplying
by \(Y\) is therefore \(Y(w-p)+p_3N_4-\beta Q_4\).
Use \(X=1-Y\) to convert to the actual clock-prefixed word;
the origin and degree bounds are unchanged.

Let \(h_0=X(X-1)(2X-1)\), \(h_1=h_0(2X-1)^2\), and
\(U=h_0\mathbb R[X]_{\le3}\), the exact joint size-six
and nonunary size-seven discrepancy space of the fixed head.
The [signed-transpose source argument](../erk12-twenty-one-real/README.md)
requires actual scalar primitive defects \(\delta(V)\) to be
orthogonal to \(\lambda U\) at length four. All shorter
ancestors have honest scalar words and primitives and vanish
by degree-eleven Fubini. The nonunary size-seven source has
no size-six child. The four eligible nonmidpoint interior
clocks evaluate \(U\) invertibly, so every eligible defect
is **pointwise zero** on \(V\).
Using actual size-six sources also forces
\[
 \mathcal{E}_h(f)=\sum_j C_{h,j} f(y_j)
               -\sum_i \lambda_i h(x_i) I_{y_i} f=0
 \quad (h=h_0,h_1,\quad f\in V+YV),
\]
where \(C_{h,j}=\sum_i\lambda_i h(x_i)\Gamma_{ij}\).
For the clock-prefixed length-five tests, adding a leaf at
the first parent skips the otherwise interfering unary size-seven
source. This argument does not separately zero any coupled
unary terms.

The last eligible scalar column \(\ell\) has \(C_{h,\ell}=0\)
even if the midpoint follows it, since \(h\) vanishes there.
If \(V+YV=Y\mathbb R[Y]_{\le4}\), take a degree-five polynomial
vanishing at zero and the four interior sites other than
\(\ell\). Its payout \(\sum_j C_{h,j}f(y_j)\) is zero,
but by quadrature and Fubini its integral is
\(\lambda_\ell H_h(x_\ell)f(y_\ell)\ne0\) for \(h=h_0\),
where \(H_h(X)=I_X h\).
The endpoints contribute zero and \(H_{h_0}=(1-(2X-1)^2)^2/32\)
is nonzero at \(\ell\).
Consequently \(\dim(V+YV)\le4\).

## The low excess rank is exactly one

Let \(L=\langle Q_4,R_4,S_4\rangle\subseteq Y\mathbb R[Y]_{\le2}\).
If \(\dim L=3\), \(L+YL\) already fills degrees one through
four, and \(YN_4\) gives a fifth direction.
If \(\dim L=2\), the required dimension bound implies
\(\dim(L+YL)=3\) and \(N_4\in L+YL\).
A nonzero element in \(L\cap YL\) now gives
\(L=\langle P,YP\rangle\). Necessarily \(\deg P=2\) since
\(N_4\) has degree four, and \(P\) is a multiple of \(Y(Y-u)\).
Thus \(V=Y(Y-u)\mathbb R[Y]_{\le2}\).
At the first eligible scalar clock \(v\), the only possible
prior observation is the midpoint \(m=1/2\).
Its exact primitive on \(V\) must satisfy \(I_v f=\gamma f(m)\).
Use \(Y(Y-u)(Y-m)\) and its product by \(Y\).
The two vanishing integrals give \(u+m=6v/5, um=3v^2/10\);
hence \(6v^2-12v+5=0\).
Its rational gcd with the nonmidpoint Lobatto polynomial
\((2v-1)^4-10(2v-1)^2/11+5/33\) is one.

If \(L=0\), \(Q_4=0\) forces all nonzero \(d_i\) to be
supported at two clock labels \(a,b\):
\(c^2d\in\langle d,Cd\rangle\).
Write \(d=d_a+d_b\) on those two disjoint supports.
The identities \(D_R(Rd)=D_R(R(Cd))=0\) put both \(Rd_a,Rd_b\)
in their span. Let \(a\) label the first nonzero defect
(the first nonzero clock, with \(d=-a^2/2\) there).
Strictness at the first \(a\) and then the first \(b\)-support
row gives \(Rd_b=0, Rd_a=k d_b\).
One can now induct in the chronology:
until the first clock \(b\), the only clocks are 0 and \(a\),
with \(c=(a/(-a^2/2))d_a\) on that prefix.
At any attempted other nonzero clock, \(d=0\) and
\(Rc=0\), impossible. On an \(a\)-row the same relation
gives \(d=-a^2/2\).
If \(b\ne0\), its first clock fixes a common nonzero defect
\(d_b=b_*\) there by
\((1-ak/(-a^2/2))b_*=-b^2/2\).
Then the induction continues with
\(c=(a/(-a^2/2))d_a+(b/b_*)d_b\); new nonzero clocks
remain impossible, since \(Rd_a,Rd_b\) vanish at them.
If \(b=0\), the initial representation of \(c\) works
throughout, regardless of the varying \(d_b\) values at 0.
In either case the decoder cannot reproduce four independent
clock powers. This proves \(\dim L=1\).

## Chronological rank-one algebra

From here the six raw reverse clocks are denoted
\(0,a,b,c,q,r\), in that order (indices zero through five).
The first clock \(a\ne0\) by the decoder basis.
If \(b=a\), the old condition \(Rd=\ell(c)d\) with
\(\ell(a)=0\) forces the tap into the earlier \(a\) row
to be zero, so those two rows have identical defects.
This is impossible.

First consider \(b\ne0,a\). Put \(t=d_2\ne0\),
\(\tau_0=R_{21}=(t+b^2/2)/a\), and \(d_1=-a^2/2\).
The guard \(t\ne0\) follows from cubic decoding of \(Rd\):
\(t=0\) would force \(\tau_0d_1=0\), inconsistent with
\(t=-b^2/2+a\tau_0\).
The two actual lower defects give affine functions \(E,\ell\):
\[
 Rc^2=c^3/3+E(c)d,\qquad Rd=\ell(c)d,\qquad
 (E(a),E(b))=(2a/3,(a^2\tau_0-b^3/3)/t),
 \quad (\ell(a),\ell(b))=(0,\tau_0d_1/t).
\]
To represent the three low polynomial modes modulo the decoder
kernel, subtract their unique affine correction on the first two
rough rows. The three resulting actual columns have components
\[
 J_i=(c_i-a)(c_i-b)d_i,\quad
 P_i=(R(C-a)d)_i,\quad
 S_i=(Rc^3)_i-c_i^4/4-S_0(c_i)d_i,
\]
where \(S_0(a)=a^2/2\) and \(S_0(b)=(a^3\tau_0-b^4/4)/t\).
The second formula uses \(D_R(Rd)=0\).
They vanish in the first three rows, and their span is one
by the quotient definition of \(L\).

### A clean third donor or a repeated early nonzero clock

If \(c\ne0,a,b\) and \(d_3=0\), then \(P_3\ne0\).
Otherwise \((b-a)t R_{32}=0\) and \(Rd=0\) at row 3
would leave no nonzero clock tap, contradicting
\(Rc=c^2/2\) there. Since \(J_3=0\) and the three
columns have rank one, \(J=0\) everywhere.
Thus all new nonzero clocks outside \(a,b\) are clean.
The only possible rank-one condition is \(S=\eta P\).
Write \(L_1=b-ta/d_1\) and
\(g=(a+b)2c/3-ab\); the clean row at \(c\) gives
\(L_1 R_{32}=c^2/2\ne0\) and rough second-to-first
moment ratio \(2c/3\).
If \(q\) is another new clock it is also clean.
The clock moment equations now give
\(R_{43}=q^2(q-c)/c^2\) into the first clean row,
and \(L_1R_{42}=q^2(3/2-q/c)\).
The residual \(S_4-\eta P_4\) is
\(-q^2(q-c)^2/4\).
If \(q=a\) or \(b\) repeats, subtract its old literal row,
and let \(\Delta\ne0\) be the change of its defect.
For \(q=a\) write \(u=\Delta\); for \(q=b\) write
\(u=-b^2\Delta/(2t)\).
On the difference equations the effective first rough blend
is \(u(3-2q/c)\) and the clean tap changes by
\(2(q-c)u/c^2\).
After the fixed affine defect contribution is subtracted,
the same \(S-\eta P\) residual is \(-(q-c)^2 u/2\).
Both are impossible. A repeat \(q=0\) or \(c\) has \(d_q=0\)
by \(J=0\), hence a duplicate decoder row.

If \(c=a\) or \(b\) repeats, its defect must change by
\(\Delta\ne0\). Its \(J_3=0\), and \(P_3\ne0\):
at \(a\), zero \(P_3\) kills the \(b\)-tap and then
\(Rd=0\) kills the \(a\)-tap; at \(b\), zero \(P_3\)
kills the \(b\)-tap and \(Rd=\ell(b)d\), \(Rc=b^2/2+d\)
recover exactly the old defect \(t\).
Thus \(J=0\) again.
When \(a\) repeats first the ratio \(\eta=S_3/P_3\)
is \(b(2b-a)/(2t)\).
When \(b\) repeats first, its lower equations give
\(t=-ab^2/[2(3a-2b)]\) and its ratio is
\(b^2(2a-b)/[2t(3a-2b)]\).
These follow by subtracting the old row: the \(b\)-tap
variation is respectively
\(-a\Delta/[3b(b-a)]\) and
\((E(b)-a)\Delta/[b(b-a)]\), and the cubic clock
moment on the predecessors is
\((a+b)Rc^2-ab Rc\).
If \(q\) is a new nonzero clock, it is clean by \(J=0\).
Its clock moments fix the single still-unrepeated rough
coefficient. They give \(S_4-\eta P_4\) equal to
\(-q^2(q-a)^2/4\) for an earlier repeat at \(a\),
or \(-q^2(q-b)^2/4\) for one at \(b\).
Repeating the other rough clock instead gives a different
ratio: for the order \(a,b\) of repeats the ratio difference
is \(-3b(a-b)^2/[2t(3a-2b)]\); for the order \(b,a\)
it is \(-3(a-b)^2/[a(3b-2a)]\).
The latter uses the now single original \(a\) tap:
\(P_4=(a-b)d_1R_{41}\) since \(Rd=0\) at \(a\).
If a displayed ratio denominator vanishes, that row's
\(P_4\) is zero while its actual \(S_4\) is nonzero
\((\Delta\ne0)\); it cannot share the same line.
A third copy of the same clock, or a repeat at zero with
\(J=0\), would violate independence of the decoder rows.

### A zero third donor after distinct nonzero clocks

If \(c=0\), its defect is nonzero to avoid a duplicate.
The two old moment equations and \(Rd=\ell(0)d\) require
\(t=-b^2/2\) or \(t=-ab/2\).
In the former case \(E(Y)=2Y/3,\ell=0\), and the
rank-one coefficients \(P/J,S/J\) fixed by row 3
are \(1/2,-1/2\), respectively.
Before row 4 one has \(Cd=-c^3/2\) even at the dirty zero,
so the condition on \(P_4\) together with \(S_4\) gives
\(d_4=-q^2/2\) for nonzero \(q\).
Then \(Rc=Rc^2=0\) on row 4; the two old nonzero taps
vanish and \(Rd=0\) also kills the dirty-zero tap.
The condition \(P_4=J_4/2\) forces \(q=a\) or \(b\),
then its defect duplicates the earlier row.
In the second case \(E(Y)=a-2b/3+(2b-a)Y/(3a)\),
\(\ell(Y)=(Y-a)/2\), and the coefficients are
\(1/3,-(a+b)/(6a)\).
Using \(Cd=-a c^2/2\) before row 4 now gives
\(d_4=-aq/2\) for nonzero \(q\).
The condition \(Rd=\ell(q)d_4\) kills the dirty-zero
tap, and its remaining required cubic clock moment has
residual \(-q^2(q-a)(q-b)/4\).
Again only duplicate defects are possible.
In both branches \(q=0\) would be a third zero clock.

### The regular nonzero \(c\)-precursor and its sole remaining repeat

Now \(a,b,c\) are nonzero and pairwise distinct, \(d_3\ne0\).
Let \(E_n=tE,\ell_n=t\ell,S_n=tS_0\), \(g=(c-a)(c-b)\).
The row at \(c\) has two nonorigin coefficients
\(X_0+X_1 d_3/t, Y_0+Y_1 d_3/t\), where
\[
 \begin{split}
 Y_0&=(c^3/3-ac^2/2)/(b(b-a)),&
 Y_1&=(E_n(c)-at)/(b(b-a)),\\
 X_0&=(c^2/2-bY_0)/a,& X_1&=(t-bY_1)/a.
 \end{split}
\]
Then \(d_3=tU_0/V_0\) for
\(U_0=-d_1X_0-tY_0\),
\(V_0=d_1X_1+tY_1-\ell_n(c)\).
The exact resultant in \(t\) is
\(ac^5(a-c)(b-c)/(36b(a-b)^2)\), so neither
\(U_0\) nor \(V_0\) vanishes on this branch.
Define
\[
 R_n=(b-a)(Y_0V_0+Y_1U_0),\quad
 D_n=(a^3X_0+b^3Y_0-c^4/4)V_0+
        (a^3X_1+b^3Y_1-S_n(c))U_0 .
\]
The known ratios are \(k=R_n/(gU_0)\) and
\(s=D_n/(gtU_0)\) for \(P/J,S/J\).
The unknown row at \(q\) therefore satisfies five
linear equations in its three nonorigin taps and defect,
with coefficient rows
\[
 \begin{pmatrix}
 a&b&c&-1\\
 a^2&b^2&c^2&-E(q)\\
 d_1&t&d_3&-\ell(q)\\
 0&(b-a)t&(c-a)d_3&-k(q-a)(q-b)\\
 a^3&b^3&c^3&-S_0(q)-s(q-a)(q-b)
 \end{pmatrix},
 \qquad b(q)=(q^2/2,q^3/3,0,0,q^4/4)^{\mathsf T}.
\]
The replay clears the third-column factor \(V_0\) and
fourth-column factor \(gtU_0\); both are proved nonzero.

For \(q\ne0,a,b,c\) the augmented determinant equals, up to
the guarded factors, \(t(2t+b^2)^3(2t+ab)\).
For a repeat at \(a,b,c,0\), subtract the corresponding
earlier row at the same clock: the repeated decoder read
requires a nonzero homogeneous solution with different
defect. Every four-minor of the coefficient matrix is
therefore zero. The selected exact minors give the following.

* For \(q=a\) or \(b\), off \(t=-b^2/2,-ab/2\) the
  two remaining required factors are incompatible.
  For \(q=a\), substitute \(t=ab/2-b^2\) into the
  other factor; it gives \(b(a-b)(a-c)\ne0\).
  For \(q=b\), substitute \(t=-ab^2/[2(2a-b)]\);
  the other factor gives
  \(ab^2(a-b)(b-c)/(2a-b)\ne0\), and \(2a=b\)
  cannot satisfy the first factor.
* For \(q=0\) the minor forces the same two values
  \(t=-b^2/2,-ab/2\).
  With no intermediate new zero clock, these values
  propagate \(d=-c^2/2\) or \(d=-ac/2\) at all
  nonzero rows by the displayed cubic identities.
  The product \(Cd\) would then be a nonzero pure
  clock power, incompatible with the decoder.
  If row 4 itself is zero, the same conclusion on
  \(Cd\) follows at the final row despite its possible
  dirty-zero predecessor. For the first cone the
  ratios at row 3 were \(k=0,s=1/2\); they force
  \(R(Cd)=0\), \(Rc^3=c^4/4+(c^2/2)d\), and
  \(Cd=-c^3/2\) on the predecessors.
  For the second cone \(k=1/3\) and on predecessors
  \(Cd=-ac^2/2\), so the \(P/J\) and \(Rc^2\)
  conditions give \(d=-ac/2\) at any nonzero final
  clock. A zero final clock contributes zero to \(Cd\).
* For \(q=c\), the remaining factor is
  \(2t(2a-c)+ab(2b-c)=0\).
  Thus \(t=ab(c-2b)/[2(2a-c)]\), with both
  \(2a-c,2b-c\ne0\). This is a genuinely different
  possible reverse prefix with a repeated nonzero
  clock and differing defects, not a limit of a
  well-conditioned all-distinct row solve.

In this last pattern collapse the two incoming taps at
clock \(c\) into their sum and their \(d\)-weighted sum,
which are independent variables since their defects differ.
The last-stage determinant has nonzero factor
\((r-c)\Lambda(r)\), where
\[
 \Lambda(y)=-abc+(2ab-ac-bc+c^2)y .
\]
The determinant replacing the defect column is a nonzero
factor times \(r^2(r-c)^2\). A triple repeat \(r=c\) is
impossible; \(\Lambda(r)=0\) gives inconsistency since
\(\Lambda(0)\ne0\). Otherwise the exact required defect is
\[
 d_5=-\frac{a r^2(r-c)(2b-c)}{2\Lambda(r)} .
\]
For \(r=0,a,b\) this duplicates the already present defect,
so only \(0,a,b,c,r\) with distinct clocks remain.

Let \(J_*(Y)\) be the quartic interpolant of
\(Y^2(Y-c)^2/\Lambda(Y)\) at \(0,a,b,c,r\).
It is, up to one common nonzero factor, the interpolant
of \((y-c)d_y\) on those five clock labels (all zero at
the two repeated \(c\)-profiles). Its quartic coefficient
\(j_4\ne0\) is required by the cubic decoder basis:
otherwise a pure cubic vector would agree with
\((c_i-c)d_i\) on all six rows.
Both pure \(c^4\) and \(c^2d\) force the affine defect
coefficient at the repeated clock \(c\), by comparing its
two independent samples. Consequently their unnormalized
excesses span exactly
\[
 \left\langle J_*(Y),\;(Y+c)J_*(Y)
                   -j_4Y(Y-a)(Y-b)(Y-c)(Y-r)\right\rangle .
\]
For \(c^4\), subtract a multiple of the interpolant of
\((y-c)d_y\) to eliminate the quartic coefficient.
For \(c^2d\), the pure polynomial before the same
quartic correction is the interpolant of
\((y+c)(y-c)d_y\), exactly the second displayed expression.
Thus the needed first eligible primitive is known on
these two **actual** modes without solving for further
scalar taps. [clock_census.py](clock_census.py) checks all
360 ordered \(a,b,c,r\) choices in the exact real Lobatto
radical field. There are 1,328 remaining first-eligible
tests after the stated pivot restrictions. All 240
determinant zeros have *both* midpoint evaluations zero
and at least one required integral nonzero; there are
no genuine first-pilot pairs.

### A first return at clock zero

It remains to allow \(b=0\) with nonzero defect \(t\).
The cubic equalities now give \(E(Y)=a-Y/3\),
\(\ell(Y)=(Y-a)/2\).
If \(c=0\) this is a third copy. If \(c=a\), the identity
\(Rc^2=a Rc\) on that row forces \(d_3=-a^2/2\),
duplicating the original \(a\)-read.
Otherwise row 3 must have
\[
 d_3=c(c-3a/2),\quad
 R_{31}=3c(c-a)/(2a),\quad R_{32}=c^2(c-a)/(2t).
\]
The Lobatto clock list has no ratio \(3/2\), so its \(J_3\ne0\).
Here the rank-one coefficients are
\(k=a/(3a-2c)\), \(s=-(a-c)/(2(3a-2c))\),
and \(S_0(Y)=a^2-aY/2\).
The exact augmented row-4 determinant forces \(q=0,a,c\).
The first is a third zero; for \(q=a\), the two equalities
\(Rc^2=(2a/3)Rc\), \(R(Cd)=0\) force the tap into \(c\)
to vanish by \(c(c-a)(c+a)\ne0\); then the \(a\) tap
vanishes and the \(a\)-defect duplicates.
For \(q=c\), subtract the earlier \(c\)-row and let \(w\)
be the additional tap into it. The pure moment equations
give tap change into \(a\) equal to \((3a-4c)w/a\)
and defect change \(3(a-c)w\).
The \(P/J\) difference then contains the nonzero
prefactor times \((2a-c)w\), forcing \(c=2a\) to
obtain independent samples.
The only such Lobatto pair is \(a=1/2,c=1\).
Then the fourth pure clock excess is exactly
\(Y(Y-1/2)(Y-1)(Y-r)\); there must be a fourth distinct
clock \(r\). Its midpoint observation is zero and
the 16 exact \(r\)/eligible clock integrals are all
nonzero. This too fails.

## Replay and scope

Run `python3 -B symbolic.py` with SymPy for the exact
rational-function identities, and `python3 -B clock_census.py`
alongside the published 22-stage Lobatto packet for the small
real radical-field arithmetic. The latter accepts the path
to that packet as an optional first argument.
These are algebraic coefficient checks, not floating fits.
The construction could still require a different forward
head, a different scalar mesh or fold, or the **dependent**
\(d,Cd\) cubic kernel, not eliminated here.
