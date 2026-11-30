# Original real DIRK14 M4 (2,2): active off-grid extra head, constant remainder, is impossible

**Scope.** In the original ordinary real order-14 width-19
full-\(E_{11}\) \(M_4\) \((k,z)=(2,2)\) residual of fifth
rank three and nonzero numerical \(q\)-pools, assume the
second forward core clock \(\tau\) is an active head,
\(G(\tau)\ne0\), and the true remainder is a **nonzero
constant** \(t\):
\[
                 G+SP=tK_0,\qquad K_0(\tau)\ne0,
\]
where \(K_0\) is the monic degree-six hull of the six other
head clocks. This entire subcase is impossible, including
the numerical terminal clock \(\tau=1\) when the terminal
and exceptional states are separate. No common- or
distinct-clock hypothesis on the two reverse axes is needed.
A genuinely affine remainder is not covered.

## 1. True class trace and the clean signed residue

Use the [two-core low-head reduction](../dirk14-m4-rank-three-two-core-low-head-residual/README.md).
The actual shape is \(v=w+u_v\in F_4,\ v^2=wP+u_8\),
\(e_s=G(c)+u_s+wS\), with \(u_v,u_8,u_s\in U_f\),
\(\deg P\le4,\ \deg S\le3\), \(w=P(c)\ne0\) on off-\(\tau\)
heads. The degree-seven leading term of \(G\) and the
degree-six remainder force \(\deg P=4,\deg S=3\), with
\([x^4]P[x^3]S=-429\).
Also \(P\) is nonzero at all roots of \(G\): a common
root would be an off-\(\tau\) head with \(w=P=0\).

Here \(D_\infty=\operatorname{Ann}U_r\) is a literal
17-class space. The local proof in the
[k=1 class analysis](../dirk14-m4-rank-three-two-core-low-k1-classes/README.md)
uses only \(G(\tau)(G+SP)(\tau)\ne0\), the actual local
square, and \(hw=0\). These hold here too: the local
\(hw\in F_9\) refund has a head polynomial of degree
at most five and **six** other head zeros, sufficient
also for this \(k=2\) chart. A two-amplitude \(h\) at
\(\tau\) would span the whole local core, so an active
unmasked row would have \(G+SP=0\), impossible.
Thus \(h\) has one amplitude. On the unmasked
exceptional block \(u_\tau,w\) span the trace and
\(G{\bf1}+S w\) is a multiple of \(u_\tau\).
If \(S(\tau)=0\), \(u_\tau\) is a nonzero constant
there and the square is genuinely quadratic in \(w\).
If \(S(\tau)\ne0\), \(w=w_0+s u_\tau\), \(w_0=-G/S\),
and \(v=w_0+r u_\tau\). The scalar square polynomial
in \(u_\tau\) has nonzero constant term \(w_0(w_0-P)\);
so it has at most two amplitude classes, also exactly
two by the two-dimensional trace. If the separate
mask shares \(\tau\), the terminal core coefficient
in \(u_\tau\), when nonzero, makes that coordinate
constant on the mask. If it vanishes, \(w=w_0\) on
the complement; the square forces the \(u_\tau\)
coefficient of \(v\) nonzero (otherwise its nonzero
constant square read would fail there).
The genuine \(hv\in F_7\) is then local pure core by
its off-\(\tau\) head zeros, so \(h u_\tau\in U_f\).
Choose \(u_\tau\perp h\): since \(u_\tau\) is nonconstant
on the complement, this makes it zero on the mask.
Thus the mask is indeed a single separate class.
This uses \(E_9\subset D_\infty\) only; there is no
assertion \(E_{10}=D_\infty\).

As in the [two-forward tail](../dirk14-m4-two-forward-one-reverse-invisible-tail/README.md),
neither actual exceptional \(u_\tau\) value is zero
(the local terminal and square would give \(w=P\)
and \(G+SP=0\) there). Both exceptional signed class
pools are nonzero by the local \(q u_\tau\)-kernel
and \((qw)_\tau\ne0\); their ordinary pools are zero
from \(b u_\tau\in U_r\). All six other heads are likewise
signed-only. The mask is silent. Count eight ordinary
clean classes, six off-\(\tau\) heads, two exceptional
classes, and one mask. The two redundant physical
rows need not be distributed in any specified way.

Write \(P_*=(x-\tau)P\), and \(K=(x-\tau)K_0\).
The exact signed \(qw\) pools are \(\eta/K'\) on the
seven head clocks, and the numeric \(q\) moments vanish
through degree nine. Its scalar Cauchy transform
times \(GK\) has numerator degree at most three.
At every head clock its numerator value is \(-\eta S\)
by the true terminal relation (at any shared \(G\)-root
both sides are zero, because the transform has only
simple poles and \(qw\ne0\)). Thus the transform is
\[
           -\frac{\eta S}{G K}=\frac{\eta}{P K}
                             -\frac{\eta t}{P_*G}.
\]
The first fraction supplies precisely the head-class
residue at a shared \(G\)-root (none of these equal \(\tau\)).
So the literal clean signed entry is
\(W_r=-\eta t/[P_*(r)G'(r)]\) at those seven roots,
with \(P_*(r)\ne0\). At \(\tau=1\), the literal terminal
has \(q_s=0\), so it adds no residue and remains a
separate ordinary coordinate.

Use earliest-forward class insertion and reverse class
sum for the two-dimensional \(U_r\). It is causal and
the projected \(M_4,M_5,M_6,M_7^0\) multipliers have
degrees \(0,1,2,3\), respectively. The exact advance
correction is affine because \(N U_r\subset M_5\).
Use the
[nohead two-axis proof](../dirk14-m4-two-two-offgrid-no-head-exclusion/README.md)
for these very same genuine scalar/head caps, not for
a different stage rank.

## 2. Pay the missing grade at the terminal

Use \(\Theta_*=(C-\tau)(P(c)-v-\text{mask correction})\),
a genuine grade-five clean-only vector of model \(P_*\).
Choose a constant \(B\) with \(B(\tau)=S(\tau)/t\) and
put \(U=K_0-PB\). The actual grade-six vector
\(Z=U(c)+wB+[U(\tau)/G(\tau)]u_{s,\tau}\), with its
separate mask cleared, is clean-only: at off-\(\tau\)
heads it reads \(K_0=0\), and at both exceptional
classes it vanishes by the same terminal calibration
as the [two-axis shadow](../dirk14-m4-two-forward-one-reverse-single-class-shadow/README.md).
Its clean model is \(U\). The polynomial comparison
gives \(G=tU+P(tB-S)=tU+P_* V_2\), where
\(V_2=(tB-S)/(x-\tau)\) is quadratic and
\([x^2]V_2=-[x^3]S\ne0\). This is the literal
clean-class identity \(e_s=tZ+V_2(C)\Theta_*\).
Consequently
\[
 C^2\Theta_*-\rho e_s\in E_6,\qquad
                \rho=\frac{1}{[x^2]V_2}=\frac{[x^5]P_*}{429}.
\]
This is the crucial grade refund. The same subtraction
does not alter a true \(A\) or \(K_A=CA-AC-A^2\) read,
since \(Ae_s=0,\ Ce_s=e_s\).
In particular for \(\Phi_1=C\Theta_*\in E_6\),
the true \(Z_a=(C-a)\Phi_1-\rho e_s\) is grade six
and vanishes through the first proper clean \(a\).
Its \(F_8\) commutator kills the \(H_8\) sample line
at \(a\); at the second proper \(b_2\), its literal
first pivot gives **zero second diagonal**, since
\(b_2(b_2-a)P_*(b_2)\ne0\).
Only \(F_8\) has been used in that refund.

This lowering did require \(t\) constant. For an affine
remainder a multiplication by the remainder would
generally cost a genuine grade on the \(wB\) term.

## 3. All eight signed-only class representatives are earlier than the first clean

The genuine grade-six single-class shadows of the
[two-forward shadow](../dirk14-m4-two-forward-one-reverse-single-class-shadow/README.md),
§2, apply with \(K_0\) of degree six: for an off-\(\tau\)
selected \(\xi\) the numerator \(\Omega=K_0/(x-\xi)\)
now has degree five, so all bounds hold. An exceptional
selected \(\xi=\tau\) is paid by \(w\mathcal P_2\subset F_6\)
and by cancelling the other class with its nonzero
\(u_\tau\). For a selected late class the model is
\(F=x(x-a)Q\), \(P_*(r)=k(r-\xi)Q(r)\) at every other
proper \(r\), all denominators guarded. For the off-\(\tau\)
shadow the nonzero \(\gamma\) uses the prior fixed unequal-center
contact if its terminal comparison has zero quadratic
coefficient, exactly as before. No equation at \(E_{10}\)
is needed: pure clean \(F_8,F_9\) lines are read through
the actual class ordinates in \(D_\infty\).

The two fixed late cuts of that source give every
signed-only class representative before \(b_2\);
our genuine \(k=2\) reflected caps are narrower.
If a head is still between \(a,b_2\), choose the
latest first representative among all eight signed-only
classes. Its genuine \(F_8\) commutator is zero at
\(a\); its degree-at-most-four head term has at least
five distinct earlier off-\(\tau\) zeros. One earlier
exceptional class with nonzero \(u_\tau\) then kills
the remaining local core, while the actual early
mask is zero. Thus \(K_A\Phi_\xi=0\) exactly, with no
division between the two equal numerical \(\tau\) clocks.
The literal selected diagonal is zero and \(A\Phi_\xi\)
is zero through that row, including at all earlier
head/mask representatives. Any later raw copy has
the same grade-seven class value.
At the second clean, \(A^2\Phi_\xi\) vanishes: the
first clean was input-zero and its first advance zero,
the second clean's actual diagonal is zero by §2,
and all heads/mask have zero first advance.
Thus \(K_A\Phi_\xi(b_2)=0\) forces the sum of raw
taps from the selected class to vanish, just as in
the [latest-head nonhead proof](../dirk14-m4-two-two-offgrid-no-head-exclusion/README.md).
The four actual forward contacts are \(JF(a)=JF(b_2)=0\)
and \(J[xF](r)+l H_8(r)=0\), \(r=a,b_2\).
The first five proper reverse cleans now precede
the first signed-only row and have the same true
factorized ratios; the degree-five scalar and linear
head outputs in \(W\mathcal P_2\) give the very
same affine five-value fit after factoring its root.
The exact binary quintic batches are unchanged.
Hence no signed-only class is after the first clean.

## 4. Last two exact cuts

If the first actual clean diagonal is nonzero,
\(K_A\Phi_1\) is clean-only with nonzero \(H_8\)
line. The true \(q,cq\in M_5\) give \(L_7/P_*\)
of degree at most three on the six proper clean
sites. The anchored degree-four ratio and *affine*
reflected cap give the monomial and three global reads,
as in the nohead source §4. The genuine upper scalar
input degree six uses \(M_7^0\). At the first signed-only
class of nonzero inverse clock, the two \(k=1,2\)
reads force different diagonals. If both exceptional
classes are at numerical reverse zero, both input
coordinates are zero in these two tests and remain
separate from each other and the literal terminal.

If the first actual clean diagonal is zero,
\(K_A\Phi_1=0\): it is grade eight, clean-only by the
earlier head placement, and has zero \(H_8\) coefficient
from the first clean. All actual first advances prior
to \(b_2\) are zero (the heads earlier, first clean
zero diagonal, later raw copies constant through grade
seven); the zero second diagonal gives \(A^2\Phi_1(b_2)=0\).
Thus \(K_A\Phi_1(b_2)=0\) gives zero class tap from the
first clean. We obtain zero primitives on \(\Phi_1\)
and the lowered \(C\Phi_1-\rho e_s\) at \(a,b_2\).
The actual \(A(CZ_a)\) also vanishes there by the
true lower triangular prefix. Its genuine grade-eight
clean leak yields the common \(l H_8\). Thus the six
homogeneous contacts on \(P_*\in\mathcal P_5,l\) are
\[
 \begin{aligned}
 J[xP_*](r)&=0,\\
 J[x^2P_*-\rho G](r)&=0,\\
 J[x^2(x-a)P_*-\rho xG](r)+l H_8(r)&=0,
       \qquad r=a,b_2,\quad \rho=[x^5]P_*/429 .
 \end{aligned}
\]
For each ordered pair \(a,b_2\), their fixed coefficient
matrix has rank six, with a projectively unique nonzero
quintic profile from cofactors. On the other four proper
knots use \(V_i=\beta_{1-y_i}P_*(1-y_i)G'(1-y_i)\)
as the true clean ratios up to nonzero scale.
The first four retained proper clean rows are headless.
Take the actual degree-four anchored scalar interpolation
\(p(y_i)=1/V_i\); its input agrees with the appropriate
constant multiple of \(W\) across that prefix. Both
primitive errors are **affine**, because \(k=2\).
Thus \(V_i Jp(y_i)\) has an affine fit on those four.
The fixed highest cubic divided difference is nonzero
for each of the 30 orders at all four split primes,
contradicting even a quadratic fit. It need not be
assumed affine on any omitted node.

## Verification

~~~sh
python3 -B verify_inputs.py
bash replay.sh
lean -j1 ActiveConstant.lean
sha256sum -c SHA256SUMS
~~~

The new replay checks the 6-by-7 ranks and fixed last-four
mixed fits at four fully split primes, with independent
Bareiss and optional FLINT. The older 6-by-6/8-by-8/10-by-10
late cuts are rerun unchanged. No unknown timetable,
weight, or polynomial coefficient is reduced. The module
checks the cleared terminal grade-refund identity and
degree arithmetic; the rooted grade and chronology proof
is mathematical.
