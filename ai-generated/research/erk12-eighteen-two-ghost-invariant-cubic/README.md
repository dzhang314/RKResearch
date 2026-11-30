# Invariant \(f_6=6\) forces the two ghosts to be the entire cubic pure room

**Result.** Suppose a real strict explicit width-eighteen ordinary
order-twelve tableau has exactly two physical zero output weights,
\(f_6=6\), and a genuinely \(C\)-invariant \(F_6\),
where the grade is rooted size minus one and \(C=\operatorname{diag}(c)\).
Then the two ghosts are exactly physical rows **2 and 3** and
\[
                         F_3=\ker B,\qquad B=\operatorname{diag}(b).
\]
Moreover \(BF_6=L_5\) consists of four actual one-clock rank-one
fibres, and at least two of those fibres have nonconstant nonzero
amplitudes \(h_i/b_i\) on their active rows. The remaining
\(F_3=\ker B\) case is not excluded. No statement about the
unrestricted eighteen-stage question follows.

## 1. Invariance forces the full ghost plane and the exact four-fibre room

Use the genuine paid order-twelve flags as in the
[global invariant split](../erk12-eighteen-two-ghost-f6six-ingress/README.md).
Write \(G=\ker B\), \(H_j=F_j\cap G\),
\(W=\operatorname{Ann}(E_6)\), and \(\pi\) for restriction to the
sixteen actual living (nonzero-output) physical coordinates.
The split gives \(f_5=5,F_6=F_5+CF_5,H_5\ne0\),
\(E_6=P_6(c)\oplus F_6\), and \(\dim W=5\) with \(W\)
not invariant. It also gives \(bA=b(I-C)\),
\[
     L_j=hP_{j-2}(c)\quad(2\le j\le5),\qquad
     h=2b(I-C)A-b(I-C)^2,\qquad
     L_5=\{r\in W:r_{18}=0\},\quad\dim L_5=4 .
\]
Every genuine pure has physical origin read zero.

In fact \(BF_6\subset W\), even though a generic grade-six by
grade-six product would exceed the order budget. For \(v\in F_6\),
the row \(Bv\) kills constants by the paid grade-six condition,
so \(C\)-invariance of \(F_6\) lets it kill every scalar clock power.
It kills \(F_5\) by the genuine grade-six plus grade-five payment.
It also kills \(CF_5\): move the extra \(C\) onto \(v\), which
is still genuinely in \(F_6\). This proves the containment.
If \(\dim H_6=1\), then \(BF_6\) has rank five, equals \(W\),
and would make \(W\) invariant, contradiction. Thus \(H_6=G\)
and both ghosts are internal. The actual \(BF_6\) is invariant
and rank four; write \(Q=BF_6\) as a row space and
\(\mathcal V=\pi F_6\) as its equivalent living column space.

We claim \(Q=L_5\).
Their intersection in \(W\) has rank at least three.
If a localized \(h\) row at an active clock \(\lambda\) fails
to belong to \(Q\), then for every \(p\in P_3\) with \(hp\in Q\)
the numerical value \(p(\lambda)\) must vanish. This is because
\(Q\) is invariant and diagonal interpolation localizes
each of its rows. There can be at most one such label:
the coefficient space for \(Q\cap L_5\) has dimension at least
three and the map \(p\mapsto hp\) on \(P_3\) is injective.
If \(h\) had at least five distinct active clocks, at least
four of its separate localized rows would therefore belong
to \(Q\). A fifth inside \(Q\) is impossible by rank. The four
span \(Q\), and all four have zero terminal read, so \(Q=L_5\).
But a four-dimensional invariant cyclic span for \(h\) can
have only four active clocks. Consequently \(h\) has exactly
four, and \(L_5\) is itself invariant. If \(Q\ne L_5\) their
sum is \(W\), again making the latter invariant. This proves
\(Q=L_5\).

In particular \(h\) vanishes at both actual ghosts, at origin,
and at terminal, and \(\mathcal V\) is the sum of four rank-one
localized living profiles. At each label \(\lambda\), let
\(S_\lambda\) be the actual living support of that profile,
i.e. the rows with \(h_i\ne0\) at clock \(\lambda\). A living
row outside this support is called dormant, even at a head
clock. The raw supported profile on \(S_\lambda\) is \(h_i/b_i\).
All \(F_6\) reads are zero on dormant rows. Both actual origin and
terminal are living dormants. No sign or range restriction
has been made on the numerical clocks or weights.

## 2. At most one nonconstant active fibre is impossible

Call \(S_\lambda\) exceptional if its constant indicator is
not in \(\mathcal V\). In this rank-one setting that means the
nonzero \(h_i/b_i\) amplitudes are not all equal.
Suppose there is at most one exception, at clock \(\rho\)
if any. Every other active fibre has pooled ordinary weight
zero: its genuine localized indicator read lies in \(F_6\)
after an arbitrary allowed ghost lift, and the true \(b\)
kills it. A scalar quadrature through degree eleven must have
at least six distinct labels with nonzero pooled weight,
since otherwise the squared monic hull of its at-most-five
scored labels has positive integral and vanishes on them.
Thus at least five distinct living dormant labels exist, as
every score comes from a dormant label or the one exception.
In particular there are at least two distinct nonzero living
dormant clocks \(u,v\), taken in actual physical order:
\(u\) is the first nonzero living dormant clock and \(v\) is
the first other nonzero living dormant clock. They need not
be adjacent physical rows and intermediate head peers,
ghosts, and repeats at 0 or \(u\) are allowed.

In the separated actual grade-five bank \(E_5=P_5(c)\oplus F_5\),
require numerical zero on every active living row, both
actual ghosts, and the physical origin. Each active fibre
costs at most one numerical equation if nonexceptional, and
two if exceptional. Indeed \(F_6=F_5+CF_5\) gives exactly the
same restricted pure room on that one clock at grades five
and six, and all nominal polynomials give a scalar constant
on the fibre. So the total cost is at most eight, or seven
if there is no exception. If the exceptional clock is
\(\rho=0\), its two equations already include the origin
condition on scalar models: because its indicator is
independent of its pure line, a zero read on the fibre
requires \(K(0)=0\). Thus the cost is again at most seven in
that case. Numerically pure \(F_5\) columns are injected
by those tests, since they vanish elsewhere on living rows
and both ghost reads are tested. Since \(E_5\) has rank 11,
the scalar models of this actual zero bank form a space
\(\mathcal K\) of dimension at least three (at least four
in the seven-equation cases).

Any \(K\in\mathcal K\) has \(K(0)=0\); if \(\rho\ne0\) is
exceptional, also \(K(\rho)=0\).
At the first nonzero living dormant \(u\), all its strict
predecessors read zero in the corresponding actual input, and
the true grade-six pure error at \(u\) vanishes. Therefore
\(JK(u)=0\), with \(J\) the primitive from zero.
Without a nonzero exceptional clock, these two independent
conditions exhaust the dimension, as in the
[two-dormant cut](../erk12-eighteen-two-ghost-invariant-cut/README.md),
so \(\mathcal K=\{K:K(0)=JK(u)=0\}\).
With a nonzero exceptional clock, the third condition is
independent: \(K=X(X-\rho)^2\) vanishes at both 0 and \(\rho\)
but its anchored integral at nonzero \(u\) is positive,
by scaling to weight \(x\,dx\). Thus in that case
\[
             \mathcal K=\{K\in P_5:K(0)=K(\rho)=JK(u)=0\}.
\]

At the first different nonzero living dormant \(v\), every
predecessor in the corresponding actual input is again zero
except possibly living dormants at \(u\). Each such read is
\(K(u)\). Therefore \(JK(v)=tK(u)\) on \(\mathcal K\),
where \(t\) is the sum of the actual taps into those
identical scalar reads. Both original ghost reads individually
remain zero; neither ghost tap has been merged. Factoring
through \(JK(u)\), on the whole anchored model space (with
\(K(\rho)=0\) if imposed) one has
\[
                           JK(v)=\alpha JK(u)+tK(u).
\]
In the case of just the origin anchor, the moment test in the
cited two-dormant cut again gives \(v^2(v-u)^2=0\).

In the other case set \(a=\rho/u\ne0,\ r=v/u\notin\{0,1\}\)
and \(\beta=t/u\). On the four polynomials
\(K=X^{j+1}(X-\rho)\), \(0\le j\le3\), the exact conditions
after denominators are cleared are
\[
 r^{j+2}\big((j+2)r-(j+3)a\big)
 =\alpha\big((j+2)-(j+3)a\big)
   +\beta(j+2)(j+3)(1-a).
\]
Let \(F=-5a^2+4ar+3a-2r\), \(D=-6a^2+5ar+4a-3r\).
The determinants of their two successive three-row windows,
with columns the two right-hand coefficient columns and
the left-hand value, are respectively
\[
     12r^2(a-1)(r-1)^2F,\qquad 20r^3(a-1)(r-1)^2D .
\]
If \(a\ne1\), this forces \(F=D=0\), whereas
\((5a-3)F-(4a-2)D=-a(a-1)^2\ne0\).
If \(a=1\), the tap column vanishes and the determinant
of the first two rows in the remaining two columns is
\(-3r^2(r-1)^2\ne0\). Both cases contradict the actual
advances. This scalar last gate itself is purely algebraic;
ordering has only been used in the quadrature count and
the positive independence test.

## 3. The cubic room is wholly hidden at physical 2 and 3

Suppose there is a true \(v_0\in F_3\) with \(Bv_0\ne0\).
By the paid pairing with \(E_8\),
\(Bv_0\in L_3=hP_1(c)\). A nonzero affine coefficient
cannot vanish at more than one of the four active \(h\) labels.
Thus \(v_0\) has nonzero amplitude on at least three of the
rank-one living fibres, proportional to the corresponding
profile at each. Its genuine square \(v_0^2\) lies in \(F_6\)
by grade three plus three. On each of those fibres its
square is in the same one-dimensional localized line,
so \(v_0\) is uniform on its nonzero support and that fibre
contains its constant indicator. Hence at most one fibre
could be exceptional, already excluded in section 2.

Thus \(BF_3=0\), and since \(f_3\ge2\) while \(G\) has
dimension two, \(F_3=G\). In particular the quadratic pure
\(d=Ac-c^2/2\) and its actual advance \(Ad\) are supported
on the ghosts. Physical \(2\) is a ghost since \(c_2\ne0\)
by literal origin nonduplication and \(d_2=-c_2^2/2\ne0\).
If physical 3 were living, strictness and \((Ad)_3=0\)
give \(A_{32}d_2=0\), hence \(A_{32}=0\).
Then \(d_3=0\) forces \(c_3=0\) and \(A_{31}=0\).
Physical 3 would literally duplicate origin, impossible by
the width floor. Therefore physical 3 is the second ghost.
Section 2 also requires at least two nonconstant active fibres.

The companion module checks the exact cleared determinant
identities and their scalar consequence in a commutative
ring with explicit no-zero-divisors and nonzero integer
guards. These are not native proofs of the full graded
ingress or the remaining explicit two-ghost case.

