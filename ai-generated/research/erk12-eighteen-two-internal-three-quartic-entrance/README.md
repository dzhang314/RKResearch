# A literal 4/5 equal-clock entrance at quartic rank three, with two ERK12 ghosts

**Scope.** Let a real width-eighteen strict explicit tableau have
true order at least twelve, exactly two internal zero weights,
\(f_6=7\), \(\dim(F_5\cap\ker B)=1\), and non-clock-invariant
\(W=\operatorname{Ann}(E_6)\). Assume \(f_4=3\).
Then, with physical labels,
\[
 c_3\ne0,\qquad c_4=c_5=2c_3,\qquad
 \text{the ghost positions are }\{2,4\}\text{ or }\{2,5\}.
\]
If both ghost reads of the quadratic defect are nonzero,
the position is necessarily \(\{2,5\}\), with
\(c_2=c_4=c_5=2c_3\). If the second ghost is silent in that
defect, the physical 4/5 cubic amplitudes are unequal.
This is a causal reduction, not an exclusion of its survivors
or a higher real stage bound.

## 1. Common true cubic and quartic primitives

Use the [exact two-ghost placement](../erk12-eighteen-two-ghost-placement/README.md);
the second ghost \(g\) is at \(3,\ldots,10\), the physical
quadratic defect \(d=Ac-c^2/2\) is ghost-supported, and \(d_2\ne0\).
Set \(s=d/d_2\), \(v=As\), \(\theta=c_2\), \(t=c_3\).
If the two defect values are nonzero, \(s=e_2+e_g\)
and \(c_g=c_2\), with \(g\ne3\); otherwise \(s=e_2\).
Then \(v_3=A_{32}\), \(c_2A_{32}=t^2/2\), and
\(\theta,t,v_3\ne0\) by the actual quadratic reads
and origin nonduplication at rows 2 and 3.
In the silent \(g=3\) case \(v_3\ne0\) has zero \(d\)
read, so a ghost-only \(v\) would contradict that
\(F_5\) has only its line \(s\) on the ghosts.
Thus \(v\) always has a nonzero living projection.

The actual living \(F_5\) is \(wP_3(c)\), with at least
eleven effective labels and \(w=h/b\) on living rows.
Two genuine clock shifts show that \(v=wR(c)\) on the
living part, with \(0\ne R\in P_1\). Its first two
living clock powers are independent. Since \(s,v\)
are true cubic pures and growth permits only two
through \(f_4=3\), the **whole original** flags are
\[
              F_3=\langle s,v\rangle,\qquad
              F_4=\langle s,v,Cv\rangle.
\]
This gives cubic, quartic, and \(Av\) identities on
actual physical rows, not just positive-weight rows.

Use \(X=c/t,\ U=\theta v/t^2\).
On rows whose quadratic defect is zero, remove all
literal ghost donors of the uniform defect \(s\), and
write \(M=A/t\) for the resulting marked numerical
operator at the rows under consideration. If \(s=e_2\),
only row 2 is removed, keeping \(g\) in this submatrix.
If \(s=e_2+e_g\), we first use it only in the prefix
strictly before \(g\), where the later ghost is not
a donor. In either case the removed donor clocks
are \(\theta\); the removed contribution to a scalar
mark \(c^j\) is precisely \(\theta^j v\).
The actual cubic primitive in \(F_3\), calibrated
at physical 3, consequently gives
\[
     M X=X^2/2-U,\qquad M X^2=X^3/3-(2/3)U.
                                                               \tag{1}
\]
The first retained nonorigin is physical 3 with
\(X=1,U=1/2\). Whenever physical 4 is not a
second *active* ghost, its clock \(x=c_4/t\)
and (1) give
\[
          M_{43}=x^2(x-1),\qquad U_4=x^2(3-2x)/2 .
\]
If \(x=0\) or \(1\), this is an actual duplicate
of the literal origin or of physical 3, using the
removed column read \(U_4\) and the physical row sum.
Thus \(x\ne0,1\). The genuine \(Av\in F_4\) has no
\(s\)-coefficient (physical row 2), and the first
two reads at physical 3 and 4 calibrate it. In
particular \(U_4\ne0\) and \(2x-3\ne0\):
otherwise its nonzero incoming \(M_{43}U_3\)
could not equal an affine multiple of \(U_4\).
The fixed quartic and \(Av\) formulas are then
\[
  M U=\lambda(X-1)U,\qquad
  M X^3=X^4/4+\big[-1/2+\mu(X-1)\big] U,\qquad
  \lambda=\frac1{3-2x},\quad \mu=\frac{x-1}{2(2x-3)} .
                                                               \tag{2}
\]
Here (2) for \(MU\) uses zero removed \(U\)-reads
when \(s=e_2\), and before the later ghost otherwise.
These are exactly the actual
[three-quartic entrance identities](../erk12-eighteen-sole-ghost-three-quartics/README.md),
whose determinant replay is reused below.

For later induction with uniform predecessor \(U\)
values at clocks \(0,1,x\), the augmented determinant
of (1)–(2) is
\(12(2x-3)xy^2(x-1)(y-1)(x-y)^2\)
at the next clock \(y\). Only \(0,1,x\) can arise.
The coefficient minor is nonzero at those three
except for \(x=y=2\), so it restores the calibrated
\(U\) values there in every nonsingular case.
When physical 4 is living, the true grade-five
\(A(C/t-I)U/t\) has literal zero at that first \(x\)
row (the prior \(U\)-nonzero clock is only 1).
Its projected expression \(wP_3(c)\), with \(w_4\ne0\),
therefore vanishes at every actual living row at \(x\).
For a living \(y=x=2\) with calibrated predecessors,
this enforces zero incoming pooled tap at \(x\),
restoring the same calibrated \(U\) value.
This mask does not say its read is zero at the
second ghost.

## 2. Silent second ghost

When \(s=e_2\), all the low equations remain exact
on every retained physical row, including \(g\),
because the only removed \(U\)-read is \(U_2=0\).
If \(x\ne2\), the determinant and nonsingular minor
propagate the same \(U\) reads at \(0,1,x\) through
all retained rows, with no living assumption.
All ordinary mass would then lie at at most three
clocks, contradicting the nonsingular ordinary
moment Gram through degree six. Hence \(x=2\).

If \(g\ne4\), physical row 4 is living. The first
possible deviation from the calibrated \(U\) at a
repeated \(x=2\) can occur only at the second ghost,
by the actual grade-five mask just proved.
In particular if \(g=3\) no deviation is possible
after the first \(x\), giving the same scalar
contradiction. If \(g\ge6\), physical row 5 would
be an exactly calibrated repeat of \(0,1,2\).
Its two grouped taps in (1) are into the literal
rows 3 and 4; their unique values are precisely
those of the original calibrated row (with zero
self-coordinate as appropriate). The input from
physical 2 is determined by \(U_5\), and that from
physical 1 by the physical row sum. Hence physical
5 would be a literal duplicate, impossible.
Thus \(g=5\) if \(g\ne4\). In either \(g=4\) or
\(g=5\), physical 5 has only the original calibrated
predecessors. The determinant allows \(0,1,2\);
the first two or the calibrated third reproduce a
literal earlier row as above. So its clock is 2
and its \(U\) differs from the physical row-4 \(U\).

## 3. Two active ghost defect values

Now \(s=e_2+e_g\) and \(c_g=\theta\).
At \(g=4\), only the one earlier nonzero **retained**
clock \(t\) is available. At this ghost the pure
\(s\)-coefficient of the scalar cubic error is
\(-\theta^3/3\), by evaluation at physical 2;
the other coefficient is still calibrated at
physical 3. The actual \(d_g=d_2=-\theta^2/2\)
and this cubic identity cancel both scalar powers
in (1) at \(g\), giving the two equations
\(T=-U_g,\ T=-(2/3)U_g\) for the tap into \(t\).
Thus \(U_g=T=0\), so this actual row, with clock
\(\theta\) and only the physical origin donor, is
a literal duplicate of physical 2. Consequently \(g\ge5\).

If \(g\ge6\), apply the entire preceding living
four-row entrance up to physical 5. The old determinant,
and the living first-\(x\) mask at its only singular
repeat, force a fully calibrated duplicate at row 5
as before. Thus \(g=5\), while rows 3,4 are living,
with the same \((1,1/2)\), \((x,x^2(3-2x)/2)\)
calibration. Denote \(q=\theta/t\), \(U_*=U_5\),
and let \(T,S\) be the two actual grouped taps
from 3,4 into this ghost, in the \(M\)-scale.
The true \(s\)-coefficients of the scalar cubic
and quartic residuals are \(-\theta^3/3,-\theta^4/4\),
respectively, by the actual physical 2. Thus the
same scalar powers cancel at this ghost, while
the \(Av\) residual has no \(s\)-coefficient.
The four true equations at the physical ghost are
\[
\begin{aligned}
  T+xS&=-U_*, & T+x^2S&=-(2/3)U_*,\\
  T/2+\big[x^2(3-2x)/2\big]S&=\lambda(q-1)U_*,
   & T+x^3 S&=\big[-1/2+\mu(q-1)\big]U_* .
\end{aligned}
\]
If \(U_*=0\), the first two equations force \(T=S=0\),
and its tap into physical 2 is also zero. It is
again a literal copy of physical 2, impossible.
For \(U_*\ne0\), the first two give
\(S/U_*=1/[3x(x-1)]\) and
\(T/U_*=-1-1/[3(x-1)]\).
Substitution in the \(Av\) row gives
\(q-1=(x+1)(2x-3)/3\). The last row is
\((x-2)/3=(x^2-4)/6\), so \(x(x-2)=0\).
As \(x\ne0\), it follows that \(x=2,q=2\).
Thus both ghost clocks and the adjacent living
physical 4 have the stated common \(2t\) clock.

No distinct-clock assumption is made at any
remaining physical or living coordinates. The
new argument uses only the rational identities
displayed here and the already verified
three-quartic determinant/cut formulas. No new
Lean source or numerical enumeration is needed.
