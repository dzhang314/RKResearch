# A uniform first-eight chronology for the three-layer two-head core

**Theorem.** In the real strict width-nineteen three-layer two-head
full-spread core, write \(d=Ac-c^2/2,\ F_3=d\mathcal P_1(C),\
F_4=d\mathcal P_2(C),\ F_5=d\mathcal P_3(C)+\mathbb Rw,\
U=d\mathcal P_4(C)\), with five true dirty blocks, and write
\(d_i=D(c_i)\ne0\) on dirty stages. After normalizing by the
first nonzero clean clock, the original first eight stages have labels
\[
                        (0,a,b,1,1,r,r,s).
\]
The dirty stages are \(2,3,4,6,8\), at five different clocks.
The nonterminal clean stage weights of the true forward head satisfy
\[
             w_5\ne0,\qquad w_7=r^3(6r^2-15r+10)w_5.
\]
The result covers signed and zero clocks, linear or quadratic \(D\),
and all affine-marker roots, including active poles. In particular
physical stage 8 is **not** an extra repeated representative.
The result needs neither a fourth adjoint rank of four nor singleton
assumptions on the full fibre comparison. Its only late input is the
[third-clean cut](../erk12-nineteen-full-spread-r2-last-core-reveal/README.md),
which uses the two-head forward ranks and the five invariant indicators.
It applies to the remaining late-surplus \(q=3\) chart. No unrestricted
bound is claimed.

## Normalize the first three dirty clocks without selecting a special row

By the [first-clean theorem](../erk12-three-layer-first-nonzero-clean-is-fifth/README.md)
the first clean is 5, with three different dirty predecessors.
Use its clock as length unit. Write \(H_2=X^2+lX+k=(X-a)(X-b)\)
for the first two dirty labels. Let \(z\) be the third. With exactly
these predecessors, the first congruence of that theorem gives
\(Mz=N\); additionally the primitive at the true clean 5 gives
\(E((X-z)H_2)(1)=0\), not a dirty-clock remainder evaluated at a
clean site. Here for monic normalized \(D\) put
\(E(H)=J(D(0)H-H(0)D)\), \(Jf(X)=\int_0^X f\).
The inputs contain the true dirty correction as in the preceding proof.

If \(D=X^2+uX+v\), then \(v=-(3+4u)/6\) from \(J(XD)(1)=0\);
\(v,D(1)\ne0\). With \(S=(MX-N)H_2\), exact reduction gives
\[
 E(S)(1)=(4u+3)\operatorname{Res}(D,H_2)
       [6(2u+1)k+(8u+6)l+4u+3]/432.
\]
The first two factors are nonzero. On the resulting affine relation,
\(M=N=-(4u+3)(6k+4u+3)^2/2592\).
The squared factor is nonzero since
\(\operatorname{Res}(D,H_2)=(2u+3)(6k+4u+3)^2/[72(4u+3)]\)
there. Hence \(z=1\).
If \(D\) is linear it is proportional to \(X-2/3\). For this
monic choice the leading coefficient of
\(E(H_2)-D L_1=\alpha(X-z)H_2\) is \(\alpha=-2/9\).
The value modulo \(D\), together with \(E((X-z)H_2)(1)=0\),
has \(z\)-resultant
\((3k+2l+1)(9k+6l+4)/243\). The second factor is
\(9H_2(2/3)\ne0\); the first vanishes and the original affine
equation then gives \(z=1\).

Thus clean 5 and dirty 4 share a numerical clock but have different
true defect entries. No division by \(b\) has occurred. In particular
the dirty third stage may have clock zero.

## Physical 6 is a new dirty; its clock fixes the shape of D

Let \(H_3=(X-1)H_2\) and \(v=D(0)\), with the numerical defect
scaled alongside \(D\) whenever convenient. Form the grade-at-most-three
input with scalar part \(vH_3+H_3(0)(X-1)D\), replacing \(D\) in
its second summand by the clean-supported column \(D(c)-d\).
It vanishes through physical 5, including the clean origin and the
two different profiles at 1. Its model primitive
\[
 P=vJH_3+H_3(0)[J(XD)-JD]
\]
has double roots at 0 and 1: its derivative vanishes at each,
and the value at 1 is zero by the preceding clean measurement.
It has degree at most four and is not zero. Otherwise its derivative
would make \(vH_2=kD\), impossible on the first two genuine dirty
labels. Consequently \(P\) is a nonzero multiple of \(X^2(X-1)^2\).
Its primitive discrepancy is in \(d\mathcal P_2(C)\).

A clean stage 6 would therefore have clock 0 or 1. It cannot repeat
such a stage; a dirty stage 6 cannot repeat a dirty clock either.
Indeed the corresponding old and new incoming rows agree on
\(1,c,c^2,c^3,d,Cd\). On the five old sites scalar interpolation
separates distinct clock groups; \(d,Cd\) separate the possible
dirty/clean contrasts at 0 and 1 (use \(D(0),D(1)\ne0\)).
Thus the two incoming rows would be identical, contradicting the
real width floor. Stage 6 is the fourth dirty label \(r\).

The primitive now gives \(X^2(X-1)^2=D L_2\) at the four dirty
labels. Since \(D(1)\ne0\), \(L_2(1)=0\), and division by \(X-1\)
as a *polynomial identity of the difference*, not as a stagewise
division, gives
\[
 X^2(X-1)-D L_1=\lambda H_2(X)(X-r).                                \tag{1}
\]
The scalar \(\lambda\) is nonzero, since \(D\) is nonconstant,
\(D(0),D(1)\ne0\). In the quadratic case the brackets modulo \(D\)
of \(X^2(X-1)\) with \(H_2,XH_2\) are, respectively,
\(u(6k+4u+3)/36\) and \((4u+3)(6k+4u+3)/72\).
By (1) their ratio (second over first) is \(r\): the second is
nonzero, so \(u\ne0\). In the linear case leading coefficients in
(1) give \(\lambda=1\). Evaluate at \(2/3\) with \(H_2(2/3)=1/9\)
to obtain \(r=2\). In both cases, rescaling the dirty amplitude once
more, the uniform equations are
\[
 D(X)=(4-2r)X^2-3X+r,\qquad
        l=-\tfrac12-(r+1)k/r,\qquad r\ne0,1.                       \tag{2}
\]
In particular \(b=0\) forces \(a=1/2\). In what follows \(d\)
denotes the numerical defect rescaled by the same nonzero factor
as \(D\).

## The same two inputs place both 7 and 8

Write \(H_4=(X-1)(X-r)H_2\). Use the grade-at-most-four inputs
\(P_i(c)-dS_i(c)\), \(i=1,2\), where
\[
 \begin{array}{ll}
 S_1=X(X-1),&P_1=D S_1,\\
 S_2=k(X-1),&P_2=D S_2+H_4 .
 \end{array}                                                        \tag{3}
\]
They vanish on the literal first six rows: on the four dirty labels
use \(H_4=0\), and on the clean labels \(0,1\) both scalar parts
vanish. Write \(J_i=JP_i,\ u_i=J_i(1)\). The model primitive of the
input \(z\) formed as \(u_2\) times the first input minus \(u_1\)
times the second is
\[
 J_* =u_2J_1-u_1J_2
      =\frac{(r-1)(2kr-4k+r)}{60r}\,X^2(X-1)^2(X-r).             \tag{4}
\]
The prefactor is nonzero: at \(r=2\) the last factor is 2;
otherwise its vanishing would give \(H_2=D/(4-2r)\) by (2),
contrary to \(D(a)D(b)\ne0\). In particular not both \(u_i\)
vanish. The two true discrepancies are in \(F_5\). At clean 5
they give the nonzero head \(w_5\) because at least one \(u_i\ne0\).
The combination defining \(z\) cancels the global \(w\) coefficient
there; hence \(Az=J_*(c)-d B_3(c)\) for an actual cubic-or-lower
\(B_3\) on the whole tableau.

Through 7 the true \(Az\) is zero. An admissible clean clock at 7
must therefore be \(0,1,r\). For a dirty candidate, its discrepancy
polynomial \(J_*-DB_3\) on the dirty fibre is the same nonzero
constant times \(\lambda (X-r)H_4\). Indeed multiply (1) by
\((X-r)(X-1)\): it gives the required scalar polynomial in (4)
minus a cubic times \(D\); that cubic is uniquely calibrated at
the four different old dirty labels. Thus no new dirty clock at 7
is possible. No old profile can repeat there: on the first six
sites the six columns \(1,c,c^2,c^3,d,Cd\) are independent.
For a dependence \(P_3+dL_1=0\), \(P_3+D L_1\) has four distinct
dirty roots, so is identically zero. On the clean labels \(0,1\)
this forces \(L_1=0\) by their nonzero \(D\)-values, then \(P_3=0\).
The actual stage 7 is clean at clock \(r\). Formula (3) on this row
and on clean 5 gives \(w_7/w_5=r^3(6r^2-15r+10)\), because exactly
\(J_i(r)=r^3(6r^2-15r+10)u_i\) for both inputs. The quadratic
factor has negative discriminant.

At clean 7 the input \(z\) itself now has the value \(J_*'(r)\ne0\);
it was zero through 6. It supplies a seventh independent predecessor
column. Its advance is already known to be \(J_*(c)-d B_3(c)\),
so a new stage repeating an old clean or dirty profile has the same
seven actual incoming evaluations, a forbidden identical row.
A third distinct nonzero clean cannot precede the first occurrence
of the final dirty block, by the true forward third-clean cut.
Thus 8 is that final dirty, at new label \(s\).

**One more consequence.** Restricted to the first eight physical
sites the eight columns in \(\mathcal P_4(c)+d\mathcal P_2(C)\)
are independent: \(P_4+D L_2\) zero on all five dirty labels must
vanish identically, and the clean labels \(0,1,r\), with
\(D(0)D(1)D(r)\ne0\), then force \(L_2=0\). Their true advances
have discrepancies in \(F_5=d\mathcal P_3+\mathbb Rw\).
Thus physical 9 is either a new nonzero clean clock or an old
same-clock, same-dirty/clean-status site with a **different**
\(w\)-reading. When the usual nonzero affine marker satisfies
\(F(c)=e_{19}+u_0+wQ(c)\), a varying reading is possible only at an
occupied root of \(Q\). No claim that a root is unoccupied is used.

This proof uses exact polynomial identities, not a numerical search
or a native Lean endpoint.
