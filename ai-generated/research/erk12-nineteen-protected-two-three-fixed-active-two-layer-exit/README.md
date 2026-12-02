# The two-layer cubic core cannot survive a shared fixed active pole

**Result.** In the exact protected real strict width-nineteen
ordinary ERK12 \((r,q)=(2,3)\) shared fixed active pole of the
[signed Radau reduction](../erk12-nineteen-protected-two-three-fixed-active-signed-radau/README.md),
the two-layer core \(U=\mathbb R d+vP_3(C)\), \(v=Ad\), is impossible.
Together with the separate three-layer exit this closes the shared fixed
active pole, not unprotected tableaux or width nineteen in general.

## 1. The second clean clock is at physical 8 with two nonzero earlier taps

Retain all original grade conventions. Put \(t=c_3\ne0,\ p=2t\),
\(x=c/t,\ A_0=A/t,\ V=v/v_3\) with \(v_3\ne0\), and
\(W=A_0((x-1)V)\), with products coordinatewise.
The [actual two-layer core](../erk12-nineteen-full-spread-r2-lower-core/README.md#2-the-two-layer-lower-head-k2)
gives
\[
 F_3=\mathbb Rd+\mathbb RV,\quad
 F_4=\mathbb Rd+VP_1(x),\quad
 F_5=\mathbb Rd+VP_2(x)+\mathbb RW,\qquad A_0V=(1-x)V .
\]
It supplies \(c_4=c_5=p,\ V_3=1,V_4=-4,V_5=0\),
and the fresh actual sixth clock \(S=c_6/t\notin\{0,1,2\}\)
with \(V_6=S^2(2-S)\ne0\). Its six-effective-label guard is
paid by the Cauchy census as in the active-pole packet.
The original \(d\)-block is disjoint from the four
\(v\)-blocks. The signed Radau first-nine count puts
the literal origin at 1, the only early \(d\)-representative at 2,
cubic-dirty representatives at 3,4,6 and one of 7/8,
and clean clocks first \(p\) at 5, second \(b\) at the other of 7/8,
third \(h\) at 9. The three clean clocks are nonzero and distinct;
no assumption on the numerical order of the clocks is made.
All early clean taps to physical2 are zero since \(Ad=v\) is zero
there and no second \(d\)-representative occurs in this prefix.

The original fifth row has \(A_{53}/t=4/3,\ A_{54}/t=1/3\),
from the low-row calculation with \(V_5=0\), so \(W_5=-4/3\).
On any early clean row, \(A_0 x^k=x^{k+1}/(k+1)\)
for \(k=0,1,2,3\), by \(F_4\)'s support.
The true grade-five primitive of \(x^4\) differs
from \(x^5/5\) there by a constant \(W\)-multiple.
At physical5 its actual discrepancy is \(20/3-32/5=4/15\).
Thus on these original clean rows
\[
                       A_0 x^4=x^5/5-W/5.                    \tag{1}
\]

Set \(D(x)=x^2(2-x)\). On the non-2 predecessors
of the second clean row, \(V=D(x)\) at the origin,
at 3 and 6, and at clean 5. There is an exception
of \(-4\) at raw 4 (clock \(x=2\)), and possibly an
exception \(\Delta=V_7-D(\Gamma)\) at the fourth cubic raw
if it precedes the second clean, with \(\Gamma=c_7/t\).
Using \(A_0V=0\) at this receiver, subtract \(A_0V\) from
\(W=A_0((x-1)V)\). The raw-4 discrepancy then disappears,
and (1) gives
\[
 \frac45 W_i+\frac{x_i^5}5-x_i^4+\frac43x_i^3
       =(\Gamma-2)\Delta(A_0)_{i7},                            \tag{2}
\]
with the right side zero if the fourth raw does not precede \(i\).
Here \((x-2)D=-x^4+4x^3-4x^2\), and the omitted raw-2 tap
really is zero.

All three nonzero clean \(W\)-reads are proportional by one
nonzero constant to \(G(c)\), \(G(X)=F(X)/(X-\xi)\).
Indeed the actual marker of the Jacobi cut has this form
on nonterminal nonpole clean sites; the chosen \(W\) represents
the same one-dimensional actual \(F_5/(F_5\cap U)\) head and all
\(U\)-terms vanish there. The signed Radau gate makes each
\(G\)-value nonzero.
If the left side of (2) vanished at \(b\), the first clean
normalization \(W_5=-4/3,\ p=2t\) would give
\[
                  p^5G(b)-b^3(6b^2-15pb+10p^2)G(p)=0.        \tag{3}
\]
The first exact test below excludes (3) at every ordered
pair of distinct Radau roots and every fixed \(\xi\).
Therefore the fourth cubic raw is 7, \(b\) is physical 8,
and \(A_{87}\Delta\ne0\).

For the remaining actual tap, at an early \(d\)-clean
row write a primitive \(\widetilde A_0 x^k\) for the
original sum omitting physical2. Since that row's only
earlier \(d\)-source is 2, its subtracted term is a fixed
multiple of \(V_i\) for each \(k\). Its genuine equations are
\[
 \widetilde A_0 x=x^2/2-V/2,\quad
 \widetilde A_0 x^2=x^3/3-V/3,\quad
 \widetilde A_0 x^3=x^4/4+(x-2)V/4 .
\]
For the first, use \(d_2=-c_2^2/2,\ v_3=-c_2t^2/4\)
to obtain \((A_0)_{i2}x_2=V_i/2\).
For the second, \(F_3\) leaves a constant coefficient
after subtracting this raw term; at stage3 the true remaining
first-positive-power taps all vanish, fixing it to \(-1/3\).
For the third, \(F_4\) similarly leaves an affine coefficient;
the stage3 read fixes \(-1/4\) at \(x=1\), and the stage4 read
fixes zero at \(x=2\) since \((A_0)_{43}=4\) by \(A_0V\).
Use \(H(x)=x(x-1)(x-2)\). The combined right side of its
compensated primitive is \((x-2)(V-D(x))/4\).
At raw7 the only earlier nonzero compensated \(H\)-read
is physical6, so
\[
                 4(A_0)_{76}H(S)=(\Gamma-2)\Delta\ne0 .
\]
This proves the two actual adjacent nonzero taps \(A_{76},A_{87}\).
The clock \(\Gamma\) is a different cubic block from \(1,2,S\);
it need not be nonzero or distinct from either other clean clock.

## 2. The actual commutators force a missing fourth-grade model

Use the true weighted-seven row
\(\omega=(1-\xi)^5\nu A/(1-\xi)\) of the signed Radau proof,
back in the original coordinates. It has density \(S_\xi\),
is supported on original \(1,5,8,9\), and has \(\omega_9\ne0\).
Write \(\eta=\omega A\), a genuine weighted-six row by Fubini,
of density
\[
 \int_X^1 S_\xi(Y)\,dY=\frac{(1-X)^3(\xi-X)^3}{6}.
\]
In particular it kills the original \(F_5\). No new weighted
tableau is defined, only original score/weight-vector pairings.

Suppose \(A_{98}=0\). Then \(\eta\) is supported through 7.
For \(R=A^2+AC-CA\), the genuine \(RE_3\subset F_5\)
gives \(\eta R\) annihilating \(E_3\) with physical support
through 6. This first-six cut is full: \(P_3(c)\) separates
the four distinct scalar sites \(0,t,p,c_6\) outside row2,
\(V\) distinguishes the original \(p\) pair 4/5, and \(d\)
isolates row2. Thus \(\eta R=0\), whose column 6 is
\(\eta_7 A_{76}(c_6-c_7)\), forcing \(\eta_7=0\).
Within first6, killing \(d\) and \(VP_2(c)\) kills the
scores at \(2,3,4,6\) (the three nonzero \(V\)-amplitudes
are at distinct clocks). The remaining support \(1,5\)
would give zero on the scalar test \(X(X-p)^2(X-\xi)\)
of degree four. Its weighted integral, however, has
integrand \(-X(1-X)^3(X-p)^2(\xi-X)^4/6\), strictly negative
off finitely many points in \((0,1)\). Therefore \(A_{98}\ne0\).

Now \(\omega R\) is supported through 8 and nonzero at 8,
with read \(\omega_9A_{98}(c_8-c_9)\ne0\).
It kills \(E_4\) by the true cost-two \(RE_4\subset F_6\).
Since \(\dim E_4=5+3=8\), there exists a nonzero genuine
fourth-grade column \(g=P(c)+\alpha d+V L_1(c)\)
zero through physical8, where \(P\in P_4\), \(L_1\in P_1\).
A pure column \(g\in F_4\) cannot be such a kernel vector:
\(d_2\ne0\), and \(V_3,V_4\ne0\) on distinct clocks fix
the affine coefficient. Thus \(P\ne0\).
At the true clean rows \(1,5,8\), \(P\) vanishes.
Hence \(P=X(X-p)(X-b)L(X)\) with nonzero affine \(L\).

Strictness gives \(Ag=0\) through physical9,
including all three clean clocks \(p,b,h\).
The primitive defect \(A P(c)-(IP)(c)\) and
\(A(\alpha d+V L_1(c))\) belong to the genuine \(F_5\);
the second has zero model, and \(I\) is forward primitive
from zero. At clean sites \(F_5\) has precisely its
constant \(W\)-coefficient. Consequently
\(IP(p)/G(p), IP(b)/G(b), IP(h)/G(h)\) are equal.
These are two homogeneous linear conditions on \(L\).
The second exact test below makes their determinant nonzero,
contradicting \(L\ne0\).

## 3. Finite free arithmetic, with all orientations covered

Use the same monic \(D_5/132\) and signed Radau \(H_3\) as
in the preceding two packets. For a root \(p\) of \(H_3\),
adjoin \(b\) by the monic quadratic
\(H_3(X)/(X-p)\), so the third root is \(h=-c_2-p-b\)
where \(c_2\) here denotes the quadratic coefficient of \(H_3\).
For \(k=0,1\) let
\[
 I_k(z)=z^{k+4}/(k+4)-(p+b)z^{k+3}/(k+3)
                           +pb\,z^{k+2}/(k+2).
\]
The two rows of the second test are
\(G(p)I_k(z)-G(z)I_k(p)\), \(z=b,h\).
Their determinant and the expression in (3) are reduced
in the same free algebra (six ordered-pair coordinates
over each \(\xi\)). For each reduced value \(U(p)+V(p)b\),
the replay checks its quadratic norm is coprime to \(H_3(p)\)
at all five distinct split places of each of 479 and 1373.
The moment denominators, 132 and the upstream Hankel
pivots are units there. The monic degree-three and
degree-two bases persist in characteristic zero; nonzero
finite-field multiplication determinants imply nonzero
characteristic-zero determinants covering every actual
orientation. Neither \(c_7\) nor any raw amplitude is reduced
modulo a prime.

Run `python -B replay.py` for these exact checks. The
real sign argument, rooted grades and physical chronology
are written, not a native Lean theorem.
