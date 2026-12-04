# The fifth scored clock is the first nonzero triple-mark primitive

**Result.** In the remaining real ordinary ERK12 width-nineteen
aligned full-spread one-escape \((r,q)=(4,3)\) chart, normalize
the reflected coordinates and the reversed transpose \(N\) by the
nonzero physical half clock \(t\). In reverse physical order
write \(1,2,a,b,z\) for the first five distinct nonzero numerical
clocks scored by the compensated ordinary row \(B\). Then the
first nonzero read of the actual primitive
\[
                 V=N\!\left(BY(Y-1)(Y-2)\right)
\]
is **exactly the first \(B\)-scored read at \(z\)**. Both earlier
fibres \(a,b\) make individually nonzero incoming weighted
contributions at this receiver. Before it, the incoming contributions
from each of those two fibres vanish separately at every receiver.

For each of the previously earned finitely many normalized and
physical inlet data, there are at most **four** possible real \(z\)'s.
At each, the ratio \(g_z/B_z\) and the two incoming contributions
relative to \(B_z\) are fixed. Thus at most **4,960** algebraic
ordered tuples can occur when the fifth distinct scored clock
and these three relative reads are appended to the
[earlier at-most-1,240 inlet tuples](../erk12-nineteen-late-surplus-four-three-finite-clocks/README.md).
These are caps on candidates, not counts of methods or of solutions
surviving all original conditions. The proof does not assume positivity
of any ordinary weight, numerical ordering of \(a,b,z\), or singleton
witnesses at the earlier clocks.

## 1. Zero ordinary reads cannot conceal a third-adjoint read off the double

The [forced seventh theorem](../erk12-nineteen-late-surplus-three-adjoint-forced-seventh/README.md)
gives the actual global row identity
\[
                        v\odot w=T_0g+\mu d,\qquad T_0\ne0 .
\]
Here \(v\) is the ordinary row in reverse coordinates,
\(d\) is the one-clock second adjoint in its prior normalization
(\(B=v+2d\)), and \(w\) is the genuine forward cubic pure \(A d_f\)
in the same coordinate order; \(d_f=Ac-c^2/2\) is the forward
quadratic pure, not \(d\). The literal forward penultimate has
\(g_{18}=0,\ v_{18}=-2d_{18}\ne0\).
The two subscripts here are physical (not reversed-list indices);
they give \(\mu=-2w_{18}\).
The true localized row \(d\odot w\) belongs to \(K\): it kills
\(E_6\) at total grade \(2+3+6=11\), and one-clock localization
makes it invariant in \(W=\operatorname{Ann}E_6\).
If \(d\) is off the double, its fibre in \(K\) is a single line,
so \(d\odot w=w_{18}d\) and
\[
                             B\odot w=T_0g
\]
globally. If \(d\) is on the double, the same equality holds at
all *other* clocks since \(d=0\) there. Therefore at every site
of clock different from 2,
\[
                            B_i=0\quad\Longrightarrow\quad g_i=0.  \tag{1}
\]
This statement includes individually silent peers of a proper fixed
failure. Neither this equality nor a proportionality of \(B,g\) is
claimed on a coincident \(d\)-and-double fibre.

## 2. A single physical induction

Use the [original primitive identities](../erk12-nineteen-aligned-paired-clock-commutator/README.md)
in the physical-half-clock normalization, and write
\[
 \begin{gathered}
 P=X(X-1)(X-2),\qquad U=X^2(X-2)^2/4,\qquad G=BP(Y),\\
 V=NG=BU(Y)-(Y-2)g,\qquad N(YG)=YV-NV,\\
 H=(Y-2)(YB+4g),\qquad NH=(Y-1)V-5NV .
 \end{gathered}
\]
The genuine fifth-grade row
\(NH-BJ_H(Y)=gQ_2(Y)+kZ\), \(J_H=X^3/3-X^2\),
has \(\deg Q_2\le2\), with \(Z\) supported only at the doubled clock.
The first \(d\)-pivot already removed the possible \(d\) term in
the [genuine reciprocal proof](../erk12-nineteen-late-surplus-three-adjoint-inlet/README.md).
Through the first nonzero \(G\) at \(b\), all \(V=0\); and at the
first readings of \(1,a,b\) we have \(g_i=\gamma(x)B_i\ne0\)
with \(\gamma(X)=X^2(X-2)/4\). Hence
\[
 (X-2)Q_2(X)+4(X/3-1)=k_0(X-1)(X-a)(X-b),\qquad
 k_0=-4/[3(2-a)(2-b)]\ne0 .                                    \tag{2}
\]
Indeed both sides have degree at most three, the three equalities
follow by \(NH=NV=V=0\) at the measured receivers, and the value
at 2 fixes the factor. Put
\[
 D_2(X)=Q_2(X)+(X-1)(X-2),\qquad
 E(X)=J_H(X)-(X-1)U(X)=-X^3(3X^2-15X+20)/12 .
\]
In particular \(D_2(0)=k_0ab/2\ne0\). Since
\(3X^2-15X+20\) has negative discriminant, \(E(x)\ne0\)
for every nonzero *real* \(x\).

At any actual receiver \(i\) whose predecessors all have \(V=0\),
strictness gives \(NV_i=0\). If \(x=Y_i\ne2\), using \(Z_i=0\)
in the two expressions for \(NH\) gives the one equation
\[
                             E(x)B_i+D_2(x)g_i=0.                 \tag{3}
\]
On clock 0 it forces \(g_i=0\), hence \(V_i=0\), even if the
ordinary \(B_i\) there is nonzero.
At a repeat of \(x=1,a,b\) the same equation was already satisfied by
the earlier measured pair \((B_x,\gamma(x)B_x)\).
Since \(E(x)\ne0\), it defines exactly that same solution line;
therefore \(V_i=0\) again, including at a repeated fixed failure.
At the double \(V_i=0\) identically. At every other unscored row,
(1) gives \(B_i=g_i=V_i=0\).
Thus \(V=0\) until the first new nonzero \(B\)-clock \(z\).
Such a clock exists: the ordinary scalar moments through eleven
require at least six distinct nonzero scored clocks
(the integral of physical \(X\) times their squared hull is positive
if there were at most five). The next new clock after \(z\) exists
too, so its first read is before the literal forward origin.

At that first \(z\), \(NV=0\) still holds. Equation (3) implies
\[
              D_2(z)\ne0,\qquad g_z/B_z=-E(z)/D_2(z)\ne0 .
\]
It cannot equal \(\gamma(z)\): from (2),
\[
 E(z)+\gamma(z)D_2(z)
    =J_H(z)+\gamma(z)Q_2(z)=z^2 k_0(z-1)(z-a)(z-b)/4\ne0 .
\]
Thus \(V_z=B_z U(z)-(z-2)g_z\ne0\), the first nonzero read.

Through this receiver the earlier \(G\)'s have only the labels
\(a,b\). At any such site let \(m_a,m_b\) denote the actual incoming
sums of their \(G\)-reads from those two fibres separately. Since
\(NV=0\), the two exact equations are
\[
          m_a+m_b=V_i,\qquad a m_a+b m_b=xV_i .
\]
Before the \(z\)-read both sums are zero. At the \(z\)-read they
are \(V_z(z-b)/(a-b)\) and \(V_z(a-z)/(a-b)\), respectively,
and both are nonzero. This forces a genuine nonzero original tap
from each fibre in the reversed matrix, not merely a formal graph edge.

## 3. The finite selection

Use the fixed monic cubic \(\pi\), nonzero coupling \(T\), and
physical exceptions \(u,v\) from
[the finite inlet](../erk12-nineteen-late-surplus-four-three-finite-clocks/README.md).
On a regular clock \(tz\notin\{u,v\}\), its actual initial
read satisfies \(Tg_z=B_z\pi(tz)\). It is neither the numerical
terminal nor the literal origin, as verified above; even if its
clock equals the origin clock, the origin correction is on a
strictly later reverse row. Consequently (3) requires
\[
                  F(X)=T E(X)+D_2(X)\pi(tX)
\]
to vanish at \(z\). This degree-at-most-five polynomial is nonzero
because \(F(0)=D_2(0)\pi(0)\ne0\).
Let \(k\) be the number of regular clocks among \(1,a,b\).
Each of those already supplies a distinct root of \(F\) by the
earlier measured pairs and the same ratio. Each of the other
\(3-k\) clocks consumes one different exception from \(u,v\).
There are therefore at most \((5-k)+(2-(3-k))=4\) remaining
candidates for the distinct new \(z\), including all possible
exceptions; ignoring a failure used at 2 only enlarges the cap.
At each possible \(z\), the ratio and both normalized contributions
are fixed by §2. No ratio of two unknown tableau taps is presumed
nonzero or reduced at a finite prime.

This is a written proof with exact symbolic arithmetic; it neither
constructs a tableau nor rules out the entire real nineteen-stage problem.
