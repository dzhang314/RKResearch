# The first-midpoint, zero-adjacent F9/R4 nine-site branch also fails

This closes the **singular** branch of the
[mixed-root veto](../erk12-f9-r4-seven-interiors-mixed-veto/README.md)
for the literal \(F_9/R_4\) nine-scalar splice: both scalar
endpoints are nontransmitting, the seven other scalar clocks
are distinct and live, the real degree-eleven quadrature may
be signed and exterior, the genuine old horizon \(r\) is one
of the seven, and the last nonendpoint scalar clock is **not**
the midpoint. No stage bound for other charts is claimed.

In the remaining case both adjacent coefficients vanish.
The previous exact result forces the genuine
\(\delta(B_4)\) to be a rank-one line supported on the first
scalar midpoint \(p=1/2\). This is not a dead mass: its
scalar weight is nonzero and its first primitive is nonzero
on \(V_3\). The \(p\)-column of each \(C_h,\ h\in U_6\),
is zero by the actual unary-pair identity.

## Literal second and third receivers

Write \(s\) for the second and \(t\) for the third interior
clock **in physical chronology**, not ascending order.
Both must have zero \(\delta\) on \(B_4=Y(Y-r)\mathcal P_2\).
At \(s\), the only earlier potentially transmitting donor is
\(p\); \(f(Y)=Y(Y-r)(Y-p)\) and \(Yf\) both vanish there.
The endpoint scalars are nontransmitting and contribute no
alternative tap. Thus \(I_s f=I_s Yf=0\), with the actual
\(s\ne0\). After \(Y=sZ\), the two scaled roots \(p/s,r/s\)
are exactly the two roots of \(10Z^2-12Z+3\): its monic
multiple is the unique quadratic orthogonal to \(1,Z\) for
the positive weight \(Z\,dZ\) on \([0,1]\). This includes
the possibility \(s\) is exterior. Coincidence \(r=p\)
could not satisfy these two equations, whose two roots are
distinct.

At \(t\), the actual earlier donors are \(p,s\). Now use
\(Y(Y-r)(Y-p)(Y-s)\in B_4\), zero at both. Its primitive is
exactly
\[
                   \frac{Y^2(Y-s)^2(4Y-3s)}{20}.
\]
Hence \(t=3s/4\), since the actual \(t\) is distinct from
0 and \(s\). These are the true first two receiving equations,
not an interpolation at nonphysical or reordered clocks.

Let \(\xi=p/s\), so \(\xi\) is a root of \(10\xi^2-12\xi+3\).
The other branch root is \(6/5-\xi=r/s\). Thus
\(p=1/2,\ s=p/\xi,\ r=s(6/5-\xi),\ t=3s/4\)
pin four actual interior nodes in the quadratic field
\(\mathbb Q(\xi)=\mathbb Q(\sqrt6)\).
The nodal product of all seven interiors is \(H_4 Q_3\)
with \(H_4=(Y-p)(Y-s)(Y-t)(Y-r)\) and \(Q_3\) monic cubic.
Degree-eleven quadrature and the two endpoints force
\[
             \int_0^1 J(Y) H_4(Y)Q_3(Y) Y^k\,dY=0
                             \qquad(0\le k\le2),
\]
since the corresponding polynomials vanish at every scalar
site. These linear equations have a unique \(Q_3\) in the
quadratic field; two finite-place nonsingular reductions are
checked. If a real physical mesh exists, the three remaining
clocks must be its three roots. No reality assertion is
needed for the veto.

## Tail pairing and exact finite-place certificate

The penultimate and last interior clocks \(w,\ell\) are two
different members of the remaining four nodes: \(r\) and
the three roots of \(Q_3\). The first three \(p,s,t\) are
fixed by chronology. Strictness gives \(C_{h,\ell}=0\)
and also the *literal* relation
\[
                   C_{h_1,w}-(2\ell-1)^2 C_{h_0,w}=0,
\]
because only \(\ell\) is an output receiver in that column
(the endpoints have zero \(U_6\) values). We do not divide
by either coefficient, so a zero penultimate tap or zero
individual weighted coefficient is included.

Each \(C_h\) has its five true moments on \(Y,\ldots,Y^5\)
by \(E_h(B_5)=E_h(Y)=0\) and \(r\ne0\). The two coordinates
\(p,\ell\) are zero. Five-node cardinal interpolation gives
\(C_{h,w}\) as the integral of \(Y F_h(Y) P_4(Y)\) divided
by \(wP_4(w)\), where \(P_4\) has the four other live donor
roots (all interior roots except \(p,\ell,w\)). This
denominator is nonzero by actual distinctness and \(w\ne0\).
For the two basis rows the exact primitive difference is
\[
 F_{h_1}(Y)-(2\ell-1)^2F_{h_0}(Y)
       =2J(Y)^2\left(J(\ell)-\frac23J(Y)\right).
\]
After dropping the common nonzero factor 2, the necessary
numerator to vanish is
\[
         \int_0^1 YJ(Y)^2\left(J(\ell)-\frac23J(Y)\right)
                                    P_4(Y)\,dY .            \tag{*}
\]
This requires no sign restriction on the discrete masses.

At each fixed simple place \((23,\xi=11)\) and
\((29,\xi=23)\), the three-by-three \(Q_3\) system has unit
pivots and its cubic splits into three simple distinct roots,
apart from all four seed nodes and both endpoints. All
twelve ordered choices \((\ell,w)\) have nonzero numerator
(*) at both places. The product over the twelve ordered
pairs is symmetric in the three cubic roots, hence belongs
to \(\mathbb Q(\xi)\), and its reduction is exactly the
product of those twelve units. All divisions (including
the moment denominators) have good reductions. This proves
the product is nonzero in characteristic zero, under
**both** real embeddings of the quadratic field. Evaluating
a nonzero algebraic field element at either embedding cannot
give zero. Thus no choice of the actual last two clocks and
no singular penultimate coefficient can pass.

Combining with the mixed-root result closes the specified
nine-site layout whenever its last nonendpoint scalar clock
is not the midpoint. A **last** midpoint is not covered;
nor are repeated clocks, zero scalar masses, or changes
to the old quadratic frame. No new ordinary upper bound
is established.

## Replay

Run python3 -B verify.py and sha256sum -c MANIFEST.sha256.
The script verifies the exact rational primitive identity,
both simple split places, and all 24 individual residues.
It needs only Python and SymPy.
