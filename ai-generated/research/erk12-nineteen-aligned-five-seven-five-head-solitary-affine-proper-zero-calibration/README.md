# No vanishing calibration in the proper affine cubic contact

**Scope.** Keep the original real width-19 protected
[proper affine zero-tap flag](../erk12-nineteen-aligned-five-seven-five-head-solitary-affine-proper-tap-zero/README.md)
and the notation of the [separate quadratic late-contact exclusion](../erk12-nineteen-aligned-five-seven-five-head-solitary-affine-proper-residual-quadratic/README.md).
Here the contact numerator \(N=\gamma H-R f\) of the proper pole
has degree four, and the residual \(E_3=E/(X-p)^2\) has degree
three, with distinct actual roots \(z,w\).
We exclude \(C_*=tH_p-R(p)(H_p+tH'(p))=0\).
As a separate consequence, the coefficient of the remaining
third-root linear recovery is nonzero throughout any surviving
cubic-contact case. The case \(C_*\ne0\) itself is not excluded
by this packet.

## 1. The third late-contact root only depends on \(t\)

Use \(p=2t\ne0,\ U_*=t^3\), \(R=X-\eta=X+h-p\) with \(h=R(p)\),
\(H_p=H(p),\,H_t=H(t)\), \(C_p=H_p+tH'(p)\).
\(H=H_0+H_1X+H_2X^2+H_3X^3+X^4\) is the monic fixed omitted quartic.
The actual seven abscissae through row 10 are distinct and nonzero,
and have nonzero \(R,H,\omega\) at the active reads.
Set \(D_3=(X-t)(X-x)(X-y)\), \(Q_2=(X-z)(X-w)\).
As in the quadratic-contact proof, \(\rho\ne p\) is the remaining
root of \(N=n D_3(X-\rho)\), \(a=p-\rho\), and
\[
 \lambda=a tH_p h+(a C_*+h tH_p)(X-p),\qquad
 E=4t^3H\lambda-tH_p^2 R X R_+(X-\rho),\quad
 R_+=3X^2-15tX+20t^2 .
\]
Put \(E_3=\ell Q_2(X-\kappa)\) with nonzero \(\ell\);
\(\kappa\) is real and may repeat a root of \(Q_2\).
The true six-site shape is \(Q_2\propto(X-p)\lambda\bmod R_+\).
Hence reducing \(E=(X-p)^2E_3\) modulo \(R_+\) gives
\[
                    H/(X-p)^3\propto X-\kappa \pmod{R_+}.
\]
The quotients and cancellations are in the real quadratic
field defined by the strictly positive \(R_+\):
neither a real affine \(\lambda\) nor \(X-p\) obstructs them.
The nonzero proportionality follows since \(\ell\ne0\) and
\(H\) has only real roots. Define
\[
\begin{split}
 S&=1000t^4+360H_3t^3+120H_2t^2+36H_1t+9H_0,\\
 T&=2400t^4+800H_3t^3+240H_2t^2+60H_1t+9H_0 .
\end{split}
\]
In \(Y=X/t\), \(H(tY)/(Y-2)^3\) has remainder \((T-SY)/8\)
by the inverse \(9(1-Y)/8\) modulo \(3Y^2-15Y+20\).
Thus \(S\ne0\) and \(\kappa=tT/S\), allowing \(\kappa=p\) or \(0\)
if not ruled out by another condition.

## 2. The vanishing case has \(\rho=\kappa\)

The true double deflation can be written
\[
 G=\frac{4U_*hH-H_p R X R_+}{X-p},\qquad
 J_G=\frac{H_pG+4t^2 H C_*}{X-p},\qquad
 E_3/(tH_p)=G+(a/H_p)J_G.
\]
The first division is exact by the value at \(p\).
Its value after division is \(G(p)=-4t^2 C_*\) by the
true derivative there, proving the second exact division.
When \(C_*=0\), \(G\) itself is divisible by \(X-p\) and the
last identity becomes \(E_3/(tH_p)=(X-\rho)G/(X-p)\).
The actual \(Q_8,Q_9\ne0\) earned in the quadratic-contact packet
give \(N(z),N(w)\ne0\). Therefore \(\rho\) cannot be \(z\) or \(w\),
and must equal \(\kappa\). In particular, in this subcase \(\kappa\ne p\)
even if the unrestricted cubic parameterization allows it.

As \(tH_p\ne0\), \(C_p\ne0\) and \(h=tH_p/C_p\).
Define \(K=tT\), \(R^\flat=C_p(X-p)+tH_p=C_pR\).
The true quadratic \(Q_2\) is proportional to
\[
 q=\frac{4t^4 H-R^\flat X R_+}{(X-p)^2},
\]
a nonzero multiple of \(G/(X-p)\).
The replay checks both synthetic divisions. The reduced leading
coefficient is nonzero at a candidate because \(\deg E_3=3\).

## 3. Exact \(t\)-polynomials from the actual root and marked primitive

Use
\[
 D^\flat= t^4(H_p-C_p)H-R^\flat H_t X^2(p-X)
                       = C_p t^3 H_t N .
\]
Then \(D^\flat/(X-t)\) is a genuine cubic with remaining root
\(\rho=\kappa\). This remains true when \(\rho=t\) is
a repeated root, so no division by \(\rho-t\) is made.
The first necessary polynomial is
\(F_0=S^3[D^\flat/(X-t)](K/S)\), in homogeneous polynomial form.
The synthetic double quotient
\[
      D_3^\flat=S^2(X-t)\ \frac{D^\flat/(X-t)}{X-K/S}
\]
has polynomial coefficients using the quotient formula from
the quadratic-contact packet. On the true root equation it is a
nonzero scalar multiple of the actual \(D_3\).
Take \(k_4^\flat=J[X(X-p)D_3^\flat]/X^2\), with \(J=\int_0^X\).
The genuine independent six-site primitive condition \(\Omega=0\)
from that packet supplies the second polynomial determinant
\[
     F_1=\det\bigl((X-p)^2 q,\ X(X-p)^2 q,\
                  k_4^\flat (S X-K)\pmod{XR_+}\bigr).
\]
Indeed \(\lambda=h tH_p(X-\rho)\) when \(C_*=0\).
The marked primitive is the same actual grade-five
\(X(X-p)D_3(c)\) corrected separately at literal raw 2;
it vanishes on both raw axes, and its \(A\)-advance is
genuinely grade six. Its zero ninth read uses original
\(A_{9,8}=0\), not any bound on the honest row's support.

Over \(\mathbb Q\) at \(\xi=1/2\) and over \(\mathbb Q[\xi]\)
at the irreducible quartic \(D_4/66\), the replay computes
the exact polynomial pair with original degrees \(23,39\).
It verifies division by \(t^3,t^{11}\) by multiplying back.
The resulting degrees \(20,28\) are unchanged at prime 59,
at \(\xi=30\) for the midpoint and \(\xi=29\) for \(D_4/66\).
All coefficient denominators in the reduced power basis are
units there. Both passes have leading residues \(52,25\)
and an explicit Bézout identity. Thus their original
Sylvester determinants are nonzero in the corresponding
source fields, covering all actual real \(\xi\) embeddings.
Since \(t\ne0\), no candidate was discarded by the verified
power division, and no actual real \(t\) can satisfy both.

## 4. Consequent nonsingular third-root recovery

In any remaining case \(C_*\ne0\). We have \(H(\kappa)\ne0\).
Indeed if it were zero, the fixed positive node \(\kappa\)
would differ from \(p\) and from the pole, and \(E(\kappa)=0\)
would force \(\rho=\kappa\). But then
\(N(\rho)=-R(\rho)f(\rho)\ne0\).
If the coefficient \(J_G(\kappa)\) were zero, the true equation
\(E_3(\kappa)=0\) would also give \(G(\kappa)=0\).
For \(\kappa\ne p\), the defining identity for \(J_G\)
and \(H(\kappa)\ne0\) imply \(C_*=0\).
For \(\kappa=p\), the verified \(G(p)=-4t^2 C_*\)
gives the same conclusion. Thus \(J_G(\kappa)\ne0\)
and \(a=-H_p G(\kappa)/J_G(\kappa)\) exactly.
This is a two-parameter \(t,h\) necessary representation,
not its elimination.

Run python -B replay.py mid and python -B replay.py quartic,
using python-flint and the public sibling exact_poly.py.
The module ProperZeroCalibration.lean verifies the two good
places, preserved leading units and all coefficients of the
two modular Bézout identities on stock Lean 4.34.1, 4.35.0,
4.36.0 and 4.37.0-rc1. The original grade and elimination
logic above are written mathematics.
