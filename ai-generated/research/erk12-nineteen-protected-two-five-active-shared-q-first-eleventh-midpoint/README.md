# The remaining ERK12 10/11 clean pair cannot be at the fixed midpoint

**Result.** Retain real strict nineteen-stage ordinary rooted ERK12
with original protected flags
\[
 bA=bY,\quad(bA)_{18}\ne0,\quad(f_5,f_6)=(5,7),\quad
 F_6=F_5+CF_5,\quad(\dim L_4,\dim L_5;r,q)=(4,5;2,5).
\]
In the two-layer q-first case with an active shared fixed root
\(\kappa=1/2\), the sole later varying peer is not physical 11.
The regular 12th-position cases which genuinely permute into
that chart are excluded as well. This does not exclude a
different nonzero fixed root, three layers, or width nineteen.

Use the
[literal eleventh clean pair](../erk12-nineteen-protected-two-five-active-shared-q-first-eleventh-clean/README.md).
Its common clock is \(x=\kappa/t\ne0\), \(t=c_3\ne0\);
the actual first four nonzero clean clocks are \(2,z,r,x\).
The two real scalar equations \(A_2(x)=B_2(x)=0\)
are the exact equations of that proof, with
\(D(r)D(x)\ne0,\ M_r\ne0,\ E(x)\ne0\), and all
actual clock differences retained. Their primitive
integer numerators have degrees \((8,4,2)\) in
\(z,r,X\), and their padded resultant in \(X\)
is nonzero, proportional to \(zr S_3 S_{12}\),
where \(S_3,S_{12}\) have bidegrees \((7,3),(24,12)\).
No lower-stage approximation has been substituted.

## 1. The two genuine midpoint marker probes

Here
\[
   D_5(Y)=(2Y-1)J_4(Y),\quad
   J_4(Y)=66Y^4-132Y^3+84Y^2-18Y+1 .
\]
For the rest of this proof \(X\) is the formal
variable in place of the actual \(x\). Since
\(t=1/(2x)\), the normalized removable marker
uses the polynomial \(C(U,X)=X^4J_4(U/(2X))\)
(up to an immaterial rational multiplier).
At the distinct actual offsite clocks \(z,r\),
\(W_U=-2U C(U,x)/(3C(2,x))\).
The denominator \(C(2,x)\ne0\) follows from
the genuine \(p5\) calibration with \(x\ne2\).
At \(z\) use the separately paid \(W_z=-z^3P/12\);
at the actual \(r\) use its true elementary
primitive \(D(r)W_r=-JE(r)\), \(J\) anchored at
zero. The two genuine cleared polynomial equations
are
\[
 Q_4=\frac{8C(z,X)-z^2P C(2,X)}{z-2},\qquad
 R_4=2r D(r)C(r,X)-3JE(r)C(2,X).
\]
The first division is an identity in the polynomial
ring and \(z-2\ne0\) at the actual probe.
Use their primitive integer numerators; the only
additional denominators are rational constants and
\(P>0\). They have degrees \((3,0,4),(3,6,4)\)
in \(z,r,X\). Neither probes a nonexistent
nonzero marker at the shared \(x\).

## 2. Three exact projections and complete small real fibres

Use the three padded \(X\)-resultants
\[
 M_A=\operatorname{Res}_X(A_2,Q_4),\quad
 M_B=\operatorname{Res}_X(B_2,Q_4),\quad
 M_R=\operatorname{Res}_X(A_2,R_4)
\]
formed from the primitive integer polynomials.
Their \((z,r)\) bidegrees are \((38,16),(38,16),(38,28)\).
The original finite common roots give each
zero at the actual \((z,r)\), even if any leader
drops there. For each of \(S_3,S_{12}\) project
these three equations in \(r\).
The exact respective univariate degrees are
\((202,202,280)\) and \((768,768,1032)\).
Their triple gcds have only the following factor lists:
\[
\begin{array}{c|l}
S_3&
(z-4),\ 3z-5,\ Z_3,\ P,\ z-3,\ 9z^2-46z+60,\ z-2,\ z\\
S_{12}&
3z-5,\ Z_3,\ P,\ z-3,\ 9z^2-46z+60,\ z-2,\ z
\end{array}
\]
where \(Z_3=9z^3-39z^2+50z-12\).
The two quadratics \(P,9z^2-46z+60\) are positive
over the reals. The actual inlet excludes \(z=0,2\).

For \(3z-5,Z_3,z-3\) specialize in the full
characteristic-zero field before computing
\(\gcd_r(S_i,M_A,M_B,M_R)\).
Its degree, and the degree contributed by the
forbidden guard factors, agree:
\[
 \begin{array}{c|cc}
        &S_3&S_{12}\\ \hline
 3z-5 &(1,1)&(3,3)\\
 Z_3  &(1,1)&(3,3)\\
 z-3  &(2,2)&(6,6)
 \end{array}
\]
The guard product uses only
\(r(r-1)(r-2)(r-z)\), \(\mathcal Q(r)\)
from the paid \(D(r)M_r=-B_*(r)\ne0\),
and the original numerator of \(D(r)\).
The second degree measures full saturation by
a large enough power, not just a squarefree guess.
Irreducibility of \(Z_3\) is checked, so every
real embedding is covered.

In the remaining \(S_3\), \(z=4\) fibre,
the true common \(r\)-gcd is \(r-8\).
At that pair the actual common \(X\)-gcd of
\(A_2,B_2,Q_4,R_4\) is \(X\) itself.
It would force \(x=0\), contrary to the
literal nonzero first-four clean clock.
This comparison does not assign a scale at \(x=0\);
that value only arises in the padded polynomial
specialization and is immediately excluded.

Run `python -B replay.py` using SymPy/python-flint to
repeat the exact rational projections and the complete
small fibres. All conclusions use original equations,
not finite-field feasibility, and no Lean or new
unrestricted bound is claimed.
