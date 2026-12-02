# A real full-fifth separated F8 terminal cannot meet either clean contact

In the genuine full-\(P_3+\mathbb R\chi\)
[terminal adjoint](../erk12-f8-separated-endpoint-active-terminal),
assume the original true old correction and regular separated
F8 forward construction. The physical primal clock \(r\) of
the last active scalar must differ from **both** nonunit clean
forward abscissae \(x,y\). This includes signed real scalar
weights, exterior abscissae, and either orientation. It does not
assume that the penultimate rank gate was paid, or that
\(h_0(r)\ne0\); in fact the excluded placements have \(h_0(r)=0\).
The off-contact moving equations, other architectures, and the
global ERK12 stage bound are not settled here.

## Undivided actual equations

Use the genuine clean amplitudes at \(x,y,1\):
\[
 m=(1,\omega,\nu),\quad
 \omega=\frac{y^3(10x^2-15xy+6y^2)}{x^5},\quad
 \nu=\frac{30x^2y-20x^2-60xy+45x+30y-24}{x^5}.
\]
All are live, and \(x,y,1\) are mutually distinct and nonzero.
Let \(M_3(X)=(X-x)(X-y)(X-1)\) and
\[
 h_0=XM_3,\qquad h_1=X^2M_3,\qquad h_2=Xp_2,
 \qquad p_2(x_i)=m_i/x_i .
\]
These are three actual bottom sources: their values lie
in the actual clean amplitude line, and their degrees
are at most five with the real zero at \(X=0\).
They are independent because \(h_2\) has nonzero clean
values and \(h_0,h_1\) have different degrees.

Write \(I_z h=\int_0^z h\), and set
\[
 \Lambda(h)=\sum_i\frac{I_{x_i}h}{m_iM_3'(x_i)},\qquad
 B_*=\sum_i\frac{x_iJ_5(x_i)}{m_iM_3'(x_i)},\qquad
 J_5(X)=-1+20X-120X^2+300X^3-330X^4+132X^5 .
\]
By reflection \(J_5(1-X)=-J_5(X)\), the actual
terminal equations on these three sources are
\[
           B_* I_r h_j-rJ_5(r)\Lambda(h_j)=0,\qquad 0\le j\le2 .
\]
These are the undivided form, valid even when \(r\)
is itself a forward contact. The original derivation
uses polynomial interpolation of actual cofactors, not
a division by \(r-x_i\) at any contact. The exceptional
[Jacobi-zero branch](../erk12-f8-separated-endpoint-terminal-exceptions)
already forbids \(J_5(r)=0\) under the same forward and
full-fifth hypotheses; that prior guard is used below.
No division by \(B_*\) is needed here.

## Exact arithmetic in each physical placement

Reconstruct the three equations with \(r=x\), or with \(r=y\),
from the displayed \(h_j\), removing common rational
denominators supported only on the known nonzero abscissae,
distinctness differences and live amplitudes. Independently
check that the remaining numerator triple is divided only
by \((x^6,x^6,x)\) for \(r=x\), and only by \((xy,xy,y)\)
for \(r=y\). In either case take the gcd of the three
pairwise exact resultants eliminating \(y\). Every finite
common pair \((x,y)\) must give a root of this gcd, even
where a leading coefficient specializes to zero.

* **\(r=x\).** The exact primitive gcd is
  \[
  x^8(x-1)^4J_5(x)^4
      (10x^2-15x+6)(15x^2-30x+16)(20x^2-45x+24)^2 .
  \]
  The first three factors are physically forbidden. The
  next two quadratics have negative discriminants. Over
  the entire remaining quadratic number field the original
  three specialized equations have common monic \(y\)-gcd
  \(y\). Their actual \(y=0\) is forbidden.
* **\(r=y\).** The exact primitive gcd is
  \(x^{12}(x-1)^2 Q_5(x)Q_{20}(x)\), where the replay
  reconstructs the exact irreducible factors of degrees
  5 and 20. In the degree-five field the original equations
  force \(2y-1=0\). In the degree-twenty field the original
  common monic \(y\)-gcd has degree one and divides \(J_5(y)\)
  exactly. Both force the already incompatible \(J_5(r)=0\).

The residue-field checks apply to every embedding; they do
not select a real root by its approximate position. There
is no claim that a zero of a resultant alone would supply
a physical tableau.

## Replay

Requires Python 3, SymPy, and python-flint.

    SYMPY_GROUND_TYPES=flint python3 -B verify.py | cmp - verify.log
    sha256sum -c MANIFEST.sha256
