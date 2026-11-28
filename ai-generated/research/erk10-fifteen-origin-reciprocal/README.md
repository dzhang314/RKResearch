# The final reciprocal remainder is automatic in the regular origin-root chart

The earlier [moving-outer chart](../erk10-fifteen-moving-outer/README.md)
reduces the fixed-\(q\) family to \(c,f,\tau\), with \(\tau=de\).
Here the **last reciprocal remainder also follows from the two
actual head equations and the paid outer moments**. It imposes no
additional condition on \(\tau\), even when \(g,h,R\) are not fixed
or when the mod-29 decic is not used. The remaining split and
physical regularity conditions are not proved automatic.

Work over a characteristic-zero field, with the original distinct
nonzero labels and the regular head, cofactor and phase guards.
The two harmless polynomial nonvanishing hypotheses in the proof
are specified below; they hold identically over the rational
domain of interest. Write \(I\) for the formal integral on
\([0,1]\), \(B(y)=y(y-1)(y-c)\), \(V=V_c\) for the actual
terminal cubic, \(T=(y-f)(y-g)(y-h)\), and
\[
 \begin{aligned}
 P(y)&=y^2-cy+\tau(1+\omega y),&
 Q(y)&=(y^2-sy+p)P(y),\\
 \omega&=210c^3-336c^2+168c-28,&
 D&=1+c\omega.
 \end{aligned}
\]
Thus \(Q\) is the actual monic quartet hull on \(a,b,d,e\).
Assume \(T(0)\ne0\), and put \(\beta=V(0)/T(0)\).
We do not divide by individual scalar cardinals in this proof.

## 1. Remove the already-paid tail factors

The literal cardinal polynomial on the seven singletons is
\[
 \mu(Y)=I_y\!\left(B(y)\frac{Q(y)T(y)-Q(Y)T(Y)}{y-Y}\right).
\]
The second head row gives the affine interpolation \(L(Y)\)
of \(\mu(z)V(z)/z\) at \(z=f,g,h\), as in the
[automatic phase](../erk10-fifteen-moving-outer/AUTOMATIC-PHASE.md).
Its usual normalized value is \(q_1=-L/C_\nu\),
with \(C_\nu=(1-R)V(R)\ne0\).
Define the cubic moment-polynomial readouts
\[
 \nu_W(Y)=I_y\!\left(B(y)W(y)\frac{Q(y)-Q(Y)}{y-Y}\right).
\]
For \(Q(z)=0\), \(\mu(z)=\nu_T(z)\). Moreover
\[
              \frac{\mu(z)V(z)-zL(z)}{T(z)}=\nu_V(z).
\]
To see the second equality, put \(W_0(y)=(V(y)-\beta T(y))/y\).
The Bezoutian identity for the three tail Lagrange factors is
\[
 \sum_{u=f,g,h}\frac{W_0(u)}{T'(u)}
                   \frac{T(Y)}{Y-u}\frac{T(y)}{y-u}
 =\frac{W_0(Y)T(y)-W_0(y)T(Y)}{y-Y}.
\]
Substituting the formula for \(\mu(u)\) yields \(L(Y)\) by integration.
At a root \(z\) of \(Q\), subtract the expression for \(zL(z)\)
from \(\mu(z)V(z)\), then use \(V(z)-zW_0(z)=\beta T(z)\).
After dividing by the paid \(T(z)\), the result equals
\(\nu_V(z)-I(BQ W_0)\). The latter moment already vanishes by
the second head row. These identities allow zero singletons'
cardinals; only the fixed actual clock differences are divided.

Consequently the genuine reciprocal equation for
\(U_0=(y-1)V/C_\nu\), \(T_4=(y-R)T\), is equivalent to
\[
 (Y-1)\nu_V(Y)+\sigma(Y-R)\nu_T(Y)\equiv0\pmod Q
\]
for a scalar \(\sigma\); the quartic realizing it is
\(U=U_0+(\sigma/C_\nu)T_4\).
The three tail factors already cancel by interpolation.
No score-nonzero guard is needed for this polynomial implication.

## 2. Three coefficients do not involve the inner pair

For any scalar \(v\) and polynomial \(W\), one has
\[
 \operatorname{rem}_{Q}\big((Y-v)\nu_W(Y)\big)=
     \nu_{(y-v)W}(Y)-I(BWQ).
\]
This follows by subtracting the two divided differences; the
only degree-four correction is \(I(BW)Q(Y)\).
Set \(E_j=I(B(y-1)V\,y^j)\) and \(F_j=I(B(y-R)T\,y^j)\).
Since \(Q\) is monic degree four, the coefficients in degrees
\(3,2,1\) of the reduced reciprocal are triangularly equivalent to
\[
                       E_j+\sigma F_j=0,\qquad j=0,1,2.
\]
They depend only on the outer geometry. The two true outer
moments give \(F_2=cF_1\) and
\(c(c-1)F_0+(D+1-c)F_1=0\). The exact cubic \(V_c\) gives
\[
 840(E_0,E_1,E_2)=\bigl(-(D+1-c),\,c(c-1),\,c^2(c-1)\bigr).
\]
If \(k=F_1-cF_0\ne0\), then \(F_1=k(c-1)/D\ne0\).
Here \(k\ne0\) is precisely the original nonzero affine
cofactor scale after removing the nonzero \(\tau\), and
\(D\ne0,\ c\ne1\) are paid. Thus the three coefficients
are paid with
\[
                            \sigma=-\frac{cD}{840k}.
\]
The final constant is
\[
              E_3+\sigma F_3-I\big(B(V+\sigma T)Q\big).
\]

## 3. The final scalar is a redundant head row

Let \(m_j=I(BTP\,y^j)\), \(\kappa=\tau k\). Put
\(W_*=F_1 V-E_1 T\), \(\Theta=F_1 E_3-E_1 F_3\), and
\(\Psi=(y-1)(y-c)P(T(0)V-V(0)T)\).
The two paid head rows and the last reciprocal row, on the
column vector \(\mathbf v=(s,p,1)^\top\), are, in order,
\[
\begin{aligned}
 &\big(
 m_0Rc^2-2\kappa c,\quad
 m_0(-Rc-c^2)+m_1c+(c+2)\kappa,\quad
 -m_1Rc^2+\kappa c^2
 \big),\\
 &\big(-I(y\Psi),\ I(\Psi),\ I(y^2\Psi)\big),\\
 &\big(I(BW_*Py),\ -I(BW_*P),\ \Theta-I(BW_*Py^2)\big).
\end{aligned}
\]
Multiplying the conditional reciprocal constant by \(F_1\)
gives exactly the third row against \(\mathbf v\).
Each row is homogeneous linear in the four coefficients
of \(T\) and affine in \(\tau\); the consistency determinant
is a homogeneous cubic in those coefficients and has
degree at most three in \(\tau\).

The [symbolic replay](universal.py) proves the determinant
identically zero in the polynomial ring \(\mathbb Q[c,R,\tau]\),
after imposing only the two displayed linear outer moments
on \(T\). Take the two outer-row kernel basis vectors
by Cramer's rule, scaled by the \(0,1\) column minor.
This minor is a nonzero polynomial. The replay checks the
determinant on the first vector, the second, their sum and their
difference as exact polynomial identities, not at numerical
values of \(c,R,\tau\). These four evaluations prove the entire
homogeneous binary cubic identity on the generic kernel.

This also covers an actual zero of the selected \(0,1\) minor.
Any other nonzero two-column minor gives a polynomial Cramer
basis for the **same** generic kernel. Applying the homogeneous
identity in that basis gives a zero polynomial over
\(\mathbb Q[c,R,\tau]\), hence can be specialized whenever that
alternative actual minor is nonzero.

There is always such an actual minor for the rational chart.
A dependence of the two outer rows gives a nonzero polynomial
\((y-c)(y-R)H(y)\), \(\deg H\le2\), orthogonal to all
polynomials of degree at most three for the weight \(y(1-y)\).
Here \(H\) is a combination of \(y^2-cy\) and
\(c(c-1)+(D+1-c)y\) with independent coefficients since
\(c\ne0,1\). The rational Gram matrix on degree at most
three is nonsingular. A degree-at-most-four polynomial
orthogonal to that space is therefore proportional to
\[
                   42y^4-84y^3+56y^2-14y+1 .
\]
That quartic is projectively rootless modulo \(11\).
It cannot vanish at a rational \(c\), so the dependence is
impossible. The same reasoning holds over a characteristic-zero
field wherever this Jacobi quartic and \(D\) do not vanish at \(c\).
Finally the regular two-by-two head determinant makes the
first two three-column rows independent, so the third row
does vanish on their unique actual head solution.

## Resulting constructive frontier

For an eligible asymmetric split outer cubic, \(\tau\) need not
solve another polynomial consistency equation. It remains subject
to the two genuinely split quadratics, the head determinant and
the original physical/score guards, including a nonzero phase where
required. In particular another rational point has **not** been
constructed by this identity alone.

The practical next target is a split asymmetric outer spectrum
with one or more nonunit anchor quantities, then the simultaneous
inner and head discriminants. This route is different from varying
\(\tau\) at the fixed decic or solving a residual that is
identically redundant.

## Exact replay

    python3 -B universal.py | diff -u universal-exact.txt -
    python3 -B reciprocal.py ../erk10-fifteen-moving-outer | sed -E 's/ mod (29|37|41)//g' | diff -u reciprocal-exact.txt -

The first is symbolic over the exact rational polynomial ring.
The second independently checks the Bezoutian consequences and
actual head-ratio residues at the literal \(29\)-seed and scans
coefficient polynomials modulo \(29,37,41\). The scan is a check,
not the reason for the general result. The symbolic polynomial
identity and the rational bridge above do not assert a new
end-to-end native Lean tableau.
