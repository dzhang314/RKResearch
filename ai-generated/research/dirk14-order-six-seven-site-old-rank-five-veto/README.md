# A live sixth print forces rank five in the standard seven-site old emitter

This is a proof about a **seven-row donor**, not a global lower bound.
It rules out using its slightly weakened order-six output in a
degree-eight old decoder **while keeping the original cubic first
defect and quadratic reversed defect**. Signs of the individual
weights are irrelevant. A changed reversed defect is outside the
theorem.

## Literal hypotheses and conclusion

Let \(A\) be a real lower triangular seven-row matrix,
\(C=A\mathbf1\). Its physical clocks are distinct, with the first
clock \(0\) and last clock \(1\). Assume literal stage order two
\(AC=C^2/2\), and let the signed output \(\beta\) have ordinary
order at least six. Assume the genuine missing scalar moment
\(\varepsilon=\beta C^6-1/7\) is nonzero. Write \(Y=1-C\) and
\(L(T)=\prod_i(T-C_i)\). The original defect hypotheses are
\[
\begin{aligned}
 h&=AC^2-C^3/3,\\
 h_i&=\mu P(C_i)\quad(C_i\ne0),& h_0&=0,&
 P(T)&=16-120T+240T^2-140T^3,\\
 A^\top(\beta Y^2)-\beta Y^3/3
   &=\left(\kappa\,C_i(1-C_i)/L'(C_i)\right)_i .
\end{aligned}
\]
Here \(\mu\ne0\); no assumption on the sign or liveness of
\(\kappa\) is needed. The reversed identity is raw, without
a division by \(\beta_i\). It retains the literal output
conditions and the decorated defect from the
[earlier seven-site bank](../dirk14-degree-seven-cauchy-pilot-rank-five-old/README.md).
Let \(F_m\) be the span of all original stage profile deviations
through rooted size \(m\) from their scalar monomial baselines.
Then **\(\dim F_6=5\)**, not four.

## What rank four would force before using chronology

Put \(\rho_3=AC^3-C^4/4\), \(\rho_4=AC^4-C^5/5\).
The actual scalar identity \(Ch=\mu C P(C)\) holds also at
the origin. Expanding \(A(Ch)\) with the literal \(AC\) and
\(h,\rho_3,\rho_4\) shows that the vector
\[
          U(C)=\int_0^C T P(T)\,dT
             =4C^2(1-C)(7C^2-8C+2)
\]
belongs to \(F_6\). Indeed \(Ch,A(Ch)\) have genuine
sizes five and six; the three other deviations cost at most
six as well. Hence \(F_6\) contains
\(h,Ch,C^2h,U\). These are independent: at the six distinct
proper clocks they are evaluations of polynomials of degree
at most five, \(h=\mu P\), and \(P\) is coprime to \(U\).
So rank four would identify the whole \(F_6\) with this span.

For every \(v\in F_5\), \(Cv\in F_6\) by a true leaf pad,
and \(\beta Cv=0\) by order six. In the proposed basis for
\(F_6\), write \(v=h(\alpha+\eta C+\gamma C^2)+\delta U\).
Exact scalar quadrature through degree five and the support
at the physical origin give
\(\beta C^3 h=-140\mu\varepsilon\) and
\(\beta C U=-28\varepsilon\).
The lower terms vanish by the original leaf moments.
Thus \(\delta=-5\mu\gamma\).
If \(\gamma\ne0\), then \(C(C^2h-5\mu U)\) must again
belong to \(F_6\). Its proper-site polynomial has degree at
most five, since the degree-six terms cancel. The six proper
evaluations therefore make any such representation a polynomial
identity. Modulo \(P\), it would require \(T U\) to equal a
constant times \(U\); coprimality contradicts \(\deg P=3\).
Consequently rank four forces \(F_5\subseteq\langle h,Ch\rangle\).

## The first three actual proper rows cannot realize that rank

In that small \(F_5\), both \(Ah\) and \(\rho_3\) are affine
multiples of \(h\). The exact reversed quadratic identity
sets their affine slopes. Its residual pairs to zero with
\(h\) and with \(C^3\), because the cofactor numerators
are \(\mu T(1-T)P(T)\) and \(T^4(1-T)\), respectively,
both of degree at most five. The origin contributes zero.
For \(Ah\), the resulting moment is
\(\beta Y^2 Ah=\beta Y^3 h/3\). For \(\rho_3\), the moment is
\[
   \beta Y^2\rho_3
          =\beta\left(C^3Y^3/3-C^4Y^2/4\right)
          =-\tfrac7{12}\varepsilon .
\]
The polynomial has zero continuous integral and degree-six
coefficient \(-7/12\). Since
\(\beta Y^2 Ch=-140\mu\varepsilon\), the slopes are
\(-1/3\) and \(1/(240\mu)\).

Let \(x,y,z\) be the first, second and third **physical**
proper clocks. At \(x\), lower triangularity and
\(AC=C^2/2\) give actual self \(x/2\),
\(h(x)=x^3/6\), \(Ah(x)=(x/2)h(x)\) and
\(\rho_3(x)=(3x/2)h(x)\).
In particular \(P(x)\ne0\) and
\(\mu=x^3/(6P(x))\).
The two required affine profiles at any proper clock
\(t\) are thus
\[
       Ah(t)=h(t)(5x/6-t/3),\qquad
       \rho_3(t)=h(t)(3x/2+(t-x)/(240\mu)).
\]

At \(y\), pay the first three literal scalar inputs at
\(0,x,y\). The actual tap on \(x\) is
\(p=(h(y)-y^3/6)/(x(x-y))\) and the self is
\(y/2-xp/y\). The cubic defect is
\((x+y)h(y)+y^3(y-2x)/12\), by the scalar nodal factor
\(T(T-x)(T-y)\). In the two affine comparisons just above,
cancel only the live \(x,y,x-y,P(x)\) factors.
The two exact numerators have resultant
\[
 6400(30x^2-25x+4)^3
      (35x^3-60x^2+30x-4)^4
      (175x^3-240x^2+120x-16).
\]
The middle factor is ruled out by \(P(x)\ne0\); the last
factor has **unit original gcd in \(y\)** in its full
exact quotient, rather than representing an affine common
root. For the first factor the original gcd is
\(y-5/6+x\). Thus
\(30x^2-25x+4=0,\ y=5/6-x\).
These conclusions treat leading-degree drops separately
and do not divide by \(h(y)\).

At \(z\), the specified cubic \(\rho_3(z)\) and the lower
three scalar comparisons fix the taps at \(0,x,y,z\).
Applying the literal cubic \((T-x)(T-y)(T-z)\) fixes the
origin tap. Using \(h=\mu P(C)-16\mu e_0\), the
actual \(Ah(z)\) minus its required affine value is
\[
       \frac{4(15x-4)(z-1)^2(z-x)(z-y)}{3z}.
\]
The exact quotient replay checks the factor and its live
coefficient. Since \(z\ne0,x,y,1\) by the physical
distinctness and the later fixed endpoint, this is nonzero.
Rank four is impossible.

Lastly all \(F_6\) deviations have zero origin coordinate
and are killed by \(\beta\), by literal order six. The
restriction of \(\beta\) to the six proper sites is nonzero
because \(\beta C=1/2\). This puts \(F_6\) in a space of
dimension five, proving the asserted exact rank. Letting
the quadratic reversed numerator gain a term, changing the
cubic \(P\), changing the number of physical proper sites,
or permitting repeated clocks is not covered.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
