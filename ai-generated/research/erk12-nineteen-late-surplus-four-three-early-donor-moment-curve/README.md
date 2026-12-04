# Four inputs force the unique nonmodel donor into physical stages 3--7

**Theorem.** In the real width-nineteen ordinary ERK12 aligned,
late-surplus, full-spread, one-clock-escape four/three chart, the
unique nondirty off-double nonmodel donor \(j\) before the other
proper honest failure is at one of the original stages
\[
                                  j\in\{3,4,5,6,7\}.                \tag{1}
\]
If 4,5 have the doubled abscissa then \(j\in\{3,6,7\}\); otherwise
\(j\in\{4,5\}\). Both the stationary and the nonstationary
backward defect are covered, without a bound on an unknown
early amplitude or a sign restriction on any tableau entry.
The unrestricted real 19-versus-20 question is not settled.

The [physical census](../erk12-nineteen-late-surplus-four-three-exceptional-rigid-suffix/README.md)
and [unconditional honest witness](../erk12-nineteen-late-surplus-four-three-other-failure-honest/README.md)
already give the second assertion when \(4,5\) are off-double:
their unequal amplitudes at one clock cannot both be scored model
reads, and neither can be the honest witness (\(e\ge9\)).
It remains to exclude \(j\ge8\) when 4,5 are the two early doubled
peers. Under just these assumptions 3,6,7 are individually scored
model reads at distinct abscissae. In particular \(c_6\ne c_7\)
and \(e=10\) or \(11\). The
[compensated support theorem](../erk12-nineteen-late-surplus-four-three-stationary-literal-compensation/README.md)
proves that **every one** of these and all later scored model
rows is zero on the invariant space \(U\), including when it
has the backward defect clock.

## Four independent inputs vanishing through seven

Use forward \(\beta=1-\xi,\epsilon=1-\eta,\ s=\beta/2,\ E=\epsilon/s\);
\(x=c/s,\ A_0=A/s,\ V=w/\rho(s),\ P(X)=\rho(sX)/\rho(s)\)
with \(\rho(X)=\pi(1-X)\). Let \(H=X^2(2-X)\), \(J=P-H\).
The roots of \(J\) are the distinct \(1,x_6,x_7\). The cubic
does not vanish at \(0,2\) and \(P\) is nonzero at all three
roots. Again put \(W=A_0((x-1)V)\) and \(U_0=W-VL(x)\), where
\(L\) is the quadratic interpolating \(W_i/V_i\) at 3,6,7.

The first two sections of the
[three-input proof](../erk12-nineteen-late-surplus-four-three-other-failure-honest/README.md)
give the following local formulas with no dependence on whether
the *later* failure is honest. For completeness, the model
reads kill \(U\), so \(U_0\) is the true invariant accessory
modulo the dirty direction. On the \(\beta\)-fibre the normalized
square \(V(V-P(2))\) spans the one nondirty accessory line: it is
nonzero on some of the four or more distinct amplitudes there.
The 4,5 independence of \(W,V\) therefore gives
\(U_{0,i}=kV_i(V_i-P(2))\) there for \(k\ne0\).
With \(V_4=-4,\ V_5\ne V_4,\ W_4=0,\ W_5=-(4+V_5)/3\)
one obtains \(L(2)=k(P(2)+4)\) and \(kV_5=-1/3\);
in particular both \(V_i\) are nonzero. The harmonic interpolation
for \(L\) gives exactly
\[
 q\coloneqq\frac{V_4+V_5-P(2)}{V_4V_5}
           =\frac{P(2)+P'(2)+4}{4P(2)} .
\]
This argument does not require both early amplitudes to differ
from the model value.

For \(N\in X\mathcal P_4(X)\) define \(M_N\) to be the polynomial
of degree at most two congruent to \(-N/P\) modulo \(J\).
Impose the one linear condition
\[
                            M_N(2)+qN(2)=0 .                        \tag{2}
\]
Every such \(N\) gives a genuine input of grade at most five
with scalar part \(N\), vanishing on all original sites 1--7:
\[
                      z_N=N(x)+V M_N(x)+h_N U_0+\gamma_N d_f .
\]
Indeed the congruence cancels the three model reads. At 4,5 first
divide the two necessary equations by their nonzero \(V_i\).
The affine interpolant of \(1/V_i\) in the variable \(V_i\) has
value \(q\) at \(P(2)\). Thus (2) is exactly the condition for
a common \(h_N\) to solve both equations, since \(k\ne0\).
The origin is zero and \(\gamma_N\) cancels row 2, using its
nonzero true forward quadratic defect. No tableau entry is changed.

Put \(I_N(X)=\int_0^X N(z)\,dz\), and let \(D_N\) be the unique
polynomial of degree at most three with
\[
 D_N\equiv-I_N/P\pmod J,\qquad D_N(2)=-qI_N(2).
\]
At any model row of normalized abscissa \(X\), the values of the
input and its actual primitive are \(J(X)Z_N(X)\) and \(J(X)Y_N(X)\),
respectively, with
\[
             Z_N=(N+PM_N)/J,\qquad Y_N=(I_N+PD_N)/J .              \tag{3}
\]
The first assertion is the definition of \(z_N\). For the second,
the true primitive discrepancy belongs to
\(F_6=\langle d_f,U_0,xU_0\rangle+V\mathcal P_3(x)\);
its seven initial evaluations are zero by strictness. Three
model evaluations give divisibility by \(J\), and the two
same-clock equations at 4,5 give the displayed value of \(D_N(2)\)
by the same affine interpolation. The two polynomials in (3)
have degrees at most two and three, respectively.

The space cut out by (2) has dimension four; the exact arithmetic
below further shows that \(N\mapsto Y_N\) on that space is an
**isomorphism onto the cubics**, for every fixed pair of failure
roots. Change the basis of the four genuine inputs so that the
column of primitive polynomials and the column of input polynomials
are
\[
      v(X)=(1,X,X^2,X^3)^\top,\qquad
      z(X)=(z_0(X),z_1(X),z_2(X),z_3(X))^\top .
\]
Here \(z_i\) have degree at most two and are explicitly obtained
from (3), not fitted to later stage data. Let \(i\) be the column
of the four scalar integrals evaluated at \(E\) in this basis.
Thus an honest stage at \(E\) must read exactly \(i\) on their
four primitives.

## Original-stage causality and a secant of the cubic moment curve

Stage 8 cannot be model: the four inputs vanish on 1--7,
whereas \(J(x_8)v(x_8)\ne0\) at a new model clock.
Thus 8 is the unique donor \(j\). Stage 9 is model;
write \(X=x_9\). The four primitive values there can only
come from the one actual tap on row 8. Since \(J(X)\ne0\)
and \(v(X)\ne0\), the four actual inputs at 8 span the line
of \(v(X)\). Their amplitudes and abscissa are otherwise
irrelevant. At 9 the input column spans the line of \(z(X)\)
if nonzero. Every other physical row before 8 contributes zero.

If 10 is honest, it follows at once that
\[
                        i\in\operatorname{span}(v(X),z(X)).       \tag{4}
\]
Put \(D_m=z_{m+1}(X)-Xz_m(X)\) and
\(J_m=i_{m+1}-Xi_m\), \(m=0,1,2\). Equation (4) forces all
\(K_{mn}=D_m J_n-D_n J_m\) to vanish. The certified nonzero
homogeneous resultant of \(K_{01},K_{02}+K_{12}\) excludes
(4), without any division by a projective coordinate.

If instead 11 is honest, 10 is model at a different new abscissa
\(Y=x_{10}\). Then
\[
    v(Y)\in\operatorname{span}(v(X),z(X)),\qquad
    i\in\operatorname{span}(v(X),z(X),z(Y)).                     \tag{5}
\]
The first assertion uses the same two original source rows 8,9;
the second additionally permits the actual inputs at 10. Because
\(X\ne Y\), \(v(X),v(Y)\) are independent; hence
\(z(X)=a v(X)+b v(Y)\) with \(b\ne0\). Subtracting consecutive
components yields \(D_m=b(Y-X)Y^m\). In particular \(D_0\ne0\),
\(Y=D_1/D_0\), and necessarily
\[
                             D_0D_2-D_1^2=0 .                     \tag{6}
\]
The second equation of (5) forces
\(\det[v(X),v(Y),z(Y),i]=0\). Substitute the obtained \(Y\)
and multiply its second column by \(D_0^3\) and its third column
by \(D_0^2\), obtaining a polynomial of degree at most 18 in \(X\).
The second exact resultant excludes a common root with (6),
whose degree is at most six. This proves (1).

The first stage at which an input can be nonzero is essential to
this argument: an assumption about independently chosen formal
evaluation functionals would not imply either span in (5).

## Exact universal arithmetic

The replay works over *every* ordered pair of distinct roots of the
five-point interior Lobatto polynomial, using its finite free rank-20
pair algebra and the split primes 653,709. The characteristic-zero
unit transfer, including nongeneric denominator and degree-loss
checks, is the one proved in the preceding three-input packet.
In particular no unknown \(X,Y\) is reduced to a finite prime.
Each of the two primes independently certifies all 20 characteristic-zero
pairs by nonzero componentwise determinants.

For reproducibility the four input polynomials use
\(n_0=X+X^2,\ (n_1,n_2,n_3,n_4)=(X^2,X^3,X^4,X^5)\).
Writing \(a(N)=M_N(2)+qN(2)\), one has \(a(n_0)\ne0\) at
all 20 pairs. Use \(N_k=a(n_0)n_k-a(n_k)n_0\) for \(1\le k\le4\).
The coefficient matrix of the four \(Y_{N_k}\) in the monomial
basis is invertible at every component. Its inverse gives \(z(X)\)
and \(i\). The replay checks the full homogeneous determinants
at degree caps \((4,4)\) and \((6,18)\). Thus vanishing of a
leading coefficient for one member cannot remove a common root
at infinity silently. This is a written proof with exact arithmetic,
not a native Lean endpoint.
