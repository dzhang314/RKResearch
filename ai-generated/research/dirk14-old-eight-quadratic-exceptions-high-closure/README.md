# Both quadratic exceptional ratios are impossible in the distinct 8+12 fold

Use the real eight-old two-free-copy bank, with three live old
copy weights and five zero old weights, followed by twelve
individually live, distinct late clocks disjoint from the
three old copy clocks. All late coefficients and relative
placement are arbitrary. This packet closes **both** ratios
\[
                       170r^2-165r+36=0
\]
for true ordinary order fourteen, without a clock sign or
weight sign assumption. It does not address \(r=-5/3\),
repeated late labels, zero late physical weights, a different
old weight support, or unrestricted real width 20.

The proof uses the actual \(BP_4\subset Z_8\) in the
[exceptional old-rank packet](../dirk14-old-eight-early-defect-three-exceptions/README.md)
and the forced purity through size six and \(D_0=0\) of the
[quadratic size-five cap](../dirk14-old-eight-quadratic-exceptions-size-five-cap/README.md).
The primary proof below uses two independent primitive contacts.
A separate low-flag comparison spells out the earlier
fifth-proper obstruction's hypotheses.

## Literal unary correction, and the complete old projection of \(Z_7\)

Write \(X=1-c\), \(B=(X-1)(X-\alpha)(X-\beta)\) for the
three old reflected copy labels, and use \(Z(v)=v_L-ED(v_O)\),
where \(D\) is the literal old decoder and \(ED\) its evaluation.
\(Z_m\) is its span on actual rooted inputs through size \(m\).
Let \(N\) be the true lower triangular late block. The image
of \(v\mapsto Z(Av)-NZ(v)\) lies in \(Z_7\): it depends
only on the old coordinates; the eight old dictionary
directions \(1,c,\ldots,c^5,h,ch\) have actual representatives
with \(Z=0\) and size at most six. Here
\(h=A(c^2)-c^3/3\) and \(ch\) vanish late, and the decoder
annihilates both on the old rows. A unary root of any such
representative pays \(Z_7\). Thus in particular
\(N Z_7\subset Z_8\) and \(N^\top Z_m^\perp\subset
Z_{m-1}^\perp\) for \(m\ge8\).
The true weighted lifts give
\(D_j=N^\top(wX^j)-wX^{j+1}/(j+1)\perp Z_{13-j}\)
for \(0\le j\le6\). Clock padding has only the old
polynomial correction in \(BP_{k+2}\) for \(k\) leaves;
the safe size-eight rank and further bushes pay every
such correction in the higher grades used below.

Put \(F=B^2,\ \sigma=-F'(X)\). Since true late profiles
through size six are pure, the only extra old-to-new tap
direction above \(JD-NED\) is \(e[c^5]D\), with \(e\) a
literal primitive discrepancy at the size-six bush input
\(c^5\). In fact the old inputs through size five span
\(1,c,\ldots,c^4,h,ch\), and their true late inputs and
primitives are scalar. The full true size-six primitive
discrepancy space is
\[
                     U=\operatorname{span}\{e,f\},
                              \qquad f=N\sigma-F .
\]
For an actual size-six child, its old decoder is its pure
degree-five monomial plus a scalar multiple of \(\sigma\);
after subtracting the values on the true copies this gives
exactly the two directions displayed. Conversely, use the
actual input \(c^2h\) of size six, with late values zero
and \(D(c^2h)=\lambda\sigma\) for
\(\lambda=1/[12(32r^2-32r+7)]\ne0\), along with the bush.
The ordinary one-child tests give \(b^\top U P_7=0\),
and \(U\ne0\) is necessary by the predecessor's pure-through-seven
argument. In particular every nonzero \(u\in U\) has at least
nine nonzero late values (its cofactor over the late hull
derivative has degree at most three).

Let \(S\) be the safe pure polynomial space of residuals
of size at most seven with root children of size at most
five. The exact old quotient audit gives dimension three,
with basis the three residuals of \(c^2 A(c^2), c^6,
c^3 A(c^2)\). Define the actual other two inputs' old polynomials
in forward coordinate \(c\) by
\[
 p_e=c^6/6-D(A_O c^5),\qquad
 p_f=6p_e+D(A_O(c^2h))/\lambda .
\]
They lie in \(BP_3\). The actual two residual vectors in \(Z_7\)
are \(p_e+e=Z(Ac^5)\) and \(p_f+f=
6Z(Ac^5)-Z(A(c^2h))/\lambda\).
The old template is written with \(A_O\) acting only on old input
vectors. All formulas in the dimension argument are physical;
polynomial expressions mean evaluation at the late clocks.

For any size-six input its old and late profile is a combination
of the actual \(c^5,c^2h,h,ch\): the first two set its decoded
degree-five monomial and \(\sigma\) coefficient, the other two
are the old kernel, and its actual late values are pure.
The unary roots of the last two are already safe. Therefore
\[
                       Z_7=S+\langle p_e+e,\ p_f+f\rangle .
\]
The audit checks that \(p_e\notin S\). Thus **every**
\(p\in BP_3\) has an actual lift \(p+u\in Z_7\) with \(u\in U\),
and lifts can be chosen linearly. This is not a claim that
unmodified \(BP_3\subset Z_7\).

For the exact amplitude comparison, in normalized scale use
the determinant with the three displayed safe rows first,
and coefficients \(c^3,c^4,c^5,c^6\). Its values at the two
true ratios are
\[
 \begin{split}
 a_e&=281785601/19776282624-(198061067/9888141312)r,\\
 a_f&=12241/138816-(33745/277632)r.
 \end{split}
\]
The first is a unit in the exact quadratic quotient, and
\(k=a_f/a_e=(263520r+441600)/84031\).
Both fourth vectors scale the same way, so \(k\) is independent
of the nonzero old scale. For example any hypothetical rank-one
\(U\) would have to satisfy \(f=k e\): otherwise the two actual
lifts recover unmodified \(BP_3\) and the earlier repeat-free
contradiction directly applies. The closure below does not
impose this ratio or a rank-one hypothesis.

## Primary two-contact rank proof

Let \(I=\int_0^1\), \(Jp(X)=\int_X^1 p(T)\,dT\).
Actual unary roots of size-six inputs and at most one leaf
give \(U P_1\subset Z_8\) after subtracting the paid polynomial
\(BP_4\) correction (degree at most seven). Thus the base space
\(\mathcal B=BP_4+U P_1\) is contained in \(Z_8\).
This sum is direct: a polynomial \(g\in BP_4\) with values
in \(U P_1\) gives true \(b^\top g P_6=0\), also vanishing
at all old copies. Testing \(g/(X-1)\) and using degree-13
scalar precision yields \(I((X-1)(g/(X-1))^2)=0\), forcing
\(g=0\). Since \(U\ne0\), the dimensions are at least \(5+2=7\).

Consider the two-dimensional pure space \(B P_1\) and choose
linear actual lifts \(p+u\in Z_7,\ u\in U\).
Suppose \(N(p+u)\in\mathcal B\) for such a lift. Write it
\(p_{\rm out}+u_{\rm out}\), with \(p_{\rm out}\in BP_4\)
and \(u_{\rm out}\in U P_1\). The true \(D_j\) equations
on \(Z_7\), \(0\le j\le6\), give
\[
 I(X^j p_{\rm out})=\frac{I(X^{j+1}p)}{j+1}=I(X^j Jp).
\]
The defect terms vanish by the true \(b^\top U P_7=0\).
All polynomial degrees are at most thirteen, and the omitted
old samples vanish by \(B\). The difference \(p_{\rm out}-Jp\)
has degree at most seven and vanishes at \(1\); the same signed
square now shows it is zero. Therefore \(Jp(\alpha)=Jp(\beta)=0\).
These two contacts are independent on \(B P_1\): the zero
interval integrals over the two intervals cut by the three
distinct knots \(1,\alpha,\beta\) force the multiplying linear
polynomial to have two distinct roots, because \(B\) has strict
constant sign in each open interval. The knot order can be
arbitrary. Hence \(p=0\).

It follows that \(N\) of these actual lifts gives **two**
independent quotient directions in \(Z_8/\mathcal B\).
Thus \(\dim Z_8\ge9\) and \(\dim Z_8^\perp\le3\).
For nonzero \(D_1\) its true five pads through \(X^4\) are
in \(Z_8^\perp\) and independent: \(D_1\perp BP_8\) gives a
degree-two cofactor on the twelve distinct labels and at least
ten live entries. So \(D_1=0\), in addition to \(D_0=0\)
(and the six \(D_0\) pads would prove the same conclusion).
The physical final late row has reverse clock zero, as its
self tap is otherwise forced to equal both \(X\) and \(X/2\).
It has zero diagonal. The immediately preceding nonzero
row has \(H=D_2\ne0\) at its own column, namely \(wX^3/6\),
by the true degree-one moment and only later zero clock.
Now \(H\perp BP_7\), with degree-three cofactor and at least
nine live values. Its four actual pads through \(X^3\)
are independent in \(Z_8^\perp\), a contradiction. This is
the primary closure.

## Verification against the existing fifth-proper low flag

Alternatively using only **one** of the independent contacts
above gives \(\dim Z_8^\perp\le4\), still forcing \(D_1=0\)
and \(Z_8^\perp=H P_3\) by the four pads.
All premises of the
[fifth-proper low-flag contradiction](../dirk14-repeat-free-fold-rank-obstruction/README.md#a-fifth-proper-site-is-incompatible-with-the-actual-low-flag)
are then obtained directly:
* The true signed normalized reverse matrix is
  \(\widehat A_{ij}=N_{ji}w_j/w_i\) in reverse order.
  All weights are live, the first reverse clock is zero
  with row zero, and \(H_i/w_i=X_i^3/6\) at the first proper
  reverse clock by the true two-tap row.
* For \(j=2,\ldots,5\), \(D_j\) and its \(5-j\) pad are in
  \(H P_3\), so \(D_j=H T_j\) with \(\deg T_j\le j-2\).
  The initial \(T_0,T_1,T_2\) are \(0,0,1\).
  Polynomial comparison is valid on at least nine live \(H\)
  sites and uses powers of degree at most six.
* For \(q=0,1,2\), true \(N^\top(H X^q)\perp Z_{10-q}\)
  by the actual unary correction proved above, and its
  \(2-q\) further pad lands in \(H P_3\). Thus it equals
  \(H R_q\) with \(\deg R_q\le q+1\), using the same live support.
* \(H\perp BP_7\) is paid by the true \(Z_{11}\) membership
  and the size-eight+bush rank. Degree-13 scalar integration is
  true signed quadrature. In particular the earlier monomial
  propagation's \(B^2\) and \(qB^2\) tests are exactly the
  same polynomial and degree budgets here.

These are the earlier local scalar and three marked equations
on all physical rows, with no assumed \(D_6\) cofactor and
no presupposed \(BP_3\subset Z_7\). Its fifth-proper contradiction
is an independent exit from these weaker intermediate dimensions.

## Replay

    python3 -B replay.py
    sha256sum -c SHA256SUMS

The quotient replay uses the literal old generic-eight.json.
Its SHA256 is
4c61042b0ce754f9ebb648b7474e739f6fa1a3bd33aafaf79f9e6f4d208692a4.
The quadratic size-five input packet is SHA256
5a5da3df02a3e6006e6cfe8fd8b47d710a715fdd39db8730d3cbbcb020ef60b6.
For the alternative comparison, the exact predecessor fifth-proper
packet is SHA256
a3582aed78d6b3f8f3270f5f89b259fb6a691dc1de23126614cc82c96d25fa03.
The real interval sign and dimension arguments are above;
the finite replay checks the original old profile and amplitude data.
