# The finite scalar bank at a matched DIRK contact

**Written and independently audited; not Lean-certified.** This
separates the finite scalar test from its application to
[numerical width-twenty pivots](DIRK14-NO-PROPER-FIVE-FIVE-CONTACT.md).
A proper anchored match consists of a forward grade-\(j\) column
starting at a zero-diagonal site and a reflected grade-\(k\) column
ending there, with nonzero corner product \(S\). Their models
\(Q(x),H(y)\) vanish at their own origins. Put \(\mu=x_r\ne0,1\),
\(L=p-1-j-k\) for word order \(p\), and \(Jf(x)=\int_0^x f(u)\,du\).
In the scalar calculations the paid integers are units. The final
witness is over the reals and is not a numerical tableau.

## A reusable finite bank

For the moment function \(M(z)=\int_0^1 x^z H(1-x)\,dx\),
write \(Q=\sum_{i\in I}q_i x^i\). At each advance length
\(0\le n\le L\), put \(U_i=q_i M(i+n)\). The complete fixed-shift
test is
\[
  \sum_i U_i=\mu^n S,\qquad
  \sum_i\frac{U_i}{i+r}=0\quad(1\le r\le n).
\]
Indeed a word with primitive positions \(E\subseteq\{1,\ldots,n\}\)
gives denominator \(\prod_{r\in E}(i+r)\). After clearing
all \(n\) factors, the single-primitive rows span the degree
at-most-\(n-1\) polynomial numerators: evaluate them at
\(-1,\ldots,-n\) to see independence. Every nonempty primitive
word is therefore already covered. An opposite operation can be
moved across the pairing, replacing the clock by \(1-x\) and
the reflected primitive by \(J\). Expansion in \(1-x\) shows
that forward tests imply all mixed tests of the paid total
advance length. In particular if \(|I|\le L\), the top
primitive rows separate all the \(U_i\), contradicting
\(\mu^L S\ne0\). The mirror holds for \(H\).

For \(a,b\ge0\), \(a+b\le L\), let \(\mathcal V_a(Q)\) be the
span of scalar descendants through \(a\) advances, and define
\(\mathcal V_b(H)\) similarly. Their mutual pairing has rank
exactly one: every primitive-marked row or column pairs zero,
and the pure clock matrix is the geometric outer product
\(S\mu^u(1-\mu)^v\). This assertion is about the induced
pairing, not dimensions of either descendant span.

In particular, with \(L\ge3\), the two opposite descendants
\(JH,(y-(1-\mu))H\) are independent and both annihilate
\[
 \mathcal V_2(Q)=
       \operatorname{span}\{Q,xQ,JQ,x^2Q,J(xQ),J^2Q\}.
\]
When the exponents of \(Q\) number at least three, the last
three models are independent by the primitive Vandermonde,
and \(Q,xQ\) have two smaller distinct least exponents.
Thus \(\dim\mathcal V_2(Q)\ge5\). For \(d=\deg Q\), compare
the full pairing \(x\mathcal P_{d+1}\) against \(y\mathcal P_k\).
Its kernel has dimension \(\max(0,d+1-k)\), by the
[weighted Gram matrix](DIRK-EVEN-TIGHT-BORDERS.md#why-the-weighted-moment-matrices-are-invertible)
for \(x(1-x)\,dx\). The restricted rank is at most \(k-1\)
because of the two opposite descendants. If dimension
equality uses the whole ambient kernel, its Jacobi kernel
polynomials belong to \(\mathcal V_2(Q)\).

## A recurrence whenever the two-step span has dimension five

Let \(c,d\) be the least and greatest exponent of \(Q\).
If \(\dim\mathcal V_2(Q)=5\), the unique relation is
\[
 JQ-\frac{xQ}{c+1}=A x^2Q+B J(xQ)+C J^2Q .
\]
Its corner read gives \(A=-1/((c+1)\mu)\).
Comparing degree \(i+2\) coefficients and using \(q_{d+1}=0\)
shows that a single shape parameter \(t\) satisfies
\[
 \boxed{\quad
 q_{i+1}=\frac{(i-d)(i+t)}{\mu(i-c+1)(i+1)}\,q_i,
 \qquad c\le i<d .
 \quad}
\]
In detail, multiply the relation at degree \(i+2\)
by \((c+1)(i+1)(i+2)\). The quadratic on \(q_i\) has
leading coefficient \(-1/\mu\) and root \(i=d\);
moving the sign from \(c-i-1\) gives the displayed equation.
Any internal zero would propagate to \(q_d\), so the support
has no gaps.

For a \((5,6)\) contact with budget three (word order fifteen),
use the degree-five side as \(Q\). The opposite space \(y\mathcal P_6\)
has dimension seven, so the rank cap is five and the ambient
pairing has no kernel. Consequently \(\dim\mathcal V_2(Q)=5\),
and the recurrence applies with
\[
                   (c,d)\in\{(1,4),(1,5),(2,5)\}.
\]
The degree-six side has descendant dimension at most six;
if it attains six, it contains both ambient Jacobi kernel
directions. The degree-five side does not automatically contain
a Jacobi kernel polynomial, unlike the \((5,5)\) case.

## When the top Jacobi model is in the five-dimensional span

Suppose \(d\ge4,\ (d+5)!\ne0,\ \dim\mathcal V_2(Q)=5\),
and the normalized Jacobi model \(K=xD_{d+1}\) both belongs to
\(\mathcal V_2(Q)\) and pairs to zero with \(H\). Then no proper
contact is possible. These are sufficient hypotheses, not
consequences for every matched grade. The Jacobi coefficient
formula used below defines \(K\) by \(K_1=1\) and
\[
 K_{i+1}=\frac{(i-d-2)(i+d+3)}{i(i+1)}K_i .
\]
Only denominators that are units are used; for an actual
proper match with three paid shifts, \(p\ge d+8\) since
the opposite model must also use at least four exponents.

Jacobi containment forces \(c=1\); normalize \(q_1=1\).
Set \(r_i=\mu^{i-1}q_i,\ f(i)=(i-d)(i+t)\), and scale the
variable \(x=\mu z\), dividing both \(K,Q\) by \(\mu\).
In the basis \(Q_s,zQ_s,z^2Q_s,J(zQ_s),J^2Q_s\) of the
scaled span, the first two coefficients of \(K_s\) are
\(1,\beta=K_2\mu-r_2\), where \(K_i=[x^i]K\).
The \(z^2Q_s\) coefficient is \(-1-\beta\): pull the basis
back to \(x\), pair with \(H\), and use the zero Jacobi and
primitive reads and the geometric clock reads.
Thus for \(i=1,\ldots,d\)
\[
 E_i=\frac{(i+1)(i+2)}{r_i}
    (K_{i+2}\mu^{i+1}-r_{i+2}-\beta r_{i+1})
\]
is a quadratic in \(i\) with leading coefficient \(-1-\beta\).

Using the displayed Jacobi coefficient formula, put
\(U_i=\mu^{i-1}(d+6)_{i-1}/(1+t)_{i-1}\) (rising factorials).
The exact expression for \(E_i\) is
\[
 \frac{d(d+1)(d+4)(d+5)\mu^2 U_i}{i(i+1)}
 -\frac{f(i)f(i+1)}{i(i+1)}
 -\frac{\beta(i+2)f(i)}{i}.
\]
In the last two terms the polynomial part has leading coefficient
\(-1-\beta\). Their simple remainders at \(0,-1\) are
\(-d(d+1)(d+4)\mu t/i+d(d+1)t(t-1)/(i+1)\):
use \(r_2=-(d-1)(t+1)/2\) and \(K_2=-(d+1)(d+4)/2\).
The residual values must consequently be affine. Equivalently a
cubic
\[
 P(i)=i(i+1)(A_0+A_1 i)+(d+4)\mu t(i+1)-t(t-1)i
\]
satisfies \(P(i)=(d+4)(d+5)\mu^2 U_i\) for \(i=1,\ldots,d\).
The resulting recurrence
\[
           (i+t)P(i+1)=\mu(i+d+5)P(i)
\]
holds at \(1,\ldots,d-1\), and at \(0,-1\) by the displayed
values of \(P(1),P(0),P(-1)\). There are at least five roots
of the degree-at-most-four discrepancy. Hence it is an identity,
whose leading terms imply \(\mu=1\) since \(P(1)\ne0\).

For example the ambient-kernel argument supplies these hypotheses
whenever \(d=5\) and the opposite declared grade is at most five:
the descendant dimension is exactly five and it contains the
whole Jacobi kernel. If \(d=4\) in that same situation, the
ambient rank count alone contradicts the minimum dimension five.

## Exact real limit: the full-degree (5,6) scalar bank

Take \(\beta=13/2\) and \(Q(x)=\mu zR_4(z)\), \(z=x/\mu\), where
\(R_4\) is orthogonal through degree three for \(z(1-z)^\beta\,dz\)
on \([0,1]\). For \(a>0\) put
\[
 \Lambda_a(A)=B(2,a)^{-1}\int_0^1(1-z)^{a-1}A(\mu z)\,dz .
\]
Here \(B\) is the beta integral. On \(Q\), \(\Lambda_\beta\) gives
a nonzero unmarked read and geometric clock reads: multiplication
by \(z^n-1\) adds the factor \(1-z\), leaving an orthogonality test
through degree \(n-1\). The unmarked read is nonzero because
\(R_4(1)\Lambda_\beta(Q)=\Lambda_\beta(QR_4(x/\mu))\) by
orthogonality, and the right side is a positive square integral.
Every primitive word through three advances pairs to zero:
reverse integration increases the exponent of \(1-z\), so after
factoring the orthogonality weight the multiplier has degree
at most two. Likewise \(\Lambda_{\beta+1}\) kills every paid
descendant, including clocks (multiplier degree at most three).

To realize these reads by an anchored \(H\) of degree at most six,
choose \(\Lambda_\beta+\lambda\Lambda_{\beta+1}\) to kill the two
Gram kernel models \(K_6,K_7\) in \(x\mathcal P_7\), where
\(K_n=xD_n\) and \(D_n\) is the degree-\(n\) polynomial for
\(x(1-x)\,dx\) normalized at zero. Set
\[
 F_n^{(a)}(x)=\sum_{l=0}^n(-1)^l\binom nl
                  \frac{(n+3)_l}{(a+2)_l}x^l .
\]
The beta moments give \(\Lambda_a(K_n)=\mu F_n^{(a)}(\mu)\).
Let \(f=F_6^{(\beta+1)}\), \(g=F_7^{(\beta+1)}\). Termwise,
\(F_n^{(\beta)}=F_n^{(\beta+1)}+x(F_n^{(\beta+1)})'/(\beta+2)\).
Thus the required two-by-two determinant vanishes exactly at
an interior zero of \(W=fg'-gf'\).

At zero \(W(0)=-16/(\beta+3)<0\). At one the finite beta
identity gives
\[
 F_n^{(\beta+1)}(1)=(\beta-n)_n/(\beta+3)_n,\qquad
 (F_n^{(\beta+1)})'(1)/F_n^{(\beta+1)}(1)=-n(n+3)/(\beta-1).
\]
The terminating sum is the beta integral of \((1-z)^n\)
where the beta parameters are positive, then a rational identity
by clearing denominators. Since \(f(1)>0\) and \(g(1)<0\),
\(W(1)=-16f(1)g(1)/(\beta-1)>0\). Choose an interior root \(\mu\).
The monic residues of \(f,g\) at 37 are
\[
 x^6+7x^5+11x^4-5x^3-15x^2+10x+14,\qquad
 x^7-x^6+14x^5-4x^4+x^3+17x^2+3x-16.
\]
The denominators and leading coefficients are units there.
Their Euclidean degrees are \(7,6,5,4,3,2,1,0\); hence they
do not share a root. The homogeneous functional is therefore
nonzero on at least one kernel element, and a common scalar
\(\lambda\) kills both. The moment pairing on the Gram quotient
gives the desired \(H\). If it had degree at most five, these
same reads would violate the proper \((5,5)\) scalar obstruction,
so it has degree six.

Thus the entire proper \((5,6)\) scalar bank at order fifteen
has a witness with actual degrees five and six. Declaring both
grades six also gives a \((6,6)\) scalar witness at order
sixteen, still with degrees five and six, not two sextics.
No tableau, numerical pivot, or stage-count conclusion is
asserted by either witness.

## An exact full-degree scalar (6,6) witness at word order sixteen

**Scope.** This is an algebraic real example for the scalar contact
moment bank with three paid advances. It is not a DIRK tableau
or a pair of numerical stage columns. The preceding full-degree \((5,6)\) witness uses the corresponding two-kernel-mode construction.

Put \(\beta=13/2\), \(Q(x)=\mu zR_5(z)\), \(z=x/\mu\), where \(R_5\)
is the degree-five polynomial orthogonal through degree four for
\(z(1-z)^\beta dz\). Define
\[
 \Lambda_a(A)=B(2,a)^{-1}\int_0^1(1-z)^{a-1}A(\mu z)\,dz .
\]
The same direct adjoint integration as in the two-mode witness gives
a nonzero geometric contact read for \(\Lambda_\beta\), with all
primitive words through three advances zero.
Both \(\Lambda_{\beta+1}\) and \(\Lambda_{\beta+2}\) kill every
descendant through three advances: after adjoint integration their
densities are \((1-z)^\beta\) times polynomials of degree at most
three or four, respectively.

The Gram kernel on anchored polynomials of degree at most nine
against an anchored opposite sextic is spanned by \(K_6,K_7,K_8\),
where \(K_n=xD_n\) and \(D_n\) is the degree-\(n\) polynomial for
\(x(1-x)\,dx\) normalized at zero. As before
\[
 \Lambda_a(K_n)=\mu F_n^{(a)}(\mu),\qquad
 F_n^{(a)}(x)=\sum_{j=0}^n(-1)^j\binom nj
                    \frac{(n+3)_j}{(a+2)_j} x^j .
\]
Set \(f_n=F_n^{(\beta+2)}\) and
\(W_{abc}=\det[(f_n,f'_n,f''_n)]_{n=a,b,c}\).
Termwise contiguous identities
\(F_n^{(a)}=F_n^{(a+1)}+x(F_n^{(a+1)})'/(a+2)\)
show that the determinant for the three functionals on
\(K_6,K_7,K_8\) is a nonzero factor times \(W_{678}(\mu)\)
for interior \(\mu\).
At 0 the three columns are polynomials in the increasing numbers
\(d_n=n(n+3)\), with leading coefficients
\(1,-1/(\beta+4),1/((\beta+4)(\beta+5))\), so \(W_{678}(0)<0\).
At 1 the same leading signs hold after dividing row \(n\) by
\[
 f_n(1)=\frac{(\beta+1-n)_n}{(\beta+4)_n},
\]
since the first two derivative ratios are
\(-d_n/\beta,\ d_n(d_n-4)/(\beta(\beta-1))\).
The signs of \(f_6(1),f_7(1),f_8(1)\) are \(+,+,-\), so
\(W_{678}(1)>0\). Exact values are \(-8704/1127\) and
\(113152/1044249809644085625\). Take an interior root \(\mu\).

The two homogeneous columns are independent at any interior
point. Otherwise the vector \((f_6,f_7,f_8)\) and its derivative
would be proportional (the vector itself is nonzero).
Use the exact three-term identity
\[
 xf_7=-175 f_8/306+161 f_7/288+7 f_6/544 .
\]
The vector is nonzero because \(f_6,f_7\) are coprime
(their degrees 6 and 7 are preserved modulo 37, where their
gcd is 1). Differentiating this identity under
proportionality gives \(f_7=f'_7=0\). This is impossible at an
interior point of the regular equation
\[
 x(1-x)f_7''+(\beta+4-4x)f_7'+70 f_7=0 .
\]
The differential equation follows coefficientwise, and a
double root there would force every derivative to vanish.
Thus \(\Lambda_\beta+\lambda_1\Lambda_{\beta+1}
+\lambda_2\Lambda_{\beta+2}\) can kill the three Jacobi modes,
with coefficient one on \(\Lambda_\beta\); it has an anchored
opposite representative \(H\) of degree at most six.

If \(H\) had degree at most five, the combined functional
would also kill \(K_5\), forcing \(W_{567}(\mu)=0\).
But \(W_{678},W_{567}\) have degrees 18 and 15 preserved
modulo 37 and are coprime there. Their Euclidean degrees
are \(18,15,14,\ldots,0\). Hence \(H\) has degree exactly six.
The paid scalar reads are geometric clocks and zero primitive
reads by construction.

For replay, \(f_n=\sum_{j=0}^n(-1)^j\binom nj(n+3)_j/
(\tfrac{21}{2})_j\,x^j\). Symbolic multiplication verifies
the given three-term identity; compute the two Wronskians
modulo 37 and use Euclid. This check only certifies a real
polynomial witness, not an order assertion in positive
characteristic.
