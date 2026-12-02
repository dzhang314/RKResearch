# One-cubic off-mesh F9 splice with a live fourth origin cannot have order twelve

This closes the precise active-fourth-origin one-cubic
chart used by the
[rational order-eleven control](../erk12-f9-offmesh-half-terminal-eleven).
The proof works with signed/exterior scalar labels and
arbitrary regular taps subject to these explicit hypotheses.
It does not cover a moved origin, additional genuine cubic
mode, or unrestricted real width 20.

Use the literal off-mesh F9 topology and guards of the
[full-fifth-rank result](../erk12-f9-offmesh-half-terminal-full-fifth-veto).
In particular there is a complete old origin/Euler pool before
the nine regulars, the nonzero old Euler is the scale \(Y=1\),
and the only later actual scalar receivers are the true
terminal contact pair. In this chart the first four regular
clocks are \(s,t,r,0\), with \(s,t,r\) distinct and nonzero.
The remaining regular labels, including fifth \(y\) and sixth
\(v\), are distinct and nonzero. Work in normalized clock
\(Y=T/b\) with \(b\ne0\), so \(L\mathbf1=Y\). Use the actual
cardinal numerators \(\gamma_i\) of the off-mesh result,
with their arbitrary shared nonzero normalization.

Assume the following **original** low readings on regular
receivers:
\[
 d=LY-Y^2/2=0,\quad f=Ld,\quad
 e=LY^2-Y^3/3=\eta f,\qquad f(0)\ne0
\tag{1}
\]
at the fourth regular origin. On the true old Euler
\(d=-1/2\), \(f=0\), \(e=-1/3\). The older origin has zero
nonconstant profiles and the signed mates are identical
before folding. The \(\eta\) in (1) is one constant
for all regulars. The first regular forces \(\eta=4s/3-2\).
Write \(S_j\) for the genuine regular polynomial parts
of actual nominal-zero reverse profiles through length
\(j\), multiplied by \(\gamma\). The old Euler values
can be removed using the real pure-old input \(d\),
without changing these polynomial parts.

We will show that rank at most two in \(S_4\) is impossible
already at the third row. At rank three, if \(S_5\) is not
full, the only two possible polynomial spaces yield a
fifth/sixth actual row conflict. The full \(S_5\) case is
the independent known midpoint collision.

## Actual quartic rank at least three

If an order-12 method existed, the linked true-tree proof
would give \(S_4\subset P_3\), \(S_5\subset P_4\), where
\(P_j\) denotes polynomials of degree at most \(j\).
By actual words and clock marking, the following four are
in \(S_4\):
\[
 F=\gamma f,\quad YF,\quad
 G=\gamma(LY^3-Y^4/4),\quad H=\gamma Lf .
\tag{2}
\]
Equation (1) and the physical first two nonzero regular rows
give
\[
 f_s=-s^2/4,\qquad f_t=-t^2(3s-2t)/(4s),\qquad
 L_{t,s}=t^2(t-s)/s^2.
\tag{3}
\]
Indeed the only nonzero older clock at the first row is
the old Euler. Its actual total tap at each regular is
\(-2f\). The actual \(Y,Y^2\) equations on the second
then give (3). In particular \(F\ne0\), and \(F,YF\)
are independent. At rank two both \(G,H\) must be
affine multiples of \(F\).

Set \(w=t/s\), \(z=r/s\). If \(w=3/2\), then \(F(t)=0\)
but \(H(t)=\gamma_t L_{t,s}f_s\ne0\), contradiction.
Otherwise take the affine \(G/F\) from the first two
genuine rows, and \(H/F=h(Y-s)\), with
\(h=s/(3s-2t)\). At the third row put \(u=f_r\); its
two original nonzero scalar taps solve
\[
 p\,s+q\,t=r^2/2+2u,\qquad
 p\,s^2+q\,t^2=r^3/3+(\eta+2)u .
\]
Set \(D=3z-2w^2+w\) and \(E=(2w-1)z-3w\).
The genuine residual \(H(r)/\gamma_r-h(r-s)u\) is
\[
             \frac{s}{12(2w-3)}
                  \bigl(4uD+z^2s^2(2w-3)E\bigr).
\tag{4}
\]
For \(D\ne0\), solve (4). Substituting in the original
third \(G\) equation gives residual
\[
                 -\frac{3z^2s^4(z-1)(z-w)^2}{4D},
\tag{5}
\]
which is nonzero by original distinctness. If \(D=0\),
(4) gives \(E=0\); then \(w\ne0\) and
\(z=w(2w-1)/3\) imply \((2w-1)^2=9\). The choices
\((w,z)=(2,2),(-1,1)\) both collide. These computations
do not use the fourth or any high receiver.

## True rank-three alternatives

Full \(S_5=P_4\) is already impossible by the linked
actual-tree/Fubini theorem with genuine pure-old direction
\(d\). Otherwise the dimension is at most four. Since
\(S_4+Y S_4\subset S_5\), rank four in \(S_4\) is
impossible, so rank is three. The leading degrees of
a basis of a polynomial space are obtained by column
elimination. If a three-dimensional space \(W\subset P_3\)
has \(\dim(W+YW)\le4\), its three distinct leading
degrees and their three successors must have union of
size exactly four. Hence they are \(m,m+1,m+2\).
The degree-\(\le m+2\) part of \(W+YW\) is \(W\)
itself. Starting from its least-degree nonzero polynomial
\(Q\), this implies \(YQ,Y^2Q\in W\). Therefore
\[
            S_4=Q P_2,\qquad S_5=Q P_3,\qquad
            Q\in\{1,\ \mu-Y\}
\tag{6}
\]
after rescaling. In both cases \(F=Q f_1\) with
\(f_1\in P_1\), because both \(F,YF\in S_4\).

## Original fifth/sixth compatible-moment identities

First suppose \(Q(Y_i)\ne0\) at every one of the first
five regular labels. This includes \(Q=1\). Define \(E_n\)
to be the actual first-\(n\) regular nodal and set
\[
 C_j^{(n)}=\sum_{i\le n}
       \frac{\gamma_iY_i^{j+1}}{Q(Y_i)E_n'(Y_i)},\qquad
 M_j^{(n)}=\sum_{i\le n}\frac{\gamma_iY_i^{j+1}}{E_n'(Y_i)}.
\]
The row combination with coefficients
\(\gamma_i/(Q(Y_i)E_n'(Y_i))\) sends \(Y^j\) to
\(C_j^{(n)}/(j+1)\) for \(j=1,\ldots,n-1\)
and kills actual positive-length nominal-zero
through-\((n-1)\) inputs, for \(n=4,5\). For \(Q=1\),
this is ordinary leading interpolation of the actual
output discrepancies in \(P_{n-2}\); for \(Q=\mu-Y\),
it is evaluation of their degree-\(\le n-1\) discrepancy
at the common root after multiplication by the common
divisor \(1/E_n(\mu)\). Thus these are consequences of
original word equations, not formal polynomial donors.

By strictness, at \(n=5\) its support is the first four
regulars and old history. The effective old Euler is killed
by \(d\). The three real reciprocal probes
\(Q P_2/\gamma\) on the four earlier distinct nodes are
killed, so the actual covector is a multiple of their
one-dimensional leading annihilator there. The still earlier
old origin is irrelevant for these nonconstant tests.
Write \(B_j=C_j^{(5)}\). The four actual pure reads give
\[
 B_j=(j+1)\lambda C_{j-1}^{(4)}
     =(j+1)\lambda(B_j-yB_{j-1}),\qquad 1\le j\le4 .
\tag{7}
\]
The second equality is exact nodal removal of the fifth
label \(y\).

For the first six rows use the **ordinary leading**
combination \(\sum_{i\le6}\gamma_i L_i/E_6'(Y_i)\),
not evaluation at \(\mu\). True length-five discrepancies
have degree at most four, and this combination kills them.
On the first five regular donors it kills \(Q P_2/\gamma\)
and has an affine numerator in that same leading action.
The effective old Euler again vanishes. Thus
\[
  M_j^{(6)}/(j+1)=\alpha B_{j-1}+\beta B_j,\qquad 1\le j\le4.
\tag{8}
\]
Its actual pure reads have that right-hand side because
the physical causal recipient at rank six sees only the
first five, and the reciprocal annihilator there has
dimension two. There is no assumed value at the sixth
donor. With \(Q(Y)=q_0+q_1Y\), nodal removal gives
\[
             M_{j+1}^{(6)}-v M_j^{(6)}
                =M_j^{(5)}=q_0 B_j+q_1 B_{j+1},
                      \qquad j=1,2,3.
\tag{9}
\]

## All ordinary shifted moments and their exceptional slopes

Exactly four of the first five labels are nonzero. Their
four weights in \(B_j\), after absorbing the first power,
are nonzero. Vandermonde therefore forbids
\(B_0,\ldots,B_3\) all zero or \(B_1,\ldots,B_4\) all zero.
In particular \(\lambda=0\) is impossible by (7).
Since \(y\ne0\), equation (7) rewrites (8) as
\(M_j^{(6)}=A(j+1)B_j\) with a single affine \(A\),
without dividing by \((j+1)\lambda-1\).
If \(B_1,B_2,B_3\) are live, (7)--(9) give
\[
  (n+1)\lambda y\,\{A(n+1)-q_1\}
    =((n+1)\lambda-1)\{vA(n)+q_0\},\qquad n=2,3,4.
\tag{10}
\]
This is a quadratic identity in \(n\). Since \(v\ne y\),
its top coefficient kills the slope of \(A\). Its constant
in \(n+1\) and its linear coefficient then give
\(vA+q_0=0\) and \(A=q_1\). Thus \(Q(v)=0\).

The only possible zero-moment slopes are
\(\lambda=1/N\), \(2\le N\le5\); otherwise one zero
propagates to all moments by (7). At a resonant slope,
\(B_0,\ldots,B_{N-2}=0\) and the remaining moments
are live. The cases \(N=2\) and \(N=3\) still give (10)
at all three arguments: for \(N=2\) the required
moments are live; for \(N=3\), at \(n=2\) equation (9)
directly gives \(A(3)=q_1\), the missing equation.
For \(N=5\) the four first moments vanish, already
excluded. For \(N=4\), exact transfer of (7) gives
\[
      C_0^{(4)}=C_1^{(4)}=0,\quad
      C_2^{(4)}=B_3\ne0,\quad C_3^{(4)}=4y B_3 .
\]
Because the fourth label is actually zero, the four-site
shifted moments reduce for \(j\ge0\) to the three-site
leading expressions
\(\sum_{i=1}^3(\gamma_i/Q(Y_i))Y_i^j/E_3'(Y_i)\).
Thus \(\gamma_i/Q(Y_i)=B_3\) on the first three, and
\(s+t+r=4y\). By (6) the true \(f_i=F(Y_i)/\gamma_i\)
on these three is affine. The actual \(n=4\) row combination
has only the first three regular donors after the true old
Euler is killed. Its \(Y\) test is zero and its \(f\) test
is zero. If the affine intercept of \(f\) were nonzero,
the sum of the three regular covector coefficients would be
zero. Then its \(Y^3\) read divided by its nonzero \(Y^2\)
read would be \(s+t+r=4y\) by leading interpolation on three
sites. But its true \(C_3^{(4)}/4,C_2^{(4)}/3\) give
\(3y\), impossible. Hence the intercept is zero, so
\(F(0)=0\). This contradicts the actual live fourth origin.

We have proved \(Q(v)=0\) in every surviving case with all
first-five denominators live. For \(Q=1\) this is immediately
impossible. For \(Q=\mu-Y\) it means the **actual sixth**
is honest through five, with \(v=\mu\ne0\). Its real row
kills the pure-old \(d\) and \(Q P_2/\gamma\) on the first
five, hence has the same affine-numerator form as (8).
Its nominal pure reads give a single affine \(\bar A\)
with \(\mu^{j+1}=\bar A(j+1)B_j\), \(j=1,\ldots,4\).
If any of these four \(B_j\) is zero this is impossible.
Otherwise the successive ratios in (7) yield the exact
quadratic identity
\[
       \mu\bar A(n)((n+1)\lambda-1)
        =\bar A(n+1)(n+1)\lambda y,\qquad n=2,3,4.
\]
Its top coefficient kills the slope because \(\mu\ne y\);
its constant in \(n+1\) kills the resulting constant
because \(\mu\ne0\). This contradicts the nonzero actual
pure reads and eliminates the noncollision branch.

## All early common-root contacts

It remains to handle \(Q=\mu-Y\) at an actual one of the
first five labels. If \(\mu=s\) or \(\mu=0\) at fourth,
the corresponding \(f\) is live. If \(\mu=t\), the second
real row with \(f_t=0\) has no older Euler tap, so actual
\(Y,Y^2\) require \(s=2t/3\). Its genuine fourth residual
\(LY^3-t^4/4=-t^4/36\ne0\). If \(\mu=r\), that third
actual row has no old Euler tap and only \(s,t\) for
its nonconstant reads. Its required pure \(Y,Y^2,Y^3\)
and \(f\) give
\[
  r^2/4-(s+t)r/3+st/2=0,\qquad
  r(s-2t)+3st=0 .
\]
The second comes from (3) and the true two-tap solve;
if \(s-2t=0\) it is impossible. Substitution in the
first gives, at \(w=t/s\ne0\), the factor
\(-9w(w-2)/(2w-1)^2=0\) after multiplying by \(12/s^2\).
Thus \(t=r=2s\), a forbidden collision.

Finally let \(\mu=y\) be the actual fifth label. It is
honest through five. Its own row kills \(d\) and the three
actual \(Q P_2/\gamma\) probes, so on the first four it
has the one leading direction. Its pure \(Y^j\) payments
give \(C_j^{(4)}=\kappa y^{j+2}/(j+2)\) for \(j=0,\ldots,3\)
with \(\kappa\ne0\). The ordinary first-six leading
combination still kills the same actual probes. Its support
is now that one leading direction on the first four plus
the actual fifth column, dark to \(Q P_2/\gamma\).
Consequently its pure reads are
\(M_j^{(6)}=y^j\{A+(j+1)B\}\) for \(j=1,\ldots,4\).
Exact nodal removal of the sixth gives
\[
 M_{j+1}^{(6)}-v M_j^{(6)}
        =-\kappa y^{j+2}/(j+2)
          +(\gamma_5/E_4(y))y^{j+1},\qquad j=1,2,3.
\]
After division by \(y^j\), the left is affine in \(j\).
Multiplication by \(j+2\) makes an identity of degree at
most two at three points. Evaluating at \(j=-2\) forces
\(\kappa y^2=0\), impossible. This accounts for every early
common-root placement.

The contradiction in every case uses actual row equations
through five plus the independently derived full-rank
higher endpoint test. Neither a sign of any scalar weight
nor a numerical root is invoked.

## Replay

The symbolic check uses Python 3 and SymPy. It independently
recomputes the original third-row residuals, exceptional
pivot, honest third and both quadratic comparisons. The
Vandermonde and chronological arguments are given above.

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log
