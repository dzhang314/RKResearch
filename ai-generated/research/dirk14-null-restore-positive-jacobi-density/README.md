# Positive Jacobi density and the exact zero-cofactor barrier

These are exact scalar reconstructions for the
[eight-old null-restore fold](../dirk14-eight-old-null-restore/README.md).
They do not imply that any contact-first search has a common
real ninth. The zero-cofactor statement is independent of
the chronological head.

## A positive scalar moment problem before selecting the old sites

Fix \(n\in\{5,6,7\}\) distinct true proper contacts \(Y_i\)
with nonzero pooled heights \(h_i\). Let \(X_i=\eta Y_i\)
for \(\eta\ne0\), \(E_Y=\prod(Y-Y_i)\),
\(E=\prod(X-X_i)\). In the reflected coordinate write the
entire degree-thirteen numerical hull as
\[
 \Omega=X(X-1)E T,\qquad T\hbox{ monic of degree }11-n.
\]
The remaining roots of \(T\) include both nonendpoint old
shape sites \(X_b=1-s,\ X_*=1-as\). Other roots are
unassigned proper late sites. Until selected, all of
these roots must be checked real and simple with all
physical distinctness and mass guards. The repeat's two
physical shares are distinct chronological rows but one
numerical label here.

Put \(U=\eta^{n-2}\gamma\) for the constant proper
cofactor numerator, and
\[
 \mathcal M(p)=\sum_i\frac{Y_i p(X_i)}{h_i E_Y'(Y_i)}.
\]
The \(n\) prescribed true cofactor integrals
\(\int\Omega/(X-X_i)=X_i U/h_i\) and \(\int\Omega=0\)
are equivalent to
\[
 \langle T,p\rangle=-\gamma\mathcal M(p),\qquad p\in P_n,
 \qquad \langle f,g\rangle=\int_0^1 X(1-X)f(X)g(X)\,dX .
\]
Indeed test with \(E/(X-X_i)\) and \(E\), using
\(E'(X_i)=\eta^{n-1}E_Y'(Y_i)\). These give a basis of
\(P_n\). The two endpoints and ordinary cardinal rule
then give exact quadrature through degree thirteen,
provided all numerical labels are distinct. No
signed Gram inverse is required for this formulation.

Let \(G_j\) be the monic orthogonal polynomials for this
positive weight and \(R_n=\sum_{j=0}^n \mathcal M(G_j)
G_j/\langle G_j,G_j\rangle\). Positivity gives exact
choices:
- At five contacts, \(T=G_6-\gamma R_5\).
- At six, \(\mathcal M(G_6)=0\), \(T=-\gamma R_6\) and
  \(\gamma=-1/[X^5]R_6\) with live degree-five coefficient.
- At seven, \(\mathcal M(G_5)=\mathcal M(G_6)=\mathcal M(G_7)=0\),
  \(T=-\gamma R_7\), \(\gamma=-1/[X^4]R_7\) with live
  degree-four coefficient.

Thus for seven actual contacts including a prescribed
regular ninth, the *three* positive-weight Jacobi tests
are independent of the old geometry. Afterward choose
two of the four remaining real roots as \(X_*,X_b\),
put \(s=1-X_b,\ a=(1-X_*)/s\), and impose the one
old orientation and all literal old/late guards.
This removes the signed Gram issue and retains exactly
the seven contact amplitudes, not their approximations.

## Why a raw amplitude sign flip can be spurious

At five contacts \(\gamma=0\) forces \(T=G_6\), and
conversely \(T=G_6,\gamma=0\) pays those unguarded
scalar equations. This makes the two old sites two
of the six interior roots of \(G_6\), and the four
quarter-density roots its other four roots. The
orthogonal polynomial has six simple interior roots:
otherwise the product of the fewer than six
sign-changing factors would give a lower-degree test
of strictly one sign under the positive weight.
At every prescribed early proper site the cofactor
integral and hence its scalar mass vanish when \(\gamma=0\).
It is therefore excluded from the live constant-cofactor
chart even if other lower equations have limits there.

For the old Jacobi \(J_6\) of weight \(X^2\) used in the
[old orientation](../dirk14-null-restore-projected-budget/README.md),
the exact monic identity is
\[
 \int_X^1 J_6(t)\,dt=\frac{1-X}{7}G_6(X).
\]
The old-clock primitive feet are therefore
\(I_1(s)=G_6(X_b)/7,\ I_a(s)=aG_6(X_*)/7\).
There are fifteen ordered distinct interior pairs
\(0<X_*<X_b<1\) from \(G_6\); each pays the *unguarded*
old orientation with **both** feet zero, not the live
old foot required in the actual fold. At a valid
nonzero cofactor and nonzero old feet, the old orientation
can instead be imposed directly in the \(G_6\) values
\(\lambda_a G_6(X_b)-a\lambda_1G_6(X_*)=0\).
In the five-contact Riesz formulation its same live
equation becomes
\(\lambda_a R_5(X_b)-a\lambda_1R_5(X_*)=0\) after
\(T(X_b)=T(X_*)=0\); here \(\gamma=G_6(X_b)/R_5(X_b)\)
and the denominator must be live. A numerical change of
sign across a zero-cofactor pair cannot certify a regular
ninth. No statement about complete tableaux outside
these heads follows.

    PYTHONDONTWRITEBYTECODE=1 python replay.py | diff - replay.txt
    sha256sum -c SHA256SUMS
