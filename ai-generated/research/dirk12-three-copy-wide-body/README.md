# General paid-offset body completion and a fixed-pilot exclusion

This is a scoped exclusion of a larger three-copy DIRK12
construction family over \(S=\mathbb Z[1/12!]\), not a global
stage lower bound. Keep the old ten-row forward bank, its three
actual copies at \(1/3,1/2,2/3\), twelve distinct scalar sites,
and the five low and two top reverse conditions of the
[fixed-body proof](../dirk12-fixed-seven-three-copy-exclusion/README.md).
The seven reverse body knots and their offset vector
\(\boldsymbol\Delta\) are paid. Body gaps and proper head gaps
are allowed to be unpaid. The proof below closes all cases in
which at least two of the four noncopy body clocks lie in
\[
\left\{
1/18,\ 1/6,\ 1/4,\ 5/6,\ -2/3,\ 2/7,\ 2,\ 2/5,\ 4/9,\
1/12,\ 3/4,\ 2/11,\ 5/11,\ 3/10,\ 1/5,\ 4/5
\right\}.
\]
There is no bound on the heights of the other two body clocks
or of the three proper heads. Body/copy sets not using two of
these pilots, or an unpaid bare offset masked by other variables,
are outside the claim.

## Complete body extension for each fixed pilot pair

Write \(I(F)=\int_0^1F(X)\,dX\) and \(Y=1-X\).
Fix two pilots and the three copy knots \(C_{\rm fixed}\).
Put \(P=X\prod_{c\in C_{\rm fixed}}(X-c)\), and set
\[
m_j=-I(X^jPY^3)/6,\qquad j=0,1,2 .
\]
The paid offset moments through degree eight force the two
remaining body clocks \(d,m\), with effective scores
\(u_d=\Delta_dP(d)\), \(u_m=\Delta_mP(m)\), to give these
three moments. In particular
\[
H=m_0m_2-m_1^2
  =u_du_m(d-m)^2,\qquad
m=\frac{d\,m_1-m_2}{d\,m_0-m_1}\quad(H\ne0).
\]
The denominator cannot vanish when \(H\ne0\), by the two-site
nodal equation. All factors in the determinant identity are
elements of \(S\), even without unit base gaps. Consequently the
product of the unpaid parts of the six primitive gap forms
from \(d\) to the roots of \(P\) divides the unpaid part of \(H\).
In reduced \(d=n/e\), these forms and \(e\) are seven nonzero
linear forms in \(n,e\). The gcd of two values divides their
pair determinant. For each of the five paid primes at most one
form exceeds its maximum paid pair-determinant valuation.
Thus at least two divide their known bounds, and enumerating
signed divisors for every eligible pair exhausts all \(d\).
Calculate \(m\) by the displayed fraction and check the
literal offset vector, keeping actual nonzero offsets.

One of the 120 pilot pairs has \(H=0\), namely \(5/6,2/11\).
In that case \(m_0=1/181440\ne0\). Exactly one of the two new
effective scores would have to be zero while the other, live
score forces the active sixth clock to be \(m_1/m_0=2/33\).
The unique six-active-site offset vector has unpaid denominator
parts \(493,43,29,731\) on \(2/33,2/11,1/2,5/6\), respectively;
no location for the zero-score knot can repair them.
This is not an exclusion of all possible six-active offset meshes.

## Proper heads without unit terminal-to-body gaps

The remaining meshes have seven nonzero offsets. In each of
their six first-two charts, the literal mixed gate from the
earlier proof gives \(t_1+t_2+t_3=L\), \(t_i=1/(1-h_i)\).
Use \(B=(X-1)X\prod_{c\in C}(X-c)\) and
\((U,V,0)=(I(B),I(BY),I(BY^2))\), all exact, with \(V\ne0\).
Its two-by-two weighted moment determinant is \(-V^2\);
the effective head terms have the pair determinant expansion
in the [previous variable-body proof](../dirk12-three-copy-variable-body/README.md).
At an unpaid prime \(p\) write \(v=\nu_p(V)\).
The same expansion bounds any pole of \(t_i\) by
\(\max(2v,-\nu_p(L),0)\): two \(1-h_i\) with valuation
above \(2v\) would make every term in the determinant too
divisible, and one strict largest pole survives in their sum.

For \(c\ne1\) in the base put \(t_c=1/(1-c)\) and
\(\gamma_c=\nu_p(1-c)\), now possibly positive. If
\(e=\nu_p(h_i-c)>\max(2v,\gamma_c)\), the two other effective
head terms carry the whole leading determinant. Their
\(1-h_j,1-h_k\) valuations sum to at most \(2v\).
Testing the actual degree-11 polynomial
\(B(Y-(1-h_j))(Y-(1-h_k))\) gives
\(\nu_p(t_i-L+U/V)\ge e-3v\).
Also \(\nu_p(t_i-t_c)=e-2\gamma_c\), because then
\(\nu_p(1-h_i)=\nu_p(1-c)\). Thus
\[
e\le\max\bigl(2v,\gamma_c,\,
    \nu_p(L-U/V-t_c)+\max(3v,2\gamma_c)\bigr).
\]
For a constant \(L-U/V-t_c=0\) omit that one form from the
bounded enumeration; the other nine remain sufficient.

For \(t_i=n/e'\) and \(t_c=n_c/e_c\) reduced,
\(h_i-c=(e_c n-n_c e')/(n n_c)\).
The denominator \(n n_c\) has only paid prime factors because
\(h_i,c\) are paid. This is why the exponent bound applies to
the **primitive integer gap form** even when \(t_i,t_c\)
both have an unpaid pole. The denominator form is handled
by the separate pole bound. Hence the same signed-divisor
reconstruction gives a complete set of possible individual
reciprocal heads.

## Exact outcome

The replay accounts for 120 pilot pairs (one singular), 11
distinct paid-offset body meshes, 66 first-two charts and a
sum of 885 individual reciprocal candidates across the charts.
The only triple with the required sum is again
\((-15/2,4,18)\) in the original body chart. Its unique
degree-11 scalar rule has terminal weight \(37361/2356200\),
unpaid at 17. Nothing further about the late \(K\) rows
or scalar fit is needed to exclude these charts.

Run \(\mathtt{python3\ -B\ check.py}\) with SymPy available
for exact integer factorization; outputs are in
\(\mathtt{check.txt}\). The program verifies every recorded
factorization product before its divisor use. This is an exact
mathematical and arithmetic certificate, not a native Lean
proof or a universal 18-stage impossibility result.
