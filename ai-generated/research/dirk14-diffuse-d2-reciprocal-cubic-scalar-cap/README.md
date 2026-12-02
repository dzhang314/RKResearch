# The live reciprocal-cubic eighth has no fourteen-site real scalar attachment

The [literal reciprocal-cubic eight](../dirk14-diffuse-d2-reciprocal-cubic-eight/README.md)
is valid as a local real prefix with individually live test weights.
This independent result rules out attaching the **nonzero
cofactor-discrepancy branch** of that prefix geometry to a
degree-thirteen real scalar rule with fourteen distinct sites.
It allows arbitrary real scale and all motions of the other
old and late scalar sites, provided the weighted old endpoint
\(1\) stays and the origin is a distinct other site.
It does not exclude the equal-cofactor branch, a different
endpoint normalization, or different low flags or scalar support
counts. No general DIRK14 width claim is made.

Use physical reflected abscissa \(X\) with scalar integral on
\([0,1]\). Let \(\Phi_6\) be the monic hull of the six initial
proper reverse sites and let \(x_*\) be the seventh proper
site (eighth physical row including the origin). All seven
proper sites are distinct and nonzero, and none is the old
endpoint \(1\). Put
\[
 q_0(X)=\Phi_6(0)+\Phi_6'(0)X,\qquad
 \Phi_6(X)-q_0(X)\in X^3\mathbb R[X],\qquad
 S_7(X)=(X-x_*)\Phi_6(X).
\]
These are exactly the nonpolar branch conditions, unchanged
by nonzero scaling from \(Y\). In particular \(q_0(0)\ne0\).
For the prescribed real cofactor at **every one of the seven
proper contacts**, the true cardinal integrals must satisfy
\[
 I_i X_i^3=\Theta q_0(X_i),\qquad \Theta\ne0 .
\]
Indeed \(c_i=X_i/I_i\), and on the nonzero-discrepancy branch
the actual \(c_i\) is a common nonzero multiple of
\(-X_i^4/q_0(X_i)\) on those seven sites. At the six earlier
sites this follows directly from \(Y/M\) and
\(\Phi_6=Y^3M+q_0\); the seventh is the original raw
receiver result, not an extra imposed contact.

## From literal cardinal integrals to three real moments

On fourteen distinct real sites, an exact degree-thirteen
scalar rule must have the unique cardinal weights; no sign
restriction is needed. Write its whole hull \(L=S_7R_7\),
where the residual monic \(R_7\) of degree seven has roots
\(0\) and \(1\) (these are outside the seven matched proper
sites). Then
\(I_i=\int_0^1 L(X)/(X-X_i)\,dX\). Lagrange interpolation at
the seven matched clocks gives, for every \(p\in P_6\),
\[
 \int_0^1 R_7 p =
  \Theta\sum_{i=1}^7\frac{q_0(X_i)p(X_i)}
                           {X_i^3 S_7'(X_i)}
  =-\Theta[X^2]\frac{q_0(X)p(X)}{S_7(X)} .
\]
For the last equality, divide \(q_0p\) by \(S_7\); its
polynomial quotient is at most constant. The simple
fraction at \(X_i\) is
\(q_0(X_i)p(X_i)/(S_7'(X_i)(X-X_i))\) and its \(X^2\)
Taylor coefficient at zero is the desired negative
summand. All seven roots and \(X-x_*\) are nonzero at
the expansion point. Moreover
\(q_0/\Phi_6\equiv1\bmod X^3\). Thus the right side is
\[
                  -\Theta [X^2]\frac{p(X)}{X-x_*}.
\]
In particular testing \(p=X^3 h\), \(\deg h\le3\),
makes the right side vanish, while for \(p=1,X,X^2\)
one obtains
\[
 m_0=\Theta/x_*^3,\qquad m_1=\Theta/x_*^2,\qquad
 m_2=\Theta/x_* ,\qquad m_j=\int_0^1 R_7 X^j .
\]
These are the original scalar/cardinal consequences.
They require \(m_0m_2-m_1^2=0\).

## Exact pencil obstruction over the reals

Since \(R_7=X(X-1)Q_5\), the four preceding vanishing
tests imply monic \(Q_5\perp P_3\) for the positive
inner product of \(X^4(1-X)\,dX\) on \([0,1]\).
Let \(J_j\) be the corresponding monic Jacobi polynomials.
Consequently
\[
                         Q_5=J_5+\alpha J_4
\]
for a real \(\alpha\). This uses a continuous positive
norm, not positivity of any individual or pooled
quadrature weight. For this exact pencil the first three
literal integrals are
\[
 \begin{aligned}
 m_0&=1/8008-\alpha/2002,\\
 m_1&=1/126126-\alpha/24024,\\
 m_2&=1/2522520-\alpha/360360 .
 \end{aligned}
\]
They give
\[
 m_0m_2-m_1^2=
    -\frac{441\alpha^2-147\alpha+17}{1272621430080}
    =-\frac{441(\alpha-1/6)^2+19/4}{1272621430080}<0 .
\]
This is a contradiction for every real \(\alpha\), before
ordering any of the other seven scalar sites or imposing
particular old interior contacts. No need to discard any
zero of an auxiliary moment or to divide by \(m_0\).

The standalone Python replay uses exact rational arithmetic
for the complete Jacobi norms and all three moments and
with SymPy verifies the Taylor and strict quadratic factors.
It imports no other packet.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
