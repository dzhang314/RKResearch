# The asymmetric five-row support test and an exact full-pencil cap

This refines the
[asymmetric scalar ingress](../dirk14-seven-old-asymmetric-center-scalar/README.md).
Keep its literal old bank, both first-forward zero-weight helper
rows, center repeat, live late origin, three restores, raw \(D_0=0\),
local \(D_1=d=(w_*/2)e_*\), and all max-child-seven conditions through
fourteen. The present tests are necessary for **ordinary order
twelve**. They neither assert a new tableau nor change the real
DIRK14 width bound.

## The five physical rows and the exceptional cases

Use \(U=2X-1\), \(X=1-c\), and the seven-site forced outputs
\(Y_j=2Nz_j\), \(j=0,1\), of the two actual size-seven inputs in
the scalar ingress. The end-stage localization gives
\(h=N^\top d\perp Z_9\) at order twelve. The actual adjoint
test gives \(D_2\perp Z_9\) as well. Unary and one-clock padding
then give both the ordinary and \(U\)-padded reads on each \(Y_j\).
The shallow polynomial and helper terms are already paid.

For a pooled density \(v(U)=\lambda+\beta U\) on the nine
distinct proper labels, the four support rows have Hankel
pairs
\[
 S=\begin{bmatrix}A_{00}&A_{01}\\ A_{01}&A_{02}\\
                  A_{10}&A_{11}\\ A_{11}&A_{12}\end{bmatrix}.
\]
They act with right-hand side \(b=(\kappa_0,0,\kappa_1,0)/8\)
on the \(h\)-density and \(5b/6\) on the \(D_2\)-density.
These constants use the **actual** entries \(-w_C/8\) and
\(-5w_C/48\) at the last reverse proper center, not chosen
density normalizations. The original \(h,D_2\) helper entries
are zero by the shallow placements. The repeat center is
pooled only for the polynomial density; its later entry is
the literal one used in \(b\).

Define \(q\) to be the \(D_2\)-density minus \(5v/6\), so
\(Sq=0\) before any rank assumption. At the last arm
with signed clock \(\ell\), let \(y=(1+\ell)/2\).
Eliminating self and center coefficients in the genuine
\(D_0,D_1\) column equations gives
\((D_2)_y=w_y y^2(y/6-1/4)+(1-y)h_y\).
The undivided fifth equation, **including the kernel
correction**, is
\[
 48q(\ell)+8(3\ell+2)v(\ell)
       =(\ell+1)^2(\ell-2)\Theta(\ell).
\]
Here \(\Theta(\ell)\) is the live cardinal numerator of
the full scalar hull. The right side is nonzero at every
strict proper arm. There is no division by \(y-1/6\) or
by a prospective center split.

* If \(S\) has rank two, \(q=0\) and the fifth row is
  a constraint on \(v\) alone. In particular \(\ell=-2/3\)
  is impossible, **before dividing**.
* If \(S\) has rank at most one, first require \(Sv=b\)
  to be consistent. Put \(e=(1,\ell)\).
  If \(e\) lies in its row space, rank is one and the
  corresponding two Hankel rows in each pair satisfy
  \(S_{j,1}=\ell S_{j,0}\). Because \(\ell\ne0\), this forces
  \(b=0\). Both \(v(\ell)\) and \(q(\ell)\) are then zero,
  contradicting the fifth equation. If \(e\) is outside
  its row space, the evaluation on \(\ker S\) is nonzero
  and \(q(\ell)\) can pay the fifth equation for this
  *finite test*, including at \(\ell=-2/3\). This is not
  a construction of the remaining physical rows.
* In either case, rank two for the **two homogeneous
  \(U\)-padded rows** forces both densities zero and
  contradicts the fifth equation. On the full-support
  rank-two branch those homogeneous rows cannot both
  be zero, by their Hankel form. Hence their rank must
  be exactly one. This is a genuinely global necessary
  gate, not a numerical choice of support pivot.

## Exact regular reduction with named first and last arms

Let \(P=(U-r)(U-\ell)Q_4\) with \(Q_4\) monic.
The three scalar moments and undivided fourth causal moment
are four linear equations on its nonleading coefficients.
Their coefficient determinant must be live on the scalar
regular chart; the following reduction does not discard
singular scalar coefficient systems.

On the full-support rank-two branch with \(\ell\ne-2/3\)
set \(g=(\ell+1)^2(\ell-2)\Theta(\ell)/[8(3\ell+2)]\).
Substitute \(\lambda=g-\ell\beta\). This leaves the four
true one-column equations
\[
 (A_{j,k+1}-\ell A_{jk})\beta=b_{jk}-g A_{jk}.
\]
The coefficient column cannot vanish identically because
\(S\) has rank two. The six original two-by-two augmented
minors are necessary and sufficient for this finite regular
compatibility. An equivalent useful workflow is to use the
rank-one homogeneous kernel direction, pay the unpadded
compatibility and then the undivided final ratio.

All the entries are exact rational functions of \(a,r,\ell\)
by the quotient formula from the ingress. In particular
the leading coefficient of \((U-\ell) F\bmod P\) equals
that of \(F\bmod(P/(U-\ell))\) for a regular rational \(F\).
The \(z_1-rz_0\) numerator also vanishes at \(r\) by the
true fourth moment, so its \(U-r\) factor can be removed
without losing an equation. Scalar and support denominator
guards are the linear scalar determinant, simple proper
roots and \(P(0)\ne0\), and multiplication by \(U\Theta\)
invertible modulo \(P\). The last is actual cardinal
liveness. Cramer's rule uses only these units. No inference
about the general variety is made from approximate starts.

## The entire ingress pencil is exactly excluded

Fix just the ingress's first pair \(a=3/7\) and its first signed
arm \(r\), the smaller positive root of
\(143r^4-126r^2+15=0\). The four scalar equations are rank four
on the five nonleading coefficients of \(Q_5\), and all their
literal solutions are \(Q_5=Q_{5,0}+tB\) in the ingress notation.
This covers every coefficient \(t\) and every one of the other
five arms as the last arm, not just a fixed asymmetric fixture.

Work over the exact real quartic field in \(r\), with polynomial
parameter \(t\). The replay forms the multiplication determinant
of \(U\Theta\) modulo the monic sextic \(P\) and the **same** Cramer
numerators for all six moments, using fraction-free determinants.
The six coefficient minors have common degree three; every
factor divides a denominator already known live. Thus rank loss
cannot occur at any guarded member of the entire pencil.
The four original augmented minors have common degree ten;
after removing only powers of those live denominator factors
the exact common polynomial is \(t\). At the surviving symmetric
member the original support system is rank two and has zero
pooled density. The actual undivided fifth-row polynomial in the
last arm is then coprime to \(Q_5\). No choice of the last arm
passes it. This exclusion does not apply when \(a,r\) move or
to a different stage topology.

    python3 -B replay.py | diff -u expected.txt -
    sha256sum -c SHA256SUMS
