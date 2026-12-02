# Full polynomial fifth rank fails for a matched point source of rank at least three

Suppose the last active scalar is matched at primal \(\rho\ne0\)
and the **actual** size-six source space \(H\) is contained in
\(X(X-\rho)P_3\) with dimension at least three. With the true
high primitive debts and all actual old corrections, full
polynomial fifth rank \(P_3\) forces an original third-from-last
contradiction. Unlike the
[three-polynomial cap](../erk12-f8-matched-point-three-cofactor-veto),
this does not require the size-six source to be the full
four-dimensional point hyperplane. It covers the entire
nonzero/zero branch of \(I_\rho\) on \(H\) without requiring
a canonical forward contact relation. No global stage bound follows.

## Actual scalar high read

Use the same genuine matched transpose, physical quadrature
of degree eleven, and ten active scalar sites (eleven total).
The first eight high backward scalar columns use the true
primitive; the last and penultimate are zero because the
last active primal clock is \(\rho\), \(h(\rho)=0\), and the
discarded \(T=1\) endpoint has \(h(0)=0\).
The actual nominal-zero old corrections kill all old nonorigin
coefficients. Assume the genuine through-five input tests
supply each polynomial member of \(R P_3\) after multiplying
by the reciprocal bare ratio \(R_i=1/\gamma_i\).
There may be a spike only at the matched last clock, which
does not contribute to any high test. No such polynomial mode
is presumed from scalar clocks alone.

Use the actual normalized \(Q_h\in P_9\) interpolant of the
original high backward read as in the previous cap, and
\(S_h(T)=I_{1-T}h/(1-T)\in P_5\).
The full leading pairing test against \(P_3\) forces
\(Q_h\in P_5\) by the true ten-site nondegeneracy.
The five genuine pure-power primitive tests and exact Fubini
therefore give \(Q_h-S_h=c_hJ_5\) for the monic
weight-\(T(1-T)\) Jacobi polynomial.
No degree-twelve moment appears: the compared
polynomial products have degree at most \(1+5+5=11\).
This is the genuine final primitive bridge from the
[point-contact proof](../erk12-f8-separated-endpoint-point-contact-high-veto).
For a literal forward rank-three head its use from ordinary
twelve still requires the actual through-five cofactor degrees,
point-vanishing paired intermediates, and actual eligible
size-seven span. In the canonical two-contact case the combined
size-seven space is the full point hyperplane; the intermediate
size-six paired coefficient only needs to vanish at \(\rho\),
since \(P_3\) plus the supported contact annihilates that entire
point hyperplane, not just its genuine rank-three subspace.
Outside the rooted bridge these high payments are explicit
hypotheses of this theorem.

Let \(u\ne0,\rho\) be the actual penultimate primal clock and
\(k=1-\rho,\ q=1-u\). The two real zero columns impose
\[
             S_h(k)+c_h J_5(k)=0,\qquad
             S_h(q)+c_h J_5(q)=0
               \quad(h\in H).
\]

## Both branches, and the genuine third-from-last column

If \(J_5(k)\ne0\), the two displayed equations force
\(S_h(q)=S_h(k)J_5(q)/J_5(k)\) on the whole actual \(H\);
in particular \(I_u\) is proportional to \(I_\rho\) there.
On the at-least-three-dimensional \(H\) choose nonzero \(h\)
with \(I_\rho h=0\) and \(h(u)=0\).
Then also \(I_u h=0\). Its primitive has double zeros
at \(0,\rho,u\): the zero value of \(h\) at the first two is
the point-source premise, and the value at the third
was just imposed. Its degree is at most six, so it is a
nonzero constant times
\[
                     X^2(X-\rho)^2(X-u)^2 .
\]
The actual terminal boundary gives \(c_h=0\) and \(Q_h=S_h\).

If \(J_5(k)=0\), the same equations force \(I_\rho=0\) on
\(H\). On the ambient \(X(X-\rho)P_3\) the functional \(I_\rho\)
is nonzero (its value on \(X(X-\rho)\) is \(-\rho^3/6\)).
Its kernel there has dimension three. Since \(\dim H\ge3\),
this proves \(H\) equals the actual integral-zero kernel.
It contains \(h_*=X(X-\rho)(X-\rho/2)\), whose integral
at \(u\) is \(u^2(u-\rho)^2/4\ne0\). The second original
boundary therefore forces \(J_5(q)\ne0\).
The same squared polynomial as above has derivative in
\(H\), because it is zero at \(0,\rho,u\) with exactly the
required primitive values and contact zero. This derivative
has \(I_u=0\) and \(h(u)=0\), so the actual second boundary now
gives \(c_h=0\) and \(Q_h=S_h\) also in this branch.
No integral-nonzero assumption was added at the true horizon.

In both cases the original third-from-last scalar at primal
\(v\ne0,u,\rho\) has no high backward read, since only the
original later \(u,\rho,0\) may contribute and \(h\) vanishes
at all three. But its required \(Q_h=S_h\) value is a nonzero
constant times \(v(v-\rho)^2(v-u)^2\).
This contradiction closes all the stated cases. Lower fifth
rank, missing genuine old corrections, or an actual size-six
span of dimension at most two are not treated.

## Replay

Requires Python 3 and SymPy.

    python3 -B verify.py | cmp - verify.log
    sha256sum -c MANIFEST.sha256
