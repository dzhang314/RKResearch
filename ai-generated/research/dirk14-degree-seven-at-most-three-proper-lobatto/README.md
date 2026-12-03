# At most three proper labels: the original printed moments force Lobatto geometry

Keep the literal degree-seven 12+8 fold with the first nine old
half-trapezoid rows up to uniform nonzero scale, and any three
further actual \(P_5,F_6\)-clean old rows. The five measured
old labels are distinct and have all old weight support; the
old \(P_7+F_6\) decoder is live. The new reverse first origin
is the only new origin, and the seven proper physical new rows
have \(m\le3\) distinct numerical labels, all off the measured
old hull. Signed and erased weights and any multiplicities are
allowed. Ordinary order 14 is impossible for \(m\le2\). At
\(m=3\) the precise necessary numerical rule below follows.
It is not a tableau or a new general stage bound.

## A second exact signed quadrature from the original moments

Let \(a=1-\lambda\) be the second inherited clean old label
in \(X=1-c\). The old hull has the form
\(B(X)=(X-1)(X-a)C_3(X)\), where \(C_3\) is the hull
of the three physically appended old clean sites in \(X\).
Let \(Q_m\) be the hull of the distinct proper new sites.
If the original ordinary order is 14, its scalar rule is
exact through degree thirteen. In particular
\[
             \int_0^1 X B(X)Q_m(X)q(X)\,dX=0
                   \qquad(q\in P_{7-m}).
\]
This uses actual numerical zeros of the product, also if
the first new origin coincides with an old measured clock;
a double factor there creates no extra assumption.

Put \(\nu'=X(X-1)(X-a)Q_m\). The preceding equality says
the signed functional \(f\mapsto\int\nu'f\) is represented
on \(P_{10-m}\) by the three cardinal sites of \(C_3\).
Indeed divide each polynomial by \(C_3\), then integrate
the interpolating remainder. Denote the three resulting
signed cardinal masses by \(\kappa_i\). They are **not**
the original scalar weights.

For each true size-eight discrepancy \(v\) in
\(\{\rho_6,A(c^3h)\}\), write \(T=D(v_o)\). The actual
weighted rooted moments of \(v\) against \(X^j\) vanish
for \(0\le j\le6\). In particular use the polynomials
\(XQ_m q\), \(q\in P_{5-m}\). These annihilate the entire
new contribution at its actual clocks, even when two
same-clock profiles differ. The old supported values are
the true \(T\) evaluations. Global scalar exactness for
\(XQ_m q T\) (degree at most thirteen) gives
\(\int XQ_m q T=0\).

Reduce \(T\) modulo \(B\): its remainder has degree at
most four and vanishes at the **two inherited** measured
endpoints, since both inherited true eighth prints vanish
there. Thus it is \((X-1)(X-a)P\), \(P\in P_2\). The
quotient by \(B\) has degree at most two and contributes
nothing by the first displayed moment equation. Consequently
\(\int\nu' Pq=0\) for \(q\in P_{5-m}\). Since \(m\le3\),
all three degree-two old cardinal tests are included.
They imply \(\kappa_i P(X_i)=0\) at the three physically
appended clean sites.

The true first appended marked print \(A_o(c^3h)\) is nonzero
at every admissible real proper clock, as proved from its
[actual first-clean formula and polar guard](../dirk14-degree-seven-nonzero-sixth-moving-unscaled-order14-cap/README.md).
Neither of its two inherited endpoint factors vanishes at
the first appended measured site, so the first signed
cardinal mass \(\kappa_i\) is zero. At most two signed
cardinal sites of \(\nu'\) remain live.

## Positive degree count and the exact surviving numerical geometry

Let \(G\) be the hull of the remaining live \(\nu'\) sites,
and let \(r=\deg G\le2\). Then
\(\int\nu' G f=0\) for \(f\in P_{10-m-r}\).
Writing \(S=(X-a)Q_mG\), the integrand is
\(-X(1-X)S f\). If \(m+r\le4\), the genuine degree
budget allows \(f=S\) and the integral of
\(X(1-X)S^2\) is strictly positive, a contradiction.
This excludes all \(m\le2\) and also \(m=3,r\le1\).

Thus \(m=3,r=2\) is the sole remaining case considered
here. Now \(S\) is monic degree six and orthogonal to
\(P_5\) for the positive weight \(X(1-X)\). It equals
monic shifted \(J_6^{(1,1)}\). Its six distinct interior
roots are exactly \(a\), the **three proper new labels**,
and the **last two physically appended old clean** labels.
Both actual old prints at those last two sites vanish,
by their live \(\nu'\) masses and the preceding cardinal
identities. The first appended old label is not among
these six roots. In particular an unscaled old endpoint
\(a=0\) is already impossible.

The eight-node scalar rule on \(0,1\) and the six
Jacobi roots integrates degree thirteen by polynomial
division and the same orthogonality. Its weights are
positive: for an interior root test
\(X(1-X)(J_6(X)/(X-x_i))^2\); for the endpoints use
\((1-X)J_6^2\) or \(XJ_6^2\). Each polynomial is within
the actual degree budget and is nonzero on precisely
its required node. Uniqueness of the ordinary scalar
cardinal weights on all observed numerical labels
therefore makes the first appended old scalar weight
zero if its clock is not shared with the new origin.
If it is shared, only the total origin mass is fixed.
The three proper numerical new pools are strictly positive;
this says nothing about individual physical weights,
equality of original profiles within a group, or late
causal feasibility.

## Replay

The original physical marked formula is pinned. The replay
checks both inherited printed zeros, the first proper
guard, the exact degree inequalities and the six
positive-weight Jacobi moments. No finite numerical
root-fitting is used.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
