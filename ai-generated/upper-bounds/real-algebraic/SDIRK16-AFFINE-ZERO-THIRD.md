# Affine old pair with zero third old defect

Keep the affine-old-pair hypotheses: real fixed-head causal
physical chart, ordinary order ten, \(M\mathbf g\ne0\),
\(g_2\ne0\), no length-three mean kernel, \(b=2a-1\),
and both endpoints outside the old labels. This supplement
assumes **no masks and \(g_b=0\)** and excludes that slice.
It does not treat the other exceptional \(a\)'s or rule out
the generic no-mask frames.

## The zero old entry simplifies the pure mean line

Use the affine-old-pair notation \(K,C,\gamma,Q,u,V,U,Z\).
Since \(D=a^3-7a^2+10a-2\ne0\) and \(g_2\ne0\),
the formula for \(g_b\) requires \(4a^3-24a^2+39a-17=0\).
Its three real boxes have \(\gamma\ne0\) and nonzero \(C\)
on all old labels. A first live old label would require
\(C(i)=0\) (no masks), so \(w\) is first. Hence
\[
 u_w=-\mu(w)/C(w),\qquad V_w=\gamma Q(w)/C(w),
 \qquad \mu=JK-K .
\]

Write the four-dimensional zero-model space in its
\(p(X)\mathbf g+\eta\mathbf k\) form. Its old projection
has rank three, and \(g_b=0\) forces \(k_b\ne0\).
For an old-null pure vector the coefficient \(\eta\)
must therefore vanish, and its quadratic \(p\) must
vanish at \(1,a\). Thus its mean line is exactly
\(\mathbb R\,uQ_2\) with \(Q_2=(X-1)(X-a)\).
No division by \(g_b\) is used.

Let \(z\) be the second live label; it is old. The
commutator mean there is \(-A_z V_z\), where
\(A_z=1+(z-w-2)C(z)\). For \(z=1,a\) it must be zero,
so \(w=z-2+1/C(z)\) because \(V_z\ne0\). For \(z=b\),
\(V_b=-u_b\); comparing \(Z_b=A_bu_b\) and \(Z_w=-V_w\)
on the line \(uQ_2\) gives
\[
 A_b\frac{\mu(w)}{w-b}-\gamma Q_2(b)=0.
\]
The quotient is a polynomial: \(\mu(b)=0\), from
\(JK+cK=\gamma Q\) and \(K(b)=0\). The collision \(w=b\)
is inadmissible. This gives one cubic for the last second-label
choice. In each of the three \(a\) boxes its real cover has
three boxes. Thus all second-label choices give fifteen
ordered \((a,z,w)\) boxes. For each box, (1) of the affine
note determines \(T\) by its affine equation with \(w\)
fixed, and determines \(\tau\) by its scalar equation.
Both divisors and all six distinctness checks separate.

## A shared second-row primitive cut

The model \(R_T\) does not vanish at \(b\). Indeed, if it
did, the normalized terminal input (mean \(\mathbf e_T/q_T\))
would have zero kernel coefficient by \(k_b\ne0\).
No masks would force \(R_T\) to vanish on the other
two old labels as well, leading to a literal quartic
supported at just one of the six sites, impossible.
Equivalently the old kernel vector can be normalized to
\((1-\rho_i)R_T(i)\) on all three old labels.

Take the old-null input \(Q(\mathbf x)\), of length at most
three, and its paid primitive, of length at most four.
Let \(p_0\) be the affine polynomial interpolating at
\(i=1,a\) the values
\[
 -JQ(i)/g_i+
 \frac{JQ(b)}{R_T(b)}(1-\rho_i)R_T(i)/g_i .
\]
This corrects its \(JQ\) model on the two nonzero old
defects, after the forced kernel multiple removing the
third old value. Since the latter has zero mean, the
primitive mean is \(EJQ+u(p_0+\theta Q_2)\).
At \(w\) it equals \(Q(w)\), giving
\[
 \theta=\frac{Q(w)-JQ(w)-u_w p_0(w)}{u_w Q_2(w)} .
\]
The only fresh strict tap received at \(z\) is
\(-C(z)V_z/V_w\) from \(w\), by the paid transport of \(V\).
The \(Q\)-input at \(z\) is zero, so the following residual
must vanish:
\[
 JQ(z)+u_z(p_0(z)+\theta Q_2(z))
              + C(z)V_z Q(w)/V_w .
\]
It is separated by more than \(2^{-7}\) in all fifteen
boxes, with all the displayed divisors separated. Thus the
zero-third-old-defect slice is impossible.

Run `python3 -B sdirk16-nonsparse-affine-zero-third.py`
beside the affine and complementary companion replays.
This is a written proof with exact directed arithmetic,
not a Lean result.
