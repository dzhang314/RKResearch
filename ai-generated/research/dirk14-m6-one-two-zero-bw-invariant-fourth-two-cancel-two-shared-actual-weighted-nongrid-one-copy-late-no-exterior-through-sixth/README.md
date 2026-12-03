# Real DIRK14 M6 (1,2): the one-copy-late branch has no signed-only raw before its sixth proper

**Scope.** Original real ordinary order-14 lower triangular
Runge–Kutta on 19 physical stages, full \(E_{11}\), actual
M6 double gain, \((k,z_{\rm rank})=(1,2)\), nonzero numerical
\(q\)-pools, genuine nonlocal cubic, zero numerical \(bw\)-pools,
true \(F_4=U_f\), and \(h=e=2\) with both genuinely
mismatched fixed proper shared heads. The two opposite
ordinary-live copies at the distinct genuinely nongrid
core clock satisfy \(p<i_3<j\) in physical forward order.
Let \(\eta\) be the true number of off-pair exterior heads
forward later than \(i_3\). Then necessarily \(\eta=0\),
and in reverse the second copy \(p\) and **every**
ordinary-zero \(d\)-live raw are after the sixth proper
weighted row. In particular \(10\le i_1\le12\).
This is not an exclusion of the entire one-copy-late
chart or of real width 19.

## 1. At most one signed-only raw before the sixth

The
[one-copy-late ingress](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-one-copy-late-ingress/README.md)
proves \(\eta\in\{0,1\}\) and the exact tail through
the fourth proper in reverse. When \(\eta=1\) there is
one exterior, and \(p\) and any further signed-only
raw are after the sixth proper by its §3. Under
\(\eta=0\), the
[repeat-before-sixth exclusion](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-one-copy-late-repeat-before-sixth-exclusion/README.md)
also puts \(p\) after the sixth. If two signed-only
exteriors appear before that sixth under \(\eta=0\),
the prefix through the second has four or five
true proper weighted rows and only the single copy
\(j\), contradicting the two-exterior rank transfer
in ingress §2. An extra signed-only raw at a seen
proper is excluded where it occurs by the fixed
pure-compensated primitive, and the two actual
shared heads are already earlier forward than \(i_1\).
Actual singleton support precludes a second head
at one exterior label. Thus at most one genuine
exterior can occur before the sixth proper, at
any position. Ordinary and signed zero raws in
the gaps do not alter the physical prefix tests.

## 2. A literal exterior supplies the one polynomial root

Suppose the sole exterior \(X\) has appeared before
the actual sixth proper, and put \(x=y_X\).
Choose two causal prefixes: one with the first five
weighted propers, the existing copy \(j\), and \(X\),
ending at the later actual row of \(X\) and the fifth
proper; the other means through the sixth proper.
If \(X\) is between the fifth and sixth, the first
prefix ends at the exterior itself, not prematurely
at the fifth proper. Neither prefix contains \(p\).
They have no further ordinary or signed-live sources
besides the literal terminal and indicated rows.

Use original \(N=A^{\mathsf T}\), \(v=b\), \(y=1-c\),
\(d=N(vy^2)-vy^3/3\), and \(z=1-\theta\).
For any anchored \(P\) of degree at most six and
\(\pi\in P_2\), use the true mixed source
\[
       vP(y)-d(y-x)\pi(y)
          -\frac{v_jP(z)-d_j(z-x)\pi(z)}{\ell_j}\ell .
\tag{1}
\]
It cancels the actual single copy's full value,
not merely its scalar part. The exterior's signed
input is killed by \(y-x\); at the terminal inputs
vanish. When \(P(t)=D_t(t-x)\pi(t)\) on the proper
rows in the corresponding prefix, (1) is
literally zero there, hence its actual advance
is zero there. The comparison is
\(vIP+dR_4+\alpha\ell\) with \(\deg R_4\le4\),
paid by \(M_7^0\). In particular the exterior gives
\(R_4(x)=0\) because \(v_X=\ell_X=0,d_X\ne0\).
This root requires no pair comparison yet and
is valid at reflected \(x=0\). There is no assumed
root at the single copy's clock.

On the first five proper labels apply \(P=y\Pi_5\)
and \(\pi=0\) to obtain true nonzero \(D_t\) from
the fixed nonzero primitive. For all other
admissible \(P\), dividing the signed polynomial
by \(y-x\) yields its cubic quotient, so at the
propers \(IP(t)=-D_t(t-x)Q_3(t)\).
Thus **exactly** the
[fixed first-five base](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-three-proper-zero-exterior-projective-complete/README.md)
§1 follows with effective \(V_t=D_t(t-x)\): one
fixed pure equation on \(\lambda\), then the three
moments and four reciprocal agreements.
That derivation uses only the proper equations
with a cubic quotient, not the mechanism that
earned its root.

At the sixth proper \(r\), let \(\pi=(y-r)y^i\)
for \(i=0,1\). Choose the same
\(P_i=(y-r)\sum_{t\in T}t^i V_t C_t\) as the
[sixth-proper rank proof](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-one-copy-late-repeat-before-sixth-exclusion/README.md)
§2. This satisfies (1) across the whole actual
prefix through \(r\). If \(d_r=0\), both
\(IP_i(r)=0\). Otherwise the true divided read
on the six propers has the first five coefficients
\(\lambda_t/(t-r)\) and a single common sixth
coefficient for the two choices of \(i\).
Consequently the same determinant \(A_0B_1-A_1B_0\)
vanishes. Its fixed 680/700 rank exclusion with
the same twenty exact boundary tests applies
without any modification. No coefficient of
either nongrid clock occurs in that test, and
no second physical copy was brought forward.
This contradicts the hypothesized single exterior
at any placement before the sixth proper.

Therefore \(\eta=1\) is impossible and the residual
\(\eta=0\) has no signed-only raw through the sixth.
Earlier forward than \(i_1\) must be the five
distinct nongrid signed-only exterior heads, the
two actual shared heads, the earlier copy \(p\)
and the literal ordinary origin: nine distinct
raws. At or after \(i_1\) are at least the six
ordinary propers, \(j\) and terminal, eight raws.
This proves the range \(10\le i_1\le12\).

The join replays verify the five direct inputs.
The 680/700 arithmetic is in the cited exact parent,
where both independent modes exercise all six
fixed placements and both complete split primes.
No new arithmetic or Lean run is claimed here.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
