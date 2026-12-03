# Complete zero-square exclusion for the original saturated escaping local live DIRK14 M6 (1,2) chart

**Exact theorem.** No original real ordinary lower triangular
19-stage order-14 Runge–Kutta tableau has full \(E_{11}\),
original \(M_6\) double gain \(E_7\to E_8\), actual core
ranks \((k,z)=(1,2)\), both numerical \(q,bw\) pools nonzero,
original clock-local \(0\ne d=D_3\in U_r\), true \(f_5=4\), actual
escaping grade-four head \(X=w+u_X\in F_4\), and
zero second signed terminal square quotient \(\lambda_0\).
Here \(\lambda_0\) is the actual constant in
\(G L_r U+S V_2=\lambda_0 K\), as defined in the
[original signed-square classification](../dirk14-m6-one-two-live-bw-local-saturated-escaping-signed-square/README.md),
not a raw square or an individual sign hypothesis.

The actual local fibre theorem used in that classification
makes \(d\) an opposite two-raw pair under \(f_5=4\).
The classification then restricts the chart with
\(\lambda_0=0\) to \(h=\deg J=2\) or \(3\), with
\(J=\gcd(G,S)\), no headless \(q\)-live exception, and
\(0\ne u=S/J\). Since \(\deg S\le3\), its exhaustive
cases are:
* \(h=2\), \(u\) constant. The
  [original constant h2 exclusion](../dirk14-m6-one-two-live-bw-local-saturated-h2-constant-zero-square-complete/README.md)
  reaches a contradiction at the regular sixth.
* \(h=2\), \(u\) genuinely affine. The
  [original affine h2 exclusion](../dirk14-m6-one-two-live-bw-affine-h2-zero-square-complete/README.md)
  covers all virtual poles and all actual next events
  after the sixth, including a proper clean repeat.
* \(h=3\). The [original h3 exclusion](../dirk14-m6-one-two-live-bw-local-saturated-h3-zero-square-complete/README.md)
  uses its actual local pole and both possible genuine
  fifth types. It does not divide by the h2 lower charge.

These are applications of the exact original hypotheses
rather than comparisons of numerical-profile shapes.
This dispatch closes **only the zero-square part of the
saturated escaping local live-both \((1,2)\) cell**.
The independent [original one-two reduction](../dirk14-m6-one-two-original-nonlocal-complete/README.md)
already earns local actual cubic and both live pools.
Its [rank-three invariant fourth](../dirk14-m6-one-two-live-bw-local-invariant-fourth-complete/README.md)
is also separately closed. In the larger original
one-two chart the present open cases are precisely
the surviving proof obligations
\(f_5=3,\ F_4
ot\subset U_f\);
\(f_5=4,\ F_4=U_f\); and
\(f_5=4,\ F_4
ot\subset U_f,\ \lambda_0
e0\).
The last has an independent [literal origin and amplitude-product reduction](../dirk14-m6-one-two-live-bw-local-saturated-nonzero-square-origin-and-amplitude-product/README.md).
This ledger does not assert that any open case has a
tableau. No result changes the unrestricted real
order-14 interval.

## Replay

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~

The dispatch pins the already verified original constant
and \(h=3\) endpoints and replays the new four affine
leaf calculations through the affine endpoint. The
two earlier endpoints retain their own full replay
commands. No Lean or new numeric claim is used.

