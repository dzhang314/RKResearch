# Original real DIRK14 M6 (1,2): a local live saturated fourth cannot escape

**Exact theorem.** Assume an original real ordinary lower
triangular order-14 Runge–Kutta tableau with 19 stages
has full \(E_{11}\), the genuine \(M_6\) double gain
\(E_7\to E_8\), and actual core dimensions \((k,z)=(1,2)\).
If \(f_5=4\), necessarily \(F_4=U_f\).
In particular the **entire original saturated escaping**
\((1,2)\) cell is impossible. This does not exclude
19-stage real DIRK methods generally.

The [original one-two reduction](../dirk14-m6-one-two-original-nonlocal-complete/README.md)
earns the actual clock-local \(d\in U_r\) and both live
numerical \(q,bw\) pools from the original assumptions,
independent of the actual fourth. Saturation gives
\(F_5=U_f\oplus wP_1(c)\) in those original flags.
If \(F_4\not\subset U_f\), choose an actual
\(wL(c)+u\in F_4\) with \(L\ne0,\deg L\le1\).
Its clock mark still lies in \(F_5\).
Since \(C U_f\subseteq U_f\) and local powers of
the actual head are independent through degree two
modulo the core on the numerical spine, it follows
that \(cL\in P_1\), hence \(L\) is constant.
Rescale to get the genuine escaping direction
\(X=w+u_X\), which gives the
[original second signed square quotient](../dirk14-m6-one-two-live-bw-local-saturated-escaping-signed-square/README.md)
as a scalar \(\lambda_0\).
The [zero-square dispatch](../dirk14-m6-one-two-live-bw-local-saturated-escaping-zero-square-complete/README.md)
excludes \(\lambda_0=0\) by the true \(h=2\) constant
and affine and the true \(h=3\) chronologies.
The [nonzero-square dispatch](../dirk14-m6-one-two-live-bw-local-saturated-nonzero-square-complete/README.md)
excludes \(\lambda_0\ne0\), including all marked
placements with separately weighted physical rows.
This exhausts the original scalar split.
The original \(f_4\ge2=\dim U_f\) then makes
\(F_4\subseteq U_f\) equivalent to \(F_4=U_f\).

Within original M6 \((1,2)\), the remaining proof
obligations are \(f_5=4,\ F_4=U_f\) and
\(f_5=3,\ F_4\not\subseteq U_f\).
The \(f_5=3\) invariant fourth is
[separately excluded](../dirk14-m6-one-two-live-bw-local-invariant-fourth-complete/README.md).
They are not decided here; the global real DIRK14
interval stays unchanged.

## Replay

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~

The two backends pin both scalar branches, the actual
rank/visibility ingress and the separate invariant
rank-three exclusion. They re-run the zero/nonzero
square joins with the corresponding exact arithmetic
receipts. No Lean or global floor is claimed.

