# Original real DIRK14 M6 (1,2): complete three-cancellation low-overlap invariant-fourth exclusion

**Exact result.** Consider original real ordinary order-14 lower
triangular RK on 19 physical stages, with full \(E_{11}\), actual
M6 double gain \(E_7\to E_8\), actual invariant-core dimensions
\((k,z)=(1,2)\), and all numerical \(bw\) pools zero.
In the true invariant-fourth case \(F_4=U_f\), this excludes
\[
                  h=\deg\gcd(G,S)=3,\qquad
                  e=\deg\gcd(G,K)\le1 .
\]
Here \(G=xD\) and \(S\) are the original terminal scalar and
head coefficients and \(K\) is the original simple eight-head
hull. No raw ordinary sign, singleton or adjacency assumption
is added. In this rank cell, **\(h\le2\)** and **\(h=3,e=2,3\)**
remain outside this join. The real unrestricted interval
is still **19–21**.

## 1. True fifth split and all pole choices

The [original escaping-fourth join](../dirk14-m6-one-two-zero-bw-escaping-fourth-complete/README.md)
gives \(f_5=3\), actual nonlocal \(d\), and a nonzero
numerical \(q\) pool in this residual.
As \(F_4=U_f\) has dimension two and the true cap is
\(F_5\subset U_f+wP_1(c)\), the original quotient
\(F_5/U_f\) is exactly one line represented by \(wL(c)\)
with a nonzero \(L\in P_1\).
The head coefficient is unique up to scale because
the genuine head bank is independent.
There are the following disjoint choices:

* A constant \(L\) is exactly the
  [true constant fifth](../dirk14-m6-one-two-zero-bw-invariant-fourth-constant-fifth-three-cancel-low-overlap/README.md).
  Its single genuine square moment resolves the at-most-one
  shared defect and the exact cofactor proof excludes it.
* A genuinely affine \(L\) with no root on a shared
  head is the
  [affine nonpole case](../dirk14-m6-one-two-zero-bw-invariant-fourth-affine-fifth-three-cancel-nonpole/README.md).
  For \(e=0\) this guard is automatic. Its true \(L^2\)
  weighted square moment pays the sole missing pool if present.
* Otherwise \(e=1\) and the sole shared head \(a\) is
  exactly the root of \(L\). Since \(G=xD\),
  \(G(1)=1\), and the six \(D\)-roots are proper,
  either \(a=0\) or \(a\) is proper. The
  [origin-pole case](../dirk14-m6-one-two-zero-bw-invariant-fourth-affine-fifth-origin-pole-exclusion/README.md)
  is excluded by its literal reverse primitives without
  demanding a square fit at \(a\). The proper pole splits
  exactly as below.

## 2. Exhaustive proper-pole reverse clocks

Here \(a\) is proper, \(\gcd(G,K)=x-a\), \(L\propto x-a\),
\(J_*=\gcd(G,S)\) has degree three, and \(\theta\) denotes
the sole actual reverse-core clock. These are original
physical clock alternatives, not reordered numerical arrays.

| Actual \(\theta\) and local trace | Exact route |
| --- | --- |
| \(\theta=0\) | [Reverse core at zero](../dirk14-m6-one-two-zero-bw-invariant-fourth-affine-fifth-proper-pole-reverse-origin/README.md); retains both physical zero copies and both unanchored Legendre directions at grade eight. |
| \(\theta=a\) | [Reverse core at the shared pole](../dirk14-m6-one-two-zero-bw-invariant-fourth-affine-fifth-proper-pole-reverse-shared/README.md); the two signed prefix cuts pay the \(a\) sample even with ordinary splitting, and high count seven uses only the four other samples. |
| \(\theta\ne0,a\), \(J_*(\theta)=0\), class trace | [Proper distinct canceled class](../dirk14-m6-one-two-zero-bw-invariant-fourth-affine-fifth-proper-pole-reverse-canceled-class/README.md); necessarily unheaded, including the signed doubled clean pair and guarded chronological pooling. |
| \(\theta\ne0,a\), \(J_*(\theta)=0\), nonclass trace | [Proper distinct canceled nonclass](../dirk14-m6-one-two-zero-bw-invariant-fourth-affine-fifth-proper-pole-reverse-canceled-nonclass/README.md); genuine two-ghost scalar detector and literal zero-weight stage isolation. |
| \(\theta\ne0\), \(J_*(\theta)\ne0\), headed | [Noncanceled headed](../dirk14-m6-one-two-zero-bw-invariant-fourth-affine-fifth-proper-pole-reverse-headed/README.md); keeps the genuinely mixed raw cut and discards its unpaid high projection. |
| \(\theta\ne0\), \(J_*(\theta)\ne0\), unheaded proper fixed | [Noncanceled fixed unheaded](../dirk14-m6-one-two-zero-bw-invariant-fourth-affine-fifth-proper-pole-reverse-fixed/README.md); pays the fixed primitive despite repeated classes and omits the single ordinary correction site at the high fit. |
| \(\theta\ne0\), \(J_*(\theta)\ne0\), unheaded nongrid or numeric one | [Other noncanceled unheaded](../dirk14-m6-one-two-zero-bw-invariant-fourth-affine-fifth-proper-pole-reverse-offgrid/README.md); constructs the genuine compensated \(E_8\) extra vector from three actual later \(d\)-live clean carriers. |

Every canceled clock is fixed and not one, and only a shared
head can be headed there. Outside \(J_*\) the fixed clock
possibilities other than zero are proper roots or numeric
one; the remainder is exactly nongrid. Therefore the table
covers every actual clock, including repeated terminal or
origin rows. Its class/nonclass split at the distinct proper
canceled block needs no interpolated coincidence assumption.
This finishes exactly \(h=3,e\le1\) in the invariant fourth,
not all zero \(bw\) or all real width nineteen.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~

Both modes verify eleven canonical direct manifests and
cold-replay the maximal arithmetic leaves, including the
remaining proper-pole descendants transitively. Python-flint
is required by older arithmetic. This dispatcher invokes no
compiler, introduces no new scalar check, and leaves all
physical/grade arguments in the actual cited packets.
