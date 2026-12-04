# Real DIRK14: a pure raw14 cannot follow a retained raw15 carrier

**Theorem.** In the original real order-14 width-19 \(M_6(2,2)\) chart with full \(E_{11}\), both live numerical pools, twelve heads, escaping fourth, a unique proper formal headed mark, and four distinct amplitudes at the shared proper headed carrier \(\theta\) whose sole weighted retained inverse occurrence is physical raw15, actual raw14 cannot be pure at \(\theta\). Keep literal raw19 and compensate only raw18. No assumption about the raw immediately following this alleged pure row is made. This proof uses no scale calculations or later fifth row.

## 1. The actual pair forces a fixed earlier field and a zero fourth diagonal

The first three actual distinct nonzero weighted inverse labels \(1,x,y\) are at raws \(17,16,15\), with \(y\) the carrier and the third diagonal zero. Use \(p_3=X(X-1)(X-x)\), \(p_4=(X-y)p_3\), \(L=Ip_3\), \(H=\ell R\), and \(\alpha(X)=\phi(X)-y\) as in the [actual third-contact theorem](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-third-contact/README.md). An actual pure raw14 has \(\beta_{14}=0,\ H_{14}\ne0\). The \(p_4\) input is zero through this raw, so its error \(H\alpha\) forces \(\alpha(y)=0\). The exact identity is
\[
                  \alpha(y)=
       \frac{3x(x+1)(x^2-3x+1)}
            {5(x-2)(2x-1)(x^2-4x+1)} .
\]
The original first-clock guards therefore give \(x^2-3x+1=0\), \(y=x+1\), and \(\alpha(X)=k(X-y)\) with \(k=6/5\).

The first four distinct nonzero weighted detections exist from the [actual head-count and grade budget](../dirk14-m6-two-two-live-bw-twelve-head-headed-five-exterior-reads/README.md). Let \(u\) be the fourth, wherever it occurs. The \(p_4\) commutator on the weighted scalar input has its true form \(H\) times a quadratic in the clock plus a multiple of \(U\). It is zero on the whole prefix preceding \(u\): all earlier weighted labels are roots of \(p_4\), as are oriented zeros, and any additional pure rows have zero compensated scalar input. At \(1,x\) the two nonzero exterior heads give two roots of the quadratic. On the two actual carrier rows, \(H,U\) are independent: \(U=F\beta+G H\) in the [physical retained-root split](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-retained-root-tail/README.md), \(F\ne0\), and one row has \(\beta\ne0\) while the other has \(\beta=0,H\ne0\). These two rows kill the quadratic's value at \(y\) and the entire \(U\) coefficient. The commutator is therefore identically zero. At \(u\), its genuine first-input value \(-T_{u,u}^2\beta_u p_4(u)\) forces zero diagonal. This argument allows every actual preceding interposition.

## 2. The fourth scalar residual has only forbidden roots

Write \(J_4=Ip_4\) and \(K_4=I(Xp_4)\). In the original quadratic field \(x^2-3x+1=0\) one has \(J_4(y)=K_4(y)=0\) exactly. Let \(\psi\) be the true quadratic multiplier in the \(Xp_4\) error \(H\psi+\zeta U\). Both actual \(Xp_4\) advances at the weighted and pure carrier rows are zero. Their scalar terms are also zero, by \(K_4(y)=0\) or \(\beta=0\). The same two-row independence therefore gives \(\psi(y)=0\) and \(\zeta=0\). Thus \(\psi\) is the quadratic interpolating \(K_4(1)/L(1)\), \(K_4(x)/L(x)\), \(0\) at \(1,x,y\). In particular we never assign an unmeasured effective ratio to the carrier.

At the actual exterior fourth, its zero normalized diagonal and the one initial scalar input imply
\[
             J_4(u)+\alpha(u) B_u=0,\qquad K_4(u)+\psi(u) B_u=0 .
\]
Eliminating \(B_u\) gives \(\alpha(u)K_4(u)-\psi(u)J_4(u)=0\). But the exact scalar identity in the original quadratic field is
\[
 \alpha(X)K_4(X)-\psi(X)J_4(X)
   =\frac{L(1)k(4-2x)}{(y-1)(y-x)}
          X^2(X-1)(X-x)(X-y)^3 .
\]
The coefficient is nonzero by the original clock and first-ratio guards, and \(4-2x\ne0\). Every root is forbidden at the new distinct nonzero \(u\). This contradiction excludes the proposed pure raw14.

## Replay

Both modes verify the actual-source manifests and the same quadratic-field factorization by independent cardinal or Newton interpolation of the true error multiplier. The chronology and two-row independence are the written arguments, not an arithmetic approximation. No Lean theorem is claimed.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
