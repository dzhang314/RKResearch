# A local terminal line leaves only a one-weight suffix obstruction at rank nineteen

**Theorem (real, scoped).** Consider an original real 20-stage ordinary lower triangular Runge–Kutta tableau satisfying order fourteen with actual ranks \((e_6,e_7,e_{11})=(13,14,19)\). Suppose the line \(M_2=\operatorname{Ann}E_{11}\) is supported at one numerical clock. Write \(q\) for a nonzero generator. It has \(q_s\ne0\) at the actual terminal \(s\), so its clock is \(a=c_s\). Assume the rooted stage profiles through grade six are constant on the physical support of \(q\). This last hypothesis is automatic for a two-row support, or when \(f_5=5\) and the local invariant adjoint core at \(a\) has dimension one. Then the only remaining obstruction to the clock-local terminal fold is one earlier output weight at a different clock \(d\ne a,1\). That row is a genuinely clean row for the quadratic defect, and the displayed diagonal and core restrictions below hold. No raw positivity or new stage lower bound is asserted.

Use grade equal to rooted tree size minus one and \(M_j=\operatorname{Ann}E_{13-j}\). Write \(Y=I-C\), \(D_j=A^{\mathsf T}(Y^{j-1}b)-Y^j b/j\), and \(U_r\) for the actual maximal clock-invariant subspace of \(M_6\), of dimension \(k\). Original \(D_1=0\) is paid in the non-\(C(2)\) rank window. When \(c_s\ne1\), \(D_{2,s}=b_s(1-c_s)^2/2\ne0\); at \(c_s=1\) the [terminal-mark stop](../dirk14-width-twenty-unmarked-rank-nineteen-terminal-mark-stop/README.md) gives \(q_s\ne0\) instead. In either case \(b_s\ne0\) by trimming otherwise to the known forbidden width nineteen. The [actual rank-nineteen adjoint theorem](../dirk14-width-twenty-unmarked-rank-nineteen-adjoint-support-cap/README.md) gives \(q\in U_r\).

## 1. How much local stage agreement is forced

Let \(r_a\) be the dimension of the local part of \(U_r\) at clock \(a\), and let \(m\) count the physical support of \(q\). Then
\[
          m\le2r_a \quad(f_5=5),\qquad
          m\le2r_a+1 \quad(f_5=4).                               \tag{1}
\]
Indeed \(qE_5\subset M_7\) by the genuine grade \(5+6=11\) test and is supported at \(a\). Every local member of \(M_7\) belongs to \(U_r\): in the effective band \(M_7=U_r+\eta\mathcal P_{6-k}(c)\), the head has at least \(8-k\) labels and is orthogonal to the local core on every fibre, so an off-core polynomial supported only at one label must have at least \(7-k\) roots. The restriction \(E_5|_{\operatorname{supp}q}\) therefore has dimension at most \(r_a\), since multiplying there by the nonzero entries of \(q\) is injective.

When \(f_5=5\), \(E_6=E_5+CE_5\); when \(f_5=4\), this clock span has at most one additional pure direction in \(E_6\), by the actual rank gains and noninvariance. Multiplication by \(C\) is scalar on the support of \(q\). Thus the \(E_6\) restriction there has dimension at most \(r_a\) or \(r_a+1\), respectively. The annihilator of that restriction is local in \(M_7\), hence of dimension at most \(r_a\). This proves (1). In particular \(r_a=1,f_5=5\) forces an exact two-row support. With \(r_a=1,f_5=4\), only a genuine three-row support can evade agreement: its \(E_6\) restriction then has dimension two. A two-row \(q\) kills summation, so its entries are opposite and \(q\in\operatorname{Ann}E_{11}\) gives genuine agreement through grade eleven.

## 2. The failed fold has a single late shifted weight

Perform only a weight test, not a physical fold, by setting
\[
 \lambda\coloneqq b_s/q_s,\qquad
 \widehat b\coloneqq b-\lambda q,\qquad
 u\coloneqq A^{\mathsf T}q-(1-a)q .
                                                                    \tag{2}
\]
The terminal components of \(\widehat b,u\) are zero. Also \(D_2\in M_2\), and its actual terminal component gives
\(D_2=\lambda(1-a)^2q/2\) even at \(a=1\). Since \(q\) has one clock, the reflected defects formed by the original \(A\) and shifted weights satisfy
\[
             \widehat D_1=-\lambda u,\qquad
             \widehat D_2=-\lambda(1-a)u .                          \tag{3}
\]

The [clock-local terminal trim](../dirk14-width-twenty-terminal-clock-local-annihilator-trim/README.md) already proves the full order-preserving removal if \(u=0\), or if the physical suffix starting at the rightmost \(u\)-live index \(t\) contains a nonzero shifted weight at \(a\) or at two distinct clocks. These possibilities contradict the known width-nineteen bound, under the paid profile agreement. The suffix cannot be completely unweighted by (3) and triangularity. Consequently all its shifted live weights have one common clock \(d\ne a\).

On that suffix, triangularity gives
\[
       \widehat D_{2,i}
       =(1-d)\widehat D_{1,i}
          +\tfrac12(1-d)^2\widehat b_i,\qquad i\ge t.               \tag{4}
\]
In fact every contributing shifted weight has clock \(d\); this also proves the identity at rows whose own shifted weight is zero. If \(d=1\), then (4) at \(t\) gives \((1-a)u_t=0\) by (3), impossible since \(a\ne d\). At \(i>t\) both defects in (4) vanish, so \(\widehat b_i=0\). Thus \(t\) itself is the sole live shifted suffix row. In particular its actual original weight \(b_t=\widehat b_t\) is nonzero since \(q_t=0\) at \(c_t=d\). Every original live weight after it is on the actual terminal clock \(a\), because there \(b_i=\lambda q_i\).

The true original \(b\odot g\in M_2\) makes \(g_t=0\). Evaluating (3)–(4) at \(t\) in the original triangular order gives the exact diagonal condition
\[
        (d-a)\bigl(A_{tt}-(1-d)\bigr)=\tfrac12(1-d)^2 .             \tag{5}
\]
In particular \(u_t\ne0\) is not an abstract missing read: it is tied to the literal diagonal of the last shifted-live physical row.

## 3. The additional actual reverse-core restrictions

The covector \(u\) belongs to \(M_3\) by genuine unary advancement. The [earlier reverse-band degree cap](../dirk14-width-twenty-unmarked-forward-core-weighted-coupling/README.md#3-the-k4-e1119-edge-has-its-double-gain-at-the-first-forward-step) gives \(M_3\subset U_r\) if \(k\ge3\): successive clock powers through the next three grades would otherwise push the numerator past its degree budget in \(M_6\), or, equivalently, the general band bound is \(M_j\subset U_r+\eta\mathcal P_{j-1-k}\). Thus \(d\) is an actual core clock and the local projection of \(u\) onto \(d\) has rightmost nonzero coordinate \(t\). More generally, \(u\) uses at most \(k-1\) labels in this case. Its nonzero clock-local pieces are independent and independent of \(q\), which has nonzero terminal coordinate while all those pieces have zero terminal coordinate. When the local core at \(a\) is one-dimensional, \(u\) vanishes on all physical rows at \(a\).

There is also a literal pair of higher-defect conditions without assuming \(k\ge3\). At \(t\) put \(\alpha=1-a,\ \delta=1-d\ne0,\ h=A_{tt}\). Using the single shifted suffix weight to read the true primitive and adding back the weight shift gives
\[
 \frac{D_j(t)}{b_t\delta^j}
       =\frac h\delta-\frac1j
          -\left(\frac{\alpha}{\delta}\right)^{j-1}
                       \left(\frac h\delta-1\right),\qquad j\ge1.  \tag{6}
\]
Here \(q_t=0\); the only added adjoint term is \(\lambda\alpha^{j-1}u_t\). In particular \(D_2(t)=0\). If \(D_3(t)=0\) also, subtracting the normalized \(j=2,3\) equations gives \(\alpha/\delta=1/3\) and \(h/\delta=1/4\). The normalized \(j=4\) expression is then \(1/36\), nonzero. Thus at least one of the original \(D_3,D_4\) is nonzero at \(t\). None of these necessary conditions eliminates the remaining singleton suffix by itself.

## Replay

Both exact modes verify the rank counts, the signed single-suffix defect algebra, and the \(1/36\) value by rational controls. The width-19 order transfer and the paid rank/core premises are pinned. This is a scoped mathematical proof, not a native Lean result.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
