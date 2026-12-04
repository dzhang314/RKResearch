# Real DIRK14: no shared proper headed carrier has four distinct amplitudes

**Theorem (scoped).** An original real ordinary lower triangular 19-stage Runge–Kutta tableau of order 14 cannot have all of: full \(E_{11}\), actual \(M_6(2,2)\), both numerical \(q,bw\) pools live, twelve actual heads, an escaping fourth, unique proper formal \(a\) headed, and a genuinely headed proper \(\theta\ne0,1,a\) shared by \(d,e\) on four distinct physical amplitudes. The additional first \(h\) singleton at \(\theta\) is allowed in the premises and does not evade the exclusion. This is not an unrestricted width-19 theorem or an exclusion of the equal-amplitude shared pair, the opposite \(h\) pair, or isolated \(d\).

**Proof.** Use the [exact affine weight split on the four amplitudes](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-shared-four-amplitudes/README.md). The carrier amplitudes \(v_i\) are real and pairwise distinct. For the last forward amplitude \(p\), write \(C=b_p/d_p\ne0\). On these four actual raws
\[
            b_i\bigl(f(\theta)+g(\theta)v_i\bigr)=d_i(L+Bv_i),
                   \qquad B\ne0.
\]
The split uses the actual nonzero ordinary square read and shows that the three rows remaining after the inverse \(p\) compensation either have all three adjusted weights \(\beta_i=b_i-Cd_i\) nonzero, or exactly one nonzero. The latter occurs only if the affine factor has a root at an actual retained carrier; that root is the unique weighted row, and the other two are genuinely pure in the inverse bank. The [retained affine root exclusion](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-retained-root-complete-exclusion/README.md) rules out this case, including all three literal ordinals of its weighted row.

The [all-weighted causal exclusion](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-all-weighted-complete-exclusion/README.md) rules out the other case. It retains both a possible root at the removed pivot and the possibility \(g(\theta)=0\), including its zero reciprocal in the late pair comparisons and the separate early pole proof. The actual split is exhaustive, so no such shared four-amplitude carrier exists.

## Replay

Both stdlib modes verify the exact manifests of the two endpoints and their original split. They test all three affine-root locations (none, removed, retained) and the zero-slope case. No Lean or unconditional interval improvement is claimed.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
