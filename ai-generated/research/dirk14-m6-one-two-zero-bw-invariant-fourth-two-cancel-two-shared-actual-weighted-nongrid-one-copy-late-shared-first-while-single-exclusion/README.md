# Real DIRK14 M6 (1,2): a first shared head before the second copy needs at least two earlier exteriors

**Scope.** Original real ordinary order-14 lower triangular
Runge–Kutta on 19 physical stages, full \(E_{11}\),
actual M6 double gain, \((k,z_{\rm rank})=(1,2)\),
nonzero numerical \(q\)-pools, genuine nonlocal cubic,
zero numerical \(bw\)-pools, true \(F_4=U_f\), and
\(h=e=2\) with both genuinely mismatched fixed
proper shared heads. Use the actual one-copy-late
chronology, \(p<i_3<j\) forward, with the two
opposite ordinary-live copies at the distinct nongrid
clock. Assume a shared proper head occurs before the
second copy \(p\) in reverse. Then the first such
shared head must be preceded in reverse by **at
least two** off-pair signed-only exteriors.
The case in which the shared head follows the second
copy, or two or more exteriors precede it, is not
excluded. No unrestricted stage conclusion is made.

## 1. A genuine first shared head without a second copy

The
[original chronological reduction](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-one-copy-late-no-exterior-through-sixth/README.md)
places all six proper weighted rows before every
signed-only raw and before the second copy in true
reverse order. Let \(a\) be the first actual shared
signed-only head in reverse; its own ordinary
counterpart at the same numeric clock is thus
already present, actually separate.
Assume first that **no exterior** precedes this
head. Through that physical row the only signed-only
raw is this actual head, and only the first signed
copy \(j\) has appeared.

Write \(N=A^{\mathsf T},v=b,y=1-c,z=1-\theta\),
and \(D_t=d_t/v_t\) at the proper weighted rows.
As in the
[original proper signed support](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-proper-both-mismatch-class-reverse-tail/README.md)
§1, all these actual ratios are nonzero. The terminal
has \(y=d=\ell=0\). Let \(T\) be the five proper
labels other than \(a\), and \(C_t\) the anchored
ordinary degree-five cardinal on \(T\). For any
\(\pi\) of degree at most two, put
\[
             P(y)\coloneqq(y-a)\sum_{t\in T}D_t\pi(t)C_t(y).
\]
Its degree is at most six and it is anchored at zero,
with \(P(a)=0\). The actual source
\(vP-d(y-a)\pi\) agrees to zero throughout the prefix
except possibly at \(j\), whose value is canceled by
the **single existing** \(\ell_j\ne0\).
Thus after the genuine scalar multiple of \(\ell\)
is subtracted, the whole source and its actual
advance vanish there. Its paid comparison is
\(vIP+dR_4+\gamma\ell\), with \(\deg R_4\le4\),
since the signed multiplier is at most cubic.
At the literal shared signed-only head it forces
\(R_4(a)=0\); at the separate genuine ordinary
proper at \(a\) this forces \(IP(a)=0\).
No forced root at the single copy is used.

On the other five proper rows
\(IP(t)=-D_t(t-a)Q_3(t)\) for \(\deg Q_3\le3\).
Define \(V_t\coloneqq D_t\),
\(\Delta_t\coloneqq\prod_{s\in T,s\ne t}(t-s)\),
and \(\lambda_t\coloneqq1/[V_t(t-a)\Delta_t]\).
The fourth divided difference gives
\(\sum_t\lambda_t IP(t)=0\).
Taking \(\pi=1,y,y^2\), the shared ordinary
read \(IP(a)=0\) gives three fixed homogeneous
linear restrictions on the five components of
\(V\). The checked pivot is a unit, leaving only
two coordinates for \(V\), while \(\lambda\)
has five. The divided read gives three bilinear
equations; four further bilinear equations
are the reciprocal agreements for
\(\lambda_t V_t(t-a)\Delta_t\).
Thus seven bilinear forms times all ten
bidegree-\((1,1)\) monomials give a 70-by-45
coefficient matrix in bidegree \((2,2)\).

For each of the six fixed choices of \(a\),
the replay gives full rank 45 and a nonzero
linear pivot over each of the complete split
primes 202751 and 202987. These are fixed
coefficient tests only, so the rank holds in
characteristic zero. All bidegree-\((2,2)\)
monomials would vanish at an actual solution,
contradicting nonzero coordinates of its
\(\lambda,V\) groups. There is no
normalization by an unknown coefficient.

## 2. Exactly one preceding exterior gives a different paid root

If exactly one genuine exterior \(X\) precedes
the first shared head \(a\) in reverse, through
the latter there are two signed-only raws,
\(X\) and that actual shared head. Denote
\(x=y_X\), and leave the second copy still
strictly later. For \(\pi\) affine replace
\(V_t\) by the effective \(D_t(t-x)\) and
use \(P=(y-a)\sum_t V_t\pi(t)C_t\).
Match the signed source \(d(y-a)(y-x)\pi\)
through that prefix, paying the same single-copy
\(\ell_j\) correction for the full raw value.
Both signed-only reads force their respective
roots of \(R_4\), at \(a\) and at \(x\). The
ordinary shared read still gives \(IP(a)=0\).
The resulting cubic-or-lower signed quotient
has degree at most two after both roots are
divided out. In particular on \(T\) its exact
equations are
\(IP(t)=-V_t(t-a)Q_2(t)\).
These are precisely the one-shared case of
[the 90/90 bilinear-rank proof](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-one-copy-late-shared-only-before-repeat-exclusion/README.md)
§2: two fixed linear \(V\) conditions and
two divided reads for each affine test, with
reciprocal weights \(1/[V_t(t-a)\Delta_t]\).
That fixed rank does not refer to \(z\) or \(x\),
and its old pair-root mechanism is not imported.
Here the two genuine physical signed-only roots,
not an imagined second copy, pay the full
quadratic quotient. The exterior may have
\(x=0\); every needed \(t-x\) remains nonzero.
Therefore exactly one preceding exterior is
also impossible.

Both modes independently reconstruct the
new 45-column rank, using FLINT primitives/rank
or Gaussian ordinary moments and independent
integer modular elimination, respectively.
The one-exterior transfer uses the already
proved 90-column parent. All actual comparisons
retain the original physical stage order.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
