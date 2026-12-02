# Real DIRK14 M6 (1,2): two artificial clock-contact second-rate fibres are impossible

**Scope.** Real ordinary order-14 DIRK on 19 physical stages, full
\(E_{11}\), original M6 \((1,2)\), nonzero numerical \(q\)-pools,
nonlocal cubic \(d\), zero \(bw\)-pools, \(F_4=U_f,\ h=e=2\)
with two true mismatches, and the actual both-late nongrid chart.
All three true proper predecessors of the actual second signed
copy \(p\) are before the first copy \(j\) in reverse; the single
ordinary-zero exterior is between \(j,p\). Normalize the first
proper clock to 1; write the next two proper clocks \(b,c\), the
true signed pair clock \(z\), and the three proper rates \(1/6,U,V\).
In the **regular** \(R(U,z)=0\) branch of the
[paid local fourth norm](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-three-proper-fourth-local-norm-with-debit/README.md),
we exclude exactly the two rates
\[
 \alpha=\frac{b(2b-c)(b-c)}{6(c-1)(c-2)},\qquad
 \beta=\frac{b^2(b+c)}{6(c+1)} .
\]
No claim concerns the entire \(R\)-branch or a stage bound.

## 1. Exact forbidden roots

Clocks \(1,b,c\) are distinct positive proper clocks in physical
order. If \(c=2\), the numerator of the defining equation for
\(\alpha\) is \(2b(b-1)(b-2)\ne0\). Thus the defining relation
cannot occur at that pole. Also \(c+1\ne0\). Write
\[
 L_* = 2b^3-3b^2c+bc^2-6(c-1)(c-2)U.
\]
The exact local coefficient table, with its ordinary original
\(F_n(U,V)\), gives
\[
 F_n(U,0)=c^4(b-1)U L_*/72,\qquad L_*\mid R(U,c),\qquad
 R(U,0)=c(b^2-6U)(b^3-6U)(b^2(b+c)-6(c+1)U).
\]
These are exact characteristic-zero polynomial identities,
including the exact division at \(c\). At \(U=\alpha\), the
true \(V\ne0\) and true \(z\ne c\) permit removing these two
exact roots. Hence \(V=-[V]F_n/[V^2]F_n\) and
\(z=-[z]R/[z^2]R-c\). At \(U=\beta\), the exact root \(z=0\)
is forbidden and \(z=-[z]R/[z^2]R\); retain both \(F_n\)
roots. Every divided leading coefficient is a unit at all
complete proper places. Neither root is dropped based
on a modular factor alone.

## 2. Actual two-cut contradiction

The first signed copy's true rate is \(W=-M_0/B_z\) by the
genuine low fourth filter, with \(M_0B_z\ne0\). Set
\(T=(1,b,c,z)\), and use the actual four-clock positive
moment solutions \(g_t(x)\) and genuine lower adjoints
\(H,K_1\) of the local norm. At its unassigned actual clock
\(X\), the \(d_X\)-live, ordinary-zero exterior must satisfy
\[
 B(X)=0,\quad
 B(x)=K_1(x)-xH(x)-\sum_{t\in T}(t-x)D_tg_t(x).
\]
This is the actual \(N((y-X)d)\), with its own diagonal
killed and the first, but not second, signed copy available.
Separately the original scalar \(q_5=y\prod_{t\in T}(y-t)\)
has cubic adjoint \(J_3\). It vanishes at \(X\) by the literal
zero scalar input there, and at \(z\) by adding the two
original copy equations (opposite ordinary and local
terms, nonzero original \(d\) pool). Since \(X\ne z\),
the degree-at-most-two polynomial \(Q=J_3/(x-z)\) has
root \(X\), with true proper samples
\(-I q_5(t)/(D_t(t-z))\) at \(1,b,c\). The padded
\((2,3)\) determinant of \(Q,B\) must vanish. These are
the independent tests of the
[repaired base-point proof](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-three-proper-fourth-copy-interposed-basepoint-local-debit-repair/README.md)
§2. No exterior mean or residue at \(X\) is used.

At both complete split primes every one of the 120 ordered
proper triples is checked. The two rate poles, every
divided leading coefficient, true fixed clock difference,
and fourth pivot are units at every place. At \(U=\beta\)
the actual quadratic \(F_n\) is monic after dividing by a
unit; all 240 degree-counted residues of \(V\) include every
characteristic-zero possibility. Both exact modes find
nonzero padded determinant in all 120 and 240 places,
respectively, per prime. No withdrawn manifest, Lean, or
numerical fit is used.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~

