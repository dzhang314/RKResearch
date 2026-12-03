# Real DIRK14: the original M6 (1,2) cell cannot have zero ordinary head pools

**Exact conclusion.** Consider an original real ordinary order-14
Runge–Kutta tableau with 19 physical stages and lower triangular
\(A\) (zero diagonal entries allowed). Suppose \(E_{11}\) is the
whole stage space, the genuine double gain is \(E_7\to E_8\)
(the \(M_6\) placement), and the actual reverse and forward
clock-invariant core dimensions are \((k,z)=(1,2)\).
Let \(w\) be the actual forward head in the original rank
flags. Then
\[
           \mu_{bw}(t)\coloneqq\sum_{i:\,c_i=t} b_i w_i
\]
cannot vanish at every numerical clock \(t\).
No assumption is made about individual ordinary weight signs,
the physical support of the actual cubic adjoint \(d\), numerical
clock order, or repeated input or terminal clocks.
This conclusion is **not** an exclusion with nonzero
\(\mu_{bw}\), of another rank cell, or of width 19 in general.

## 1. Reduce the original tableau to one literal indicator and one localized line

Suppose all \(\mu_{bw}\) vanish. The
[original zero ordinary-head flag split](../dirk14-m6-one-two-zero-bw-escaping-fourth-complete/README.md)
gives \(F_4=U_f\), \(f_5=3\), \(d\notin U_r\), and some
nonzero actual numerical \(q\) pool. This reduction covers
the other actual fourth/fifth ranks and local \(d\);
there is no further common-root or chronological premise.
The [original rank flags](../dirk14-width-nineteen-full-eleven-dispatch/README.md)
give \(c=A1\), \(Ac=c^2/2\), and the genuine low shifts. In
particular, putting \(H_j=Ac^j-c^{j+1}/(j+1)\), one has
\[
 H_2,H_3,AH_2\in F_4,\qquad AF_4\subset F_5,\qquad H_4\in F_5.
\]
The [invariant fourth clock bound](../dirk14-m6-invariant-fourth-two-nonzero-core-clocks/README.md)
places the two lines of \(U_f\) at exactly the first two
distinct nonzero clock debuts in **physical** forward order,
each active at its literal debut.

The [actual class-trace argument](../dirk14-m6-one-two-zero-bw-actual-core-class-exclusion/README.md)
rules out the possibility that both core-clock traces are
coordinate-class algebras. Only the clock \(\theta\) of
the single reverse-core line can have a different trace,
so it is one of those two forward core labels. At the
other, \(\sigma\), the numerical trace is the full space
on its physical rows: the reverse-core line has no entry
there, so every class is a singleton. Section 2 of the
class-trace argument proves that the one-dimensional local
\(U_f\) is spanned by an actual class indicator (rather
than merely contained in the full local trace). Together
with activity at the \(\sigma\)-debut this makes it the
literal indicator of that one row. The \(\theta\)-line
can still have unequal entries or zeros away from its
debut. Thus on the unmodified tableau
\[
                    F_4=\mathbb R e_\sigma+\mathbb R g ,
\]
where \(e_\sigma\) is the literal singleton just identified,
and \(g\) is supported on the \(\theta\)-block and has nonzero
\(\theta\)-debut entry. In particular \(e_\sigma\) need not
be a scalar-cardinal vector at its numerical clock.

The [original Gram and pool argument](../dirk14-m6-one-two-live-q-gram-single-exception/README.md)
gives pointwise \(bU_f=0\) in this zero-\(bw\), nonlocal-\(d\)
case and positive pooled ordinary mass at all six distinct
proper fixed Lobatto clocks (Sections 3–4). After excluding
the \(\theta\)-block, at least five such clocks remain.
At each remaining clock some ordinary-live physical row
is outside the singleton mask, since the weight at its
one row is zero. This earns at least two distinct nonzero
outside clocks without positing any individual positive
weight or excluding numeric repeats of \(\sigma\).

## 2. The original first outside row makes the localized line an indicator on the needed prefix

Apply the
[one-indicator, one-local-line obstruction](../dirk-one-indicator-one-local-mask-fifth-rank-obstruction/README.md)
to \(U=F_4,\ W=F_5\). The following are the actual
first-row guards in this application. Let \(a,b_*\) be
the first two distinct nonzero clocks on rows outside
the \(\theta\)-block and the one \(\sigma\)-mask row.
They follow the \(\theta\)-debut. Indeed, if \(\sigma\)
is first, each repetition of \(\sigma\) before any
second distinct nonzero label has \(H_2=\sigma^3/6\)
by the true \(C(2)\) read, and hence cannot lie outside
its singleton mask. If \(\theta\) is first there is
nothing to check.

At the first outside row \(a\), write \(s_a\) for its
literal tap to the singleton, not to all rows with
numerical clock \(\sigma\). If \(Ae_\sigma\in U\), then
\(s_a=0\), and the paid cubic with roots \(0,\theta,a\)
forces \(a=2\theta\). Otherwise let \(\gamma\) be the
unique scalar with \(H_4-\gamma Ae_\sigma\in U\).
If \(s_a=0\) in this second case, the same cubic again
forces \(a=2\theta\). But its clock multiple has zero
discrete input, zero quartic discrepancy
\(\gamma s_a\), and nonzero primitive
\(a^4(5\theta-3a)/60\). Thus \(s_a\ne0\) in this case.

For \(a\ne\sigma\) the distinct-label cardinal gives
\[
       s_a=\frac{a^3(2\theta-a)}
                   {12\sigma(\sigma-\theta)(\sigma-a)} ,
\]
so \(2\theta-a\ne0\) before it is divided out.
If \(a=\sigma\), the physical tap to the singleton
is still \(s_a\), distinct from the same-clock aggregate
that includes the new row's own diagonal. The cubic is
zero on both these inputs without any tap assumption.
It gives \(a=\sigma=2\theta\), and its clock multiple
now forces \(\gamma s_a\ne0\). No factor \(a-\sigma\)
is divided out in this case.

On any \(\theta\) row through the physical \(b_*\)-debut,
normalize \(g\) by its actual \(\theta\)-debut entry.
Subtract the calibrated quadratic and cubic equations
there, keeping separate the singleton tap and the sum
of taps to prior nonmask \(a\)-rows. Denote their
coefficients by \(B_j(\sigma),B_j(a)\), with
\(B_j(x)=x^j-\theta^{j-1}x\), and put
\(C_j=\theta^{j+1}(1/2-1/(j+1))\). If \(Ae_\sigma\in U\),
the calibrated singleton coefficient already vanishes;
the two reads force the remaining aggregate to vanish
because \(a(a-\theta)(a-\theta/2)\ne0\) at \(a=2\theta\).
Otherwise the genuine \(H_4-\gamma Ae_\sigma\) supplies
the third calibrated read. For rows \(j=2,3,4\), the
signed determinant in column order
\((C_j,\,B_j(\sigma)-\mathbf 1_{j=4}\gamma,\,B_j(a))\)
is exactly
\[
 \begin{cases}
 \displaystyle
 \frac{a\sigma\theta^3(\sigma-a)(\theta-a)^4(\sigma-\theta)}
                  {10(2\theta-a)},& a\ne\sigma,\\
 \displaystyle\gamma\theta^6/2,& a=\sigma=2\theta.
 \end{cases}
\]
Both branches are nonzero by the preceding guards.
Thus all normalized \(g\)-entries in this actual
\(\theta\)-prefix equal one. This statement holds only
on the needed prefix; no equality is imposed on later
entries.

The true low identities restrict to the principal
physical prefix by lower triangularity. Hence it
now has two literal indicator masks and at most
one additional fifth direction. The
[two-indicator primitive obstruction](../dirk-two-indicator-mask-one-fifth-direction-obstruction/README.md)
uses the same \(a,b_*\) and the paid tests
\(P=x(x-a)(x-b_*), xP\). They would give proportional
primitive rows, but their determinant is
\(a^3b_*^3(a-b_*)^3/120\ne0\).
This contradicts the original hypotheses.
No original stage is removed, no actual weight is
pooled into a new tableau, and \(d\) is not projected.

## 3. Remaining original M6 (1,2) cases

The [original M6 \(q\)-pool dispatcher](../dirk14-m6-original-zero-numerical-pools-complete/README.md)
already proves some numerical \(q\) pool is nonzero.
The present proof therefore leaves only live numerical
\(q\) **and** \(bw\) pools. At those original ranks the
[Gram reduction](../dirk14-m6-one-two-live-q-gram-single-exception/README.md)
limits the number of head labels to 11–14, or 12–14
if there is no headless clock with a nonzero \(q\) pool.
The actual fifth ranks satisfy \(3\le f_5\le4\).

| Actual cubic \(d\) | \(f_5\) | Live-\(bw\) coverage |
| --- | --- | --- |
| \(d\notin U_r\) | 4 | Entire case independently excluded by the [saturated nonlocal proof](../dirk14-m6-one-two-live-bw-saturated-nonlocal-complete/README.md), without a fourth-head premise. |
| \(d\notin U_r\) | 3 | Not dispatched here. The [eleven-head profile](../dirk14-m6-one-two-eleven-head-rational-pool-profile/README.md) also applies at this rank, but is not an exclusion. |
| \(d\in U_r\) | 3 or 4 | Not dispatched in general. The [eleven-head anomaly proof](../dirk14-m6-one-two-eleven-head-low-anomaly-exits/README.md) excludes its listed genuine fourth-head subcases; the other local-\(d\) geometries are not inferred from them. |

The document adds a written original-tableau proof and
exact scalar replays, not a Lean proof. In particular
it does not change the unrestricted real DIRK14
stage interval **19–21**.

## Replay

From this directory, with public inputs in the same
research tree (or with colon-separated absolute research
roots in \(\texttt{RK\_M5\_INPUT\_ROOTS}\)):
~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
Each mode verifies all direct pins and original byte
entries. It reruns both scalar obstruction packets
in the selected exact backend; these check their
respective signed determinants, not the entire
original-tableau flag argument by computation.
