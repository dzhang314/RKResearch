# Seven quadratic labels at eighth rank nine and reverse rank six are impossible

Let \(K\) have characteristic zero or \(103\). Consider an
original strictly explicit 25-stage Runge–Kutta tableau of
ordinary rooted order sixteen. Use \(F_j,E_j\) for its pure
and full spaces in rooted grade \(j\) (size minus one), and
\(L_j\) for its original reflected monomial flag. Put
\(c=A\mathbf 1,\ y=1-c,\ N=A^{\mathsf T}\), and let \(Y\)
act by diagonal multiplication by \(y\). Set, in the
original physical coordinates,
\[
                 s=Nb-yb,\qquad d=2N(yb)-y^2b.
\]
There is no such tableau with
\[
 \dim F_8=9,\qquad s=0,\qquad \dim L_6=6,\qquad
                         |\{y_i:d_i\ne0\}|=7.                 \tag{1}
\]
The seven values here are **numerical** labels of physical
nonzero \(d\)-rows. Repeated values, signed or zero
output weights, and the original origin are not silently
removed. This is a written dispatcher with pinned proofs,
not an unrestricted width-25 exclusion or a Lean endpoint.

## 1. Isolate the only possible extra annihilator support

The [original census](../erk16-width25-eighth-nine-backward-census/README.md)
gives \(b_t\ne0,\ y_t=d_t=0\) at the physical last row,
and
\[
 L_6=D_6=dK[Y]_{\le5}(y),\qquad E_8^\perp=D_6+K\ell,
 \qquad S_0=\{i:d_i=0\},\qquad J=\{i\in S_0:y_i b_i\ne0\}.
                                                               \tag{2}
\]
The full annihilator has rank seven. The offseed part
\(\ell|_{S_0}\) is independent of the representative
modulo \(D_6\) and a nonzero scaling does not affect
its support.

The [nonliteral terminal exclusion](../erk16-width25-eighth-nine-nonliteral-terminal-complete/README.md)
forces the literal \(e_t\in E_8\); that proof assumes only
\(f_8=9,\ s=0\) in the stated domains, not a particular
seed count. If \(\ell|_{S_0}=0\), then (2) shows that
the **entire** annihilator is seed-supported. The
[seed-only seven-to-fourteen theorem](../erk16-width25-eighth-nine-seed-only-seven-to-fourteen/README.md)
excludes it over every field with \(16!\ne0\), so in
particular here.

If the offseed part is nonzero but is **not** supported
wholly in \(J\) on one numerical clock, the
[literal offseed theorem](../erk16-width25-eighth-nine-literal-offseed-exit/README.md)
applies with the original rank-six ports in (2).
This includes an extra read at any offseed site outside
\(J\), even if all its other reads have the same clock.
It also includes support meeting different clocks in
\(J\). Thus the remaining offseed support is nonempty
and lies completely in \(J\) at one clock \(\xi\).

## 2. The genuine first-fit rank is two or three in the remaining case

By the [literal double jump](../erk-written-even-literal-all-fields/README.md)
and paid pure growth, \(f_5=5,\ f_6=6,\ f_7=7\).
The [paid clock-invariant outgoing gain](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean)
applies in each step as in the
[single-clock zero-fit proof](../erk16-width25-eighth-nine-literal-single-clock-zero-fit/README.md):
\(F_6=F_5+YF_5\) and \(F_7=F_6+YF_6\).
In the same proof \(dw\in D_6\) for \(w\in F_5\), since
the actual product annihilates \(E_8\) at size \(5+8+3=16\)
and has no offseed entries. Thus \(dw=dQ_w(y)\) with
\(\deg Q_w\le5\) and the fit is nonzero. Also
\[
           (bw)|_{S_0}=\lambda(w)\ell|_{S_0}
                                      \qquad(w\in F_7)
\]
by the actual \(bw\)-pairing of size at most \(7+8+1=16\).
The [inactive case](../erk16-width25-eighth-nine-literal-single-clock-inactive/README.md)
gives a nonzero fifth read on \(J\), so \(\lambda\) is
nonzero on \(F_5\). The [vertical case](../erk16-width25-eighth-nine-literal-single-clock-vertical/README.md),
with the established positive first fit and original
rank-six flag, says that \(\lambda\) kills the seed
kernel there. In particular it is a genuine graph
over the actual first polynomial space \(\mathcal Q\).

Let \(r=\dim\mathcal Q>0\). Evaluation through degree
six is injective on the seven distinct seed labels;
dividing by \(d_i\) is only on actual \(d_i\ne0\) sites.
The marked seed trace on \(F_6\) is exactly
\(\mathcal Q+Y\mathcal Q\). A polynomial of largest
degree \(q\) in \(\mathcal Q\) gives a new direction
of degree \(q+1\), so this trace has rank \(r+1\):
the actual pure rank gain itself is one. The kernels
of the seed traces in \(F_5,F_6\) are therefore equal,
of rank \(5-r\). They are invariant under \(Y\)
because a mark lies in \(F_6\) and preserves zero
seed reads. Applying the outgoing gain at \(j=5\)
to this original pure subspace gives
\(5-r+3\le6\), hence \(r\ge2\).

All \(Y\)-marks of polynomials of degree \(<q\) in
\(\mathcal Q\) already lie in \(\mathcal Q\): they lie
in \(\mathcal Q+Y\mathcal Q\) but have no coefficient
in the sole added degree-\((q+1)\) direction. Starting
from a nonzero polynomial \(Q_0\) of smallest degree
thus gives all consecutive marks up to degree \(q\).
They span, as subtracting them successively by leading
degree leaves only a polynomial in \(\mathcal Q\) of
degree less than \(\deg Q_0\), necessarily zero. Hence
\[
           \mathcal Q=Q_0K[Y]_{\le r-1},\qquad
                            \deg Q_0\le6-r.
\]
On \(F_6\), the augmented seed-and-\(\lambda\) trace
has rank at most \(r+1\) by the actual one-rank
step, and its seed projection already has rank
\(r+1\); it remains a graph. Since \(\lambda(Yw)=
\xi\lambda(w)\), induction on the actual consecutive
marks gives
\(\lambda(Q_0R)=\lambda(Q_0)R(\xi)\) through
\(\deg R\le r-1\). In particular \(\lambda(Q_0)\ne0\).

If \(r\ge4\), the three seed polynomials
\(Q,\ YQ,\ Y^2Q\) with \(Q=(Y-\xi)Q_0\)
are all realized by genuine fifth lifts with zero
\(\lambda\). For each lift the products \(ybw,y^2bw\)
have no offseed entries and belong to \(E_8^\perp\)
at sizes at most \(5+8+3=16\), hence belong to \(D_6\).
Comparing the two products on the actual seed labels
gives an ordinary partner \(P\) of degree at most
four, with \(ybQ(y)=dP(y)\) on the seeds.
Comparison between the successive three lifts gives
their partners \(P,YP,Y^2P\) by the same injectivity
through degree six. Thus \(\deg P\le2\), while
\(\deg Q\le3\). This nonzero cubic pair satisfies all
actual hypotheses of the [paid cubic transpose veto](../erk16-width25-eighth-nine-terminal-band-positive-ingress/README.md#1-why-the-stopped-ports-survive-the-missing-terminal-axis):
its contrast \(V=ybQ(y)-dP(y)\) is supported on \(J\).
As in the [literal offseed port verification](../erk16-width25-eighth-nine-literal-offseed-fit/README.md#2-earn-the-ports-before-applying-the-affine-rank-argument),
the reverse primitive of \(bD(y)\) has discrepancy
in \(L_6\) for \(\deg D\le6\), and \(N(dM(y))\in L_6\)
for \(\deg M\le4\). By (2) both vanish at each
original \(J\)-receiver. For \(D=YRQ,\ M=RP\),
these bounds pay every cubic test through \(\deg R=2\).
The ordinary signed moments are paid separately by
the order and the signed seed moments. Thus the cubic
veto applies, proving \(r\le3\).

## 3. Dispatch the surviving graph ranks without altering the tableau

* For \(r=3\), the [rank-three single-clock graph theorem](../erk16-width25-eighth-nine-literal-single-clock-graph-three/README.md)
  applies directly. Its active graph and physical
  seven-label hypotheses have all been earned above.
* For \(r=2\), either \(\xi\) is a seed label with
  \(Q_0(\xi)\ne0\), a seed label with \(Q_0(\xi)=0\),
  or not a seed label at all. These are excluded
  respectively by the [shared active](../erk16-width25-eighth-nine-literal-single-clock-graph-two-shared/README.md),
  [shared inactive](../erk16-width25-eighth-nine-literal-single-clock-graph-two-shared-inactive/README.md),
  and [unshared physical own-stop](../erk16-width25-eighth-nine-literal-single-clock-unshared-own-stop/README.md)
  results. The two shared alternatives refer to
  numerical coincidence, not to identifying their
  physical sites.

The branches exhaust (1). In the state
\(f_8=9,\ s=0\), the parallel rank-seven flag and the
rank-six flags with eight or more seed labels are not
covered by this dispatcher. Only its seed-only component
has the larger all-paid scope stated in its own theorem.
