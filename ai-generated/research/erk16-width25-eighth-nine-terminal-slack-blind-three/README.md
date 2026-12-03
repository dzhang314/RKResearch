# Blind rank three is impossible in the nonliteral eighth-rank-nine chart

Let an original strictly explicit 25-stage tableau have ordinary
rooted order sixteen over a field of characteristic zero or
characteristic \(103\). Use grades equal to rooted size minus one;
write \(c=A\mathbf1,\ C=\operatorname{diag}(c),\ y=1-c,\ N=A^T\),
\(s=Nb-yb,\ d=2N(yb)-y^2b\), and let \(o,t\) be the original first
and final stages. Suppose
\[
 f_8=9,\qquad s=0,\qquad \dim L_6=6,\qquad e_t\notin E_8.
\]
For \(G=\{j\notin\{o,t\}:d_j=y_jb_j=0\}\) let \(\mathcal H\) be the
carrier supported on \(G\cup\{t\}\) whose original \(b\)-mass is zero.
Then \(\dim\mathcal H\ne3\). This is a scoped exclusion; it does not
close larger blind rank, a literal terminal, or another reverse flag.

## 1. Original ranks and the fourth-grade mask

Write \(h=\dim\mathcal H=|G|\) (the terminal has \(b_t\ne0\)),
\(m=|\operatorname{supp}d|\), \(S=\{y_i:d_i\ne0\}\) and \(n=|S|\).
The [rank-nine census](../erk16-width25-eighth-nine-backward-census/README.md)
gives \(n\ge7\), \(b_t\ne0\), \(y_t=d_t=0\), and
\((E_8^\perp)_{t=0}=dK[Y]_{\le5}(y)\).
The [positive fit ingress](../erk16-width25-eighth-nine-terminal-band-positive-ingress/README.md)
gives true fifth-fit rank one or two. Its kernel is
\(F_5\cap\mathcal H\); rank one would give \(f_5=5\), hence \(h\ge4\).
In rank two \(h=3\) forces \(f_5=5\). The
[saturated rank-two exit](../erk16-width25-eighth-nine-saturated-rank-two/README.md)
removes \(m\ge16\). If \(n=7\), each \(d\)-pool is zero, so
\(m=14\) or \(15\); the census gives \(f_6=6\). If \(n\ge8\), then
\(n\le14\) would give zero \(d\)-pools by the paid degree-at-most-13
Lagrange tests and \(m\ge2n\ge16\). Thus here \(n=m=15\).
If \(f_6=7\), strict growth requires \(f_7=8\); the
[fifteen-singleton sixth-fit exit](../erk16-width25-eighth-nine-fifteen-sixth-fit/README.md)
excludes it in the stated domains. Hence \(f_6=6\) in both branches.

The actual fifth pair is a base \((Q,P)\) of degrees at most \((4,3)\)
and its first \(Y\)-mark. At least one degree saturates by the paid
cubic veto of the positive ingress. That ingress gives
\[
 F_6=F_5+CF_5,\qquad F_5\cap\mathcal H=F_6\cap\mathcal H=\mathcal H ,
\]
with \(\mathcal H\) invariant under \(C\). Refunding the actual lower
clock marks gives paired bounds \((4,3)\) in \(F_4\), \((3,2)\) in
\(F_3\). Thus \(F_3\subseteq\mathcal H\), and the \(F_4\) fit has
rank at most one, on the base line. Strict growth gives
\(f_3\ge2,\ 3\le f_4\le4\). If \(f_4=3\), then \(f_3=2\):
invariance of \(F_3\) would give two outgoing ranks; otherwise
\(F_4=F_3+CF_3\subseteq\mathcal H\), hence equality and invariance
of \(F_4\), which instead gives two incoming ranks. These are
the [paid pure Hermite gains](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean)
at grades three/four. Thus \(f_4=4\) and
\(F_4=\mathcal H+Kw\) for the actual fourth lift \(w\) of \((Q,P)\).

Let \(V=ybQ(y)-dP(y)\) be the actual contrast, \(M=\operatorname{supp}V\),
\(v\) its numerical label count, and \(q(X)=Q(1-X)\).
For clarity, \(M\) is supported on \(J=\{i:d_i=0,\ y_i b_i\ne0\}\).
Choose \(g\in\mathcal H\) with the actual blind reads of \(q(c)-w\).
Then \(\theta=q(c)-w-g\in E_4\) vanishes on the seed and blind
rows and equals \(q(c_i)\ne0\) on \(M\). Indeed \(w\in F_4\)
vanishes on \(J\) by the
[compensated visibility proof](../erk16-width25-eighth-nine-one-clock-leakage/README.md).
Outside \(M\) the only possible support is \(t\) and an
unassigned dead origin when \(Q(1)\ne0\): a seed origin has
\(Q(1)=0\) by its pure read, and a live zero-seed origin with
\(Q(1)\ne0\) is itself a contrast. No terminal axis or individual
blind weight assertion is used.

For \(\deg R\le2\), the paid forward primitive gives
\[
 A(R(c)\theta)-I_{0,c}(Rq)\in F_7 .                           \tag{1}
\]
The scalar primitive has integrand degree at most six, and the actual
two pure inputs after multiplication have grade at most six. If
\(f_7=7\), the correction has zero read on all \(J\), by the single
sixth-to-seventh step. If \(f_7=8\), the same visibility proof
gives single-clock leakage. Test its singleton mask with \(\theta\)
if there is no dead origin term, or \(C\theta\in E_5\) to kill that
term. The latter remains nonzero at each of the relevant **nonzero
forward singleton** contrast clocks. The annihilating product uses
\(Y\theta\), or \(YC\theta\), so the terminal contribution is zero.
Thus (1) has zero correction at those receivers even in a double
seventh step. The multiplier in (1) itself still uses \(\theta\),
not a new primitive of degree seven.

The actual reverse law uses only the terminal-zero cover:
\[
 (N(R(y)V))_i=b_i I_{0,y_i}(YRQ)\quad
 (d_i=0,\quad\deg(YRQ)\le6,\quad\deg(RP)\le4).
\]
Consequently the true latest contrast and the latest contrast of
a different clock give the stops \(1,Y\) and \(Y-a\), respectively,
where \(a\) is the latest reflected clock. The last multiplier
kills every later physical repeat with that clock. The original
global law \(\sum_i R(y_i)V_i=I_{0,1}(YQR)\) pays every multiplier
of degree at most ten, by the separate \(Q\)- and \(P\)-degree
bounds. All scalar proofs below use only these ingredients, not
the full-eighth physical hypotheses of their original applications.

## 2. Fifteen singleton seed labels

When \(n=m=15\), the count \(15+3+|M|+1\le25\) gives \(v=5\)
or \(6\). At six all contrasts are physical singletons, and the
origin must be seed or contrast. In the seed-origin case (1), with
\(1,X,X^2\) at the first contrast \(u\) and \(X-u,X(X-u)\) at the
first different contrast, pays the [cubic forward veto](../erk16-paid-physical-weak-ingress/README.md)
for \(q=XL\), \(\deg L\le3\). There is no extra origin term.
In the true-origin case the first two nonzero and last contrast
clocks \(u,a,z\) are distinct and nonunit. The masks \(X,X^2\) at
\(u\) and \(X(X-u)\) at \(a\) give the two left outer and single
inner stops. The two right outer stops are the unmasked latest
reverse reads; the original \(XZ_5X^j,\ j=0,\ldots,4\), where
\(Z_5\) is the hull of the five nonzero forward contrasts, give the
five beta moments. These are precisely the
[six-contrast scalar exit](../erk16-width25-six-contrast-one-inner/README.md)
in both domains.

At five numerical contrasts, there is at most one spare physical
row. If \(Q(1)=0\), the five labels avoid the reflected endpoints.
Use their degree-five hull times powers through five and the three
reverse ports above. The [root-one scalar exit](../erk16-width25-five-contrast-root-one-reverse-only/README.md)
does not require distinct physical contrast rows or any divided lift.

Now suppose \(Q(1)\ne0\). If the origin is a true contrast and a
nonzero forward contrast clock is repeated, there is no spare for
a second numerical-zero contrast. All later contrast clocks are
outside zero and one in forward orientation; the original latest
two different clocks are therefore internal as required. The three
ordinary reverse stops and the hull \( (1-Y)Z_4 \) times powers
through five give the
[direct \(103\) reverse-only proof](../erk16-width25-five-contrast-reverse-only-103/README.md)
and its [characteristic-zero transfer](../erk16-width25-five-contrast-reverse-only-charzero/README.md).
Their scalar hypothesis is unaffected by the single repeat.

In every other case with \(Q(1)\ne0\), all nonzero forward contrasts
are physical singletons: if the origin is unassigned it is dead and
uses the spare, and otherwise only a repeat at zero remains possible.
The actual forward receivers needed below are nonzero singletons,
and so (1) has zero correction there. If numerical forward zero
occurs in \(M\), the first encountered nonzero clock \(u\) and first
clock \(a\) outside \(\{0,u\}\) give the masks \(X,X^2\) at \(u\)
and \(X(X-u)\) at \(a\); they kill earlier zero-clock contrasts and
any extra dead origin. Together with the true reverse stops and
the moments for \(XZ_4X^j,\ j=0,\ldots,5\), apply the
[numerical-zero scalar exit with arbitrary repeats](../erk16-width25-five-label-zero-clock-arbitrary-repeats/README.md).
If zero is not a contrast, the same two left outer masks at the
first contrast, the two right outer ports at the last, and the
degree-five contrast hull times powers through five give the
[five-nonzero scalar exit](../erk16-width25-dead-origin-five-nonzero/README.md).
In particular no use of a forward correction at a repeated
zero-clock index is made.

## 3. Exactly seven distinct seed labels

The [seven-fibre proof](../erk16-width25-eighth-nine-seven-label-fibre-kernel/README.md)
earns \(f_7=7\), that all sites in \(J\) have **physically distinct**
clocks, and that a numerical forward zero there can only occur at
the original origin. It also earns
\[
 W=F_7+CF_7=F_8\cap\ker\Theta,\qquad\dim W=8 ,
\]
with \(\Theta\) the seven independent signed seed-fibre rows, and
\(W\) null on \(J\). The single advances give \(F_5+CF_5=F_6\),
\(F_6+CF_6=F_7\), by paid outgoing gains. Thus the original
seed trace of \(W\) is the set of reads \(Q(\alpha)p(\alpha)\)
on each physical seed at label \(\alpha\), for \(\deg p\le4\).
Writing \(s_\mathrm{act}\) for the count of seed labels with
\(Q(\alpha)\ne0\), its rank is \(\min(5,s_\mathrm{act})\).
The seed kernel lies in \(\mathcal H\): the pure origin is zero,
\(J\) is zero, and the remaining coordinates satisfy the zero
\(b\)-mass condition. As \(h=3\), \(s_\mathrm{act}\ge5\).

The disjoint count gives \(v=5,6,7\), with \(v=|M|\).
At five, use the same two forward/global systems for numerical
zero or all-nonzero as in Section 2. Here every needed read is
zero by the single seventh advance, whether or not \(Q(1)=0\).
At six, an origin outside contrast with \(Q(1)=0\) gives the
forward cubic veto: its possible residual origin value in
\(\theta\) is actually zero. A true contrast origin gives the
same four outer and one left inner tests and five beta moments
as the six-contrast scalar exit above; that scalar proof does not
count seed rows.

There remains \(v=6\) with a truly dead origin and \(Q(1)\ne0\),
or \(v=7\). Both saturate all 25 rows with \(m=14\), counting the
dead origin separately in the first case. Each true contrast
label has a nonzero signed \(yb\)-pool: its only nonseed
contributor is that original contrast, and any seed contribution
there sums to zero, by \(Q\ne0\) and the original zero \(d\)-pool.
Every further nonzero \(yb\)-pool is seed-only where \(Q=0\),
so there are at most two extra labels. At least eight nonzero
\(yb\)-pools are required by the paid weighted Cauchy Gram:
otherwise their hull of degree at most seven would have all
moments through its degree zero with weight \(Y\).

* For six and dead origin there are exactly eight pools, at the
  six distinct nonzero forward contrasts and two seed-only
  labels. Their degree-eight hull in forward orientation lies
  in the \((J_8,J_7)\) pencil for weight \(1-X\), by its seven
  moments through power six. Take \(u,a,z\) to be the first,
  second and last original contrasts. Both left outer, both
  right outer and the first left masked inner stop are paid as
  above, with \(X\) killing the dead origin whenever it is a
  possible term. The five global tests now use \(Z_6X^j\)
  (no extra \(X\)), yielding weight \(1-X\) instead of beta.
  These are exactly the scalar inputs to the
  [six-contrast dead-origin Jacobi-pencil exit](../erk16-width25-seven-seeds-six-contrast-dead-origin/README.md).
* For seven the origin must be seed or contrast; the seed
  origin is ruled out by the same forward cubic veto. There
  are eight or nine pools, with the origin in contrast. At
  eight, remove the origin from the ordinary \(yb\)-pool hull:
  the remaining polynomial is the fixed monic \(J_7\) for
  weight \(X(1-X)\), by the seven paid beta moments. The six
  nonzero contrast clocks are six distinct internal roots.
  Global hull tests through power three isolate the unused
  internal root as a factor of \(q\) by the fixed scalar
  quadrature. The three genuine right and two left outer
  tests give the [seven-contrast fixed-grid exclusion](../erk16-width25-seven-seeds-eighth-trace-grid/README.md)
  in both domains. At nine, the two extra seed-only clocks
  give two distinct factors of \(q\); the degree-eight hull
  after removing zero belongs to the beta pencil
  \(\operatorname{span}(J_6,J_7,XJ_7)\) by its six beta
  moments. All six primitive tests are paid: the original left
  inner mask is \(X(X-u)\) after the first nonzero contrast,
  and the right inner mask is the last reflected clock removed
  at the previous contrast. The four marked clocks and the
  two missing factors are all distinct internal nodes in the
  same hull. The [direct \(103\) scalar proof](../erk16-width25-seven-seeds-seven-contrast-nine-pools-103/README.md)
  and [separate characteristic-zero lift](../erk16-width25-seven-seeds-seven-contrast-nine-pools-charzero/README.md)
  apply exactly.

All steps here use original physical chronology. Only the cited
arithmetic is transferred; no full \(E_8\) band, extra exact
quadrature weight, or new Lean verification is claimed.
