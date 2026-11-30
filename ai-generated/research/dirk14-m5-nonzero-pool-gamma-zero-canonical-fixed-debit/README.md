# Real DIRK14 γ=0 invariant fourth: any fixed-clock canonical debit is excluded

**Scope.** Original ordinary real order-14 DIRK width 19,
full \(E_{11}\), actual \(M_5\) gain, \((k,z)=(2,2)\),
saturated \(f_5=4\), nonzero numerical \(q\)-pools,
\(\gamma=0\), invariant \(F_4=U_f\).
For its unmatched fourth let \(d=D_3\) and choose a
clock-local \(\ell\) spanning \(U_r\) with \(d\).
If the actual nonconstant discarded ordinary debit
associated with \(\ell\) vanishes, or if its clock is
a fixed Lobatto clock (including either endpoint),
no such tableau exists. This includes the pointwise
disjoint chart under that guard.
A genuinely nonzero debit at an off-grid clock
is not settled. Neither are invariant \(\gamma\ne0\),
unsaturated fifth, or the unrestricted real 19–21 interval.

## 1. The true canonical model without a literal class assumption

The
[support and residue theorem](../dirk14-m5-two-two-nonzero-pool-support-and-residues/README.md)
gives the fixed positive ordinary pools and
\(bw,bU_f\subset U_r\). It already excludes
\(M_4=U_r\) in this \(\gamma=0\) chart.
Thus \(M_4\cap U_r=\mathbb R d\).
Since \(Yd\in M_4\cap U_r\), \(d\) is clock-local.
The two-dimensional clock-invariant \(U_r\)
admits a clock-local second generator \(\ell\)
by its local clock decomposition, possibly at the
same clock as \(d\).

Use the actual numerical space \(D_\infty=\operatorname{Ann}U_r\),
with its clock-local span of the unit, \(w,U_f\).
Greedily retain earliest physical forward evaluation
functionals in each block, so every raw evaluation
is reconstructed from earlier retained ones.
Take the transposed reverse extraction/insertion
\(\pi,E\), \(Q=I-E\pi\), as in §1 of the
[causal dual trace proof](../dirk14-m5-zero-pool-escaping-matched-roof-exclusion/README.md).
They commute with their clocks, \(\ker\pi=U_r\),
\(Q\) is the raw clock-local projection to \(U_r\),
and \(N'=\pi NE\) is genuinely triangular in reverse.
This uses neither \(E_9=D_\infty\) nor a literal
\(E_{10}\) partition.

The ordinary \(\beta=\pi b\) is zero off the
fixed Lobatto grid because the full local ordinary
read there annihilates \(1,w,U_f\).
At \(c=0\) that normalized read is the literal
first forward evaluation (it reads 1 on the
unit and zero on the pure data); at \(c=1\)
it is the literal terminal evaluation by the same
reads, with the actual endpoint mass \(b_s\).
The real \(e_s\in E_7\) is its own retained
terminal unit. Hence the literal first reverse
row is at \(Y=0\), is zero by \(Ae_s=0\),
and \(W_0=0\) for \(W=\pi q\).
The sole ordinary inverse coordinate 1 is last.
At each proper fixed clock the ordinary vector
is nonzero by its positive pooled scalar mass.
The same-clock causal shear concentrates it at
its earliest nonzero retained coordinate, and
conjugates \(N'\) without changing either endpoint
or any clock polynomial model. We have exactly
one ordinary-live coordinate per fixed label,
not positive physical signed coordinates.

Write \(Qb=\alpha d+\delta\ell\) in raw reverse
coordinates (the raw \(Q\) is unchanged by the
shear). For scalar \(p\) the discarded input is
\(\alpha p(Y_d)d+\delta p(\theta)\ell\),
\(\theta=Y_\ell\), by locality and clock commutation.
Its first advance projects to a constant \(W\)
because \(Nd\in M_4\), and its second projects
into \(WP_2\) by \(\ell\in M_5,\ N\ell\in M_6\).
Define \(\delta\,\pi N\ell=W D_2(Y)\), \(\deg D_2\le2\).
Thus on anchored scalar inputs through degree six,
the exact model is
\[
 N'(\beta p)=\beta Jp
   +W\left(C[p]+\sum_{j=4}^6 p_j R_j(Y)
                          -p(\theta)D_2(Y)\right),
   \qquad \deg R_j\le j-3 ,
\]
where \(C[p]\) is a scalar linear functional,
absorbing the \(d\) debit and the genuine constant
degree-three error. The intrinsic lower errors
through degree two project to zero; degree six uses
the true terminal-zero \(M_7^0\) since the literal
first reverse row is zero. Also \(N'W,N'(YW)\in WP_2\):
lift \(W\) by a genuine \(R\in M_4\) and \(YW\) by
\(YR\in M_5\); the true advances and the discarded
input corrections are in the indicated cap.
Thus this is exactly the real canonical quadratic
model of the new [projected proof](../dirk14-m5-nonzero-pool-gamma-zero-projected-third/README.md),
even when signed-only head clocks are arbitrary.

The scalar debit is **zero** for anchored \(p\)
if \(\delta\,\pi N\ell=0\) or if \(\theta=0\).
In that case use any fixed proper \(\theta\) for
the representation, with \(D_2=0\).
We only consider henceforth an actual or assigned
\(\theta\) which is one of the six proper fixed
values or 1.

## 2. A fixed location always yields the exact early repairs

Let \(a\) be the first proper ordinary clock.
Its anchored hull \(f=y(y-a)\) has nonzero primitive
\(-a^3/6\) at \(a\), so \(W_a\ne0\).
The intrinsic residue on \(yf-\theta f\) is constant:
it is a degree-three scalar input with \(p(\theta)=0\).
Its primitive at \(a\) equals \(a^3(2\theta-a)/12\).
For the possible fixed \(\theta\) this is nonzero:
\(\theta=1\) uses \(a\in(0,1)\); the proper
fixed root pairs have the replayed half-clock guard.
That constant residue is therefore nonzero at \(a\).
At every earlier signed-only \(W\)-live receiver
strictly before the second proper ordinary row,
the scalar input still vanishes, and its ordinary
coefficient is zero. This would force the very
same constant residue zero. Consequently \(W=0\)
on all such ghosts, including those before \(a\).

If \(\theta\) is first or second proper, add the
causal rank-one operator
\(W(D_2(Y)-D_2(a))x_\theta/\beta_\theta\).
It is causal, since the only possible earlier
\(W\)-live ordinary receiver is \(a\), where the
factor vanishes. It cancels the entire
nonconstant scalar debit. After the usual
constant update from the first proper source
and normalization \(B_1=1\), the genuine scalar
profile is exactly the fixed mode-zero profile
in §2 of the
[pinned early arithmetic](../dirk14-m5-zero-pool-grid-escape-early-theta-exclusion/README.md).
The actual headed read on \((Y-\theta)W\)
remains quadratic, since the repair's input at
its own source is zero on that vector.
The constant update also preserves this bound.

For the first three actual proper ordinary knots,
their anchored hull \(p_3\) and \(yp_3\) now give
an affine and a quadratic residue as in the
[arbitrary-head divided difference](../dirk14-m5-nonzero-pool-gamma-zero-projected-third/README.md).
They forbid all signed-only ghosts before fourth,
regardless of numeric location. Their nonzero
primitives give the needed nonzero \(B_i=\beta_i/W_i\)
pivots, together with the fixed anchored fourth
primitive. Thus the fixed first-four **single**
quadratic headed fit of \((Y-\theta)W\) is paid
by literal earlier scalar interpolation.
Its pinned nonzero divided difference is replayed
for every first-four order and either early position,
contradiction. No older fixed-head-support
argument was used.

If \(\theta\) is third, §2 of the projected-third
proof applies directly (the debit vanishes on
\(p_3,yp_3\)). The actual third-source quadratic
repair then pays its same two fixed headed fits.
If \(\theta\) is fourth, fifth, or sixth, the
projected-fourth/late arbitrary-head companion
argument applies without either early repair.
Its hypotheses are the canonical true quadratic
debit, the two pure quadratic headed reads, and
the fixed ordinary support already proved here.
It is independent of the chronology that first
produced that model.

## 3. The remaining endpoint \(\theta=1\)

Here \(\theta\) is strictly later than all six
proper ordinary rows, since its scalar source
is the literal forward-origin class.
The first-four anchored hull and its shift still
have head degrees two and three; the genuine
quadratic debit fits both.
Exactly the
[arbitrary-companion proof](../dirk14-m5-nonzero-pool-gamma-zero-projected-fourth/README.md)
shows that before fifth any signed-only head has
a common arbitrary root with fixed companion
\(\mu\), and at most one such numeric head exists.
If present, \(U(\mu)=0\) gives the same affine
parameter elimination, with the same actual
\(B_2B_3B_4\) divisibility and quotient degrees
one and two. The replay freshly checks all
pivot and padded resultant conditions for
\(\theta=1\) at both split places.
If absent, the old late polynomial obstruction
includes \(\theta=1\) and its necessary true
first-five quadratic fits are now paid.
Thus this last fixed value also cannot occur.

This proves the stated fixed-clock/inactive debit
branch. It imposes no restriction on the signed-only
clock locations in that branch. A nonzero discarded
\(\ell\)-advance at an actual off-grid clock is not
relabelled as an endpoint or a fixed label.

~~~sh
bash replay.sh
lean -j1 M5GammaZeroCanonicalFixedDebit.lean
sha256sum -c SHA256SUMS
~~~

RK_M5_INPUT_ROOTS resolves the exact input manifests.
The finite replay freshly checks the endpoint single-head
fibre and early-mode fixed head fit; it reuses the exact
published scalar profiles and visibly accounts for all
true chronological branches. The stock module checks
the anchored cubic debit cancellation, endpoint guard
and pure constant factor. Chronological physical binding
is mathematical.
