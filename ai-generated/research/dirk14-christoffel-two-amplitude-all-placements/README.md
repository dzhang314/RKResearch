# All-placement obstruction for the two-amplitude Christoffel fold

This excludes a prescribed physical \(10+10\) construction,
not unrestricted real order-fourteen DIRK.
It includes arbitrary new weights, clock repetitions and
overlaps, arbitrary chronological positions for the two
marked new rows, and all causal late taps. An independent
new low correction outside the following rank-one fold, or a
different old bank, is not included.

## Actual hypotheses and rooted consequences

Keep the [actual ten-old Christoffel bank](../dirk14-christoffel-virtual-old-audit/README.md):
two physical clean old copies at \(c=0,1\), and two
old pilot rows at \(s=-46/63\), with virtual copy \(L_s\).
Only these four old rows may carry weights; the two pilot
weights are proportional to the coefficients of \(L_s\).
The two old size-four-bush primitive errors \(a,b\) are
distinct and nonzero, their virtual mean is zero, and
\(v_2=-ab\ne0\) is their actual signed variance.

For each raw input \(v\), write \(v_O,v_L\) for its old
and new restrictions, \(D\) for the actual degree-five
decoder, and \(Z(v)=v_L-E D(v_O)\) for the residual at the
ten new clocks (sampled by \(E\)). The sole new raw correction
is
\[
 (A v)_L=E J_c D(v_O)+N Z(v)+k H(v_O),\qquad J_c=\int_0^c .
\]
Here \(N\) is arbitrary lower triangular in the forward
physical order. The vector \(k\) is supported on two
specified late rows of the same clock \(s\), with values
\(x,y\), \(x\ne y\) and \(xy\ne ab\). The functional
\(H\) is the original pilot contrast \((A_9-A_{10})/(a-b)\).
It kills actual incoming children through size three and
is normalized on the size-four bush \(c^3\).
The full two-row affine repair is one exact choice of these
parameters, but zero new tap entries at those rows are **not**
required here.

Let \(Z_m\) be the span of actual residuals through size \(m\),
\(W_m=Z_m^\perp\). The [physical local repair packet](../dirk14-christoffel-four-site-repair/README.md)
replays the low decoder, the ranks of the child-cutoff bands,
and the exact square/variance identity. These inputs prove,
also with arbitrary \(N\) and placements,
\[
 Z_4=0,\quad k\in Z_5,\quad
 E B_3P_{m-4}\subset Z_m\ (m\ge8),\qquad
 \zeta=k^2-v_2E\psi\in Z_9.
\]
Here \(B_3=c(c-1)(c-s)\) and \(\psi\) has degree eight,
vanishes at \(0,1\), and satisfies \(\psi(s)=1\).
Only these three value properties of \(\psi\) are needed
for this obstruction. For the band at size eight use actual
children of size at most four; all have \(Z=0\), so **every**
\(N\)-tap is literally invisible in these primitives.
At most one marked child occurs in the product through size
eight, and its multiple of \(k\) can be subtracted inside
\(Z_8\). Padding by the clock gains subsequent grades.
The square at size nine also has two children of size four,
so all \(N\)-taps are again invisible. Its residual is
\(E q_9+2(s^4/4)k+k^2\), with \(q_9(0)=q_9(1)=0\) and
\(q_9(s)=-v_2\), giving \(\zeta\) after subtracting
\(E(q_9+v_2\psi)\in E B_3P_5\) and a multiple of \(k\).
Thus this is not a shallow substitute for the actual
cumulative spaces.

Suppose the tableau has ordinary order at least fourteen.
The size-five unary on \(c^3\) then gives \(b_L^\top k=0\)
after removing the pure scalar contribution (the old pilot
mean is exact). Since \(k\) has a single numerical clock,
\(b_L^\top X^j k=0\) for all \(j\) with \(X=1-c\).
Hereafter order the ten new indices physically in reverse,
so \(M=N^\top\) is lower triangular.
Put \(w=b_L\) and denote by \(X\) multiplication by the
reflected clock on these coordinates. Ordinary order gives
\[
 D_j=M(w X^j)-w X^{j+1}/(j+1)\in W_{13-j},
 \qquad 0\le j\le 6.
\]
Indeed for an actual input of size at most \(13-j\),
compare the unary with \(j\) reflected clock pads to the
\(j+1\) pads on that input divided by \(j+1\). The pure
polynomial pieces agree by \(P_{13}\) scalar quadrature and
integration by parts; those degrees are at most \(6+j\).
The old weights use evaluation and integration at the three
old copies on all raw inputs. The additional \(kH\) weighted
term is zero, so exactly the displayed defect pairs with
\(Z(v)\). Also, for \(m\ge8\),
\[
                  M W_m\subset W_{m-1},\qquad
                  X W_m\subset W_{m-1}.
\]
For the first relation
\(Z(Av)-NZ(v)=E(J_cD(v_O)-D(A_Ov_O))+kH(v_O)\)
lies in \(E B_3P_3+\langle k\rangle\).
The old evaluation/integration law gives the three roots;
the degree is at most six. The clock difference has the
same polynomial bound with no \(k\) term. The unpadded
inputs are actual trees and grafting or clock multiplication
adds at most one to their size.

## Scalar sites and the full raw residue space

Use reflected labels; the three old copy labels are now
\(0,1,S=1-s>1\). Let \(o\) be the number of distinct
numerical new labels outside these three, regardless of
their weights. Since two new slots are at \(S\), \(o\le8\).
In fact \(o\ge6\). Otherwise the hull of the clock set,
which includes the formal roots \(0,1,S\) regardless of
support, can be multiplied by a power of \(X\) into a
monic degree-eight polynomial \(X(X-1)Q\) vanishing at
all sampled labels. Scalar exactness through degree
thirteen forces \(Q\) orthogonal to \(P_5\) for the
positive weight \(X(1-X)\). A monic degree-six polynomial
with that orthogonality has six simple roots in \((0,1)\):
if it had at most five distinct sign-changing roots there,
the product of their linear factors would test \(Q\)
with a fixed nonzero integral sign. But \(Q(S)=0\).

Likewise at least one off-copy label has nonzero pooled
\(w\). Otherwise scalar quadrature would be supported only
on \(0,1,S\), contradicted by the degree-six square of
their hull. In particular a nonzero pooled \(w X\) exists.

If \(o\le7\), \(E B_3 P_6\subset Z_{10}\) forces each
off-copy fiber sum of every \(W_{10}\) vector to be zero
by interpolation. After these sums have been removed, the
\(k\) and \(\zeta\) tests are entirely on the \(S\)-fiber:
\[
 \sum_{i\in I} k_i u_i=0,\qquad
 \sum_{i\in I} k_i^2 u_i-v_2\sum_{X_i=S}u_i=0
 \quad (I=\text{two marked slots}).
\]
Indeed the sampled \(\psi\) term is zero at the other old
sites, and pools to zero at all off-copy fibers.
These two rows have determinant \((y-x)(xy-ab)\) on \(I\).
Let \(L\) be the raw joint kernel of these linear tests
and the \(o\) independent off-copy fiber sums. It has
dimension \(8-o\le2\), is a direct sum of spaces each
supported in a single clock fiber, and contains
\(W_{11}\subset W_{10}\).
No projection discards the marked positions.
If \(o=8\), use \(E B_3P_7\subset Z_{11}\) instead:
the same tests give \(W_{11}=0\).

## The causal quotient gives a contradiction

For \(o\le7\) set \(U=W_{11}\). It is invariant under
\(M,X\), as follows.

* If \(U=0\) or \(\dim U=2\), invariance follows immediately
  from \(M W_{11},XW_{11}\subset W_{10}\subset L\)
  (in the second case \(U=L\)).
* For \(\dim U=1\), a nonzero \(D_0\) or \(D_1\) spans \(U\)
  from \(W_{12}\), giving invariance by the same downward
  relations.
* Otherwise \(D_0=D_1=0\) in the full physical coordinates.
  At the first nonzero \(w_i\), the former equality
  requires \(M_{ii}=X_i\); thus \(X_i=0\) by the latter.
  Let \(t\) be the first nonzero \(w_tX_t\), which exists
  by scalar support; it is later. At \(t\), \(D_1=0\)
  requires \(M_{tt}=X_t/2\), so \(D_{2,t}=w_tX_t^3/6\ne0\)
  and all preceding entries of \(D_2\) are zero.
  The reversed zero clock contributes its own free
  direction to \(L\). The fiber of \(X_t\ne0\) contributes
  another because \(D_2\in U\). Thus these are precisely
  two one-dimensional fibers in \(L\), with only one
  physical reversed-zero coordinate, earlier than \(t\).
  The generator \(D_2\) is supported in the \(X_t\)-fiber.
  The same is true of \(M D_2\in L\), since causality
  prevents any contribution at the earlier reversed zero.
  Clock invariance is immediate as well.

In all cases, \(U\) splits by clock (\(X\)-invariance and
polynomial spectral projections onto the distinct real
labels suffice). Take the quotient by \(U\).
Gaussian elimination within each fiber, pivoting on the
earliest nonzero coordinate, eliminates a pivot basis
vector into later physical indices of the same clock.
Thus in the retained ordered coordinates the induced
\(\overline M\) is still lower triangular and
\(\overline X\) still acts by the individual retained clocks.
Every off-copy pooled-sum functional descends because
\(U\subset L\), so \(\overline w\,\overline X\ne0\)
by the scalar support fact above. The \(o=8\) case
starts directly with \(U=0\) and the same support fact.

All \(D_0,D_1,D_2\) vanish in the quotient.
At the first nonzero \(\overline w_i \overline X_i\),
the equations \(D_1=D_2=0\) require the same diagonal
entry to equal \(\overline X_i/2\) and \(\overline X_i/3\),
impossible. This excludes the stated sole two-amplitude
fold even with interleaved stages and arbitrary \(N\).
The argument would not justify dropping an independent
low correction acting on the actual incoming size-four
or smaller profiles.
