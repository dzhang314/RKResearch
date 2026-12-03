# Rank-two single-clock graph fit: an active shared seed label is impossible

Let an original strictly explicit width-25 tableau have ordinary
rooted order sixteen over a field of characteristic zero or
characteristic \(103\). Use true rooted grades, \(c=A\mathbf1\),
\(y=1-c\), \(N=A^T\), \(s=Nb-yb\), and \(d=2N(yb)-y^2b\).
Assume \(f_8=9,\ s=0,\ e_t\in E_8,\ \dim L_6=6\), and exactly
seven numerical labels on the original nonzero seed rows.
Write
\[
 E_8^\perp=D_6+K\ell,\quad D_6=dK[Y]_{\le5}(y),\quad
 S_0=\{i:d_i=0\},\quad J=\{i\in S_0:y_i b_i\ne0\}.
\]
Suppose \(\ell|_{S_0}\ne0\) is wholly supported in \(J\) on one
numerical clock \(\xi\), and the corresponding offseed read
\(\lambda\) of \(F_5\) is nonzero and determined by the first
polynomial \(dw=dQ_w(y)\). Suppose this polynomial space has rank
two. Then \(\xi\) cannot be an **active seed label**: a numerical
seed label where the smallest-degree \(Q_0\) of this rank-two
space is nonzero. This is not a conclusion about unshared or
inactive seed clocks, a rank-seven reverse flag, or a stage bound.

## 1. The marked base yields a genuine divided row on the seed

The [rank-six census](../erk16-width25-eighth-nine-backward-census/README.md)
gives \(L_6=D_6,\ b_t\ne0,\ y_t=d_t=0\). The
[literal single-clock fit proof](../erk16-width25-eighth-nine-literal-single-clock-zero-fit/README.md)
gives \(f_5=5,f_6=6,f_7=7\) and both true single clock
advances. In particular the original \(dw\) rows of \(F_5\)
are in \(D_6\), and \((bw)|_{S_0}=\lambda(w)\ell|_{S_0}\)
for \(w\in F_7\), by the paid products. Here and below a
diagonal capital \(Y\) multiplies columns by the reflected clock.

The polynomial space and its multiplied space have ranks
two and three, because the actual \(F_6\)-step gains one,
and the top polynomial degree increases on the seven
separated seed labels. The lower-degree element therefore
gives the consecutive basis \(Q_0,YQ_0\) with
\(\deg Q_0\le4\). The augmented seed-and-\(\lambda\) trace
is still a graph at \(F_6\), since the seed rank alone
has gained one. Thus the actual \(\lambda\)-coordinates
of this basis are \(\lambda_0,\xi\lambda_0\) with
\(\lambda_0\ne0\). The same graph/clock argument appears
in the [rank-three graph proof](../erk16-width25-eighth-nine-literal-single-clock-graph-three/README.md),
but here there is only one independent ordinary
\(\lambda=0\) fit direction.

Take actual lifts \(w_0,w_1\in F_5\) for \(Q_0,YQ_0\).
The actual \(w_1-Yw_0\in F_6\) has zero seed read
and \(\lambda=0\). Consequently its pointwise \(b\)
product is zero: it is zero on seed, and the paid
\(bF_6\) row is zero at every offseed coordinate when
its extra read vanishes. Thus, with \(\ell_*=bw_0\),
\[
                             bw_1=Y\ell_* .
\]
Both sides are rows annihilating \(E_{10}\), by
the actual grade-five product. Consequently
\((Y-\xi)\ell_*=dR(y)\) is seed-supported in \(D_6\)
and annihilates \(E_{10}\). Its first two \(Y\)-marks
remain seed-supported and annihilate \(E_8\), so are
in \(D_6\). Comparing degrees through six on the
seven seed labels twice gives \(\deg R\le3\).
Because \(\xi\) is a seed label, evaluation on an
actual nonzero \(d_i\) there gives \(R(\xi)=0\).
Therefore
\[
 R=(Y-\xi)R_0,\quad \deg R_0\le2,\qquad
             \ell'=\ell_*-dR_0(y)\in E_{10}^\perp .             \tag{1}
\]
Indeed the subtracted seed row is in \(L_3\) and
annihilates \(E_{11}\). The row \(\ell'\) is supported
wholly at the actual clock \(\xi\): outside that
label the pointwise equation for \((Y-\xi)\ell_*\)
gives zero. The original offseed part is unchanged.

## 2. Pool saturation identifies a single extra live row

Let \(m\) be the physical seed count, \(h\) the
compensated nonorigin blind rank, and
\(M=\operatorname{supp}(\ell|_{S_0})\subseteq J\).
The seven zero signed \(d\)-pools give \(m\ge14\).
The rank-three seed kernel on \(F_5\) has zero
extra read by the graph hypothesis, so \(h\ge3\).
From the [seven-fibre argument](../erk16-width25-eighth-nine-literal-single-clock-zero-fit/README.md),
\(W=F_7+CF_7=F_8\cap\ker\Theta\) has rank eight.
Its true seed trace and extra read are \(Q_0\) times
polynomials of degree at most four, and their same
polynomial evaluations at \(\xi\) times the \(M\)-read
of \(w_0\). The extra evaluation is already determined
by the seed trace, since \(Q_0(\xi)\ne0\) at the
shared seed. Its kernel lies in the blind carrier,
so at least \(8-h\) seed labels have \(Q_0\ne0\).
Thus \(Q_0\) has at most \(h-1\) seed roots, and
\(Q=(Y-\xi)Q_0\) adds just the root at \(\xi\).

The actual \(\lambda=0\) fit associated with \(Q\)
is \(Yw_0-\xi w_0\) at the level of \(b\)-weighted
rows, as above. In particular it gives the
pointwise seed fit \(ybQ=dYR\). At a nonzero \(yb\)-pool
receiving no offseed contribution outside \(M\),
its label is either a seed-only root of \(Q\)
(by the zero signed seed pool), or is \(\xi\),
also one of those at most \(h\) seed roots.
The other pools number at most \(24-m-h-|M|\)
by the actual disjoint physical roles.
The minimum of eight nonzero \(yb\)-pools gives
\(8\le24-m-|M|\), so \(|M|\le2\).

All scalar \(bw_0\)-moments through degree ten are
zero and have at most eight labels of support.
Each such pool is therefore zero. At a \(Q_0\)-active
seed label different from \(\xi\), this makes the
seed \(b\)-pool zero; at inactive labels all higher
\(w_0\)-powers are zero in any case. The original
\(b^T(w_0^k)=0\), \(1\le k\le3\), now leave only
the at-most-two \(M\)-weights and the one aggregate
of seed weights at \(\xi\), all with nonzero
\(w_0\)-values. Vandermonde on those nonzero values
makes the net \(b\)-mass of their union zero.
Therefore a nonzero \(yb\)-pool at \(\xi\) can occur
only from an offseed site outside \(M\), and the
separate nonzero seed-only pools now number at
most \(h-1\). This sharpens the bound to
\(8\le23-m-|M|\le8\). Consequently \(m=14\),
\(|M|=1\), and there are exactly eight nonzero
\(yb\)-pools. At the single physical \(M\)-site
the \(w_0\)-read is \(Q_0(\xi)\), from its actual
nonzero output weight, the opposite pooled seed
weight, and their first zero moment.

Every offseed contributor outside \(M\) now gives
a distinct nonzero pool. All \(h-1\) seed roots of
\(Q_0\) are genuinely realized as seed-only pools.
If the original origin is seed, \(Q_0(1)=0\) and
\(\xi\ne1\), so label \(1\) is one of them. Otherwise
the origin is a live offseed contributor outside
\(M\); it cannot be in \(M\) by pure anchoring, and
the equality count leaves no extra dead row.
Thus the true eight-pool hull is \((Y-1)B(Y)\),
where \(B\) is the fixed degree-seven monic Jacobi
polynomial for beta weight \(Y(1-Y)\), by its seven
paid weighted moments.

## 3. Subtract the shared-clock row without changing the original ports

Put \(P_0=YR_0\), of degree at most three. Consider
\[
       V_0=ybQ_0(y)-dP_0(y),\qquad
                    \widetilde V=V_0-\xi\ell' .
\]
At every seed outside \(\xi\), \(V_0=0\) by the
exact divided relation on that site's nonzero
\(Y-\xi\) value. At each seed at \(\xi\), \(V_0=\xi\ell'\)
by its actual \(Q_0\)-read. The same equality holds
at the single \(M\)-site because its just-earned
\(w_0\)-read is the actual \(Q_0(\xi)\).
Therefore **the original effective vector**
\(\widetilde V\) is supported on \(J\setminus M\),
where it equals \(ybQ_0(y)\).
If another physical \(J\)-site shares the numerical
clock \(\xi\) but lies outside \(M\), it is retained
with that true read; the argument never discards it.

The row \(\ell'\) has all its support at \(\xi\)
and annihilates the constant column. Subtracting
\(\xi\ell'\) changes no scalar moment at all.
Also \(N\ell'\in E_9^\perp\subseteq E_8^\perp\) by
(1), so its offseed restriction is on the same
line of \(\ell|_{S_0}\), and in particular vanishes
at **every** physical site in \(J\setminus M\),
even those sharing the scalar mark \(\xi\).
In the transpose test, a multiplier is constant
on the subtracted row's numeric support. Thus
the actual original right primitives on
\(\widetilde V\) at all its effective receivers
are precisely those computed with \((Q_0,P_0)\)
at their quartic/tertiary degree budgets: the
ordinary monomial discrepancy of \(bYRQ_0\) and
\(N(dRP_0)\) lie in \(L_6=D_6\), and the extra
transpose term vanishes at the stated receivers.
This argument does not assert a pointwise ordinary
fit on the original seed fibre \(\xi\).

The resulting effective contrast has at least
five numerical labels by the true cubic/weak-four
ports of the [literal fit argument](../erk16-width25-eighth-nine-literal-offseed-fit/README.md).
It has at most \(24-m-h-1\le6\), and they are
physically distinct, because the original offseed
contributing pools are distinct after the equality
count. Its true global contrast moments, the
fixed-grid quadrature at \(0,1\) and the \(B\)-roots,
and the genuine two latest unmasked and one
earlier masked ports are precisely the
[five- or six-label fixed-grid tests](../erk16-width25-seven-seeds-eighth-trace-grid/README.md).
For the endpoint \(1\), if the physical origin is
seed or outside effective contrast then \(Q_0(1)=0\);
otherwise the true effective hull contains it.
Thus the same unused-node factor is genuinely
paid, and the fixed-grid contradiction holds in
both domains. This closes the shared **active**
seed case only.
