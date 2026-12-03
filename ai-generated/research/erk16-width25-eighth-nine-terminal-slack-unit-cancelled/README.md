# The true-origin nine-pool terminal-slack case forces a cancelled unit pool

Let an original strictly explicit 25-stage tableau have ordinary
rooted order sixteen over a field of characteristic zero or
characteristic \(103\). Use true grades (tree size minus one), and
write \(o,t\) for the original first and final stages,
\(c=A\mathbf1,\ C=\operatorname{diag}(c),\ y=1-c,\ N=A^T\),
\(s=Nb-yb\), and \(d=2N(yb)-y^2b\). Assume
\[
 f_8=9,\quad s=0,\quad \dim L_6=6,\quad e_t\notin E_8,
 \qquad |\{y_i:d_i\ne0\}|=7 .
\]
At \(G=\{i\notin\{o,t\}:d_i=y_ib_i=0\}\), let \(\mathcal H\) be
the carrier supported on \(G\cup\{t\}\) with zero original \(b\)-mass.
Assume that this compensated nonorigin blind carrier has rank four. Suppose the true quartic pair has six numerical
contrasts and there are exactly nine nonzero signed \(yb\)-pools,
with the physical origin itself a contrast. Then the chart is
impossible. The literal terminal, other reverse ranks, and
other characteristics are not included.

## 1. Four active seed labels and the genuine fourth lift

The [terminal-band ingress](../erk16-width25-eighth-nine-terminal-band-positive-ingress/README.md)
gives a true affine base pair \((Q,P),(YQ,YP)\) in \(F_5\),
of base degrees at most \((4,3)\), and its support law
\(ybQ(y)=dP(y)\) on the original seeds. The true contrast is
\(V=ybQ(y)-dP(y)\). The
[seven-fibre proof](../erk16-width25-eighth-nine-seven-label-fibre-kernel/README.md)
gives \(f_5=5,f_6=6,f_7=7\), and
\[
 W=F_7+CF_7=F_8\cap\ker\Theta,\qquad\dim W=8 .
\]
Here \(\Theta\) is the map of the seven signed physical seed
fibres. All \(W\)-reads on \(J=\{i:d_i=0,\ y_ib_i\ne0\}\)
vanish, and all such clocks are distinct.

The \(d\)-pool is zero at each seed label, by the paid
degree-six Lagrange test, so there are at least fourteen
physical seeds. The exact count \(14+4+6+1=25\) accounts for
every row: fourteen seed sites (two per fibre), four blind
sites, six distinct contrasts and the live terminal with
\(y_t=d_t=0\). In particular \(J\) consists of exactly the six
true contrasts. At each true contrast label, the offseed
weight is nonzero and any seed contribution to the \(yb\) pool
sums to zero by \(Q\ne0\), the true fit and the zero \(d\)-pool.
The three other nonzero pools are seed-only, at distinct roots
of \(Q\); let \(M_3\) be their monic hull. Call them missing
labels. There must be at least four active seed labels:
\(W\) has seed trace \(Q\) times evaluations of degree at most
four by its actual single clock advances, and the seed kernel
is in the four-dimensional \(\mathcal H\), by purity and
\(W|_J=0\). Thus there are exactly four active labels, the
other four seed labels, with monic hull \(P_4\). The seed kernel
of \(W\) now has dimension four, so equals \(\mathcal H\).
In particular the original compensated axes individually
belong to \(E_8\), although \(e_t\) does not.

The actual invariant kernel of the fifth advance is
\(U=F_5\cap\mathcal H=F_6\cap\mathcal H\), of rank three.
The actual lower clock refunds give paired bounds \((4,3)\)
in \(F_4\) and \((3,2)\) in \(F_3\). The cubic veto and the
saturation of at least one degree of \((Q,P)\) therefore put
\(F_3\) in \(U\) and restrict the \(F_4\) fit to the base line.
If \(f_4=3\) then \(f_3=2\). A clock-invariant \(F_3\) would
charge two outgoing ranks. Otherwise the single step
\(F_4=F_3+CF_3\) puts \(F_4=U\), costing two incoming ranks
because \(U\) is invariant. Both contradict the
[paid Hermite gains](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean).
Thus \(f_4=4\) and \(F_4=U+Kw\) for an actual fourth lift \(w\)
of the base pair. This proof asserts neither zero terminal
read of \(w\) nor zero original blind output weights.

## 2. The partner is genuinely nonzero

At each missing label the pointwise relation and each
nonzero \(d_i\) give \(P(y_i)=0\). Thus \(P=\kappa M_3\)
by its genuine degree bound. Here \(\kappa\ne0\):
otherwise there is no \(yb\) on any active seed site.
At the last physical contrast \(i\), let \(a=y_i\ne0\).
The pure reflected primitive discrepancy for \(bY^{k+1}\)
belongs to \(L_6\) for \(k=0,\ldots,5\), so is zero at \(i\).
This is the same paid reverse primitive law used in the
terminal-band ingress, with scalar degree at most six.
Strictness and absence of later contrasts would then give
an exact degree-five signed quadrature for weight \(Y\) on
\([0,a]\) using at most the three missing labels:
\[
 \sum_{\alpha\ \mathrm{missing}}\alpha^k
    \sum_{j>i,\ y_j=\alpha} A_{ji}y_jb_j
                =b_i\,I_{0,a}(Y^{k+1}) \qquad(0\le k\le5).
\]
Later blind or terminal rows contribute zero to the left.
There cannot be at most two live pools in this quadrature,
as their hull contradicts the dilated paid Cauchy Gram.
Thus all three missing labels occur; their hull's moments
through power two force them to be \(a\) times the three
roots of the monic weight-\(Y\) cubic proportional to
\(35X^3-60X^2+30X-4\).

But the monic degree-eight original \(yb\)-pool hull after
removing the true origin label \(1\) is in the beta pencil
\(\operatorname{span}(J_6,J_7,YJ_7)\) for weight \(Y(1-Y)\),
by its six paid beta moments. It would have all three of
those dilated roots and the distinct actual contrast \(a\).
Exactly this four-evaluation fallback, including integrality
of the scale and prevention of specialization to zero, is
excluded in both domains by Sections 1–2 of the pinned
[six-late-seed scalar test](../erk16-width25-seven-seeds-six-actual-late-seeds/README.md).
Only that test is used here, not its full-eighth assumptions
or its stronger timing conclusion. This earns \(\kappa\ne0\).

For each active label \(\alpha\), \(P(\alpha)\ne0\) and its
physical \(d\)-entries are nonzero. The true pointwise
relation forces \(\alpha\ne0\) and gives
\(\alpha b_i w_i=d_iP(\alpha)\) on both of its original seed
rows. The corresponding pooled \(b\)-weight is zero,
since \(w_i=Q(\alpha)\ne0\) there and the \(d\)-pool is zero.
Each missing label is also nonzero, being a nonzero \(yb\)
pool. Thus all \(y=0\) live rows belong to the blind or
terminal sites; no seed or true contrast contributes there.

## 3. The paid pairing enforces unit-pool cancellation, not individual zero weights

Write \(B_0(v)=\sum_{y_i=0}b_i v_i\), a functional on original
columns, and \(\beta_0=B_0(\mathbf1)\). For a blind site \(j\),
\(h_j=e_j-(b_j/b_t)e_t\) belongs to \(\mathcal H\subset W\).
The paid product with \(w\in F_4\) gives
\[
        b^T(w\odot h_j)=b_j(w_j-w_t)=0.
\]
So \(w\) equals \(w_t\) on all live \(y=0\) sites. No zero
individual \(b_j\) is inferred from this identity.

The [original six-dimensional terminal-zero annihilator](../erk16-width25-eighth-nine-backward-census/README.md)
implies that the seven fibre traces of any \(v\in E_8\)
annihilate powers zero through five. Their rank-one kernel is
\[
        \Theta_\alpha(v)=\frac{\rho(v)}
               {(M_3P_4)'(\alpha)} .
\]
Indeed the displayed vector satisfies the six equations by
the top-degree coefficient in seven-node Lagrange interpolation;
they have rank six by distinctness. The seven physical rows
are independent and their intersection with \(E_8^\perp\)
has rank six (they are all terminal-zero), so the trace is
nonzero on \(E_8\). It is zero on every scalar column since
every \(d\)-pool vanishes. Hence there is an actual \(v\in F_8\)
with \(\rho(v)\ne0\).

In the true grade-twelve product with \(w\), the six contrast
coordinates have \(w=0\) and the missing seed coordinates
have \(w=Q=0\). The remaining degrees and supports give
\[
\begin{split}
 0=b^T(v\odot w)
   &=w_tB_0(v)+
     \sum_{\alpha\ {\rm active}}
       \frac{P(\alpha)}{\alpha}\Theta_\alpha(v)\\
   &=w_tB_0(v)+\kappa\rho(v)
               \sum_{\alpha\ {\rm active}}
                   \frac1{\alpha P_4'(\alpha)}
     = w_tB_0(v)-\frac{\kappa\rho(v)}{P_4(0)} .
\end{split}
\]
All divisions are legitimate: the active \(\alpha\) are
nonzero, all labels in their hull are distinct, and
\((M_3P_4)'(\alpha)=M_3(\alpha)P_4'(\alpha)\).
The last sign follows by evaluating four-node Lagrange
interpolation of \(1\) at zero. Therefore both \(w_t\) and
\(B_0(v)\) are nonzero. Now \(b^Tw=0\) has zero active
seed contributions by their signed \(b\)-pools, zero
missing and contrast contributions, and the remaining
contribution \(w_t\beta_0\). Thus
\[
                              \beta_0=0 .                     \tag{2}
\]

In fact (2) represents a single signed unit pair. For \(u\in U\),
the same paid pairings with the compensated axes give \(u_j=u_t\)
on each live blind site. The product with \(v\) gives
\(u_t B_0(v)=0\), since \(u\) has blind/terminal support.
Thus \(u_t=0\) and \(U\) is zero at every live blind site.
The blind coordinate map of \(\mathcal H\) is an isomorphism
to the four original blind reads, so a three-dimensional
\(U\) can vanish at at most one of these coordinate axes.
There is at least one nonzero blind \(b_j\) since
\(b_t\ne0\) and (2) holds. Hence exactly one such \(j\)
exists and \(b_j=-b_t\). This consequence is not a crop:
the grade-eight witness \(v\) has unequal reads on the pair.
The grade-twelve pairing does not require knowing this stronger
description of the cancelled pool.

## 4. The extra unweighted hull moments finish the chart

At any nonzero \(Y\)-label the signed numerical \(b\)-pool
is the \(yb\)-pool divided by the label. By (2) the \(b\)
distribution has exactly the same nine nonzero numerical
pools, with the true origin label \(1\) among them.
Consequently the monic pool hull \((Y-1)F(Y)\) has the
seven **ordinary unweighted** zero moments against
\(1,Y,\ldots,Y^6\), at scalar degrees at most fifteen.
Equivalently the monic degree-eight \(F\) has these seven
moments for weight \(1-Y\). By the paid Cauchy Gram and the
Rodrigues polynomials it belongs to \(J_8+\mu J_7\) for
that weight. This is the extra payment from actual unit-pool
cancellation, not an assumption that the earlier beta pencil
was itself one-dimensional.

The last two actual contrast marks \(a,b_\ast\) are distinct
nonzero roots of \(F\), and its three different missing
seed-only roots divide the actual \(Q\).
The genuine terminal-zero transpose law gives at these
marks the two unmasked and one masked stops
\[
 I_{0,a}(YQ)=I_{0,a}(Y^2Q)
                   =I_{0,b_\ast}(Y(Y-a)Q)=0 .
\]
Only the true original degree bounds on \(Q,P\) and strict
physical chronology are used. These are exactly the
[new opposite-weight scalar exclusion](../erk16-width25-unit-cancelled-right-weight-pencil/README.md)
in both domains. This closes the stated physical case without
asserting that a nonzero pool or a whole tableau specializes
to characteristic \(103\). No numerical floor or Lean proof
is claimed here.
