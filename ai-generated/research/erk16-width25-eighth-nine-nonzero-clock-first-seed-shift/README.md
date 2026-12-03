# Shifted positive-degree reverse flags for a nonzero one-clock first seed

Let an original strictly explicit 25-stage Runge–Kutta tableau
have ordinary rooted order sixteen over a field with \(16!\ne0\).
Use rooted grades equal to size minus one, actual \(F_j,E_j,L_j\),
\(c=A\mathbf1,\ y=1-c,\ N=A^{\mathsf T}\), \(s=Nb-yb\),
\(d=2N(yb)-y^2b\), and clock mark \(Y\).
Assume \(f_8=9\) and \(s\ne0\) is supported at one common
numerical label \(a\ne0\). Then the actual low invariant rank
two is impossible. In invariant rank one, an explicit shift
of the **weight row**, not of the stage matrix or clocks,
earns an ordinary quadratic band with at least seven labels.
If the original terminal is nonliteral, deleting it with
the shifted weight gives a strict width-24 order-fifteen
tableau with the full quadratic band, whose shifted last
living site is the latest quadratic seed and has nonzero
reflected clock. No order-sixteen claim is made for that
last quotient.

## 1. The original first support and the shifted weight

The [stationary one-label proof](../erk16-width25-eighth-nine-stationary-single-first-seed/README.md)
excludes \(Ns=0\), and its low cyclic decomposition is
obtained independently of stationarity. Write \(g=Ns\).
The actual \(L_1\) is \(Ks+Kg\) by nilpotence and its
rank two. Write \(d=\mu s+\beta g\).

Let \(i_0\) be the first physical nonzero-\(s\) row
in reversed order, that is, the latest such original
stage. Necessarily \(b_{i_0}\ne0\): otherwise delete
that stage and reconstruct its read from the strictly
earlier original stages with \(s^\top v=0\).
This reconstruction is exact on \(E_{14}\); in any
tree through size sixteen, every child has size at
most fifteen, so induction gives the original
retained stage values. The deleted output coefficient
was zero, so the new strict 24-stage tableau would
retain ordinary order sixteen, contrary to the
[arbitrary-ring floor](../erk16-arbitrary-ring-floor25/README.md).
This step does not assert the deleted stage's
own grade-fifteen read is reconstructed.

Since \(a\ne0\), the first reversed nonzero-\(yb\) row
occurs at or before \(i_0\). Earlier than \(i_0\),
both \(s\) and \(g=Ns\) vanish. The first \(yb\)
row has \(d_i=-y_i^2 b_i\ne0\), so it could not
be earlier by \(d=\mu s+\beta g\).
It is therefore \(i_0\), where \(g_{i_0}=0\) and
\(\mu s_{i_0}=-a^2 b_{i_0}\ne0\).
Define
\[
 \lambda=\mu/a^2=-b_{i_0}/s_{i_0},\qquad b^\sharp=b+\lambda s.
\]
The true shifted \(yb^\sharp\) vanishes through \(i_0\)
in reversed order. Since \(s\) has one clock and zero
total pool, every scalar polynomial moment of
\(b^\sharp\) is identical to that of \(b\).
Also this shift alone preserves all trees through
ordinary order fifteen by \(s\in E_{14}^\perp\).

Direct physical identities for the shifted rows are
\[
 \begin{split}
        s^\sharp&=N b^\sharp-Yb^\sharp
                         =(1-a\lambda)s+\lambda g,\\
        d^\sharp&=2N(Yb^\sharp)-Y^2 b^\sharp
                         =(\beta+2a\lambda)g=\gamma g.
 \end{split}
\]
Here \(\gamma\ne0\): otherwise at the first reversed
nonzero \(yb^\sharp\)-row its true quadratic seed
would be \(-y_i^2 b^\sharp_i\ne0\), a contradiction.
Such a row exists by the unchanged scalar moment
\(\sum_i y_i b^\sharp_i=1/2\).
In particular \(d^\sharp\in E_{13}^\perp\) by
\(g=Ns\), without assuming order sixteen for
the shifted method. At \(i_0\) we have
\(s_{i_0}\ne0,\ d^\sharp_{i_0}=b^\sharp_{i_0}=0\).

## 2. The exact positive-degree flags

For \(\ell\ge1\) define the actual shifted monomial
primitive row
\[
 r_\ell^\sharp=(\ell+1)N(y^\ell b^\sharp)-y^{\ell+1}b^\sharp
           =r_\ell+\lambda a^\ell\bigl((\ell+1)g-a s\bigr).
\]
Let \(Q_0=0\), and build \(Q_{j+1}\) from
\(Q_j,NQ_j,YQ_j\) and \(r^\sharp_1,\ldots,r^\sharp_{j+1}\).
All these rows vanish through the reversed position
\(i_0\), as both shifted weighted inputs and their
strict transpose do. The actual flags satisfy
\(L_j=Ks\oplus Q_j\) through six: \(Ys=as,\ Ns=g\),
and \(g\) is a nonzero multiple of the shifted
first positive credit \(r^\sharp_1=d^\sharp\).
The directness follows by evaluating at \(i_0\).
The original two-seed flag has the same decomposition
with the subflag generated only by \(d^\sharp,N,Y\):
its first step spans \(s,g\), and its only additional
credit is \(d\in Ks+Kg\). Since the original
two-seed and monomial flags agree through six,
the two shifted positive subflags agree as well.
In particular their exact ranks are \(j\).

At invariant rank two the [actual low decomposition](../erk16-width25-eighth-nine-stationary-single-first-seed/README.md#2-the-invariant-part-of-the-low-original-flag)
has \(L_1\) clock invariant. The actual \(Yg\) in
\(L_1=Ks+Kg\) has zero \(s\)-coefficient by
evaluation at \(i_0\); hence \(d^\sharp\) has one
numerical clock. Neither \(Q_2\) nor \(Q_3\)
can be clock invariant because the respective
\(L_j=Ks+Q_j\) is not. The
[paid quadratic one-site proof](../erk16-paid-physical-weak-ingress/README.md#2-a-fully-paid-exclusion-of-one-quadratic-seed-site)
uses only the four exact low quadratic and monomial
ranks, their two clock escapes, the positive-degree
primitive identities on the actual strict operator,
and the reflected scalar moments through order eight.
These all apply to \(b^\sharp,d^\sharp,Q_j\)
here; the proof does not require a shifted first
row to vanish separately. This eliminates rank two.

At invariant rank one, \(U=Ks\) and
\(L_2=Ks+hK[Y]_{\le1}(y)\) with at least seven
distinct quotient components. Since \(g\in L_1\)
and \(Yg\in L_2\), its quotient polynomial degree
is zero. It is nonzero, so \(g\) generates the
whole cycle. Since \(g\) and its marks vanish at
\(i_0\), the split exact flags give
\[
                    Q_j=d^\sharp K[Y]_{\le j-1}(y)
                          \quad (1\le j\le6),\qquad
                    E_8^\perp=Ks+Q_6 .
\]
The actual nonzero \(d^\sharp\)-rows therefore
have at least seven numerical labels.

## 3. The two original terminal alternatives

If \(y_t=0\) at the original last stage, then
\(s_t=0\) and all original reverse flags are
terminal-zero. Hence the actual \(e_t\in E_8\);
also \(b^\sharp_t=b_t\ne0,\ d^\sharp_t=0\).
The physical row \(i_0\) cannot be \(t\) since
\(s_t=0\), and cannot be the origin since the
nonzero \(s\) has zero total pool. Thus it is a
nonorigin nonterminal true blind row for the
shifted weight and quadratic seed. This ingress
does not claim the usual offseed scalar exit
without auditing the shifted port hypotheses.

If \(y_t\ne0\), strictness and \(b_t\ne0\)
give \(s_t=-y_t b_t\ne0\), so \(y_t=a,\ i_0=t\).
Also \(\mu=a,\ \lambda=1/a\).
The shifted terminal weight is zero and deletion
of this actual trailing stage keeps original
rooted profiles on the remaining prefix; it
has ordinary order at least fifteen. Its
\(E_8^\perp\) is exactly the restricted \(Q_6\)
because \(s_t\ne0\) and \(Q_6\) is terminal-zero.
The pure ranks are unchanged through grade
eight since \(e_t\notin E_8\).
The actual shifted first seed on the prefix
is \(\lambda g=(\lambda/\gamma)d^\sharp\).

In this invariant rank-one case the proof of
the [stationary theorem, rank-one trace part](../erk16-width25-eighth-nine-stationary-single-first-seed/README.md#3-rank-one-the-literal-first-seed-gives-an-order-sixteen-crop)
shows the original \(E_7\)-trace on the physical
\(s\)-support is uniform, before using stationarity.
For a nonunary rooted tree of size sixteen every
child of size at most seven gives a uniform unary
factor on these original sites and there is at
most one larger child, of size at most fourteen.
Its unary factor pairs to zero against \(s\)
because \(g=Ns\) annihilates \(E_{13}\).
Thus the shifted output retains every nonunary
equation at order sixteen. The only possible
errors are at a size-sixteen unary root with
child vector \(v\) of size fifteen. The error
there is exactly \(\lambda g^\top v\), the same
on the old stage vector restricted to the prefix
because \(g_t=0\).

There cannot be any nonzero shifted output
weight at a physical site \(j\) after the
latest \(d^\sharp\)-site of the prefix.
Otherwise add \(\eta e_j(d^\sharp)^{\mathsf T}\)
to the prefix matrix, using restricted columns
and original physical indices. It is strict.
The row \(d^\sharp\) annihilates the prefix
\(E_{13}\); consequently the modification
leaves all rooted profiles through size
fifteen, and all nonunary size-sixteen
profiles, unchanged. It changes each
size-sixteen unary output by exactly
\(\eta b^\sharp_j(d^\sharp)^{\mathsf T}v\).
Choosing \(\eta=-\lambda/(\gamma b^\sharp_j)\)
would repair all missing top equations and
give a forbidden width-24 order-sixteen
tableau. Finally a quadratic seed has no
entry after the last live weight by strictness,
and vanishes there too if its reflected clock
is zero. Therefore the shifted last live site
is itself the latest quadratic seed, at a
nonzero reflected clock. This is a necessary
condition, not an exclusion of the nonliteral
invariant-rank-one case.
