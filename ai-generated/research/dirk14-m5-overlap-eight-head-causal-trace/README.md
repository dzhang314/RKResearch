# Real DIRK14 local overlap: eight heads and a genuine three-pivot causal trace

**Scope.** Real ordinary width-19 order-14 DIRK, \(C(2)\),
literal-terminal-one full-\(E_{11}\) \(M_5\), \(k=2,\ z_{\rm core}=1\),
nonzero numerical \(q\)-pools, local cubic \(h=\mu H\ne0\), and
**physical** \(Hw\ne0\). This is a new normalization and rank
constraint for the remaining actual overlap only. It does not
invoke a disjoint lower theorem or assert a stage bound.

## 1. Exactly eight numerical head clocks, even at the identity

Use the independently paid
[local mismatch](../dirk14-m5-two-reverse-one-forward-overlap-mismatch/README.md)
and [local grade-nine escape](../dirk14-m5-local-overlap-grade-nine-escape/README.md).
The first nonzero physical forward clock is the proper fixed
\(\theta=\tau\) of the actual mask. In particular \(f_4=2,\ f_5=3\),
\(M_4\ne U_r\), and \(w\) really varies both on and outside the
mask at this one numerical label. There is an actual outside
head there. With \(L=x-\theta\) the true low forms are
\[
 v=wL(c),\qquad v^2=wL(c)Q(c),\quad S=L S_0,\quad
 Q\in\mathcal P_4,\ S_0\in\mathcal P_3,\qquad
 e_s=G(c)+wS(c),\quad G=xD .
\]
In particular \(v=Q(c)\) on all off-pole heads and their
one nonzero amplitude is \(Q(c)/L(c)\).
The already paid clock-local products are \(bH,bw\in U_r\)
and \(q(H)=0\). The local reverse cubic is \(d\in U_r\).

The full numerical space \(B_\infty=\operatorname{Ann}U_r\)
is invariant under clocks and has trace \(\operatorname{span}(1,H,w)\)
on each numerical block, as in the
[common bands](../dirk14-m5-reverse-core-zero-pools/README.md).
At any off-grid label the literal terminal vanishes and
\(G\ne0\), so local unit lies in the span of \(H,w\).
Its ordinary pooled value is therefore zero. The degree-13
ordinary scalar rule on the fixed grid \(\Lambda=\{0,1\}\cup D^{-1}(0)\)
is consequently the standard Lobatto rule, with all eight
strictly positive **pools**, irrespective of raw signs.
At each of these fixed labels the unit is independent of
the local \(H,w\), since the localized ordinary row kills
them and sees the unit with nonzero mass.

The numerical clock-invariant dimension is the sum
of local trace ranks: distinct-clock polynomial cardinals
separate the finitely many blocks. Off pole \(H=0\).
At the pole \(H,w\) are independent by actual amplitude
variation. The unit contributes exactly eight dimensions,
\(H\) one, and \(w\) one per distinct head clock. Thus
\[
                17=19-\dim U_r=8+1+m,\qquad m=8 .
\]
This includes the terminal-identity possibility, where the
older polynomial count alone had allowed more heads.
Off pole each fixed clock has a literal clean class:
the mask is absent there, and the single nonzero head
amplitude has zero ordinary class sum. The literal origin
and literal terminal are retained in those clean classes.

Let \(K_0\) be the seven off-pole head hull and \(K=L K_0\).
The true \(q\mathcal P_3\) on \(w\mathcal P_3\) budget yields
the barycentric \(qw\)-pools \(\eta/K'(r)\), \(\eta\ne0\):
otherwise the local terminal read forces all numerical \(q\)
pools outside the seven \(G\)-roots to vanish, contradicting
the true moment requirement of at least eleven. The genuine
Cauchy transform proof of the short chart therefore applies
also at this overlap:
\[
 \mathcal C_q=-\frac{\eta S_0}{G K_0}
      =\frac{\eta}{Q K_0}-\frac{\eta\omega}{QG},
       \qquad G+S_0Q=\omega K_0,\qquad
          (qw)_{\rm pool}(\theta)=\eta/K_0(\theta).
\]
The constant \(\omega\) may be zero. This uses only numerical
pools; it does not identify the trace coefficients of
individual raw amplitudes.

## 2. Three physical pivots, one masked and one outside base row

At the pole select the first actual mask row \(m\) and first
actual outside row \(e\), with amplitudes \(w_m,w_e\).
The former is the first actual nonzero forward clock row.
Select \(\ell\) as the first extra pivot from variation
within either side: the first mask row with \(w\ne w_m\)
or outside row with \(w\ne w_e\), whichever occurs earlier.
It may precede \(e\) only when it is masked.
These are exactly the three chronological independent
trace columns of \((1,H,w)\).
Indeed one from each side is always independent,
while the initial two in the same side are independent
exactly when their amplitudes differ; every subsequent
trace column expands in the three. Earlier columns
use only the pivots already present at that physical
time. No pivot is a numerical average.

For a covector write \(p_m,p_e,p_\ell\) for its retained
coordinates, chosen to preserve the exact pairings against
\(1,H,w\) at the pole. Use class sums elsewhere and insert
at the first forward representative of each class.
Let \(\pi,E\) be these actual linear maps. Then
\(\pi E=1,\ \ker\pi=U_r\), both commute with the numerical
clock, and \(N'=\pi N E\) is lower triangular in retained
reverse order. For this last fact, an omitted row sends
its trace only to already-present forward pivots, thus
same-or-later reverse pivots. Input insertion at a
retained pivot and the physical lower triangular \(N\)
therefore give no future dependency.

## 3. Causal local normalization and exact signed residues

Write \(B=\beta_\theta>0,\ Q_{\rm pool}=q_{\rm pool}(\theta)\),
and \(\Xi=(qw)_{\rm pool}(\theta)\ne0\).
Use an invertible further lower triangular change on
these three same-clock coordinates. The new mask
coordinate at the earliest forward row \(m\) is the
actual \(H\)-read: \(p_m\) if \(\ell\) is outside, and
\(p_m+p_\ell\) if \(\ell\) is masked. It is silent for
both ordinary and signed weights. The new head
coordinate is the actual \(w-w_mH\) read
\[
 h_*=
 \begin{cases}
  w_e p_e+w_\ell p_\ell, &\ell\text{ outside},\\
  w_e p_e+(w_\ell-w_m)p_\ell,&\ell\text{ masked}.
 \end{cases}
\]
It is ordinary silent and has signed value \(\Xi\).

The last choice is the placement of the ordinary
coordinate and hence of \(h_*\).
Here and below comparisons such as \(e<\ell\) refer
to **forward physical** indices, not clock values.

* If \(\ell<e\), it is masked. Keep the ordinary
  coordinate \(p_e\) at \(e\), and \(h_*\) at \(\ell\).
  Its ordinary and signed values at \(e\) are \(B\) and
  \(Q_{\rm pool}\), since the mask sum is zero.
* If \(e<\ell,\ w_e=0\), keep the ordinary coordinate at
  \(e\) and \(h_*\) at \(\ell\). Its ordinary value is \(B\).
  Its signed value at \(e\) is \(Q_{\rm pool}\) when
  \(\ell\) is masked, and \(Q_{\rm pool}-\Xi/w_\ell\)
  when \(\ell\) is outside. In particular this covers
  the first outside row actually clean.
* If \(e<\ell,\ w_e\ne0\), put the ordinary coordinate
  \((B/\beta_\ell)p_\ell\) at \(\ell\), and \(h_*\) at \(e\).
  Here \(\beta_\ell\) is the actual ordinary coefficient
  before this second change. For
  \(\delta=w_\ell-w_e\) when outside and
  \(\delta=w_\ell-w_m\) when masked, the exact
  pairings give
  \[
     \delta\beta_\ell=-w_e B,\qquad
                \delta W_\ell=\Xi-w_e Q_{\rm pool}.
  \]
  Thus \(\beta_\ell\ne0\), and the normalized ordinary
  row at \(\ell\) has values
  \[
                    \beta_\theta=B,\qquad
       W^{\rm ord}_\theta=Q_{\rm pool}-\Xi/w_e .
  \]

Every placement of \(h_*\) uses only its own and already
earlier reverse coordinates. Its diagonal coefficient
is respectively \(\delta\) or the known nonzero \(w_e\)
(or \(w_\ell\ne0\) in its \(w_e=0\) outside branch).
The mask uses only itself and \(\ell\), which is earlier
in reverse. Hence this is an actual invertible lower
triangular coordinate change \(S_1\), even if other
labels occur between these pivot rows. Set
\(\pi'=S_1\pi,\ E'=E S_1^{-1}\); the discarded operator
\(I-E'\pi'=I-E\pi\) is unchanged and the actual
projected \(N''=S_1N'S_1^{-1}\) is still causal.
No identity is imposed on raw weights or omitted raw
amplitudes.

Consequently the reverse projection has one ordinary
coordinate at each of the eight fixed knots, one
distinct signed/ordinary-silent head per head clock,
and a signed/ordinary-silent mask. It still uses the
true \(U_r\), not a higher-grade quotient. This
normalization is independent of the identity or
nonidentity remainder.

~~~sh
lean -j1 OverlapTrace.lean
sha256sum -c SHA256SUMS
~~~

The module checks the exact cleared two moment equations
for both placements and the weighted coordinate identity.
The real local rank, barycentric moments and chronology
are proved mathematically above.
