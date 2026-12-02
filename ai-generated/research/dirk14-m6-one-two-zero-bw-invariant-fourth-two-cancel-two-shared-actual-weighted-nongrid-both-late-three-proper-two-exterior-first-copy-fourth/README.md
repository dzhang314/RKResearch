# Real DIRK14 M6 (1,2): fourth opening of the first signed copy is impossible with no earlier exterior

**Scope.** The original real ordinary width-19 order-14
chart of the [three-proper/two-exterior ingress](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-three-proper-two-exterior-ingress/README.md):
full \(E_{11}\), original M6 \((1,2)\), nonzero \(q\)
pools, nonlocal \(d\), zero \(bw\) pools, \(F_4=U_f\),
and \(h=e=2\) with the two genuinely mismatched fixed proper
heads. Both ordinary-live opposite signed nongrid copies
are forward later than \(i_3\) and have precisely three
proper predecessors of \(p\) in reverse. Both ordinary-zero
exteriors are strictly after \(p\) in reverse (\(\eta=2\)).
Here \(j\) itself follows all three proper predecessors
in reverse. We exclude this fourth opening only.

Write \(N,y,v,d\) in the true reverse order and normalize
by the actual nongrid reflected clock \(\zeta\), so the
pair clock is 1; the ingress supplies the fixed cubic
for unnormalized \(\zeta\). The true initial distinct
nonzero weighted stages are \(a,b,c,1\) in that order,
after the terminal \(y=d=0\). Write
\(e=D_a=a^3/6,\ U=D_b,\ V=D_c\) for their actual
signed cubic per ordinary weight, and use the genuine
\(H,L_4,K_1,L_5\) bands as in
[the first position](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-three-proper-two-exterior-first-copy-first/README.md), §1.
All three proper ratios are nonzero. In this proof the
ratio \(D_j\) at 1 is not assumed nonzero.

On the four actual distinct nonzero clocks let \(m_t\)
be the pure moment solve at receiver 1 with RHS
\((1/2,1/3,1/4,1/5)\) and \(g_t\) the signed ordinary
correction with RHS \((0,1,L_4(1),L_5(1))\). The two
actual ordinary rows, grouping only ordinary numeric-1
donors, are \(m+D_jg\) and \(m+D_pg\). No exterior
occurs even at \(p\). For the two true signed
\(N((y-1)d)\) comparisons the filter kills both
numeric-1 signed entries separately. Because the
true difference \(D_p-D_j\ne0\), their difference
and the original individual \(j\) comparison give
both paid identities
\[
 \sum_{t=a,b,c}D_t(t-1)g_t=(K_1-H)(1),\qquad
 \sum_{t=a,b,c}D_t(t-1)m_t=0.
\]
The pure second equation comes from subtracting
\(D_j\) times the first from the literal \(j\) read.
It uses neither an artificial division by \(D_j\)
nor replacement of its grade-five local terms.

The fixed pure pivot \((c-1)m_c\) is nonzero (a
unit over all complete places below). Thus the second
identity sets
\[
        V=-\big(e(a-1)m_a+U(b-1)m_b\big)/((c-1)m_c),
\]
an affine expression in \(U\).
Use the literal chronological second tap and diagonal
\(T=(b^3/6-U)/(a(b-a)),\ \delta=b/2-aT/b\).
Obtain \(\bar L=UL_4\), \(\bar H=UH\) from the two
actual samples \(a,b\), precisely by the first-two
formulas of the first-position paper but with
\((P,Q)=(a,b)\):
\[
 (\bar L,\bar H)(a)=(3Ua/2,Ua/2),\qquad
 (\bar L,\bar H)(b)=(U(a+b)+b^3(b-2a)/12,U\delta+eT).
\]
At true third proper row \(c\), the scaled taps \(Y_t\)
on \(a,b,c\) solve
\((Uc^2/2,U(c^3/3+V),Uc^4/4+V\bar L(c))\) in
degrees 1–3. Its actual \(Nd\) provides
\(F=\sum D_tY_t-V\bar H(c)=0\).

The actual first-three rows likewise give
\(\widetilde L=UVL_5,\ \widetilde K=UVK_1\) by
the measured lists at \(a,b,c\):
\[
\begin{split}
\widetilde L:&\quad 9UVa^2/5,\quad
 V(Ta^4+\delta b^4-b^5/5),\quad\sum t^4Y_t-Uc^5/5,\\
\widetilde K:&\quad UVa^2/2,\quad
 V(U\delta b+Tea),\quad\sum tD_tY_t .
\end{split}
\]
Let \(\bar g_t=UVg_t\), obtained by the four-moment
solve on \((a,b,c,1)\) with RHS
\((0,UV,V\bar L(1),\widetilde L(1))\).
The first true pair identity then gives a separate
necessary equation
\[
  G=\sum_{t=a,b,c}D_t(t-1)\bar g_t -
                  (\widetilde K(1)-V\bar H(1))=0 .
\]
In particular it is the paired identity itself,
not the individual \(j\) equation multiplied by a
speculatively nonzero \(D_j\). No \(D_j\) occurs in
either \(F\) or \(G\).

After the affine substitution for \(V\), all \(Y_t\)
have degree at most two in \(U\), as does
\(\widetilde L\); \(\widetilde K\) has degree at most
three. The \(\bar g_t\) also have degree at most
two. Hence both \(F,G\) have degree at most three
in \(U\) over the original fixed clock field.
An actual solution would make their padded
\((3,3)\) determinant zero, even without any
nonzero-leading guard on a ratio polynomial.

The two exact modes retain all 120 ordered fixed
proper triples and all three roots of the paid
\(\zeta\) cubic at each of two complete primes.
The pure pivot, both cubic leading coefficients
and the padded determinant have nonzero norm in
all 360 places counted with extension degree.
All original clock denominators are units as
well. This gives an exact characteristic-zero
nonvanishing result, without reducing unknown
\(U\) or an individual copy's signed amplitude.

The two modes use independent clock factorization
and arithmetic, Gaussian vs cardinal moment solves,
and determinant expansion vs Gaussian pivots.
No Lean compiler or numerical fit is used.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~

