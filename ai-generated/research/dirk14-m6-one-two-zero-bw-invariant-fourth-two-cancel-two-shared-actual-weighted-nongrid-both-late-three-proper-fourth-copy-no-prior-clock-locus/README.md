# Real DIRK14 M6 (1,2): the exterior-free first-fourth-copy opening forces a single cubic clock locus

**Scope.** Use the original ordinary order-14, real, width-19
[actual both-late nongrid chart](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-short/README.md):
full \(E_{11}\), original M6 \((1,2)\), nonzero \(q\)-pools,
nonlocal \(d\), zero \(bw\)-pools, \(F_4=U_f\), and \(h=e=2\)
with its two actual mismatched proper shared heads. Both opposite
ordinary-live nongrid copies are forward later than \(i_3\).
In true reverse order call them \(j,p\), respectively. Suppose
exactly three fixed proper weighted rows precede \(p\), all
three precede \(j\) as well, and there is no ordinary-zero
off-clock exterior through \(p\). Let their reflected clocks
in physical order be \(a,b,c\), with common pair clock \(z\).
We prove the single necessary equation
\[
  2z^3-3(a+b+c)z^2+5(ab+ac+bc)z-10abc=0.                 \tag{1}
\]
This does not presuppose the two-exterior primitive clock
equation. In particular it applies when there are zero or one
exteriors in the tail, all necessarily after \(p\) in this
scope. It is not an exclusion of any later continuation.

## 1. Exact original rows and the sole affine elimination

After the literal terminal, whose reflected \(y=d=0\), the
prefix is exactly \(a,b,c,j,p\) by the physical tails in the
both-late chart. The three proper rows have nonzero cubic
ratios \(D_t=d_t/v_t\), \(v=b\). The true signed filter
\(N((y-z)d)\) kills both physical same-clock inputs
separately. The moment rows on the distinct nonzero
nodes \(a,b,c,z\) at the two actual copies are
\(m+D_jg\) and \(m+D_pg\), grouping only ordinary
taps at \(z\). Here \(m\) has the four positive moments
\((z^2/2,z^3/3,z^4/4,z^5/5)\), and \(g\) has
\((0,1,L_4(z),L_5(z))\). Subtracting the two actual
filtered signed equations and using \(D_j\ne D_p\)
gives the equation on \(g\); subtracting \(D_j\)
times that equation from the actual \(j\) read also gives
\[
 \sum_{t=a,b,c}D_t(t-z)g_t=(K_1-zH)(z),\qquad
 \sum_{t=a,b,c}D_t(t-z)m_t=0.                           \tag{2}
\]
Neither individual copy's \(d\) is assumed nonzero.
These are the grade-four/five comparisons of the
[fourth-copy two-exterior proof, first two paragraphs and
coefficient formulas](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-three-proper-two-exterior-first-copy-fourth/README.md),
but no use of its separate exterior clock cubic is made.

Set \(e=D_a=a^3/6,\ U=D_b,\ V=D_c\).
The actual second strict tap and diagonal are
\(T=(b^3/6-U)/(a(b-a)),\ \delta=b/2-aT/b\).
The actual \(a,b\) samples of \(\bar L=UL_4,\bar H=UH\) are
\[
(\bar L,\bar H)(a)=(3Ua/2,Ua/2),\
(\bar L,\bar H)(b)=(U(a+b)+b^3(b-2a)/12,U\delta+eT).
\]
At \(c\) let \(Y_t\) be the \(U\)-scaled ordinary taps on
\(a,b,c\); their first three positive moments are
\((Uc^2/2,U(c^3/3+V),Uc^4/4+V\bar L(c))\).
The actual \(Nd\) there supplies
\(F=\sum D_tY_t-V\bar H(c)=0\).
At \(a,b,c\) the measured quadratics
\(\widetilde L=UVL_5,\widetilde K=UVK_1\) have samples
\[
\begin{split}
\widetilde L:\;&9UVa^2/5,\quad
 V(Ta^4+\delta b^4-b^5/5),\quad\sum t^4Y_t-Uc^5/5,\\
\widetilde K:\;&UVa^2/2,\quad
 V(U\delta b+Tea),\quad\sum tD_tY_t .
\end{split}
\]
Thus \(\bar g=UVg\) solves the four moments
\((0,UV,V\bar L(z),\widetilde L(z))\).
The first identity in (2) yields the separate polynomial
\[
 G=\sum_{t=a,b,c}D_t(t-z)\bar g_t
                    -\widetilde K(z)+zV\bar H(z)=0.    \tag{3}
\]
This uses no prototype or fitted degree-six source.

Write \(M_t=(t-z)m_t\). If \(u,v\) are the other two fixed
proper clocks then, by integrating the positive-degree
cardinal at \(t\),
\[
 M_t=\frac{z^3\,\pi(u,v;z)}{60t(t-u)(t-v)},\qquad
 \pi(u,v;z)=-3z^2+5(u+v)z-10uv.                        \tag{4}
\]
For example its numerator before integration is
\(y(y-u)(y-v)(y-z)\). In particular the three possible
pivot zeros are literal degree-two conditions, not
unearned nonzero denominators.

## 2. The characteristic-zero factorization

First suppose \(M_c\ne0\), so the second identity in (2)
gives \(V=-(eM_a+UM_b)/M_c\). Normalize all clocks
and \(N\) by \(a\ne0\), and put
\(q=b/a,\ r=c/a,\ s=z/a\), now \(a=1\).
No ordered sorting is involved in this normalization.
The exact expressions for \(F,G\) have degree at most
three in \(U\); their reduced rational denominators
contain only allowed clock factors and \(M_c\). Writing
\(F_n,G_n\) for their reduced numerators, the padded
\((3,3)\) Sylvester determinant in \(U\) is precisely a
nonzero rational multiple of
\[
\begin{split}
&q^{11}r^8(q-1)^9(r-1)^3(q-r)^3s^6
(s-1)^3(q-s)^3(r-s)^3\\
&\quad\cdot\pi(1,q;s)^4\pi(1,r;s)\pi(q,r;s)
 \bigl(2s^3-3(1+q+r)s^2+5(q+r+qr)s-10qr\bigr).
\end{split}
\]
The full multivariate rational calculation uses both
the polynomial resultant and an independent subset
determinant of the six-row matrix. An actual common
root forces this padded determinant zero even at a
degree drop. The first line is nonzero by literal
distinct nonzero clocks; the \(\pi(1,q;s)\) factor
is the earned \(M_c\ne0\) branch. Equations (1) or
one of the other two pivot zeros must follow.

## 3. All three exceptional pivots are genuinely excluded

These tests use the original coefficient fields; for
them normalize by \(z\ne0\) instead, so the pair is at 1.

* If \(M_c=0\), \(M_b\ne0\): the two purported zeros
  \(\pi(a,b;z)=\pi(a,c;z)=0\) would give \(z=2a\)
  and then \(-2a^2=0\). The same argument applies
  to any two pivots with the corresponding common
  nonzero proper clock. Thus \(U=-eM_a/M_b\) is
  fixed and nonzero by (2), leaving \(V\) as the
  sole variable. Equations \(F,G\) have degree at most
  two in it: \(Y,\widetilde L,\bar g\) are all affine
  in \(V\), and every multiplication by a signed ratio
  is at most one additional factor of \(V\).
* If \(M_b=0\) and \(M_c\ne0\), (2) fixes
  \(V=-eM_a/M_c\ne0\). The sole variable is \(U\);
  \(Y,\widetilde L,\bar g\) are affine in \(U\),
  \(\bar H,\widetilde K\) have degree at most two,
  and \(F,G\) have degree at most two.
* If \(M_a=0\) and \(M_c\ne0\), \(V=-(M_b/M_c)U\).
  Both \(F,G\) have the exact polynomial factor \(U\)
  before specialization: \(Y,\widetilde L,\widetilde K\)
  and \(\bar g\) are all multiples of \(U\), and both
  subtracted terms are multiples of \(V\). After removing
  \(U\ne0\), their degrees are at most two. No modular
  zero is used to remove this factor.

At each of the two complete primes the monic six-clock
hull splits into six simple distinct nonendpoint roots.
For each of the 120 ordered choices and each of the
three pivot cases, its degree-two clock polynomial
retains both roots, counted with residue extension degree.
The complete 240-place check verifies every clock
denominator and indicated pivot is a unit, and both
degree-two leading coefficients and the padded (2,2)
determinant have nonzero norms. Therefore the determinant
is nonzero at every characteristic-zero clock solution
of that pivot equation. This uses only finite free monic
clock algebras and fixed rational coefficients; no value
of a putative actual \(U,V,D_j\) is reduced in this
argument. It excludes all the exceptional pivots
and proves (1). The two arithmetic modes use independent
finite factorizations, cardinal vs Gaussian moments,
and Gaussian vs Euclidean determinant checks.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~

