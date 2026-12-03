# A nonzero first seed at reflected zero has an ordinary quadratic band

Let an original strictly explicit 25-stage Runge–Kutta tableau
have ordinary rooted order sixteen over a field with \(16!\ne0\).
Use rooted grades equal to size minus one, pure/full spaces
\(F_j,E_j\), and the original reflected monomial flags \(L_j\).
Put \(c=A\mathbf1,\ y=1-c,\ N=A^{\mathsf T}\),
\(s=Nb-yb,\ d=2N(yb)-y^2b\), and let \(Y\) multiply by \(y\).
Assume \(f_8=9\), \(s\ne0\) is supported at the single
numerical reflected clock zero, and \(Ns\ne0\).
Then \(d\) is a nonzero scalar multiple of \(Ns\), the
original terminal \(t\) has \(b_t\ne0,\ y_t=d_t=0,\ e_t\in E_8\),
and
\[
                E_8^\perp=dK[Y]_{\le5}(y)+Ks ,
                   \qquad \#\{y_i:d_i\ne0\}\ge7 .
\]
The extra \(s\) is nonzero at a true nonorigin
nonterminal blind row \(g\) with \(d_g=y_gb_g=0\),
and is zero at every \(J\)-site
\(J=\{i:d_i=0,\ y_i b_i\ne0\}\).
In the low cyclic decomposition of \(L_2\), the
invariant rank-two alternative is impossible over
every paid field. The displayed remaining
rank-one alternative is not excluded in this note.

## 1. The quadratic first read fixes the original seed

By the [nonzero-first census](../erk16-width25-eighth-nine-backward-census/README.md)
the exact original two-seed and monomial flags
agree and have ranks \(j+1\) for \(0\le j\le6\),
with \(L_6=E_8^\perp\).
Stationarity is already excluded by the
[stationary one-label proof](../erk16-width25-eighth-nine-stationary-single-first-seed/README.md);
here it is explicitly assumed absent.
Since \(N\) is nilpotent and \(Ns\ne0\),
\(s,Ns\) are independent and \(L_1=Ks+K(Ns)\).

Read the original rows in reversed physical order.
Let \(j\) be the first nonzero \(yb\)-row;
it exists by \(\sum_i y_i b_i=1/2\).
Strictness gives \(d_j=-y_j^2b_j\ne0\).
Here \(y_j\ne0\), so \(s_j=0\).
Writing \(d=\alpha s+\beta Ns\) shows
\(\beta\ne0\), and \((Ns)_j\ne0\).
By strictness there is a nonzero \(s\)-row
strictly earlier in reversed order. At the
first such row \(g\), both \(Ns\) and \(d\)
vanish: the first has no previous \(s\)-donor,
and the second has no previous \(yb\)-donor
and \(y_g=0\). Evaluating there gives \(\alpha=0\).
Thus \(d=\beta Ns\) on the actual physical rows.

The [paid live-last census](../erk16-width25-eighth-nine-backward-census/README.md)
also gives \(b_t\ne0\). Strictness gives \(s_t=-y_t b_t\),
which can only vanish: a nonzero value would have
nonzero clock, contrary to the support of \(s\).
Thus \(y_t=d_t=0\). Every actual monomial primitive
row and its marked or transposed successor in the
flag vanishes at \(t\). The equality \(L_6=E_8^\perp\)
therefore gives the literal original \(e_t\in E_8\).
The first \(s\)-row \(g\) above is not \(t\)
because \(s_t=0\), and is not the physical origin
because that origin has \(y=1\).
It has \(s_g\ne0,\ d_g=y_gb_g=0\).
Also \(s|_J=0\) by its reflected-zero support.

## 2. Keep the positive-degree reverse credit separate

Write \(r_\ell=(\ell+1)N(y^\ell b)-y^{\ell+1}b\),
the actual normalized monomial row, for \(\ell\ge1\).
Define \(Q_0=0\) and define \(Q_{j+1}\) by taking
\(Q_j,NQ_j,YQ_j\) and adjoining
\(r_1,\ldots,r_{j+1}\).
Every \(Q_j\)-row vanishes through the original
reversed position \(g\), since all the positive
weighted inputs vanish through there, and the
two operations preserve this prefix vanishing.
The original flag recursion, \(Ys=0\) and
\(Ns=\beta^{-1}d\), \(d=r_1\), give
\[
                     L_j=Ks\oplus Q_j,\qquad \dim Q_j=j
                                \quad(0\le j\le6).
\]
The sum is direct by evaluation at \(g\).
The analogous subflag built only from \(d,N,Y\)
equals \(Q_j\) through six, by the original
equality of the two-seed and monomial flags.
This statement concerns the original positive-degree
rows, not an invented tableau with first seed zero.

Use the invariant room \(U\) of \(L_2\) and the
cyclic generator \(h\) of the
[one-label low decomposition](../erk16-width25-eighth-nine-stationary-single-first-seed/README.md#2-the-invariant-part-of-the-low-original-flag).
That decomposition and the noninvariance of
\(L_2,L_3,\ldots,L_6\) are obtained before using
stationarity, and apply here. At invariant rank
two \(L_1=U\), by the original mark
\(YL_1\subseteq L_2\) and separation of \(h,Yh\).
Since \(Yd\in L_1=Ks+Kd\), its \(s\)-coefficient
is zero by evaluation at \(g\), where \(d_g=0\).
Thus \(d\) has one numerical label. Neither \(Q_2\)
nor \(Q_3\) can be invariant, since adding the
invariant line \(Ks\) would make \(L_2\) or \(L_3\)
invariant. The
[paid quadratic one-site argument](../erk16-paid-physical-weak-ingress/README.md#2-a-fully-paid-exclusion-of-one-quadratic-seed-site)
uses exactly \(Q_1,\ldots,Q_4\) with those exact
ranks, their equality with the corresponding
quadratic-generated subflags, their two clock
escapes, and the original weighted scalar moments.
Its five low stopped equations use only the
positive-degree primitive rows and \(N,Y,d\),
not the separate \(r_0=s\). Thus it applies
verbatim with \(Q_j\) in place of the flags
named there, and gives a contradiction.

At invariant rank one, \(U=Ks\) and
\(L_2=Ks+hK[Y]_{\le1}(y)\). Since
\(d\in L_1\) and \(Yd\in L_2\), comparison on
the at-least-seven quotient components shows
the modulo-\(Ks\) coefficient of \(d\) has
degree zero. It is nonzero since \(d_j\ne0=s_j\).
Consequently the true \(d\)-class generates the
whole \(h\)-cycle; in particular
\(L_6=Ks+dK[Y]_{\le5}(y)\).
Each nonzero numerical component of its class
requires some actual nonzero-\(d\) row at that
clock. Thus there are at least seven such
numerical labels. This proves the stated ingress
without applying a scalar exit outside its
characteristic domain.
