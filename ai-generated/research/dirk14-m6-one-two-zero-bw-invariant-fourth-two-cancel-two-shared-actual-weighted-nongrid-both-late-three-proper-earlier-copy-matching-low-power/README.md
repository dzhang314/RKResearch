# Real DIRK14 M6 (1,2): neither low-power matching signed law survives an earlier copy

**Scope.** The original real ordinary order-14 width-19
full-\(E_{11}\) M6 \((1,2)\) chart of the
[earlier-copy mean reduction](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-three-proper-earlier-copy-mean-reduction/README.md):
nonzero \(q\) pools, nonlocal cubic \(d\), zero \(bw\)
pools, true \(F_4=U_f\), both proper shared mismatches,
three proper predecessors of \(p\), \(j\) among the
first three weighted debuts, and at most one exterior,
none through the fourth weighted debut. After normalization
by the first nonzero weighted clock, we exclude the
matching signed-to-ordinary ratio law \(D_t=t^k/6\)
on the first three distinct nonzero weighted rows for
\(k=1\) and \(k=2\). A nonmatching third ratio at either
fixed second ratio, the open \(L(U)=0\) locus in this
chronology, and the wider stage bound remain separate.

## 1. The actual fourth is forced to obey the same law

Use the literal reverse convention \(N=A^{\mathsf T}\),
\(v=b\), reflected \(y\), \(d=N(vy^2)-vy^3/3\),
\(D_t=d_t/v_t\) on weighted raws. Let \(s\) be the
fourth proper weighted clock, and \(z\ne0\) the true
nongrid copy clock among the first three. At each of
the first three, all nonzero weighted/signed inputs
have matching \(D_t=t^k/6\), with terminal \(y=d=0\)
and no exterior. Consequently their true \(Nd,N(yd)\)
and positive ordinary moments force the following
polynomials by the affine and quadratic degree caps:
\[
\begin{array}{c|cc}
 k&H(y)&K_1(y)\\ \hline
 1&y/2&y^2/3+1/6\\
 2&y/3+1/6&y^2/4+L_4(y)/6 .
\end{array}
\]
For example on the actual weighted prefix,
\(Nd=N(vy^k)/6\) and \(N(yd)=N(vy^{k+1})/6\);
the genuine probes determine the displayed samples
after division by the nonzero \(D_t\) at those rows.
This equality of two prefix reads is used only there,
not at an unfiltered exterior.

At the actual fourth \(s\ne0\), the ordinary
normalized row on the four clocks is \(m(s)+Wg(s)\),
with \(W=D_s\), and the genuine filtered
\(N((y-s)d)\) gives \(A_s+WB_s=0\) as in the
mean reduction. Its own \(s\)-term is filtered.
Thus the sums defining \(A_s,B_s\) may include
\(s\) with the formal value \(s^k/6\) for the
otherwise unused summand. The pure and defect
ordinary moments now give exactly
\[
\begin{array}{c|cc}
 k&A_s&B_s\\ \hline
 1&-s^3/36&s^2/6\\
 2&-s^4/72&s^2/12 .
\end{array}
\]
Hence \(B_s\ne0\) and \(W=s^k/6\) in each case. No
additional ratio matching at the fourth was assumed.
There is still no exterior through it.

## 2. The actual pair cannot have no preceding exterior

At \(j,p\), if there is no exterior through \(p\),
the true \(N((y-z)d)\) kills both physical pair
donors separately. Subtract the normalized rows
and use \(D_p-D_j\ne0\); it pays
\[
        (K_1-zH)(z)=\sum_t (t-z)D_tg_t(z)
\]
on the four distinct early weighted labels.
For \(k=1\) the right side is \(1/6\) while the
left is \(1/6-z^2/6\). For \(k=2\) the right is
\((L_4(z)-z)/6\) while the left is
\((L_4(z)-z)/6-z^2/12\). Both contradict \(z\ne0\).
This covers an exterior strictly after \(p\) as
well as no exterior.

## 3. A sole interposed exterior also fails by an independent higher read

If the first exterior \(X\) lies after \(s\) and before
\(p\), its true \(N((y-X)d)\) kills its own diagonal.
Since all four available weighted donors now match
the same degree-\(k\) law, the signed exterior comparison
just calculated applies at \(X\) instead of \(z\).
It forces \(X^2=0\), hence \(X=0\) exactly.
Numeric zero is not by itself a contradiction.

Use the genuine \(N(y^2d)=dK_2+\lambda\ell\) of
grade six, with \(\deg K_2\le3\).
At each of the three actual proper predecessors of
\(p\), the lower prefix is exterior-free and none
of those rows has an \(\ell\) term. The actual
signed \(N(y^2d)\) there is the corresponding
ordinary \(N(vy^{k+2})/6\), and yields
\[
 \begin{array}{c|c}
 k&K_2(t)\ \text{at the three genuine propers } t\\ \hline
 1&t^3/4+L_4(t)/6\\
 2&t^3/5+L_5(t)/6 .
 \end{array}
\]
At the actual exterior \(X=0\), the own \(y^2d\)
input is zero, and the earlier weighted donors
give \(L_{k+3}(0)/6\), where this is \(L_4(0)/6\)
or \(L_5(0)/6\). Each displayed cubic identity
holds globally because it is paid at the four
distinct samples: zero and the three propers.
There was no assertion about a local coefficient
at either signed copy.

Finally, at the actual two copies use
\(N(y(y-z)d)\) and subtract their normalized reads.
That true filter kills the earlier exterior at
numeric zero and both physical \(z\)-donors
separately. The local term cancels because
\(v_j=-v_p\) and \(\ell_j=-\ell_p\).
The true nonzero ratio difference gives
\[
     (K_2-zK_1)(z)=\sum_t t(t-z)D_t g_t(z)
\]
with all unique proper donors retained.
For \(k=1\), the right side is
\((L_4(z)-z)/6\); by the measured cubic the left
differs from it by \(-z^3/12\).
For \(k=2\) the right side is
\((L_5(z)-zL_4(z))/6\); the measured left
differs by \(-z^3/20\).
No zero or repeated actual signed input can alter
this because of the stated filter. This excludes
the interposed exterior. The proof uses actual
lower and higher tests, not a second Fubini read.

The exact arithmetic replay checks all constants in
the two power laws and both receipts match.
No compiler or broader stage claim is made.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~

