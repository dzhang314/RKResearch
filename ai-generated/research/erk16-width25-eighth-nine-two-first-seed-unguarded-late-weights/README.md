# Late off-pair live weights can only have reflected clock zero

Let an original strictly explicit width-25 tableau have ordinary
rooted order sixteen over a field with \(16!\ne0\), and let \(f_8=9\)
in rooted grades (size minus one). Assume exactly four actual
nonzero first-seed sites on two distinct reflected clocks \(a,z\).
Write \(c=A\mathbf1,\ y=1-c,\ N=A^{\mathsf T}\),
\(s=Nb-yb=s_a+s_z\), with \(a\) the first fibre to finish in
original physical order. The
[two-label census](../erk16-width25-eighth-nine-two-first-seed-labels-physical-census/README.md)
gives \(h=Ns_a\) and, for \(2\le j\le6\),
\(L_j=K s_a+K s_z+h K[Y]_{\le j-2}(y)\).
In particular \(h\) is supported strictly before both original
pair finishers. Let \(T\) be the original physical sites
strictly after the last nonzero \(h\)-site.

Every actual \(b\)-live site in \(T\) outside the two pairs has
reflected clock zero. A pair on a nonzero numerical label
whose two physical mates are in \(T\) has zero ordinary
signed weight sum. Both conclusions hold **without** a literal
terminal or a shifted-output hypothesis.

For a scalar polynomial \(p\) in the reflected coordinate,
write \(Jp(r)=\int_0^r p(X)\,dX\) for the formal primitive.
The [paid original primitive flag](../erk-native-paid-primitive-and-physical-reverse-port/README.md)
puts
\[
                         N(b\,p(y))-b\,(Jp)(y)\in L_{\deg p}.
\]
In particular, for
\[
                 p_k(X)=X^k(X-a)(X-z)\qquad (k=1,2,3)
\]
each discrepancy is on \(T\) a combination of the two original
signed pair rows; the true \(h\)-polynomial vanishes on \(T\).
Each \(p_k\) kills weights at the two pair labels and at zero.

If there is a live off-pair site in \(T\) with nonzero reflected
clock, let \(i\) be the physically latest such site and
\(r=y_i\ne0\). Every original site strictly later than \(i\)
is in \(T\). There \(b\,p_k(y)\) vanishes by the choice of
\(i\) and the three clock factors. Therefore by strictness
\(N(bp_k(y))_i=0\). The discrepancy also vanishes at the
off-pair site \(i\), so \(b_i\ne0\) gives \(Jp_k(r)=0\)
for \(k=1,2,3\).

Such a triple of primitive zeros at any \(r\ne0\) is impossible.
The rescaling \(X=rZ\) is a formal monomial identity and
cancels the nonzero power \(r^{k+1}\) in each primitive.
It would give
\(\int_0^1 Z^k(rZ-a)(rZ-z)\,dZ=0\) for \(k=1,2,3\).
On the three coefficients of the quadratic in \(Z\) these
equations have the respective rows
\[
       \left(\tfrac12,\tfrac13,\tfrac14\right),\quad
       \left(\tfrac13,\tfrac14,\tfrac15\right),\quad
       \left(\tfrac14,\tfrac15,\tfrac16\right).
\]
Their determinant is \(1/43200\), a unit in every paid field.
The leading coefficient \(r^2\ne0\) contradicts the zero
solution. This proves the first statement, without requiring
an orientation or ordering of the numerical labels.

Now \(b\,p_k(y)\) vanishes on **all** of \(T\). At each mate
of a pair contained in \(T\) the transpose evaluation is zero.
For that pair with label \(m\), summing the two original
discrepancy evaluations cancels the signed \(s_m\) row
(the weights of \(s_m\) are opposite), while the other
signed pair row and \(h\) are absent. Thus
\((b_{m,1}+b_{m,2})Jp_k(m)=0\) for all three \(k\).
If \(m\ne0\), the same three-primitive argument forces the
pair sum to vanish. When \(m=0\) no claim about its sum follows.
No physical stages, including any shared numerical mate of
a pair outside its first-seed support, are discarded.
