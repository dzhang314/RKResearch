# Six early internal providers violate the actual triangular tap comparisons

Consider an original strictly explicit width-25 tableau of ordinary
order sixteen, with actual pure ranks \((f_5,f_6,f_7,f_8)=(5,6,8,10)\),
zero fifth fit, and exactly eight reflected quadratic seed labels.
Work in characteristic zero or \(103\), after the
[eight-seed normalization](../erk16-width25-zero-fifth-eight-seed-normalization/README.md),
and assume the nonzero common blind output tap from the
[suffix dichotomy](../erk16-width25-zero-fifth-eight-seed-suffix/README.md).
The first nonorigin output cannot have **exactly six** earlier
internal zero-output seed rows. This result is independent of
the five- and seven-provider exits. Any earlier zero-clock
origin mate is allowed in the hypotheses.

## 1. Fix the actual scaled rows and the degree-seven hull port

Let \(u\ne0\) be the first nonorigin output clock and let
\(r_1,\ldots,r_6\) be the earlier internal zero-output seed clocks
divided by \(u\), in strict physical order. Their numerical
values are distinct, and one may equal \(1\).
Write \(s_j\) for the original physical index of provider \(j\).
Use Sections 1–2 of the
[quadratic blind-row ingress](../erk16-width25-zero-fifth-eight-seed-first15/README.md):
before specializing its test polynomial, it obtains for each
internal silent row
\[
 P_j(X)=\sigma_j+w_j Q(r_j,X),\qquad
 Q(r,X)=Q_0(X)+r(q_{01}+q_{11}X)+q_{02}r^2,
 \qquad w_j=w_{s_j}\ne0 ,
\]
where \(\deg Q_0\le2\). The constant \(\sigma_j\) is the ratio of
the common blind output scalars at the mate and the first
output. In particular
\[
                     \sigma_j=\frac{b_*L'(1-u)}
                                           {b_{o(j)}L'(1-u r_j)},
 \qquad L(Y)=YJ_7(Y),
\]
by the true reverse Vandermonde equation on the nonorigin output
labels. All its factors are nonzero. The ingress earns the
degrees of \(Q\) from \(A(F_6)\), \(A(F_7\cap\mathcal H)\) and the
actual \(E_9\) signed trace respectively, and handles the
higher primitive deviations using the genuine \(D_7\in F_7\)
and \(D_8\in F_8\).

For \(W=X\prod_{k=1}^6(X-r_k)\), of degree seven, those
deviations and the two unknown high first-output moments
give precisely
\[
 \begin{split}
 B_j&=I_{r_j}(W)-\sigma_j I_1(W)=w_j T(r_j),\\
 T(r)&=I_1(WQ(r,X))+[X^6]W\,\ell_6+\ell_{70}+r\ell_{71}
      =t_0+t_1r+q_{02}I_1(W)r^2.
 \end{split}                                                  \tag{1}
\]
The first equality uses that \(W\) vanishes at every
earlier nonzero seed input to the first output and at both
possible earlier zero-clock rows.
For \(r_j=1\), \(B_j=0\) exactly and \(T(1)=0\) as \(w_j\ne0\).
All other \(B_j\) are nonzero by the fixed-grid replay.
Thus the geometric vector \((t_0,t_1,q_{02})\) is nonzero,
without dividing by \(I_1(W)\) or \(q_{02}\).
For any unshared \(j\), (1) gives \(1/w_j=T(r_j)/B_j\).

## 2. A true triangular system yields the quadratic conditions

For each \(i\) put \(f_i=X\prod_{k\ne i}(X-r_k)\), of degree six.
Then \(f_i(r_i)\ne0\) and \(f_i(r_k)=0\) for \(k\ne i\).
At any provider \(j\le i\), the only potentially nonzero
internal test input has index \(i\) and is not earlier than
provider \(j\). Thus the provider's own earlier-seed tap
sum is zero by strictness. A zero-clock origin mate contributes
zero wherever it is placed because \(f_i(0)=0\). The first
output has the actual tap \(\lambda_i=A_{*,s_i}/u\).
Applying its common blind moments to \(P_j f_i\) and including
the literal exponent-six defect, as in the pinned ingress,
gives
\[
 K_i P_j(r_i)=I_1(P_j f_i)-I_{r_j}(f_i)+w_j\ell_6,\qquad
 K_i=\lambda_i f_i(r_i),\qquad j\le i.                         \tag{2}
\]
This earlier/later test is a comparison of physical indices,
not a sort of the abscissae. The same \(K_i\) occurs in every
row usable for port \(i\), even if the actual tap is zero.

For this port, consider only the unshared providers \(j\le i\).
Divide their equations by the known nonzero \(w_j\) and use
(1). In the arrays on these rows, pass to the quotient by
the two affine columns \(1,r_j\). There the horizontal
\(Q_0\), the linear-in-\(r_j\) coefficients of \(Q\), and the
constant \(\ell_6\) disappear. The projected equation is
\[
                             K_i [\beta]=[\alpha_i],
\]
where, with \(T_j=T(r_j)\),
\[
 \begin{split}
 \beta_j &=\frac{\sigma_j T_j}{B_j}+q_{02}r_j^2,\\
 \alpha_{ij}
 &=\frac{(\sigma_j I_1(f_i)-I_{r_j}(f_i))T_j}{B_j}
                                           +q_{02}r_j^2 I_1(f_i).
 \end{split}                                                  \tag{3}
\]
Both arrays are homogeneous **linear** forms on \((t_0,t_1,q_{02})\).
No \(K_i\) or quotient coordinate is divided out. For a usable
prefix of at least four unshared providers the quotient has at
least two coordinates; take all two-by-two minors of
\([\beta],[\alpha_i]\). They must vanish.
The affine quotient can be taken by subtracting the affine
interpolant at any two distinct rows in that prefix. At the
shared clock, use just \(T(1)=0\) multiplied by each of
\(t_0,t_1,q_{02}\) as additional homogeneous quadratic equations;
do not divide by that row's zero \(B_j\).

Each of these equations is linear in the six entries
\[
 (t_0^2,t_0t_1,t_0q_{02},t_1^2,t_1q_{02},q_{02}^2).
\]
The replay proves this coefficient system has rank six in
every geometric chronology. Over a field it therefore kills
each entry, including the three squares, contradicting the
nonzero vector in (1).

## 3. Exact replay and transfer

The replay constructs the rational beta \(J_7\), checks
orthogonality and reflection parity, and finds all its simple
roots avoiding \(0,1\) over \(\mathbb F_{103^4}\).
The nine Lobatto quadrature weights are computed by the
actual cardinal integral, with their used mass and slope
factors verified nonzero. For each first output and each
missing internal label, equation (1) gives \(B_j=0\) exactly
at a shared clock, and \(B_j\ne0\) at every other provider.
For each of the \(7\cdot7\cdot6!=35280\) possible ordered
provider lists, it checks the whole quadratic coefficient rank:
5040 chronologies with the first output clock missing from the
list and 30240 with a shared clock. All predicates on finite
field elements are explicit zero comparisons.

For characteristic zero, the finite free algebra generated by
the monic Jacobi roots has simple reduction at \(103\), with
distinct roots avoiding the endpoints. The expressions (1)–(3)
used in the coefficient matrix are integral at each such
place. Its denominator factors are moment integers, nonzero
grid differences, nonzero mass and slope factors and verified
unshared \(B_j\); they are units there. A shared clock
detected in the reduction is literally shared before reducing,
so \(T(1)=0\) is a true characteristic-zero condition too.
The rank-six minor from the geometric reduction then lifts.
No tableau or blind clock is reduced; the matrix acts on
whatever three coefficients the original normalized tableau
would have.

Run the standalone replay with Python and python-flint:

    python3 replay.py
