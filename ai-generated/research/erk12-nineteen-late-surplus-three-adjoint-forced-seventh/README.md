# The third adjoint head forces the extra seventh pure and all remaining numerical ranks

**Theorem.** In the real ordinary order-twelve strictly explicit
nineteen-stage aligned full-spread \((f_5,f_6)=(5,7)\) chart with
one adjoint clock escape and \(q=3\), the actual doubled-clock
invariant row \(Z\) necessarily has
\[
                            NZ\notin W .
\]
Here \(N\) is the normalized transpose in reverse physical order;
\(W=L_5=\operatorname{Ann} E_6\), written in these coordinates.
Consequently, in *every* such tableau the original numerical and
pure ranks would be
\[
\begin{array}{c|rrrrr}
 j&6&7&8&9&10\\ \hline
 \dim E_j&14&16&17&18&19\\
 \dim F_j&7&10&12&14&16 .
\end{array}
\]
In particular the whole alternative \(f_7=9\) is impossible.
No choice of primal head, fixed failure, ordinary weight sign or
assumption that a spectral parameter is a unit is involved. The
nonneutral \(r=2,4\) alternatives at \(f_7=10\) are not excluded.

## 1. The local invariant row is measured on the full required prefix

Work with [the genuine reciprocal inlet](../erk12-nineteen-late-surplus-three-adjoint-inlet/README.md#2-the-local-mixture-and-the-unrestricted-reciprocal-law):
the half and double are normalized to \(1,2\);
\(a,b\) are the next two distinct clocks of nonzero
\(G=BY(Y-1)(Y-2)\), in reverse physical order. The five numbers
\(0,1,2,a,b\) are distinct. The corrected ordinary score is \(B\);
the actual third-grade adjoint is \(g\). The localized second adjoint
\(d\) may share any of these clocks except zero. Write
\(W=\langle d,Z\rangle+g\mathcal P_2(Y)\), with \(Z\) supported
on 2, chosen to be zero at the first \(d\)-read and to equal
\(B-\lambda g\) at the first nonzero doubled \(g\) and its first
exceptional repeat. These two measured pairs \((B,g)\) are independent,
and
\[
                        \lambda+2=(a-2)^{-1}+(b-2)^{-1}.           \tag{1}
\]
Initially this does **not** identify \(Z\) with that combination
on the entire doubled fibre.

By the original [repeated-row calculation](../erk12-nineteen-late-surplus-neutral-three-complete/README.md#1-genuine-rows-and-the-two-new-ordinary-clocks),
in the nonneutral form supplied by the reciprocal inlet,
\(V=NG=0\) on every physical row **through and including** the
first nonzero \(G\) at \(b\).
Before each such receiver \(i\), the only possible earlier numerical
clock of nonzero \(G\) is \(a\). Therefore the incoming sum
of the \(B\)-reads at \(a\) is zero at \(i\): multiply it by the
nonzero \(a(a-1)(a-2)\) to get \(V_i=0\). At each earlier row of
clock \(a\), \(V=0\) gives \(g=\gamma(a)B\), where
\(\gamma(x)=x^2(x-2)/4\). Thus the incoming \(g\)-sum at \(a\)
is zero as well. Likewise, the genuine
\(V=BY^2(Y-2)^2/4-(Y-2)g\) makes \(g=-B/4\) at every earlier
half-clock row, \(g=0\) at clock zero, and \(g=0\) at any other
earlier clock with \(B=0\) except possibly the double. The \(B\)
at clock zero can be nonzero but never enters an ordinary positive
mark. This accounts for silent rows, repeats and a possibly
intervening read on the original \(d\)-clock.

At receiver \(i\) put \(x=Y_i\); let \(S_1,S_2\) be its incoming
sums of \(B\) at clocks \(1,2\) respectively. The first two of the
[ordinary marked primitives](../erk12-nineteen-aligned-paired-clock-commutator/README.md#ordinary-marked-primitives-through-grade-four)
in the current normalization give
\[
 \begin{split}
 S_1+2S_2&=x^2 B_i/2+2g_i,\\
 S_1+4S_2&=x^3 B_i/3+4g_i/3 .
 \end{split}
\]
They determine the two sums:
\[
  S_1=x^2(3-x)B_i/3+8g_i/3,\qquad
  S_2=x^2(2x-3)B_i/12-g_i/3 .                                  \tag{2}
\]
In particular at \(x=2\) the incoming quartic score
\(N(Y^4B)_i=S_1+16S_2=(20B_i-8g_i)/3\).
The true calibrated quartic primitive at this clock is
\[
       N(Y^4B)_i=32 B_i/5+(-8/3+4\lambda/15)g_i+(4/15) Z_i .
\]
Equating these gives \(Z_i=B_i-\lambda g_i\) on *every doubled
row in this prefix*, not only the two originally calibrated ones.
No equality is asserted about a later doubled peer.

## 2. Its actual advance cannot belong to the fifth adjoint room

At each receiver through the first \(b\), the genuine \(Ng=(1-Y)g\)
and the zero incoming \(g\)-sum at \(a\) give its incoming sum of
doubled \(g\)'s exactly \((1-x)g_i+S_1/4\).
The row \(Z\) is supported at 2, where §1 identifies every
predecessor value. Hence
\[
 (NZ)_i=S_2-\lambda\bigl((1-x)g_i+S_1/4\bigr)
 =\frac{x^2((2+\lambda)x-3(1+\lambda))}{12}B_i
          +\bigl(\lambda x-(1+5\lambda)/3\bigr)g_i.               \tag{3}
\]
This is a causal evaluation of \(NZ\); we do not assign it
a formal grade less than six.

Suppose \(NZ\in W\). Then \(NZ=gD(Y)+\rho Z+\delta d\) for a
quadratic-or-lower \(D\). At the first nonzero \(d\)-read,
\(Z=g=B=0\); (3) gives \(NZ=0\), so \(\delta=0\).
At the first genuine half-clock \(g\ne0\) we have \(Z=0\)
and \(NZ=0\) by (3). Thus \(D(1)=0\).
At \(x=2\), equation (3) is
\((NZ)_i=(1-\lambda)(B_i-g_i)/3\). Comparing the two independent
measured pairs there, with \(Z_i=B_i-\lambda g_i\), gives
\[
           \rho=(1-\lambda)/3,\qquad
           D(2)=-(1-\lambda)^2/3 .                               \tag{4}
\]
At the genuine first reads \(x=a,b\), \(g_i=\gamma(x)B_i\ne0\),
\(Z_i=0\); substituting this in (3) gives
\[
          D(x)=\lambda x+(1-4\lambda)/3+
                                \frac{1-\lambda}{3(x-2)}.        \tag{5}
\]
The same equality holds at \(x=1\) because its right side is zero.

Now the polynomial
\[
 J(X)=(X-2)\bigl[D(X)-\lambda X-(1-4\lambda)/3\bigr]
                                              -(1-\lambda)/3
\]
of degree at most three vanishes at \(1,a,b\).
Consequently \(J=k(X-1)(X-a)(X-b)\), allowing \(k=0\).
Its value and derivative at 2 from (4) are
\[
             J(2)=-(1-\lambda)/3,\qquad
             J'(2)=-(2+\lambda^2)/3 .
\]
The factored form gives, **without dividing by \(k\) or \(1-\lambda\)**,
\[
 J'(2)=J(2)\bigl[1+(2-a)^{-1}+(2-b)^{-1}\bigr]
                    =(1-\lambda^2)/3
\]
by (1). The two derivatives differ by \(-1\). This proves
\(NZ\notin W\), including \(\lambda=1\).

## 3. What the new direction buys

In original coordinates \(NZ\notin W\) means \(ZA\) (up to
nonzero scaling) does not annihilate \(E_6\); some actual
\(A e\), \(e\in E_6\), therefore has \(Z A e\ne0\).
Because \(Z\in K\) is clock-local and annihilates \(E_6\), it
annihilates \(E_6+CE_6\), as well as all scalar polynomials.
Subtracting the ordinary primitive scalar model from \(Ae\)
gives a genuine pure in \(F_7\) which is not in the span of
\(F_6+CF_6\) and the scalar alias \(JF(c)\).
The two possible seventh ranks in the
[late-surplus ledger](../erk12-nineteen-aligned-five-seven-full-spread-late-surplus/README.md)
now force \(\dim E_7=16,\ f_7=10\). Its exact annihilator is the
true \(L_4=\langle d,g,Yg\rangle\).

The rows \(d,g,Yg,Y^2g\) are independent, and \(d\) has only one
clock. Thus requiring both \(\ell\) and \(\ell Y\) to annihilate
\(E_7\) leaves exactly \(\langle d,g\rangle\).
Consequently \(E_7+CE_7\) already has rank 17; \(d,g\) are true
second- and third-grade annihilators of \(E_8\), so
\(\operatorname{Ann}E_8=\langle d,g\rangle\).
Once more the clock spread has annihilator \(\langle d\rangle\),
and the true \(d\) kills \(E_9\), so \(E_9=\ker d\).
Finally, if \(E_{10}=E_9\), stability \(A E_9\subset E_9\)
would force \(dA\) proportional to \(d\). But \(dA\) is a nonzero
multiple of \(g\), independent of \(d\). Hence \(E_{10}\) is the
whole width. The pure ranks follow from the same original alias
ledger \(\dim F_j=\dim E_j-13+j\) at these grades.

In particular on the surviving four/three candidate chart, the true
primal head \(w=A(Ac-c^2/2)\) is of grade three. The ordinary row
\(b\operatorname{diag}(w)\) therefore annihilates \(E_8\) at cost
\(3+8=11\). Its known nonzero coupling to \(g\) modulo \(K\) is
now an actual global identity **modulo \(d\) alone**, with no
independent doubled-row coefficient.

This is a written original-coordinate obstruction with an exact
characteristic-zero symbolic replay, not a native Lean endpoint or
an unrestricted stage-count change.
