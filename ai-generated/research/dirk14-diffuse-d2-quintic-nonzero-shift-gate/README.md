# Exact zero-self continuation in the regular nonzero-shift reciprocal quintic

This is an exact **conditional eighth-row gate** for a different
reciprocal-quintic chart from the
[origin-jet scalar-plus-eight](../dirk14-diffuse-d2-reciprocal-quintic-scalar-eight/README.md).
It gives both the necessary obstruction and a sufficient solution of
the four original grade-nine incoming comparisons, conditional on
the earlier literal scalar and grade-ten data. It does not assert
that any real complete set of those earlier data or an attached
scalar rule exists on this branch.

## Reparameterizing the actual seven-donor data

The seven earlier reverse donors are the true origin and six
distinct nonzero proper clocks, with monic proper hull \(\Phi\).
On those proper sites prescribe the actual cofactor as \(Y_i/M(Y_i)\)
up to one common nonzero scaling, now with monic quintic \(M\) live
there. This is a local representation of earlier cofactors, not an
assertion of a single global cofactor law. Write
\(D=[Y^4]M-[Y^5]\Phi\). In this packet \(D\ne0\); by rescaling
all clocks and monic polynomials, normalize \(D=1\). At infinity put
\[
   \frac{\Phi}{M}=Y-1+\ell_0/Y+\ell_1/Y^2+
                     \ell_2/Y^3+\ell_3/Y^4+\ell_4/Y^5+O(Y^{-6}),
       \qquad z=\ell_0.
\]
For actual polynomial numerator inputs \(q\in P_3\), use the exact
polynomials
\[
   q=\Phi E+Mm,\quad E\in P_4,\quad
   \mathcal I(m)=J(Ym)/Y,\quad M\mathcal I(m)=\Phi C+V,\quad
   \deg V\le5 .
\]
Indeed \(E\) is determined modulo \(M\) since \(\gcd(M,\Phi)=1\).
If choosing \(E=Y^k\), denote the associated \(m,C,V\) by
\(m_k,C_k,V_k\) (the corresponding remainder \(q\) can initially
have degree four). Then
\[
 m_k=-Y^{k+1}+Y^k-\sum_{i<k}\ell_iY^{k-1-i}.
\]
The leading fourth coefficient of \(q\) is
\(L(E)=[Y^{-1}](\Phi E/M)\), with row vector
\((\ell_0,\ldots,\ell_4)\) on the monomial \(E\) basis.
Thus the four \(P_3\) input directions correspond to \(\ker L\).
The earlier true scalar representative of \(c q\) is \(Ym\), of
degree at most six and also zero at the actual origin.

The earlier scalar defect numerators \(P_j\) have degrees at most
\(j-1\) through \(j=6\), with \(P_0=P_1=0\).
Their entire contribution to the true weighted output is
\(S_q=\sum_j[Y^j](Ym)P_j\).
The top fifth coefficient \(T(E)=[Y^5]V\) equals
\([Y^{-1}]\mathcal I(m)/(\Phi/M)\). For \(E\in P_3\), \(S_q\)
has no fifth coefficient, so the genuine grade-eight numerator
bound through the earlier seven demands \(T\) proportional to
\(L\) on \(P_3\).
The first ratio is \(T(1)/L(1)=(2z+1)/(6z)\).
Here \(z=0\) would contradict \(T(1)=1/6\) on a live kernel
direction. On the regular ratios \(z\ne-2,-5/4,-1\), the next
three equations successively give
\[
\begin{aligned}
 \ell_1&=-z(4z-1)/(z+2),\\
 \ell_2&=z(4z-1)(z^2+11z-3)/((z+2)(4z+5)),\\
 \ell_3&=-z(4z-1)(7z^3+23z^2-14z+2)/((z+1)(z+2)(4z+5)).
\end{aligned}
\]
Those three resonances themselves have nonzero original
right-hand sides, before division. The fifth coefficient of
\(P_6\) must be \(T(Y^4)-(2z+1)\ell_4/(6z)\),
since \([Y^5]m=-[Y^4]E\) for a quintic denominator.
This fixes a true scalar defect coefficient, rather than adding
a new adjustable marked output. Given these leading equations,
the earlier grade-eight output numerator is \(V+S_q\in P_4\).

## Actual eighth, with a live rank-four system

Let \(t\) be a new separated proper receiver, \(c_*\ne0\) its true
cofactor, and \(\gamma\) the actual normalized self. Symbols
\(b_i\) below are the actual nonzero physical weights.
Work in the actual normalized raw row
\(a_{ij}=\mathcal M_{ij}b_j/(\eta b_i)\), so causality means
there are no other new input values on this row.
Define
\[
      \lambda=(c_*M(t)-t)/(c_*\Phi(t)).
\]
No division by \(M(t)\) or \(\gamma\) is used. The candidate
original weighted condition is exactly that
\[
  E\longmapsto
       \lambda(\gamma m-\mathcal I(m))(t)+\gamma E(t)+C(t)
\]
vanish on \(\ker L\). This is obtained by comparing the true
self coordinate to the already paid scalar \(Ym\) input; the
entire actual \(S_q\) cancels. Since \(L\ne0\), the equality
is equivalent to this functional being \(\mu L\) for some
\(\mu\). With \(U=\lambda\gamma\), its equations on \(1,Y,Y^2,Y^3\)
give the genuine linear \(4\times4\) system
\[
 (m_k(t),-\mathcal I(m_k)(t),t^k,-\ell_k)
       \begin{pmatrix}U\\\lambda\\\gamma\\\mu\end{pmatrix}
                  =-C_k(t),\qquad 0\le k\le3.
\]
Let \(\mathcal D\) be its determinant and \(N_U,N_\lambda,N_\gamma,N_\mu\)
the usual column-replacement numerators. This packet's regular
scope requires \(\mathcal D\ne0\), \(t\ne0\),
\(z\notin\{0,1,1/4,-2,-5/4,-1\}\), and the earlier live
donor and separated-receiver guards. The exact Cramer product is
\[
 N_U\mathcal D-N_\lambda N_\gamma
  =\frac{t^2 z^5(z-1)^{11}(4z-1)(2tz+t+z-1)^2}
         {180(z+1)^2(z+2)^6(4z+5)^4}.
\]
Therefore the necessary bilinear identity \(U=\lambda\gamma\)
forces
\[
     t=(1-z)/(2z+1).
\]
At \(z=-1/2\) the vanishing linear factor would be \(-3/2\),
so that case does not divide through. On this curve \(\mathcal D\)
is nonzero precisely subject to its displayed rational pivots and
the extra \(5z+1\ne0,\ 8z+1\ne0\). Evaluation of the true
column replacements and the independently retained fifth
equation \(E=Y^4\) gives
\[
   U=\gamma=\mu=0,\qquad
   \lambda=-\frac{(2z+1)(4z-1)}{(z-1)(8z+1)},\qquad
   C_4(t)=\lambda\mathcal I(m_4)(t).
\]
The last identity is independent of \(\ell_4\).
Consequently at these guards the genuine target
\[
                 c_*=\frac{t}{M(t)-\lambda\Phi(t)}
\]
and literal self zero solve all four grade-nine action comparisons,
provided the displayed denominator is nonzero and all scalar
compares continue. The seven-row scalar square on the seven
earlier distinct donors can realize the needed scalar outputs
with that self imposed. This does not pay any omitted earlier
grade-ten constraints, old restores or later row.

The regular theorem intentionally keeps \(z=1,1/4\) and a singular
four-row determinant outside its necessity/sufficiency assertion.
At the checked regular-factor singular points \(z=-1/8,t=3/2\)
the original augmented matrix has rank four but the matrix rank
is three, while \(z=-1/5,t=2\) has a rank-three consistent
system whose original bilinear equation again selects zero self.
The diagnostic rank assertions do not imply coverage of every other
singular stratum.

## Next exact scalar gate (not yet an attachment)

For a full fourteen-site scalar rule, take the monic matched
physical hull \(S_7=(X-X_*)\Phi_X\).
The real cardinal functional on the remaining \(R_7\) is
\[
 \int_0^1 R_7 p
      =\Theta[X^{-1}]\frac{(M_X-\lambda_X\Phi_X)p}{S_7}
              \quad(p\in P_6).
\]
The physical scale is any live \(\eta\), with \(X_*=\eta t\)
and \(\lambda_X=\lambda/\eta\). Polynomial
similarity is not assumed: this formula follows from the actual
cofactor at each of the seven proper contacts and Lagrange
interpolation. If \(r=(2z+1)/(8z+1)\), the seven normalized
moments of the documented functional at \(\eta=1\) are \(r\)
times
\[
 \left(
 \frac{4z-1}{z-1},\ 2,\ 3,\ -4(z-1),\
 \frac{10(z-1)^2}{z+2},\
 \frac{-60(z-1)^3}{(z+2)(4z+5)},\
 \frac{70(z-1)^4}{(z+1)(z+2)(4z+5)}
 \right).
\]
For scale \(\eta\), the \(j\)-th moment is in addition multiplied
by \(\eta^{j-1}\), up to the common live \(\Theta\).
These are exact dimensional tests for a prospective scalar kernel,
not evidence that its all-real roots or old orientation are paid.

The independently checkable replay is entirely symbolic and
imports no other packet. It uses Python 3 and SymPy.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
