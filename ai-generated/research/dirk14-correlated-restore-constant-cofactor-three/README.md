# Constant-cofactor scalar attachment and three causal rows for the correlated restore

This is a separately checkable **positive prefix**, not an ordinary
order-fourteen tableau. It uses the
[actual four-copy correlated restore at old ratio −5/3](../dirk14-minus-five-thirds-correlated-restore/README.md).
The twelve live distinct late labels and true scalar degree-thirteen
quadrature are constructed. The genuine grade-seven response has
the required linear and squared moments. The first three normalized
reverse rows pay all ten scalar and marked reads, and the third
is strictly non-diagonal. Nine reverse rows and full ordinary
rooted closure remain open.

## 1. A constant-cofactor scalar construction

Use reflected \(X=1-c\). Set the rational old forward scale
\(a=89/1000\), \(v=1-a,\ u=1+5a/3,\ d=1+a\). The monic
weighted old hull is \(B_3=(X-1)(X-u)(X-v)\); the four
literal evaluation hull is \(B_4=B_3(X-d)\).
The strictly live passive primitive discrepancy is
\(\delta=71a^6/264\).
Put \(\omega=(X-1)(X-u)>0\) on \((0,1)\).
Let \(J_5,J_6\) be the monic degree-five and degree-six
orthogonal polynomials for this weight. With \(w=.97\), define
\[
   S(X)=\frac{(X-w)J_6(X)+\nu J_5(X)}{X-v},
       \quad \nu=-\frac{(v-w)J_6(v)}{J_5(v)} .
\]
Everything here is rational-coefficient and both displayed
Gauss values are live in the exact replay. The division is
exact and \(S\) is monic of degree six. Since
\(\deg((X-w)P_4)\le5\), it satisfies
\(\int_0^1 B_3 S P_4=0\). Six strict rational sign brackets
give its six simple real roots, disjoint from the four old
copies. The reference hull \(\Omega_0=B_3 S\) thus has
nine distinct scalar sites and its cardinal integral weights
\(\gamma_z\) integrate through degree thirteen. All nine
are live, including the added proper site near \(w\).
Indeed at this explicit \(a\), \(v\) is off the degree-six
Gaussian grid; numerically the minimum absolute reference
weight is \(3.7005\cdot10^{-5}\) with a strict outward guard.

Use the nonzero constant \(p=B_3(d)S(d)/\delta\).
Interpolate \(T_5\) on the six \(S\)-roots by
\[
                     T_5(z)=-\frac{p^2}{\Omega_0'(z)\gamma_z}.
\]
With \(\kappa=10^{-42}\), construct a monic \(P_6\) as below
and put \(L=S P_6+\kappa T_5\). The twelve simple real
\(L\)-roots are the late physical labels, disjoint from all
four old evaluations and all six roots of \(S\).
The three old weights and twelve late weights are
\[
 \begin{split}
   b_z&=\gamma_z+\frac{\kappa p^2}{\Omega_0'(z)L(z)}
                 &&(B_3(z)=0),\\
   b_i&=\frac{\kappa p^2}{\Omega_0(X_i)L'(X_i)}
                 &&(L(X_i)=0).
 \end{split}
\]
The passive fourth old weight is zero; all fifteen specified
weights are live.

For a polynomial \(f\in P_{13}\), write \(f=\Omega_0 q+R\)
with \(q\in P_4,R\in P_8\). The true quadrature and the
ordinary integral both kill \(\Omega_0 q\): the late sum is
a leading cardinal coefficient of \(\kappa p^2q\) on
twelve sites and the old sum is zero. For \(R\), partial
fractions of \(R/(\Omega_0 L)\) give
\[
      \sum_{L(X_i)=0}\frac{\kappa p^2 R(X_i)}
                              {\Omega_0(X_i)L'(X_i)}
      =-\sum_{\Omega_0(z)=0}\frac{\kappa p^2 R(z)}
                              {\Omega_0'(z)L(z)}.
\]
There is no residue at infinity, by degree. The interpolation
of \(T_5\) replaces the six \(S\)-root terms by the reference
weights there, while the terms at the \(B_3\)-roots cancel
their changes to the old weights. Thus this is exact scalar
quadrature, not a small scalar residual.

The **prescribed** correlated response and raw first marker are
\[
                r_i=\frac{B_3(X_i)S(X_i)}p,\qquad
                G_i=\frac{p}{B_4(X_i)L'(X_i)} .
\]
They give \(b_i r_i=\kappa p/L'(X_i)\) and
\(b_i r_i^2=\kappa B_3(X_i)S(X_i)/L'(X_i)\).
Leading-cardinal cancellation pays \(r\cdot b_L P_7\)
and \(r^2\cdot b_L P_1\) exactly. With
\(\psi=B_3/B_3(d)\), \(r-\delta\psi\) is in \(B_4P_5\)
because it vanishes after dividing by \(B_3\) at \(d\).
Hence \(G(r-\delta\psi)\perp P_5\), again by leading coefficients.
These are the exact correlated tests; \(G\) still needs to be
realized by every row of the normalized reverse matrix.

## 2. Three physical contacts including a true departure

The normalized height on a late root is
\[
                       h(X)=G_i/b_i=\frac{S(X)}{\kappa p(X-d)}.
\]
The first two numerical reverse labels \(A,B\) are the indicated
simple roots near the two smallest \(S\)-roots of
\(S(X)-(\kappa p/2)X^2(X-d)=0\). Thus their actual heights
are \(A^2/2,B^2/2\), respectively. Put \(s=A+B,\ t=AB\).
The third label \(C\) is the simple root near the third
\(S\)-root of
\[
        2(4X-3s)S(X)-\kappa p(X-d)X(sX-4t)=0 .
\]
Its height is therefore
\[
                         h_C=\frac{C(sC-4t)}{2(4C-3s)}.
\]
Each denominator is guarded. The difference
\(h_C-C^2/2=-2C(C-A)(C-B)/(4C-3s)\) is strictly nonzero.

To make these three actual \(L\)-roots, prescribe at
\(x=A,B,C\)
\[
                     P_6(x)=-T_5(x)/(p(x-d)h(x)).
\]
Factor \(P_6\) as the monic cubic with rational roots
\(10^7,2\cdot10^7,3\cdot10^7\) times a monic cubic. The
remaining cubic is uniquely interpolated from the three
prescribed values after dividing by the known cubic.
Its three roots are simple real and bracketed near the
selected contacts. All six \(P_6\)-roots are disjoint
from all six \(S\)-roots; their smallest joint gap is
about \(3.30419\cdot10^{-13}\).
The replay uses twelve disjoint strict sign brackets from
this scaffold to certify \(L\)'s real simple roots. The
three selected contacts are **exactly** roots of \(L\)
by substitution in \(L=S P_6+\kappa T_5\), not by overlap
alone. All weights and height divisions are verified.

Write the actual normalized reverse matrix as
\(\widehat A=\operatorname{diag}(b_L)^{-1}N^T
\operatorname{diag}(b_L)\), with the reverse order understood.
Use diagonal \(A,B\) for the first two physical rows.
They give the common affine \(T_2=4X/3\) and \(R_0=X\)
in the notation
\[
  \widehat A X^j=X^{j+1}/(j+1)+h T_j,\quad
  \widehat A(hX^q)=h R_q ,
\]
with \(T_0=0,T_1=1\).
The third row solves the three scalar reads on the
distinct donor columns \(A,B,C\), through power two. Its
self tap is exactly \(C/3\): apply those same reads to
\((X-A)(X-B)\), and the formula for \(h_C\) gives
\(C(C-A)(C-B)/3\). Its true \(h\) read is \(C h_C\),
because \(h-X^2/2\) is zero on the first two donors
and is multiplied by that \(C/3\) self tap. So both
the prior \(T_2\) and \(R_0\) are actually preserved.
For \(j=3,4,5\) and \(q=1,2,3\) interpolate the literal
outputs after removing the scalar part and dividing
by the live \(h\). The interpolants are in \(P_2\),
which is inside the required \(P_{j-1}\) or \(P_{q+1}\).
That gives the thirty exact physical scalar and marked
prefix reads. The matrix begins with two diagonal rows,
but is not on the three-diagonal trap branch.

This is only reverse-prefix data. An eventual full
normalized matrix would still have to pay the remaining
nine rows and the correlated literal restore
\(N\sigma=F-r/\alpha\), with \(\alpha=213/1408\).
Here its desired vector is in \(B_4P_5\) by the same
physical \(\delta\) relation and \(F(d)=\delta/\alpha\).
The scalar and low mark compatibility of a restore follow
from the just-paid scalar, \(r\), and \(G(r-\delta\psi)\)
moments. No completed matrix or order is inferred.

## Replay

With SymPy and python-flint installed:

    python3 -B replay.py
    sha256sum -c SHA256SUMS

The executable is self-contained and does not load a previous
numerical tableau. The four-copy data follow from the exact
correlated-restore predecessor. All interval equalities in the
replay are independent numerical checks of the preceding
algebraic proof; strict brackets and pivots are used to prove
real root selection and liveness.
