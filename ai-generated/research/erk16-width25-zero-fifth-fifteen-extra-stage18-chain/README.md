# Equality at stage eighteen forces a full physical tail chain

Consider the original strict explicit width-25 order-sixteen tableau
with pure ranks \((f_5,f_6,f_7,f_8)=(5,6,8,10)\), zero actual fifth
fit, and fifteen reflected seed labels on exactly fifteen physical
singleton seed sites. Work over a field with \(16!\ne0\). Suppose
the unique extra nonseed/nonblind/nonterminal row \(e\) is physical
stage 18, equality in the
[all-paid extra chronology](../erk16-width25-zero-fifth-fifteen-extra-by18/README.md).
Then the seven consecutive physical edges \(18\to19\to\cdots\to25\)
are nonzero. The first six unary extensions of the extra axis have
the exact successive rank-one signed moment profiles given below.
This is an equality-case structural theorem; this note does
not exclude stage eighteen.

## 1. The genuine seventh reverse identity forces the unique chain

Let \(y=1-c\), \(N=A^{\mathsf T}\), \(C_y=\operatorname{diag}(y)\),
and \(\xi=y_e\). The prior cut puts the six later seed rows at
stages 19–24, all singleton, with terminal \(25\) of zero reflected
clock. It also earns \(b_e\ne0,\xi\ne0,d_e=0\).

Use the
[original full-eighth band](../erk16-width25-full-eighth-lower-middle-census/README.md)
and its
[paid reverse primitive law](../erk16-paid-physical-weak-ingress/README.md).
The actual reverse flag \(L_j\) has \(L_j=dK[Y]_{\le j-1}(y)\)
for \(1\le j\le6\), \(L_0=0\) by the vanishing first seed.
Taking one \(N\) advances its grade by one, and for
\(0\le k\le6\) the actual reverse primitive gives
\[
                     N(b y^k)-\frac{b y^{k+1}}{k+1}\in L_k.
\]
Induction using these two statements gives the literal promoted
identity
\[
                           N^m b-\frac{b y^m}{m!}\in L_{m-1}
                                   \qquad(1\le m\le7).       \tag{1}
\]
In particular the degree-seven statement really uses the actual
\(L_6\), rather than one more grade beyond the paid flag.
As \(d_e=0\), it yields
\(b^{\mathsf T}A^7e_e=(N^7b)_e=b_e\xi^7/7!\ne0\).

Under strict chronology the only path of seven strictly
increasing edges starting at physical row 18 is the one ending
at 25 through every intervening site. The displayed moment is
therefore \(b_{25} A_{25,24}A_{24,23}\cdots A_{19,18}\).
Since its value is nonzero, every one of those actual edge
entries is individually nonzero. The factorized conclusion is
conditional on the equality position and does not assume
nonzero entries anywhere else.

## 2. Each unary extension has a full, signed rank-one tail profile

Set \(v_m=A^m e_e\). For \(1\le m\le6\), strictness supports
\(v_m\) only in physical stages \(18+m,\ldots,25\), and its
first coordinate at \(18+m\) is the product of the corresponding
initial consecutive edges: that is the only path of length \(m\)
to that row. This coordinate is nonzero. There are \(7-m\)
seed labels in this suffix, all distinct, and the terminal
label at 25 is kept separate. Write
\[
                       T_m(Y)=\prod_{i=18+m}^{24}(Y-y_i).
\]
The literal extra axis belongs to \(E_8\) by the prior proof,
so the true unary grading puts \(v_m\in E_{8+m}\). For
\(m\le5\), its signed \(d\)-moments vanish through degree
\(5-m\) by the paid full band at \(E_{8+m}\).
For \(m=6\), \(E_{14}\) is the full space and there are no
required vanishing moments; there is only one seed coordinate.
In both cases the \(7-m\) seed values have a one-dimensional
weighted solution space. Thus
\[
                d_i(v_m)_i=\frac{\alpha_m}{T_m'(y_i)}
                           \quad(18+m\le i\le24),
                             \qquad \alpha_m\ne0.           \tag{2}
\]
The nonzero first entry earns \(\alpha_m\ne0\). Since all
the \(d_i\) and \(T_m'(y_i)\) here are nonzero, (2) makes
every one of these original seed entries nonzero.
The next signed moment, of degree \(6-m\), is exactly
\(\alpha_m\) by Lagrange interpolation, so
\(v_m\notin E_{7+m}\). In particular these are genuine
successive grades 9 through 14 at the moving seed front,
not only upper membership bounds.

The final extension \(v_7\) is a nonzero multiple of the
terminal axis by the same unique chain. No seed coordinate
remains at that point. Equations (1)–(2) are literal
necessary conditions on this equality case. No assumption
that any numerical clocks are ordered as the physical
stages has been used.
