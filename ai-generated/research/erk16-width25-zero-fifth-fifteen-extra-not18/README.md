# The mixed reverse words exclude the singleton extra row at stage eighteen

Consider an original strict explicit width-25 tableau of ordinary
order sixteen with pure ranks \((f_5,f_6,f_7,f_8)=(5,6,8,10)\),
zero actual fifth fit, and fifteen reflected seed labels on
exactly fifteen physical singleton seed rows. Let \(e\) be the
unique physical extra row outside the seeds, the eight blind
rows and the terminal. Over any field with \(16!\ne0\), this
extra row is **at physical stage 17 or earlier**. The proof
excludes equality at stage 18 in the
[previous upper cut](../erk16-width25-zero-fifth-fifteen-extra-by18/README.md).
It is not an exclusion of the full fifteen-singleton chart.

## 1. At equality the flag has a literal tail multiplication law

Suppose \(e=18\) and use the
[stage-eighteen structural chain](../erk16-width25-zero-fifth-fifteen-extra-stage18-chain/README.md).
The six subsequent physical stages 19–24 are singleton seed
rows with distinct numerical reflected labels, followed by the
terminal at 25. Write \(y=1-c\), \(Y=\operatorname{diag}(y)\),
\(N=A^{\mathsf T}\), \(\xi=y_e\ne0\), \(v_m=A^m e_e\),
and \(B_m=b^{\mathsf T}v_m\). The structural lemma gives
\(B_m=b_e\xi^m/m!\) for \(0\le m\le7\) and proves
that every one of these scalars is nonzero.
For \(m=1,2,3\) let
\(T_m(Z)=\prod_{i=18+m}^{24}(Z-y_i)\).
The same lemma gives the true signed Lagrange profile
\[
           d_i(v_m)_i=\frac{\alpha_m}{T_m'(y_i)}
                        \quad(18+m\le i\le24),
                        \qquad \alpha_m\ne0 .
\]
The remaining possible component is at the terminal.

For \(m=1,2\), the polynomial identity
\(T_m(Z)=(Z-y_{18+m})T_{m+1}(Z)\) now gives on the
physical seed sites
\[
                     (Y-y_{18+m}) v_m
                        = \rho_m v_{m+1}
                       \quad\text{on those sites},\qquad
                          \rho_m=\alpha_m/\alpha_{m+1}.
\]
Indeed multiplication by \(y_i-y_{18+m}\) cancels the
corresponding factor in \(T_m'(y_i)\) at each later seed.
It also kills the first physical seed entry, where
\(v_{m+1}\) is zero by strictness. Thus as actual vectors
\[
       (Y-y_{18+m})v_m=\rho_m v_{m+1}+\gamma_m e_t,
                            \qquad m=1,2,                    \tag{1}
\]
for terminal axis \(e_t\) and some scalar \(\gamma_m\).
This is a signed coordinate identity, not a selection
of a numerical ordering of the labels. Strictness gives
\(Ae_t=0\).

## 2. The true mixed reverse words force two seed labels to coincide

Use the
[full actual reverse flag](../erk16-width25-full-eighth-lower-middle-census/README.md)
and its
[paid primitive law](../erk16-paid-physical-weak-ingress/README.md).
Through index six the genuine flag is \(L_n=dK[Z]_{\le n-1}(y)\)
with \(L_0=0\), and both \(N\) and multiplication by \(y\)
advance \(L_n\) to \(L_{n+1}\) at the needed grades.
Modulo those actual flags, starting with \(b\) the action
of \(Y\) multiplies its numerical model by \(Z\), and
the action of \(N\) takes the formal primitive from
zero. This follows inductively from the genuine identities
\(N(by^k)-b y^{k+1}/(k+1)\in L_k\) at the used exponents.

Apply the particular word \(N^m Y N^j\) for \(m=1,2\)
and \(j=1,2\). Its total length is \(m+j+1\le5\).
The first \(j\) integrals give \(Z^j/j!\);
after multiplication by \(Z\), the next \(m\) integrals
give \((j+1)Z^{j+m+1}/(j+m+1)!\).
The actual residual is in \(L_{j+m}\), whose extra
coordinate is zero because \(d_e=0\).
Therefore, **in this precise original multiplication order**,
\[
    b^{\mathsf T}A^jY v_m=(N^m Y N^j b)_e=(j+1)B_{m+j+1}.  \tag{2}
\]
No extra monomial assumption is made on a row of \(A\).

Apply \(b^{\mathsf T}A^j\) to (1). The terminal term is
zero since \(j\ge1\), and (2) yields
\[
        y_{18+m}B_{m+j}+\rho_m B_{m+j+1}
                                      =(j+1)B_{m+j+1}.
\]
Since \(B_n=b_e \xi^n/n!\ne0\), division gives
\[
        y_{18+m}\frac{m+j+1}{\xi}+\rho_m=j+1 .
\]
For each fixed \(m\), subtract the equations at \(j=1\)
and \(j=2\), obtaining \(y_{18+m}=\xi\).
Thus both 19 and 20, two genuine distinct singleton
seed labels, would have the same reflected label \(\xi\).
This contradicts the original singleton hypothesis.
The proof does not need to assume that \(\xi\) is
different from every individual seed label, and it uses
no ordering or positive weights.

The previous independent upper bound \(e\le18\)
therefore improves to \(e\le17\) over every paid field.
