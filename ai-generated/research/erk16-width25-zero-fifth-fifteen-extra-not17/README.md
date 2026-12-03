# Seven later singleton seeds cannot support the extra row at stage seventeen

Consider the original strictly explicit width-25 ordinary order-sixteen
chart with pure rooted ranks \((f_5,f_6,f_7,f_8)=(5,6,8,10)\),
actual zero fifth fit, and fifteen reflected seed labels on fifteen
singleton physical seed rows. Work over a field with \(16!\ne0\).
Assume all eight original blind rows precede the unique extra
nonseed/nonblind/nonterminal row \(e\). Then **\(e\ne17\)**.
This early-blind premise is earned for the nonorigin extra
row by its
[nonzero upper-primitive gate](../erk16-width25-zero-fifth-fifteen-nonorigin-extra-lower/README.md),
in particular in characteristic zero or \(103\).
Together with the
[all-paid stage-eighteen exclusion](../erk16-width25-zero-fifth-fifteen-extra-not18/README.md)
it gives \(e\le16\) wherever that premise holds.
It is not an exclusion at other possible positions, and
it does not apply the nonorigin gate to the origin case.

## 1. The constant signed tail vectors have a true mixed-moment recurrence

Assume \(e=17\). Since all blind rows are earlier, the seven
physical sites 18–24 are all singleton seed rows, followed
by the actual terminal \(t=25\). Write
\(a_i=y_{17+i}\), \(1\le i\le7\), in physical order,
and let \(\xi=y_e\ne0\) be the extra's label.
The \(a_i\) are distinct; no premise requires that any
particular one differ from \(\xi\). The
[singleton-extra structure](../erk16-width25-zero-fifth-fifteen-singleton-extra/README.md)
has \(b_e\ne0\) and \(d_e=0\).
Write \(N=A^{\mathsf T}\), \(Y=\operatorname{diag}(y)\).

For \(1\le k\le7\) let
\(T_k(Z)=\prod_{i=k}^7(Z-a_i)\).
Define \(g_k\) to have signed seed coordinates
\[
              d_{17+i}(g_k)_{17+i}=\frac1{T_k'(a_i)}
                           \qquad(k\le i\le7),
\]
and zero at all other original coordinates, including
the terminal. The
[full \(E_j\) bands](../erk16-width25-full-eighth-lower-middle-census/README.md)
and the Vandermonde kernel imply \(g_k\in E_{7+k}\).
For \(k\le6\) the degrees of the annihilating signed
moments are \(0,\ldots,6-k\), exactly below the
interpolation leading degree on this suffix.
For \(k=7\), \(E_{14}\) is the full space.
The factorization \(T_k=(Z-a_k)T_{k+1}\), and genuine
unary extension with strict chronology, give
\[
                Yg_k=a_k g_k+g_{k+1},\qquad
                A g_k=\kappa_k g_{k+1}+\gamma_k e_t
                            \quad (1\le k\le6).              \tag{1}
\]
For the second equality, on the later seed suffix
\(Ag_k\) is in \(E_{8+k}\), with \(7-k\) physical seed
sites and \(6-k\) signed moment restrictions; its
seed line is exactly the indicated line. A terminal
component is kept separate. Neither scalar in (1)
is initially assumed nonzero.

Define the actual scalars \(G_{k,n}=b^{\mathsf T}A^n g_k\).
The
[paid reverse primitive law](../erk16-paid-physical-weak-ingress/README.md)
gives \(N^n b-b y^n/n!\in L_{n-1}\) for \(1\le n\le7\),
where \(L_0=0\), \(L_j=dK[Z]_{\le j-1}(y)\) through
\(j=6\), and multiplication by \(y\) advances this
true flag. Therefore
\[
                   YN^n b-(n+1)N^{n+1}b\in L_n.
\]
When \(n\ge1\) and \(k+n\le7\), \(g_k\) kills \(L_n\)
by its earned signed moment profile, since \(n-1\le6-k\).
Apply \(b^{\mathsf T}A^n\) to (1), using \(Ae_t=0\), to
earn the two genuine recurrences
\[
 \begin{split}
 (n+1)G_{k,n+1}&=a_k G_{k,n}+G_{k+1,n},\\
 G_{k,n+1}&=\kappa_k G_{k+1,n}.
 \end{split}                                                \tag{2}
\]
The \(n\ge1\) condition is needed for the terminal term.

## 2. The extra-axis profiles have just one additional degree of freedom

Put \(v_m=A^m e_e\), with \(e_e\) the literal extra axis, and
\(B_m=b^{\mathsf T}v_m=b_e\xi^m/m!\ne0\) for \(0\le m\le7\).
This identity is the actual reverse primitive at \(d_e=0\).
The original extra axis belongs to \(E_8\) by the full
band, so \(v_m\in E_{8+m}\), supported physically at
stages \(17+m\) and later. On the \(8-m\) seed sites
in that suffix the genuine signed moment conditions
allow an affine rather than a constant numerator:
\[
             d_{17+i}(v_m)_{17+i}=\frac{P_m(a_i)}{T_m'(a_i)},
                         \quad m\le i\le7,\quad\deg P_m\le1
                               \qquad(1\le m\le6).          \tag{3}
\]
There are \(6-m\) vanishing moments for \(m\le5\);
at \(m=6\) the full space permits arbitrary data on
the two remaining seed sites. The numerator is
nonzero, since otherwise \(v_m\) would be supported
only at the terminal, \(v_{m+1}=0\), contradicting
\(B_{m+1}\ne0\).

The particular actual mixed word needed below is
\[
          b^{\mathsf T}A^nY v_m=(N^mYN^n b)_e
                                 =(n+1) B_{m+n+1},
               \qquad n\ge1,\quad m+n+1\le7.                \tag{4}
\]
Indeed its formal reverse action sends \(1\) through
\(n\) primitives, multiplication by \(Z\), and then
\(m\) primitives, producing
\((n+1)Z^{m+n+1}/(m+n+1)!\).
The genuine discrepancy lies in \(L_{m+n}\), whose
extra read is zero. This is the same literal word
order as in the stage-eighteen proof.

If \(P_m,P_{m+1}\) are proportional for \(1\le m\le4\),
multiplying (3) by \(Y-a_m\) cancels the first suffix
root, so \((Y-a_m)v_m\) equals a multiple \(\rho_m v_{m+1}\)
plus a terminal axis. Equations (4) at \(n=1,2\)
then give
\[
                         a_m(m+n+1)/\xi+\rho_m=n+1,
\]
and subtraction yields \(a_m=\xi\).
In particular neither \(P_2\) nor \(P_3\) can be
constant. A constant numerator would propagate to
all later displayed numerators via the first-order
constant basis in (1). This would give consecutive
proportionalities at \(m=2,3\) or \(m=3,4\), forcing
two actual distinct seed labels equal to \(\xi\).
The relevant later numerators are all nonzero
by \(B_{m+1}\ne0\).

## 3. Two forced coincidences are impossible

For \(m=1\) or \(2\), suppose \(a_m\ne\xi\).
Then \(P_m\) is not proportional to \(P_{m+1}\) by
the preceding word comparison, and \(P_{m+1}\)
is nonconstant. Thus
\(P_m=\rho_m P_{m+1}+\beta_m\) with \(\beta_m\ne0\).
From (3) and its suffix factor identity,
\[
                (Y-a_m)v_m=\rho_m v_{m+1}
                                  +\beta_m g_{m+1}
                                  +\text{a terminal axis term}.
\]
Pair with \(b^{\mathsf T}A^n\) and use (4). This gives
\[
       G_{m+1,n}=C_m(n+z_m) B_{m+n+1},\qquad
       C_m=\frac{1-a_m/\xi}{\beta_m}\ne0,\qquad
                        1\le n\le 6-m,                    \tag{5}
\]
for a scalar \(z_m\).
The factor \(n+z_m\) can have at most one zero among
these distinct integers. Thus \(\kappa_{m+1}\ne0\):
otherwise the second recurrence in (2) would kill
all \(G_{m+1,n}\) for \(2\le n\le6-m\).

Now use (2) at \(k=m+1\) with \(1\le n\le5-m\);
these are at least three distinct integers, all
within \(k+n\le7\). Substitute (5) in the two recurrences
and cancel the nonzero common moment scalar, without
dividing by \(n+z_m\). The resulting degree-two identity
is
\[
  \xi(n+1-\kappa_{m+1}^{-1})(n+1+z_m)
                         =a_{m+1}(n+z_m)(m+n+2).            \tag{6}
\]
It is a polynomial identity because it holds at at least
three distinct integers. Compare leading coefficients:
\(a_{m+1}=\xi\). Substituting \(n=-z_m\) and then
cancelling the nonzero polynomial \(n+z_m\) yields
\(z_m=m+1\) and \(\kappa_{m+1}^{-1}=-m\).

If \(a_1=\xi\), then \(a_2\ne\xi\) by distinctness.
Use (6) with \(m=2\) to get \(a_3=\xi\),
contradicting \(a_1\ne a_3\).
If \(a_1\ne\xi\), use (6) with \(m=1\) to obtain
\(a_2=\xi\), \(\kappa_2=-1\), and
\(G_{2,n}=C_1(n+2)B_{n+2}\) for \(1\le n\le5\).
Then (2) advances these moments to
\[
                  G_{3,n}=-C_1(n+3) B_{n+3},
                                   \qquad 1\le n\le4,
\]
all nonzero. Thus \(\kappa_3\ne0\) by the advancement
identity in (2). Using its recurrence at \(k=3\),
\(n=1,2\), and cancelling the nonzero factors gives
\((n+1-\kappa_3^{-1})\xi=a_3(n+3)\) at both integers.
Subtraction yields \(a_3=\xi\), contradicting \(a_2\ne a_3\).

This uses distinct original seed labels, but not numerical
monotonicity, positivity, or any restriction on whether
the extra numerical clock is shared once. It proves the
stated stage-seventeen exclusion exactly under the earlier
physical placement of all eight blind rows.
