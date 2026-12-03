# A Jacobi moment contradiction at physical stage fourteen

Consider the original strict explicit width-25 ordinary order-sixteen
chart with pure ranks \((f_5,f_6,f_7,f_8)=(5,6,8,10)\),
actual zero fifth fit, and fifteen reflected seed labels on fifteen
singleton physical seed rows. Work over a field with \(16!\ne0\).
Assume the unique physical extra row \(e\) outside the seeds,
eight literal blinds, and terminal is **stage 14**, and that
all eight blinds physically precede it. Then this tableau
is impossible. The earlier-blind hypothesis is earned for
this nonorigin extra in characteristic zero and characteristic
\(103\), and more generally in the stated domains of the
[nonzero primitive gate](../erk16-width25-zero-fifth-fifteen-nonorigin-extra-lower/README.md).
No claim is made for an extra at the origin, nonsingleton seeds,
or other pure-rank tuples.

## 1. Both signed suffixes are physical polynomial reads

Let \(y=1-c\), \(N=A^{\mathsf T}\), \(d=2N(yb)-y^2b\),
\(t=25\), and \(\xi=y_e\).
From the
[stage-fourteen resonance](../erk16-width25-zero-fifth-fifteen-extra-stage14-resonance/README.md),
the first later singleton has \(a_1=y_{15}=\xi\).
All stages 15–24 are actual distinct singleton seeds;
write \(a_i=y_{14+i}\) in physical order. The same
resonance gives
\[
                     b^{\mathsf T}A^n g_k=0
                              \quad(k=2,3,\ 1\le n\le5),       \tag{1}
\]
where \(T_k(Z)=\prod_{i=k}^{10}(Z-a_i)\) and \(g_k\) has
\(d_{14+i}(g_k)_{14+i}=1/T_k'(a_i)\) on the corresponding
suffix and is zero at every other physical coordinate,
including the terminal.

Let \(S(Z)\) be the hull of **all fifteen** singleton seed
labels and define \(R_k(Z)\coloneqq S(Z)/T_k(Z)\).
The [singleton seed formula](../erk16-width25-zero-fifth-fifteen-singleton-extra/README.md)
is \(d_i=\nu/S'(y_i)\) on each seed, with common
\(\nu\ne0\). On a suffix seed, \(S'(a_i)=R_k(a_i)T_k'(a_i)\),
so \(\nu(g_k)_{14+i}=R_k(a_i)\). At every earlier seed,
both reads are zero. In particular for **each** \(k=2,3\),
the earlier seed at stage 15 supplies the root \(a_1=\xi\)
to \(R_k\). Thus its value at the *separate physical extra*
is also zero; no extra-axis correction is needed.

At each literal blind stage \(j\), set \((h_k)_j=R_k(y_j)\)
and extend \(h_k\) by zero elsewhere. This is in the literal
blind carrier \(\mathcal H\subseteq F_8\) by the
[original zero-fit structure](../erk16-width25-single-step-zero-fit-seven-seeds/README.md).
At the terminal the polynomial reads \(R_k(0)\), since
\(y_t=0\), whereas \(g_k\) and \(h_k\) both read zero.
Consequently both **original physical** identities are
\[
          \nu g_k=R_k(y)-h_k-R_k(0)e_t,\qquad k=2,3.           \tag{2}
\]
This terminal correction is not merged with any seed at
numerical clock zero. By strictness \(Ae_t=0\); by the pure
unary grade law \(A^n h_k\in F_{8+n}\), whose \(b\)-pairing
is zero for these \(n\) since \(8+n\le13<16\).
Thus (1) and (2) imply
\[
                     b^{\mathsf T}A^n R_k(y)=0
                         \quad(k=2,3,\ 1\le n\le5).            \tag{3}
\]

## 2. The reverse moment residual is genuinely paid

Let \(L_n\) denote the original reflected flag. The
[paid reverse primitive identities](../erk16-paid-physical-weak-ingress/README.md)
give \(Nb=yb\), \(NL_j\subseteq L_{j+1}\), and
\(N(by^j)-by^{j+1}/(j+1)\in L_j\) in the needed degrees.
By induction they give
\[
                       N^n b-by^n/n!\in L_{n-1}
                                \qquad(1\le n\le5).
\]
For \(n=1\) the residual is zero. For \(n\ge2\) the
[full reflected band](../erk16-width25-full-eighth-lower-middle-census/README.md)
is \(L_{n-1}=dK[Y]_{\le n-2}(y)\).
Pairing the residual with \(R_k(y)\) uses signed polynomial
degrees at most \(n-2+7\le10\); all original signed moments
through degree 13 vanish. The ordinary quadrature on
\(Y^nR_k(Y)\) uses degree at most \(5+7=12\), also paid.
Here and below integration means the coefficientwise
polynomial integral on \([0,1]\) over \(K\).
Equation (3) therefore gives both moment sets
\[
                        \int_0^1 Y^nR_k(Y)\,dY=0
                                \quad(k=2,3,\ 1\le n\le5).    \tag{4}
\]

## 3. An explicitly nonzero degree-five Jacobi moment

There are \(15-9=6\) earlier seed labels in \(R_2\),
and \(R_3=(Y-a_2)R_2\). The **physical origin** is a
seed: it is neither a literal blind nor the terminal
nor the stage-14 extra. It precedes both suffixes
and has reflected value one. Hence
\[
            R_2=(Y-1)H,\qquad R_3=(Y-1)(Y-a_2)H
\]
for a monic degree-five polynomial \(H\).
With \(\beta(Y)=Y(1-Y)\), the two sets (4) say that
\(H\) and \((Y-a_2)H\) are both orthogonal, under
\(\int_0^1\beta f g\), to every polynomial of degree
at most four. Applying the second condition to \(Y^4\),
then the first to the same test, gives
\[
                             \int_0^1\beta H Y^5=0.           \tag{5}
\]

For a direct scalar check let
\[
             J(Y)\coloneqq-\frac{7!}{12!}\,
                       \frac{(\beta^6)^{(5)}(Y)}{\beta(Y)} .
\]
The numerator is divisible by \(\beta\); the leading
coefficient check makes \(J\) monic of degree five.
Five polynomial integrations by parts show that \(J\)
is orthogonal to all degrees at most four: all boundary
terms vanish since \(\beta^6\) has roots of order six at
both endpoints. Pairing with \(Y^5\) gives instead
\[
             \int_0^1\beta JY^5
                   =\frac{7!\,5!}{12!}\int_0^1\beta^6
                   =\frac{7!\,5!\,(6!)^2}{12!\,13!}\ne0.     \tag{6}
\]
The beta integral follows by elementary polynomial
integration by parts, or expansion of \(Y^6(1-Y)^6\).
Every integer divided by is a unit under \(16!\ne0\);
in particular (6), equal in \(\mathbb Q\) to
\(1/9513504\), is not a positivity argument.

Since \(Y^5-J\) and \(H-J\) have degree at most four,
the two orthogonalities give
\[
                   \int\beta HY^5=\int\beta HJ
                        =\int\beta J^2=\int\beta JY^5.
\]
This contradicts (5) and (6). The companion standard-library
Python replay checks the monic coefficient and all six
exact Jacobi moments, with the paid unit factored explicitly.

    python3 replay.py
