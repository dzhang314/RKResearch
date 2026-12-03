# Sign-free weak ERK16 scalar-pencil exits by a compound companion norm

The following two scalar systems are impossible in characteristic
zero and in all but finitely many \(16!\)-paid characteristics.
The finite exceptions are specified by nonzero integer resultants
of explicit determinant polynomials. No characteristic-dependent
root ordering or positivity is used.

* **Weak four, quartic.** Let \(Q\) have degree four and \(Z\) be
  a monic quartic. Suppose \(QZ\) annihilates scalar degrees zero
  through six for the moment weight \(X\).
* **Weak five, cubic.** Let \(Q\) have degree three and \(Z\) be a
  monic quartic. Suppose \(QZ\) annihilates degrees zero through
  five for the moment weight \(X(1-X)\).

In both cases assume \(Z(a)=0,\ a\ne0,\ Q(a)\ne0\) and the two
actual first-stop moments
\[
                    I_{0,a}(XQ)=I_{0,a}(X^2Q)=0 .
\]
The corresponding first-stop equations in the ordered ERK16 weak
packets imply precisely these assumptions. We do not use their
other local equations. This is a field-general scalar comparison,
not an unordered-field derivation of the physical packets.

## 1. The exact scalar pencil and its companion

For weak four take \(n=7,\ k=4\), the degree-seven polynomial
\(J=6435X^7-24024X^6+36036X^5-27720X^4+
11550X^3-2520X^2+252X-8\), and \(S=XK\), where
\[
 K=11440X^7-45045X^6+72072X^5-60060X^4+
       27720X^3-6930X^2+840X-36 .
\]
For weak five take \(n=6,\ k=3\) and
\[
 \begin{split}
 J&=429X^6-1287X^5+1485X^4-825X^3+225X^2-27X+1,\\
 S&=1430X^7-5005X^6+7007X^5-5005X^4+
        1925X^3-385X^2+35X-1.
 \end{split}
\]
In either case \(J,S\) have degrees \(n,n+1\) with unit leading
coefficients and pay the appropriate \(n\) global moments, checked
exactly in the replay. The weight Gram on degrees \(0,\ldots,n-1\)
is invertible: the paid beta determinant costs respectively
\(1+0+2\cdot7-1=14\) and \(1+1+2\cdot6-1=13\).
Thus the null space through degree \(n+1\) is this exact
two-dimensional pencil. After making \(Q\) monic, \(QZ\) is
monic and a multiple of \(S+\mu J\). Further,
\[
 |\operatorname{Res}(J,S)|=
 \begin{cases}
    2^{21}5^6 7^7 11^5 13^3,&\text{weak four},\\
    2^6 5^5 11^4 13^2,&\text{weak five}.
 \end{cases}
\]
Consequently \(J(a)\ne0\), because \(S+\mu J\) vanishes at \(a\).

Let
\[
 T_a(X)=\frac{J(a)S(X)-S(a)J(X)}{X-a}
       =\sum_{i=0}^{n}t_i(a)X^i .
\]
This is polynomial division without a denominator in
\(\mathbb Z[a,X]\). Since \(Q(a)\ne0\), \(Q\) divides \(T_a\)
by the actual factor \(QZ\). Define \(v_i(a)=a^i t_i(a)\) and
\(d(a)=v_n(a)\). The monic companion of
\(T_a(aY)/d(a)\) acts on basis \(e_0,\ldots,e_{n-1}\) by
\[
 C e_j=e_{j+1}\ (j<n-1),\qquad
 C e_{n-1}=-\sum_{i=0}^{n-1}(v_i(a)/d(a))e_i .
\]
At a proposed solution \(d(a)=a^n J(a)\operatorname{lc}(S)\)
is nonzero. The polynomial \(a^{-k}Q(aY)\) is a monic factor
of this same characteristic polynomial; no distinctness of its
roots other than the omitted guard \(Q(a)\ne0\) is needed.

## 2. The two necessary determinant zeros

On the standard wedge basis of \(\bigwedge^k K^n\) let \(E_i(C)\)
be the coefficient of \(z^i\) in
\(\bigwedge^k(I+zC)\). Over an algebraic closure, triangularize
\(C\). All \(E_i(C)\) are then simultaneously triangular and on
each diagonal position they read the \(i\)-th elementary symmetric
polynomial of one \(k\)-subset of the characteristic roots, with
algebraic multiplicities. The roots of the monic factor
\(a^{-k}Q(aY)\) give one such subset. Scaling the two local
moments by nonzero powers of \(a\) shows that the corresponding
diagonal entries of both
\[
 M_j=\sum_{i=0}^{k}
       \frac{420(-1)^i}{k+2+j-i}\,E_i(C),\qquad j=0,1,
\]
are zero: this is just integrating
\(Y^{1+j}\prod (Y-\lambda)\) term by term. All displayed
coefficients are integers.

In the standard monomial wedge basis each column without
\(e_{n-1}\) is independent of \(a\). In a column containing that
index, dependence on the actual last companion column is linear,
by multilinearity and because \(e_{n-1}\) occurs only once.
Multiply just these latter columns by \(d(a)\). The resulting
matrices \(M_j^*(a)\) have integer polynomial entries and remain
singular at a proposed solution. Put \(N_j(a)=\det M_j^*(a)\).
It is important that each column is cleared only once, not by
\(d(a)^k\), and that the replay takes no primitive part.

All \(v_i\) have degree at most \(2n\). More precisely, the leading
degree-\(2n\) part of \(T_a(aY)\) is
\(\operatorname{lc}(J)\operatorname{lc}(S)a^{2n}Y^n\):
before division the highest term is a nonzero multiple of
\(a^{2n+1}(Y^{n+1}-Y^n)\), and the denominator is \(a(Y-1)\).
If \(h=\binom{n-1}{k-1}\) counts the cleared columns, the highest
coefficient of \(N_j\) therefore is
\[
 [a^{2nh}]N_j=
 (\operatorname{lc}(J)\operatorname{lc}(S))^h
 \left(\frac{420}{k+2+j}\right)^{\binom nk}.
\]
Indeed the limiting normalized companion is the nilpotent shift;
each nonconstant elementary wedge term strictly raises basis
index sum, leaving the constant diagonal term. Thus the degree is
exactly 280 (weak four) or 120 (weak five), with no degree loss
at any paid prime.

## 3. Exact modular witnesses and field scope

Take \(R=\operatorname{Res}_a(N_0,N_1)\) separately for each
packet. The replay evaluates the integer polynomial determinant
matrices at \(0,\ldots,2nh\) modulo a witness prime and then
recovers exactly the full modular polynomials by Newton finite
differences. The independent theoretical degree bound just proved
and the distinct sample points certify this interpolation. The
replay also checks the exact leading coefficient and a further
sample. The resultant residues are
\[
\begin{array}{c|rrr}
 &1009&1013&1019\\ \hline
 \text{weak four quartic}&11&21&423\\
 \text{weak five cubic}&666&494&263
\end{array}
\]
so in both cases \(R\ne0\) as an integer. A common finite root
\(a\) would make the Sylvester matrix singular by evaluation at
that root. It follows that the packet is impossible in characteristic
zero and at any paid characteristic not dividing the respective
explicit integer \(R\), including the three witness primes and all
their extension fields. The arithmetic is a finite exact replay,
not a numerical search or a reliance on \(a\) lying in the prime field.
Prime factors of \(R\) outside the paid set are not claimed absent.

Together with the low-degree paid comparisons, this covers the full
weak-four scalar packet and degrees through three in weak five
in characteristic zero. The quartic weak-five packet and a
genuine unordered-field physical dispatch remain separate.
