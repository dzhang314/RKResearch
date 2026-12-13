# One true first-clean mask finishes the regular two-clean Gauss chart

**Exact scope and result.** In the original real ordinary width-twenty
DIRK14 chart of the
[regular reduction](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-reduction/README.md),
with \((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\),
\(\dim U=0,\ f_5=3\), strict cyclic support, hidden cubic,
regular affine \(m\) with no actual \(R\) zero, and exactly two
ordinarily weighted exterior cleans, the Gauss chart is impossible.
The same true mask excludes center first, center second and the
noncentral opposite pair. The
[pinned compatible-place transfer](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-gauss-p643-nonopposite-orbit-transfer/README.md)
independently excludes the remaining 24 noncentral nonopposite
roles. This is not a statement about a non-Gauss allocation,
another rank tuple, or the unrestricted DIRK14 stage count.

## 1. A genuine grade-six literal mask

Let \(a,t\) be the two distinct original ordinarily weighted Gauss
clean clocks, in physical order. The regular reduction supplies
two cleans, a literal unweighted first zero row \(O\), and just
one other unweighted exterior axis \(s\). The true forms used here
are \(v\in F_4\), \(Cv\in F_5\) and the exact \(R\)-profile
\[
            m(C)v=G(c)\quad\hbox{on }R,\qquad
            G(X)=\frac{L_7^{\mathrm{mon}}(X)}{(X-a)(X-t)}.
\tag{1}
\]
Here \(v\) has been rescaled by the nonzero common profile factor.
Indeed the genuine numerator in the two-clean Gauss fifth bank
is a nonzero multiple of the complementary quintic; the two
original numerator profiles of \(v,Cv\) are its constant and
clock multiples. The quotient defining \(G\) is a polynomial.

The [actual tied-clean theorem](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-eighth-clean-tie/README.md)
pays that the clean at \(a\) is physical raw 8, with
\(A_{8,8}=A_{8,s}=0\) at its diagonal and the actual pure-axis
column. In
particular the raw-7 donor at numerical clock \(a\) is in \(R\)
and is a different actual row from clean \(a\). The second
clean \(t\) is physically later.

Consider the true field
\[
              H=(XG)(c)-m(C)Cv .
\]
Its scalar model is exactly \(XG\), of degree six:
\(m(C)Cv=m_0Cv+m_1 C^2v\) lies in \(F_6\) by the clock
step from \(F_4\), regardless of the unknown numerical constants
\(m_0,m_1\). They multiply pure fields and cannot change the
scalar model. Thus \(H\in E_6\). For the genuine advance,
\(AH-J[XG](c)\in F_7\), with \(Jf(x)=\int_0^x f\).
Indeed this holds termwise for the scalar polynomial by
\(Ac^j-c^{j+1}/(j+1)\in F_{j+1}\), and the pure part advances
from \(F_6\) into \(F_7\). The true exterior clean annihilates
\(F_7\) at its own physical coordinate.

On \(R\) the field \(H\) is exactly zero by (1), including
the actual raw-7 donor. At the literal first row \(O\) the
polynomial value is zero from the factor \(X\), and the pure
value is zero from the literal initial stage. The only other
possible entries are the axis \(s\), the clean \(a\) itself,
and the later clean \(t\). The first two taps into the row
at \(a\) are zero by \(A_{8,s}=A_{8,8}=0\); the last tap is zero
by lower triangularity. Thus \((AH)_a=0\) in the actual tableau,
not a pooled numerical clock array. The exact grade-seven
read gives
\[
                         \int_0^a XG(X)\,dX=0.                \tag{2}
\]

## 2. Center first

Assume \(a=1/2\) and write \(Y=2X-1,\ Q=2t-1\). The latter is
nonzero since the two actual cleans are distinct. The
[centered Gauss polynomial](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-gauss-pair-resultant-finite/README.md)
gives
\[
 C(Z)=429Z^3-693Z^2+315Z-35,\qquad
 L_7^{\mathrm{mon}}((1+Y)/2)=\ell\,Y C(Y^2),\quad
 \ell=\frac{1}{128\cdot429}>0.
\]
The factor \(\ell\) follows by comparing the top coefficients
of the monic shifted polynomial and \(Y C(Y^2)\).
Here \(C(Q^2)=0\), and \(C(Y^2)\) is Eisenstein at 7, including
its constant coefficient \(-35\) with exact valuation one.
Hence \(Q\) has degree six over \(\mathbb Q\).

The two removed factors are \(Y(Y-Q)/4\), and
\(X\,dX=(1+Y)dY/4\). Thus the left side of (2) is
\[
 \ell\int_{-1}^0(1+Y)\frac{C(Y^2)-C(Q^2)}{Y-Q}\,dY .
\]
This is a polynomial quotient before evaluation or integration,
so there is no pole at a possible interior \(Y=Q\). The expression
inside the integral is polynomial in \(Q\) of degree at most
five after factoring out \(1+Y\): the leading summand in the
difference quotient is \(429\sum_{i=0}^5 Y^{5-i}Q^i\), and
the two lower-degree summands have \(Q\) degree at most three.
Consequently the rational polynomial in \(Q\) represented by the
original integral has degree exactly five, with **positive**
leading coefficient
\(\ell\,429\int_{-1}^0(1+Y)\,dY=\ell\,429/2=1/256\).
A number of degree six cannot annihilate it. This contradicts
(2) in the center-first case.

## 3. Center second

Suppose instead \(t=1/2\) and put \(Z=2a-1\ne0\). The same
centered quotient now uses \(C(Z^2)=0\), and (2) is \(\ell\)
times \(\int_{-1}^{Z}(1+Y)K(Y,Z)\,dY\), where the exact
polynomial division gives
\[
 \begin{aligned}
 K(Y,Z)={}&429(Y^5+ZY^4+Z^2Y^3+Z^3Y^2+Z^4Y+Z^5)\\
           &-693(Y^3+ZY^2+Z^2Y+Z^3)+315(Y+Z).
 \end{aligned}
\tag{3}
\]
Treat \(Z\) as an indeterminate in this integral of polynomials.
Its degree is at most seven. Integrating each monomial using
\[
  \int_{-1}^{Z}(1+Y)Y^n\,dY
   =\frac{Z^{n+1}}{n+1}+\frac{Z^{n+2}}{n+2}
     -\frac{(-1)^{n+1}}{n+1}-\frac{(-1)^{n+2}}{n+2}
\]
gives the odd part (omitting the common \(\ell>0\))
\[
 \begin{split}
 &429\frac{223}{140}Z^7
 +\left(\frac{429}{2}-693\frac{77}{60}\right)Z^5\\
 &\quad+\left(\frac{429}{12}-\frac{693}{2}
                              +315\frac56\right)Z^3
 +\left(\frac{429}{30}-\frac{693}{12}+\frac{315}{2}\right)Z .
 \end{split}
\tag{4}
\]
For an independent coefficient check, the upper-limit odd
contributions of the three lines of (3), grouped by their
degrees \(5,3,1\) in \(Y,Z\), have denominator sums
\(\sum_{j=2}^7 1/j=223/140\), \(\sum_{j=2}^5 1/j=77/60\),
and \(1/2+1/3=5/6\). The lower limit contributes positively
on the odd parameter powers before the factor \(429,-693,315\):
the quintic gives \(Z/30+Z^3/12+Z^5/2\), the cubic
\(Z/12+Z^3/2\), and the linear \(Z/2\).

Modulo the even sextic \(C(Z^2)\), using
\(429Z^7=693Z^5-315Z^3+35Z\), the odd part (4) is
\[
                         429Z^5-550Z^3+(849/5)Z .
\]
In particular the leading odd coefficient follows from
\(429/2+693(223/140-77/60)=429\).
The even part reduces to an even polynomial; it cannot
cancel this nonzero odd remainder. Thus the primitive has
a nonzero remainder of degree at most five, impossible
at the root of the irreducible sextic. This contradicts (2).

## 4. Opposite noncentral clocks

Now let \(t=1-a\ne a\) and \(Z=2a-1\ne0\).
After the same centered change the factors removed from
\(L_7^{\rm mon}\) have product \((Y^2-Z^2)/4\).
The exact quotient \(C(Y^2)/(Y^2-Z^2)\) at the given \(Z\)
is represented by
\[
    429(Y^4+Z^2Y^2+Z^4)-693(Y^2+Z^2)+315 .
\]
So (2) is \(\ell\) times the difference at \(Y=Z,-1\) of
the polynomial primitive
\[
 \begin{split}
 &429\left(\frac{Y^6}6+\frac{Y^7}7\right)
  +(429Z^2-693)\left(\frac{Y^4}4+\frac{Y^5}5\right)\\
 &\qquad +(429Z^4-693Z^2+315)\left(\frac{Y^2}2+\frac{Y^3}3\right).
 \end{split}
\tag{5}
\]
Indeed the centered integrand is \(Y(1+Y)\) times the stated
quotient, and differentiating (5) gives it term by term.
The lower evaluation is even in \(Z\); expanding the three
upper terms gives the odd part
\[
                 429\frac{71}{105}Z^7
                    -693\frac8{15}Z^5+105Z^3 ,
\]
since \(1/7+1/5+1/3=71/105\) and \(1/5+1/3=8/15\).
Reduction by the same even sextic gives
\[
                            99Z^5-108Z^3+(71/3)Z .
\]
Here the coefficients are respectively
\(693(71/105-8/15),\ 105-315(71/105),\ 35(71/105)\).
Again the nonzero odd remainder cannot be canceled by an
even part, and a remainder below degree six cannot vanish
at \(Z\). This excludes the opposite case.

## 5. Scope join and verification

The physical row and grade proof in §1 is shared unchanged
by all three integral contradictions. In particular none of
them uses a residue denominator, Gaussian weight sign, or
a replacement of raw 7 by raw 8. With the prior
noncentral/nonopposite orbit proof the ordered roles are
exhausted: 6 center first, 6 center second, 6 opposite,
and 24 noncentral nonopposite. This closes precisely the
stated regular two-clean Gauss chart. All other allocations
and stage-count questions lie outside the join.

Only the four pinned written parent inputs and the displayed
exact integrations and polynomial reductions are used. No
replay or modular probe was performed.
