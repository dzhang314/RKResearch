# The whole stage-nine single-repeat Gauss prefix is impossible

**Exact scope and result.** Use an original real ordinary width-twenty
DIRK14 tableau with \((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\),
\(\dim U=0,\ f_5=3\), strict cyclic support \(R=\operatorname{supp}\xi\),
hidden cubic, and a genuine \(M_2\) affine zero at a live-signed-pool
triple. There are two ordinarily weighted exterior cleans with
the literal unweighted exterior ghost. In the fixed Gauss residual
physical \(i,j<a<t<\omega\), the two unweighted pole peers \(i,j\)
have clock \(\rho\) and \(\omega\) is the unique ordinarily weighted
pole. Suppose \(a\) is actual stage nine and the only repeated
numerical class in its inclusive prefix, after separating the
pure \(s\) coordinate, is the pole pair. This is impossible,
regardless of the later physical position of \(t\).
The stage-nine three-repeat leaf and physical \(a\ge10\) are
not addressed.

## 1. The true grade-five input with zero prefix

Use the [actual prefix pencil](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-active-live-pool-triple-two-clean-gauss-stage-nine-pencil/README.md).
The four early off-pole \(R\) raws have distinct clocks,
different from \(0,a,\rho\), with monic hull \(W_4\).
Write the real normalization from the pencil as
\[
            \widetilde W=W_4/u=P+X(X-a)S_2,\qquad
            u\ne0,\quad S_2\ne0 .
\tag{1}
\]
Here \(P\) is the monic Gauss complementary quartic to \(a,t,\rho\),
and \(\widetilde W\) matches \(P\) at \(0,a\).
The genuine \(M=P(c)-v\), cleared at the actual \(s\)
by \(e_s\in F_3\), is grade at most four with scalar model \(P\)
and zero on off-pole \(R\).
Form the original input
\[
 F=(C-\rho I)\bigl(\widetilde W(c)-M\bigr)
       -\left[(C-\rho I)\bigl(\widetilde W(c)-M\bigr)\right]_s e_s .
\]
It belongs to the true \(E_5\) since its first two terms before
clock multiplication have grade at most four and the correction
is genuinely pure. Its scalar model is
\(\mathcal R(X)=X(X-a)(X-\rho)S_2(X)\).
It is zero on the whole inclusive prefix through \(a\):
at the literal origin \(O\) and the clean \(a\) use (1) and
their zero \(v\) values; at all four early off-pole \(R\)
use \(\widetilde W=M=0\); at both pole peers use \(C-\rho I\);
and at \(s\) use the true pure correction. This checks every
physical row of the prefix, even if \(s\) shares a numerical
clock. No row, column, or original tap is deleted.

Consequently \(AF\) is zero through \(a\). Its pure error after
subtracting \((J\mathcal R)(c)\), \(Jp(X)=\int_0^X p\), is in
the true
\(F_6=Z+v\mathcal P_2(C)\)
of the [live-triple census, §2](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-active-pole-census/README.md#2-the-triples-genuine-weighted-pole-and-its-clean-moment).
The \(Z\) part vanishes at each of the four early off-pole \(R\)
raws, since \(Z\) is supported at \(s\) and the actual
pole. There \(v=P(c)\). Thus for one real \(U_2\in\mathcal P_2\),
\[
                 (J\mathcal R)(d)+P(d)U_2(d)=0
                \quad\text{at each root }d\text{ of }W_4 .
\tag{2}
\]
There is no division by \(P(d)\); some of those true head
values may vanish.

## 2. Eliminate the actual real tableau parameters before reducing

Set \(Y=X/a,\ r=\rho/a\), and
\[
 \begin{split}
 q_r(Y)&=70[J_2(r)J_3(Y)-J_3(r)J_2(Y)],\\
 S_r(Y)&=q_r(Y)/(Y-r),\\
 J_2(Y)&=Y^2-Y+\tfrac15,\qquad
 J_3(Y)=Y^3-\tfrac32Y^2+\tfrac9{14}Y-\tfrac1{14}.
 \end{split}
\]
The division in \(S_r\) is polynomial. The pencil means
\((Y-r)S_2(aY)=\lambda q_r(Y)/70\) with \(\lambda\ne0\).
Put \(\widehat W=a^{-4}\widetilde W(aY)\),
\(\widehat P=a^{-4}P(aY)\). Then exactly
\[
       \widehat W=\widehat P+kY(Y-1)S_r,\qquad
                         k=\lambda/(70a^2)\ne0 .
\tag{3}
\]
The only coefficients of these polynomials fixed by the Gauss
roles are those of \(\widehat P,q_r,S_r\), not \(k\) or
the actual early clock hull.

Write \(\mathfrak J(Y)=\int_0^Y z(z-1)q_r(z)\,dz\).
It has double zeros at \(0,1\): the endpoint \(1\) value is
zero by the pencil's weight-\(Y(1-Y)\) orthogonality, and
the derivative vanishes at both endpoints. Thus
\[
           T(Y)=\frac{\mathfrak J(Y)}{Y^2(Y-1)^2}
                                      \in\mathcal P_2 .
\]
The exact change of variables gives
\((J\mathcal R)(aY)=a^4(\lambda/70)\mathfrak J(Y)\).
Divide (2) by that nonzero scalar coefficient \(a^4\lambda/70\)
and use \(U(Y)=(70/\lambda)U_2(aY)\). It follows that
\(\mathfrak J+\widehat P U\) vanishes on the four distinct
actual roots of \(\widehat W\).
At those roots substitute (3), then cancel \(Y(Y-1)\),
which is nonzero there by the single-repeat guard.
Consequently
\[
       Y(Y-1)T-k S_r U=\kappa\widehat W
\]
for some real scalar \(\kappa\), since both sides have degree
at most four and the left side vanishes at all four distinct
roots. This also covers an identically zero left-hand side
by \(\kappa=0\).

Reduce this polynomial equality modulo \(S_r\), using (3):
\[
                   Y(Y-1)T \equiv \kappa\widehat P
                                         \pmod{S_r}.
\tag{4}
\]
In the fixed Gauss number field \(K=\mathbb Q(a,t,\rho,\text{roots of }P)\),
\(S_r\) has degree two; for example the local unit computation
in §3 below gives \(J_2(r)\ne0\).
Form the two remainder coefficient columns for
\(Y(Y-1)T\) and \(\widehat P\) in the basis \(1,Y\) of
\(K[Y]/S_r\). Equation (4) forces their \(2\times2\) determinant
to be zero **in \(K\)** because it is zero in the real tableau
embedding. This has eliminated \(k,\kappa,U\) and the physical
clock hull before any local argument. The degree-two polynomial
division uses only the nonzero leading coefficient of \(S_r\)
in \(K\), not a unit assumption or reduction of that division
at \(7\).

## 3. Two incompatible valuations of the fixed remainder ratio

Use the \(7\)-adic place of the [fixed Gauss roots](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-active-live-pool-triple-two-clean-reverse-complete/README.md#3-the-center-receiver).
Embed the fixed rational splitting field into
\(\overline{\mathbb Q}_7\), choose one centered noncentral root
\(\pi\), and use \(v_\pi(\pi)=1,\ v_\pi(7)=6\).
The Eisenstein centered sextic and the simple scaled
\(Y^6-1\) reduction put all Gauss roots in \(\mathbb Q_7(\pi)\).
All shifted Gauss labels reduce to \(1/2\) (including the
center exactly). Thus \(a\) is a unit,
\(r\equiv1\pmod\pi\), and
\(\widehat P\equiv(Y-1)^4\pmod\pi\), since it is monic
with four Gauss-ratio roots.

The factor \(70\) makes \(q_r\) integral; its leading
coefficient \(70J_2(r)\) has valuation exactly six because
\(J_2(r)\equiv 1/5\ne0\) in the residue field.
At \(r=1\), \(q_1=14J_3-5J_2
=2(Y-1)(7Y^2-6Y+1)\); hence \(q_r\) reduces to \(2(Y^2-1)\).
Monic division by \(Y-r\) is integral, so \(S_r\) reduces
to \(2(Y+1)\). Its actual quadratic leader has order six
and its linear and constant coefficients are units.
Hensel at the simple residue root \(-1\) gives one root
\(d_0\equiv-1\pmod\pi\). The other root \(d_\infty\) has
order \(-6\) by the constant-to-leading product and the
unit value of \(d_0\). Thus they are distinct, both in
the local field. In particular \(S_r\) really has degree
two as used in constructing the fixed determinant.

The polynomial \(\mathfrak J\) has integral coefficients
since all integration denominators are at most six.
The exact monic division defining \(T\) preserves
integrality, and its quadratic coefficient is
\(70J_2(r)/6\) of order six.
At \(d_0\), the factors \(d_0,d_0-1,\widehat P(d_0)\)
are units. Indeed \(\widehat P(d_0)\equiv(-2)^4\).
Also using \(q_r\equiv2(Y^2-1)\),
\[
   \mathfrak J(d_0)\equiv
          2[-1/5-1/4+1/3+1/2]\equiv1\pmod\pi .
\]
Hence \(d_0(d_0-1)T(d_0)/\widehat P(d_0)\) is a unit.

At \(d_\infty\), \(\widehat P(d_\infty)/d_\infty^4\)
is a unit because it is \(1\) plus terms with integral
coefficients and positive-order inverse powers of
\(d_\infty\). In contrast \(T(d_\infty)/d_\infty^2\)
has order at least six: its leading coefficient already
has that order, and every other integral coefficient
comes with an inverse power of the order-\(-6\) root.
It follows that
\(d_\infty(d_\infty-1)T(d_\infty)/\widehat P(d_\infty)\)
has order at least six. The two finite/far ratios are
well-defined and cannot agree.

Evaluation on these two roots is an invertible map of the
two-dimensional remainder space over the local field. Hence the
zero determinant from (4) would make the two ratios equal.
This contradiction uses only the fixed Gauss field, not a
local embedding or integrality assertion for any unknown
tableau entry. It excludes the entire stated single-repeat
leaf, with no numerical replay or unrestricted stage bound.
