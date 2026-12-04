# Four marked moments force a polynomial square factor and a Lobatto curve

This is a structural obstruction to an order-fourteen twenty-stage real DIRK method on a particular support. Suppose sixteen physical weighted marks have **distinct** abscissae \(c_i\) and each \(b_i f_i\ne0\); all other stages have \(b_i f_i=0\). On these sixteen sites the marks must have a reduced rational form \(f_i=P(c_i)/Q(c_i)\), with \(\deg P\le5,\ \deg Q\le2\), whenever the full adjoint \(d_2=\gamma\ell\ne0\) and the low-column conditions below hold. The coprime full-degree scalar examples constructed previously therefore cannot have order fourteen, no matter how their high rows are changed. Under the additional three-measured-site geometry \(0,s,1\), only six explicit numerator/denominator pairs remain on the single-defect Lobatto inlet.

## Why four third-mark moments, not just the directly visible two

Write \(\ell=\mathbf b^\top\operatorname{diag}(\mathbf f)\), \(Y=I-C\), and \(d_j=\mathbf b^\top Y^j A-\mathbf b^\top Y^{j+1}/(j+1)\). The defect \(\mathbf f\) is a formal linear combination of tree weight vectors of size five with zero exact continuous weight. Assume also that \(C^3\mathbf f\) belongs to \(V_7\) with zero scalar weight, as in the inlet. Multiplication by \(C\) appends a side leaf. Counting grade (size minus one), \(f\) costs four and \(c^3f\) costs six. Thus order fourteen forces the first two marked moment groups
\[
    \sum_i b_i f_i c_i^j=0\quad(0\le j\le10),\qquad
    \sum_i b_i f_i^2c_i^j=0\quad(0\le j\le7).                       \tag{1}
\]
For example \(c^{10}f=(c^3 f)c^7\), \(c^7 f^2=(c^3 f)^2c\). Direct products by themselves only require \(\sum_i b_i f_i^3 c_i^j=0\) through \(j=1\). There is more information if \(d_2=\gamma\ell,\ \gamma\ne0\). Any order-fourteen tableau has \(d_2|_{V_{11}}=0\). The columns \(f^2,f^2c,f^2c^2\) belong to \(V_{11}\) by their cost; so does \(f^2 c^3=f(c^3 f)\). Consequently
\[
                   \sum_i b_i f_i^3 c_i^j=0\quad(0\le j\le3).         \tag{2}
\]
It is the complete adjoint, not a mistaken size-fourteen count of a single rooted tree, that gives the last two equations.

Here is one sufficient, earned source of that adjoint. On the previous nineteen-weighted-site geometry, if the known weighted columns through sizes eleven and twelve have ranks eighteen and nineteen, respectively, and the hidden coordinate is separately included, then \(d_0=d_1=0\) and \(d_2\) is proportional to \(\ell\): it annihilates the eighteen-dimensional known space, and \(\ell\) is its nonzero annihilator by (1). At the last weighted site \(i\) with \(y_i=1-c_i\ne0\), all later weighted \(y\)'s vanish, so \(d_1=0\) gives \(a_{ii}=y_i/2\) and hence \((d_2)_i=b_i y_i^3/6\ne0\). This proves that the proportionality scalar is nonzero. In particular these rank premises are established for the preceding coprime degree-seven/degree-four geometry with numerator nonzero at the three measured sites. Indeed a low-column relation on the marked sites is \(LP_0+FQ_0=0\) identically by degree. At size eleven the kernel consists of pairs \((P_0,Q_0)=(FD,-LD)\) with \(D\) of degree at most three vanishing at those three measured sites, giving rank eighteen; at twelve the enlarged numerator/denominator degrees give rank nineteen. We do **not** assume \(d_2\) must be proportional on a different genuine higher-codimension branch.

## Factorization on the sixteen marked sites

Let \(G(X)=\prod_{i=1}^{16}(X-c_i)\). Interpolate the following data on the sixteen distinct sites:
\[
            L(c_i)\coloneqq b_i f_i G'(c_i),\quad
            F(c_i)\coloneqq b_i f_i^2 G'(c_i),\quad
            H(c_i)\coloneqq b_i f_i^3 G'(c_i).                        \tag{3}
\]
For the degree-at-most-fifteen interpolant \(D\), the sum \(\sum D(c_i)/G'(c_i)\) is its degree-fifteen coefficient. Applying this observation successively after multiplication by \(X\) shows from (1)–(2) that \(\deg L\le4,\ \deg F\le7,\ \deg H\le11\). At all sixteen sites \(F^2=LH\); the difference has degree at most fifteen, so
\[
                                F^2=LH                                 \tag{4}
\]
as polynomials. Reduce \(F/L=P/Q\) with \(P,Q\) coprime. Writing \(L=gQ,\ F=gP\), equation (4) implies \(Q\mid g\). Hence there is a nonzero polynomial \(r\) such that
\[
          L=rQ^2,\qquad F=rPQ,\qquad H=rP^2,\qquad
          2\deg Q+\deg r\le4,\quad 2\deg P+\deg r\le11.               \tag{5}
\]
No real positivity, generic node ordering, or simple roots of \(L\) are used in this factorization. It also shows that if the branch with the full adjoint survives, the ranks of its **known low scalar/marked columns** can drop. It is not legitimate to continue assuming that they alone still give rank eighteen after reducing the rational curve.

For the [previous five-gate construction](../dirk14-unmarked-terminal-seven-scalar-four-marked-primitive-lift/README.md), the unreduced polynomials have \(G_\ast=F_\ast^2+S F_\ast L_\ast-\kappa T L_\ast^2\), sixteen simple roots, \(\deg F_\ast=7,\deg L_\ast=4\); hence \(F_\ast,L_\ast\) are coprime. Scaling the monic interpolants in (3) does not change that conclusion. Equation (4) is impossible. More explicitly its third-mark cubic moment equals \(-\kappa/[X^4]L_\ast\) and lies in \((-3.32429,-3.32428)\cdot10^{-14}\). For the equality, reduce \(F_\ast^2/G_\ast\) modulo \(L_\ast\), where it equals one, and sum the residues of \(X^3F_\ast^2/(L_\ast G_\ast)\); equivalently use the successive highest-coefficient identities again. The replay checks the literal signed sum too.

## For unmarked measured sites \(0,s,1\), determine the reduced curve

Assume that outside the sixteen marked sites all nonzero weights occur at the three distinct unmarked abscissae \(0,s,1\). Put \(M=X(X-s)(X-1)\). For every polynomial \(v\) of degree at most five, scalar exactness through thirteen and (5) give
\[
    \int_0^1 M(x)P(x)v(x)\,dx
       =\sum_{i=1}^{16}\frac{r(c_i)Q(c_i)^3 M(c_i)v(c_i)}{G'(c_i)}=0. \tag{6}
\]
The numerator has degree at most fourteen since \(\deg r+3\deg Q\le6\). The measured stages make no contribution. This proof uses neither complex partial fractions nor invertibility at any putative polynomial pole. If \(\deg P\le4\), take \(v=MP/[X(X-1)]\). Its degree is at most five and (6) becomes \(\int_0^1 x(x-1)v(x)^2\,dx=0\), impossible for this nonzero real polynomial. Thus \(\deg P=5\). Among polynomials of degree eight orthogonal to degrees at most five, imposing zeros at both endpoints leaves only a multiple of \(T=L_8-L_6\), where \(L_j\) is the shifted Legendre polynomial: \(L_6,L_7,L_8\) span the candidate space and the endpoint equations set the \(L_7\) coefficient to zero while cancelling the two even coefficients. Consequently
\[
                 MP\propto T,\qquad s\ \hbox{is an interior zero of }T. \tag{7}
\]
These six zeros are simple and lie in \((0,1)\).

Normalize \(P=T/M\). On the single-defect Lobatto inlet with \(u=(5-\sqrt5)/10\), the marks at \((1-u)s,us,s\) are fixed respectively at \((1+\sqrt5)s^4/1800,(1-\sqrt5)s^4/1800,-s^4/180\). The conjugate ordering only interchanges the first two data pairs. Thus the unique quadratic interpolating \(P(c_i)/f_i\) at these three sites is the entire denominator \(Q\). In all six cases it has degree two and is nonzero at all five roots of \(P\). Of the six denominators, in increasing order of \(s\), only the fifth has negative discriminant. This scale \(s\approx.7958500907\) avoids all real denominator poles. Equation (5) then forces \(r\) constant. This is a useful reduced constructive problem; none of (4)–(7) says that any of these six curves admits a full order-fourteen tableau.

Run `python -B replay.py` next to the hash-pinned predecessor. The factorization and orthogonality arguments above are mathematical; the replay establishes the cited actual moments, nonzero tests, and six denominator cases. No Lean-native claim or unrestricted new stage floor is made.
