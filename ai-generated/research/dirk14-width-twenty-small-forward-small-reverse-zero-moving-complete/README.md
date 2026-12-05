# Zero moving coupling with a small reverse core needs forward invariant rank at least two

**Theorem (real, scoped).** In the original ordinary real lower triangular 20-stage Runge–Kutta order-fourteen rank window \((e_6,e_7,e_{11})=(13,14,19)\), suppose zero ordinary weighted moving coupling and \(\dim U_r\le2\). Then \(\dim U_f\le1\) is impossible. This applies in particular to the remaining Gaussian or zero-retained-complement rank-four cases at \(k=2\), and to the \(k=1\) early-double cases. There is no hypothesis on the rank of \(M_4\), the terminal clock, or the complementary local weight.

The low-degree quadratic defect produces actual polynomial head values. We use the finite physical width to identify these polynomials as factors of the shifted Legendre polynomial, then apply scalar primitives at the first one or two genuine pure-zero receivers.

## 1. Common rank counts and two exact primitive obstructions

Use original \(C=\operatorname{diag}(\mathbf c)\), \(B=\operatorname{diag}(\mathbf b)\), \(k=\dim U_r\le2\), \(z=\dim U_f\), and genuine \(E_j,F_j,M_j=\operatorname{Ann}E_{13-j}\). Grade is rooted tree size minus one. The [actual band and rank theorem](../dirk14-width-twenty-unmarked-forward-core-weighted-coupling/README.md) gives
\[
                F_6=U_f+\mathbf w\mathcal P_{5-z}(C),\qquad
                F_7=U_f+\mathbf w\mathcal P_{6-z}(C),
\]
the cap \(j-1-z\) on genuine grade-\(j\) moving numerators, \(f_3=2\), and the nonzero one-dimensional \(F_2\) spanned by the true quadratic defect \(\mathbf g=A\mathbf c-\mathbf c^{\odot2}/2\). We also have \(BF_7\subset U_r\), the original seven nonzero Gauss pools, and \(L_7(\mathbf c)\in F_7\). Every one-clock member of \(M_7\) lies in \(U_r\): the moving polynomial has degree at most \(6-k\) on at least \(8-k\) effective labels, so being supported at only one of them forces it zero.

We repeatedly count rows outside a specified local support or numerical fibre. At every remaining fixed clock the \(E_6\) profile will be determined by whether the actual full-band head is zero or has one specific nonzero value. A zero-head label is necessarily Gaussian by the actual exterior Legendre identity. There are at most seven such labels. Each repeated physical row within either type at a fixed label gives an independent local relation in \(M_7\), hence in \(U_r\). If the omitted support has \(a\) independent such local relations, the duplicate excess on the remaining disjoint rows is at most \(2-a\), since \(k\le2\). In particular an omitted whole fibre of local trace rank \(r\) and local reverse dimension \(d\) has \(r+d\) rows and uses \(d\) reverse dimensions. A constant-profile mask of \(m\) rows uses \(m-1\) local differences on its support. These counts keep distinct zero and nonzero heads at a repeated numerical clock separate.

The final contradictions use two exact facts about polynomial factors, proved at the end:
* A nonzero polynomial factor \(R\) of \(L_7\) of degree at most four cannot satisfy \(\int_0^d R(x)(x-d)\,dx=0\) at any proper Gauss root \(d\).
* For \(m=2\) or 3, suppose \(R\) is a factor of degree \(m\) of \((x-\sigma)L_7(x)\), for an arbitrary real \(\sigma\). It may use only Gauss factors, or one factor \(x-\sigma\) in addition to distinct Gauss factors, including when \(\sigma\) equals one of those factors. Then at distinct proper Gauss \(d,e\) the equations
\[
               \int_0^d R(x)(x-\sigma)(x-d)\,dx=0,\qquad
               \int_0^e R(x)(x-\sigma)(x-d)(x-e)\,dx=0
\]
cannot both hold. These are the affine or quadratic resultants of the [two-receiver replay](../dirk14-width-twenty-rank-nineteen-k2-rank-four-nongauss-two-receivers-exclusion/README.md). Only its arithmetic is invoked: the resultant polynomials are nonzero for every variable \(\sigma\), including Gauss coincidences, and no rank-four or non-Gauss premise is imported.

To apply these facts, choose the first actual exterior zero-head row at a proper Gauss label \(d\), and if needed the first such row at a distinct label \(e\). In each use below all invariant support is omitted, and any exceptional numerical label \(\sigma\) is also omitted. At every retained zero-head row all of \(F_7\) is zero by the full forward band, so scalar primitives through degree six are exact there. There are at least four distinct proper Gauss labels with such rows: at each Gauss label outside the at most two local reverse labels, a raw weighted row exists from the nonzero pool and every pure \(F_7\) value is zero there by \(BF_7\subset U_r\); omitting one extra numerical label leaves at least four. If a pure nonzero mask is omitted, such a raw weighted row is never in that mask.

We will exhibit a true pure head \(\mathbf h\) of grade \(\le4\), equal to the polynomial \(R(c_i)\) at all exterior live rows and zero at all exterior zero-head rows. If a separate constant-valued mask is omitted, \(\mathbf h\) is constant there and the mask is a multiple of the pure grade-two defect \(\mathbf g\). On that mask any constant input contributes a multiple of \(A\mathbf g\in F_3\), zero at the chosen pure-zero receivers. If there is no numerical skip, use \(P=x-d\). Causality makes the numeric output of \((R(\mathbf c)-\mathbf h)\odot P(\mathbf c)\) zero at the first receiver (mask contributions as just explained, exterior live match, current zero head killed by \(P\), no prior different zero-head label). The scalar input has degree at most five and its marked counterpart \(A(\mathbf h\odot P(\mathbf c))\) belongs to \(F_7\). This gives the first excluded primitive. If there is a numerical skip \(\sigma\), use the respective products \((x-\sigma)(x-d)\) and \((x-\sigma)(x-d)(x-e)\), whose roots kill the entire omitted fibre and all preceding or current retained zero-head labels. In those cases below \(R\) has degree at most three and \(\mathbf h\) has grade at most three, so the second scalar input is genuinely degree at most six and the second marked extension grade at most \(3+3+1=7\). Thus both forbidden primitives follow. All of these are statements about the actual forward physical prefix, not about numerical sorting, averaged rows or projected stage order.

## 2. Forward invariant dimension zero

Here \(F_6=\mathbf w\mathcal P_5(C)\) and \(F_7=\mathbf w\mathcal P_6(C)\). The true grade-two cap gives \(\mathbf g=\mathbf w\odot L(\mathbf c)\) with \(L\ne0,\deg L\le1\). Its first clock mark is independent, so \(F_3=\mathbf g\mathcal P_1(C)\). The actual grade-four square has representation
\[
              \mathbf g^{\odot2}=\mathbf w\odot T(\mathbf c),\qquad
                         T\in\mathcal P_3,\ T\ne0 .
\]
The Legendre relation on every row is \(L_7(\mathbf c)=\mathbf w\odot S(\mathbf c)\), \(\deg S\le6\).

If \(L\) is constant, the nonzero full-band head value at a label is fixed by \(g=T/L\); put \(R=T/L\). A zero head has a Gauss label. With no omitted rows, there are at least \(20-7-2=11\) distinct live labels by the rank count. At these \(L L_7=R S\); the polynomial difference has degree at most nine and hence is zero. Thus \(R\) is a factor of \(L_7\) of degree at most three. Use \(\mathbf h=\mathbf g\), no skipped fibre, and the first primitive of §1.

Now suppose \(L\) is linear, with its real root \(\sigma\). If \(T\) is not divisible by \(L\), then no raw \(w\)-live row can be at \(\sigma\): there \(g=0\), while \(wT(\sigma)\ne0\) would contradict the genuine square. Thus \(w\)-live values at every label are fixed by \(w=T/L^2\) and there are at least eleven live labels just as above. They give \(L^2 L_7=T S\), a polynomial identity by degree at most nine. Since \(T\) is coprime to \(L\), it divides \(L_7\). The genuine grade-three vector \(\mathbf h=L(C)\mathbf g\) equals \(R(c_i)=T(c_i)\) at every live row and is zero at \(w_i=0\); all such zero labels are Gaussian. Use the first primitive, with no skip.

If \(T\) is divisible by \(L\), put \(R=T/L\), and omit the entire numerical fibre \(\sigma\). Its genuine \(E_6\) rank is at most two (\(1,w\)), so it has at most \(2+d_\sigma\) rows and uses \(d_\sigma\) local reverse dimensions. Off that fibre the live values are fixed by \(g=R(c_i)\) and \(w=R/L\), and zero heads are Gaussian. There are at least
\[
                       20-(2+d_\sigma)-7-(2-d_\sigma)=9
\]
distinct live labels. Thus their relation \(L L_7=R S\) holds globally by degree at most eight. Its left degree is eight and \(\deg S\le6,\deg R\le2\), so \(R\) is a quadratic factor of \((x-\sigma)L_7\) up to nonzero scale. Use \(\mathbf h=\mathbf g\) off the skipped fibre and the two excluded primitives from §1. This closes \(z=0\).

## 3. Forward invariant dimension one, with moving quadratic defect

Suppose \(z=1\) but \(\mathbf g\notin U_f\). Its moving numerator is nonzero constant by the grade-two cap. Thus we may choose \(\mathbf g\) as the full-band head:
\[
        F_6=U_f+\mathbf g\mathcal P_4(C),\qquad
        F_7=U_f+\mathbf g\mathcal P_5(C),\qquad F_3=\mathbf g\mathcal P_1(C).
\]
The last equality follows by the true first clock mark and \(f_3=2\). Let \(\gamma\) be the single clock supporting the invariant line \(U_f\). By the grade-four cap the square is
\[
                 \mathbf g^{\odot2}=\mathbf u+\mathbf g\odot R(\mathbf c),
                       \qquad\mathbf u\in U_f,\quad\deg R\le2 .
\]
Omit the whole numerical fibre \(\gamma\), whose \(E_6\) local rank is at most three (\(1\), one invariant vector, and head). Outside it, live rows have \(g=R(c_i)\) and \(L_7(c_i)=g_iS(c_i)\), \(\deg S\le5\); zero rows are Gaussian. The omitted count at most \(3+d_\gamma\) and the exterior duplicate excess at most \(2-d_\gamma\) give at least eight distinct live labels. Their equality \(L_7=RS\) is therefore a polynomial identity by degree at most seven. It forces \(R\) to be a quadratic Gauss factor. Use \(\mathbf h=\mathbf g\), skip \(\gamma\), and the two primitives of §1 with \(\sigma=\gamma\). The invariant line may have arbitrary values on that fibre, and no mask constancy has been used.

## 4. Forward invariant dimension one, with local quadratic defect

Suppose \(z=1\) and \(\mathbf g\in U_f\), so \(U_f=\mathbb R\mathbf g\) is local at a clock \(\gamma\). By the grade-three cap we can take a genuine \(\mathbf f=\mathbf w\odot L(\mathbf c)\in F_3\) with \(L\ne0,\deg L\le1\) and \(F_3=\mathbb R\mathbf g+\mathbb R\mathbf f\), subtracting its invariant part as needed. Both \(\mathbf g^{\odot2}\in F_4\) and \(\mathbf g\odot\mathbf f\in F_5\) are clock-local, hence in \(U_f\) by the genuine forward band. Thus \(\mathbf g\) and \(\mathbf f\) are constant on the nonzero support of \(\mathbf g\), and \(\mathbf g\) is a scaled indicator of that actual mask. The true square and Legendre bands write
\[
         \mathbf f^{\odot2}=a\mathbf g+\mathbf w\odot T(\mathbf c),\qquad
         L_7(\mathbf c)=b\mathbf g+\mathbf w\odot S(\mathbf c),
                \qquad\deg T\le4,\ \deg S\le5 .
\]
The scalar \(a,b\) here are coefficients, not output weights. The polynomial \(T\ne0\): otherwise \(\mathbf f\) is zero off the mask, hence clock-local and in \(U_f\), contrary to its genuine moving class. Off the mask, live \(w\) gives \(L^2 w=T\), and zero \(w\) gives a Gauss label.

If \(L\) is constant, \(\mathbf w\) is constant on the mask because \(\mathbf f\) is. Then the \(E_6\) profiles there are identical and a mask with \(m\) rows spends \(m-1\) local differences. Outside it live values are fixed by \(f=T/L\) and \(w=T/L^2\), and zero values have Gauss labels. The live-label count is at least
\[
                        20-m-7-(2-(m-1))=10 .
\]
Their relation \(L L_7=R S\), \(R=T/L\), is an identity by degree at most nine. Thus \(R\) is a factor of \(L_7\) of degree at most four. Use \(\mathbf h=\mathbf f\), keeping its constant-valued pure mask grouped, with no numerical skip and the first primitive.

If \(L\) is linear with root \(\sigma\) but \(T\) is not divisible by \(L\), no exterior live \(w\)-row is at \(\sigma\) by the square identity. The head is again constant on the actual mask: if \(\gamma\ne\sigma\) this follows from constant \(\mathbf f\), and if \(\gamma=\sigma\) variation in \(w\) there would make \(T(\sigma)=0\) by subtracting its two raw square equations (the actual \(\mathbf g\) is fixed and \(\mathbf f=0\) there). Thus the same ten-live-label count works and gives \(L^2L_7=T S\) by degree at most nine. Coprimality makes \(T\) a factor of \(L_7\), degree at most four. Use the true grade-four head \(\mathbf h=L(C)\mathbf f\), equal to \(T(c_i)\) at every exterior live row and zero at \(w_i=0\), with constant mask values. The first primitive excludes it without a skip.

Finally suppose \(L\) is linear and \(T\) is divisible by \(L\). Put \(R=T/L\), degree at most three, and omit the entire numerical fibre \(\sigma\) in addition to the mask if its clock differs. Off the omissions the live values are \(f=R(c_i),w=R(c_i)/L(c_i)\), with zero heads only Gaussian. We need at least nine distinct roots of the polynomial difference \(L L_7-R S\), which has degree at most eight.

If \(\gamma\ne\sigma\), the raw head is constant on the mask by its nonzero \(L(\gamma)\) and constant \(\mathbf f\); its \(m\) rows use \(m-1\) genuine local differences. The \(\sigma\) fibre has \(E_6\) trace rank at most two, or at most one if \(S(\sigma)\ne0\) (then the Legendre relation makes its exterior head constant). If \(\gamma=\sigma\), all mask rows are already omitted in that one fibre; its rank is at most three (constant, mask, head), or at most two if \(S(\sigma)\ne0\), by the full Legendre identity making \(w_i\) affine in \(g_i\) there. The dimensions of local relations spent on the omitted whole fibre and on any separate mask are independent of the duplicate relations on the retained exterior, by their disjoint supports. Thus in all cases the omitted row count is at most three plus its consumed local dimensions, improving to two plus those dimensions when \(S(\sigma)\ne0\). After subtracting at most seven zero-head labels and the remaining duplicate dimensions, at least eight distinct live labels remain, improving to nine when \(S(\sigma)\ne0\).

If \(S(\sigma)=0\), the difference \(L L_7-R S\) also vanishes at the additional value \(\sigma\) itself, distinct from the live labels just counted. Thus in all cases it has at least nine distinct roots and vanishes identically. Its left degree is eight and \(\deg S\le5,\deg R\le3\), forcing \(R\) cubic. It is a factor of \((x-\sigma)L_7\), so can be chosen as three distinct Gauss factors or one \(x-\sigma\) and two distinct Gauss factors (if \(\sigma\) is Gaussian it may be one of those two). Use the actual head \(\mathbf h=\mathbf f\) off the skipped fibre. Any separate mask contribution is constant times the genuine \(\mathbf g\), not a claim of equal taps from that class. The two-receiver obstruction then applies with all marked and scalar degrees paid as in §1. This closes \(z=1\).

## Exact arithmetic

The first primitive check normalizes \(R\) to a monic product of \(0,1,2,3\) or \(4\) distinct Gauss factors and tries every target \(d\) among the seven Gauss roots. There are 693 such roles including possible target-factor coincidence. Both exact modes pass every role at each of the split primes \(643,673,1000291,1000381\), using sequential multiplication versus elementary symmetric coefficients and Horner evaluation. The actual real roots of the Gauss polynomial are integral and reduce bijectively to those simple residue roots, and the relevant integration denominators are units; the role values are therefore nonzero over the real number field too.

For the second primitive use the pinned two-receiver arithmetic (2,352 affine and 1,176 quadratic roles), with no extra term for the terminal clock. Its nonzero resultants exclude all common real values of the skipped label, including coincidences with a fixed Gauss root, even if the polynomial factor uses that root twice (one fixed factor and one \(x-\sigma\)). No non-Gauss or independent parameters are assumed for this use.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~

These are scoped real factor and primitive exclusions; no whole-tableau Lean result or unrestricted width-twenty lower bound is asserted.
