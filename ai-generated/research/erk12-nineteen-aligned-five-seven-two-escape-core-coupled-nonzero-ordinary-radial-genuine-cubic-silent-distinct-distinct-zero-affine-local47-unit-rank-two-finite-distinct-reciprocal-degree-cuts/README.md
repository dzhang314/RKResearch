# Reciprocal support projection: exact cuts to degree (96,54)

**Proposition.** For the [shared paid finite-distinct unit-marker rank-two chart](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-reciprocal-projection/README.md) at \(47\) with \(B_4\ne0\), the literal padded reciprocal resultant \(S'(T,u)\) has \(u\)-degree at most 72 and is divisible by \(u^{18}\). The verified vertical polynomial \(q_2(T)\) also divides it. Consequently off the separately treated \(q_2\) scales and for \(u\ne0\) there is a necessary projection of bidegree at most **\((96,54)\)**. This cuts the potential reconstruction to 55 nonzero coefficient interpolation nodes but does not compute it. No claim is made about actual nonvertical solutions or the unrestricted real ERK12 interval (**19–20**).

Write \(u=1/\rho,\ v=1/y\) for the nonzero distinct reflected reciprocal residues, \(G(X)=X^5 D(1/X)\) with \(G(0)=1\), \(C=6u^2-15uv+10v^2\), and
\[
\begin{aligned}
 H&=u^2\frac{G(v)-G(u)}{v-u}-5(2v-u)G(u),&
 h=[v^4]H&=u^2D_0,\\
 \Lambda(a;Z)&=a^4\ell_{1-1/a}(Z),&
 {\cal L}'&=\frac{C\Lambda(u;Z)-uv\Lambda(v;Z)}{u-v}.
\end{aligned}
\]
The ordered literal resultant is \(S'=\operatorname{Syl}^{(4,12)}_v(H,P')\), where \(P'=\det M_{{\cal L}'}\) has \(T\)-degree at most 25, total \(u,v\)-degree at most 15, and \(v\)-degree at most 12. Its padded root identity is \(S'=h^{12}\prod_{\xi}P'(T,u,\xi)\), with all four roots of \(H\) counted with multiplicity. All uses of \(u\) below are as a rational-function unit or at an admissible nonzero residue, not a denominator at \(u=0\).

## 1. Lower the top u degree by an exact quotient congruence

With brackets denoting homogeneous components in \(u,v\), one has
\[
             H_{[6]}=D_0 u B'_4,\qquad
             {\cal L}'_{[5]}=\ell_1(Z)B'_4,\qquad
             B'_4=u(6u^4-9u^3v+u^2v^2+uv^3+v^4).
\]
For the first identity, only the leading \(D_0 X^5\) of \(G\) contributes:
\[
 H_{[6]}=D_0\left(u^2\sum_{j=0}^4 u^j v^{4-j}-5(2v-u)u^5\right)=D_0u B'_4 .
\]
For the second, the highest degree part of \(\Lambda(a;Z)\) is \(a^4\ell_1(Z)\), obtained by taking the constant term in \(a^{-1}\) of the polynomial \(\ell_{1-1/a}(Z)\). Substitution into the numerator and exact division by \(u-v\) give
\[
    \ell_1(Z)\frac{C u^4-uv^5}{u-v}
       =\ell_1(Z)u(6u^4-9u^3v+u^2v^2+uv^3+v^4).
\]
This scalar is also the full \(Z^4\) read \(B'_4\), because \(\ell_z\) is monic of degree four for every \(z\).

Put
\[
 \widetilde L=u({\cal L}'-\ell_1 B'_4)-\ell_1 H_{\le5}/D_0 .
\]
Its total degree in \(u,v\) is at most five and its \(v\)-degree at most four; the first summand's old degree-five part has canceled and \(H_{\le5}\) has \(v\)-degree at most three because the full \(v^4\) coefficient of \(H\) is \(D_0u^2\). There is the exact polynomial relation \(\widetilde L=u{\cal L}'-\ell_1 H/D_0\). All five line reads are linear, so \(\det M_{\widetilde L}\equiv u^3P'\pmod H\). Padded multiplication norms thus give
\[
     \operatorname{Syl}^{(4,12)}_v(H,\det M_{\widetilde L})=u^{12}S'.
\]
This is an identity of polynomials since it holds over the fraction field. It remains valid even if some specialized degrees drop. By the same fixed Sylvester index-sum bound as in the parent, the left side has \(u\)-degree at most \(12\cdot6+4\cdot15-48=84\). Hence \(\deg_u S'\le72\). No heuristic leading-term cancellation at a particular root or scale is needed.

## 2. An exact order-eighteen factor at u=0

Work over \(\mathbb F_{47}(T)((u))\) with \(\operatorname{val}(u)=1\), in a common valued splitting extension of \(H\). The exact constant \(v\)-coefficient is \(H(u,0)=u(6G(u)-1)\), not \(6uG(u)\): the \(-u\) term results from the divided difference. It has valuation \(1\) because \(G(0)=1\) and \(5\ne0\). The \(v\)-linear coefficient is \(-10G(u)+u^2\sum_{k=2}^5G_k u^{k-2}\), of valuation \(0\). All higher coefficients have valuation at least 2, with exactly 2 for \(v^4\) because \(D_0\ne0\). Equivalently the lower Newton polygon has vertices \((0,1),(1,0),(4,2)\). These valuations can also be read without invoking any generic separability: the unique integral Hensel root reducing to zero is simple because \(H(0,v)=-10v\), and comparing the constant and linear terms gives it valuation \(1\). A root of negative valuation \(w\) can only balance the linear term and the quartic leader, since the other \(v\)-powers have coefficient valuation at least 2 and their exponents are smaller. Hence \(w=2+4w\), i.e. \(w=-2/3\), for each of the other three roots (counting multiplicity).

Let \(m\) denote the three low line reads, \(d\) the fixed deflated \(\Delta\) row, and \(X=-B'_3U-B'_4V\). Use the polynomial rank-one update
\[
                   P'=\det X+d\,\operatorname{adj}(X)\,m .
\]
All entries of \(d,U,V\) lie in the constant coefficient field for this valuation. At the integral root, each \(Z^j\) coefficient of \(\Lambda(a)\) is divisible by \(a^j\); this follows from the explicit sum with exponents \(4-k+j+1\ge j\). The corresponding line coefficient of \({\cal L}'\) has no homogeneous term of degree below \(j+1\), because the numerator starts at total degree \(j+2\) and \(u-v\) is homogeneous of degree one. Hence at \(v\) of valuation 1:
\[
     \operatorname{val}(m)\ge1,\qquad
     \operatorname{val}(B'_3)\ge4,\qquad
     \operatorname{val}(B'_4)\ge5 .
\]
Every \(X\) entry has valuation at least 4, so the cubic determinant term has valuation at least 12 and the rank-one term at least \(8+1=9\). The integral-root factor \(P'\) thus has valuation at least 9.

At a pole root with \(\operatorname{val}(v)=-2/3\), one has \(\operatorname{val}(C)=-4/3\) from \(10v^2\), \(\operatorname{val}(u-v)=-2/3\), and the \(Z^j\)-coefficient of \(\Lambda(u)\) has valuation at least \(j\). Thus the first term \(C\Lambda(u)/(u-v)\) has each coefficient of valuation at least \(j-2/3\). Every coefficient of \(\Lambda(v)\) has valuation at least \(-8/3\) by its degree-four cap. The other term \(uv\Lambda(v)/(u-v)\) therefore has each coefficient of valuation at least \(-5/3\). All low and high line reads inherit the latter bound. Consequently both determinant terms above have valuation at least \(-5\): use a product of three \(X\) entries, or two \(X\) entries and one \(m\) for the rank-one term. No pointwise regularity of an unweighted tap or separate integrality of a pole read is assumed.

The factor \(h^{12}\) contributes valuation 24. Multiplying the four-root factors yields
\[
                         \operatorname{val}(S')\ \ge\
                               24+9+3(-5)=18.
\]
If \(S'\equiv0\) this divisibility is automatic; here nonidentity is already independently witnessed. Having this order over \(\mathbb F_{47}(T)\) forces the first eighteen coefficient polynomials in \(u\) to vanish over \(\mathbb F_{47}[T]\) as well. This is an exact polynomial factor, not a residue collision or an order computed only on selected scales.

## 3. The vertical factor and implementation boundary

The [verified five-scale vertical classification](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-five-scale-exact-vertical-selector/receipt.txt) proves \(S'(\tau,u)\equiv0\) for **each** of the four geometric roots of the monic squarefree \(q_2\). Thus \(q_2\) divides each \(T\)-coefficient polynomial of \(S'\), entirely separately from the exact \(u^{18}\) factor. The quotients commute, giving the literal polynomial
\[
       S_{\rm nv}=\frac{S'}{q_2(T)u^{18}}\in\mathbb F_{47}[T,u],
                       \qquad \deg_{T,u}S_{\rm nv}\le(96,54).
\]
Here \(q_2\) is removed **only** when considering nonvertical scales; no theorem is being claimed at its roots by this division. All actual remaining nonzero \(u\) satisfy this necessary polynomial. It does not impose \(r\)-integrality by itself, and still needs the unit/marker and original \(r\)-rows at any support.

If later warranted, one exact reconstruction can interpolate coefficient polynomials in \(T\) using 55 fixed nonzero nodes of \(\mathbb F_{47^2}\). At a node the norm is a quartic multiplication determinant in \(\mathbb F_{47^2}[T]\), and the exact known \(q_2\) division and scalar \(u^{18}\) normalization precede interpolation. Descent of all coefficients to the ground field would be checked. In contrast, at a single admitted scale with \(\Delta\ne0\) the inverse pencil need only form two cubics in \(B_3/B_4\) with \(r\)-polynomial coefficients and can recover \(r\) directly before an original reverse check; that tests a different (pivot-guarded) local path and does not justify reconstruction of the global projection. No reconstruction, interpolation node arithmetic, or broad scale search is executed by this proof.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
