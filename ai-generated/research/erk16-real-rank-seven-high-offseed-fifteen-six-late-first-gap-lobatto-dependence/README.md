# The attempted first-gap grade-nine test is a Lobatto identity

**Exact result.** The cleared value \(B(a,\xi)\) in the held
[first late-seed gap reduction](https://github.com/dzhang314/RKResearch/blob/6450de44a82c8b7f442b0779e356a3ff33935c7c/ai-generated/research/erk16-real-rank-seven-high-offseed-fifteen-six-late-live-origin-e3-gate/README.md)
vanishes for every ordered distinct proper pair on the fixed
nine-point Lobatto grid, before any arithmetic or sign choice.
The reference link records the previously covered after-first-seed
boundary; the proposed first-gap source itself is pinned separately
in the accompanying manifest. This is a dependency of the selected
finite test, not a tableau existence result or a stage bound.

Let \(L(X)=P_8(2X-1)\), \(Q=L'/\ell\) monic and
\(\ell=\operatorname{lc}(L')\). Take \(a,\xi\) distinct proper roots
of \(Q\); let \(J=Q/((X-a)(X-\xi))\),
\(H=X(X-a)(X-\xi)(X-1)\), and \(D_0=JH=X(X-1)Q\).
Let \(b_s\) be the fixed grid's scalar quadrature weights and
\(M_s=\int_0^1D_0/(X-s)=b_sD_0'(s)=b_sJ(s)H'(s)\).
The equality uses the exact degree-15 quadrature; the
[original chronology proof](https://github.com/dzhang314/RKResearch/blob/6450de44a82c8b7f442b0779e356a3ff33935c7c/ai-generated/research/erk16-real-rank-seven-high-offseed-fifteen-four-live-living-origin-physical-order/README.md)
identifies those weights at the four living nodes. These polynomial
identities can be assessed on the fixed numerical grid alone.

**First identity (constant pairing).** The two quotients
\(D_0/(X-\xi)\) and \(D_0/(X-a)\) are monic of degree eight, so their
difference has degree at most seven. Its integral against the
orthogonal \(L\) is zero, and exact quadrature on their product
with \(L\) has only the two selected nodes. Therefore
\[
 M_\xi L(\xi)=M_aL(a).
\tag{1}
\]

**Second identity (boundary product).** Put
\[
 K(t)=\int_0^t X(X-\xi)J(X)\,dX,\qquad
 S(t)=\int_t^1(1-X)J(X)\,dX,\quad R(a)=S(a).
\]
The derivative \((KS)'\) has degree at most fourteen and zero
integral. At zero both \(K\) and \(K'\) vanish; at one both
\(S\) and \(S'\) vanish. The other five proper nodes kill both
derivatives. The two remaining quadrature terms give
\[
 b_\xi(1-\xi)J(\xi)K(\xi)
   =b_aJ(a)[a(a-\xi)R(a)-(1-a)K(a)].
\]
Multiplying by \(a-\xi\) and using the two explicit derivatives
of \(H\) at the proper pair yields
\[
 (M_\xi/\xi)K(\xi)
   =(M_a/a)K(a)+M_aR(a)(a-\xi)/(a-1).
\tag{2}
\]
Equivalently use this identity after clearing \(a,\xi,a-1\),
which are all nonzero.

**Substitution in the held expression.** Put
\(I_j(t)=\int_0^t X^jJ(X)\,dX\) so \(K=I_2-\xi I_1\).
The shifted Legendre equation
\((X(X-1)L')'=72L\) implies
\(\int_0^s L=0\) at any proper derivative root \(s\), since the
boundary term at zero vanishes. Integrating \(XQ\) by parts,
\[
 I_3(s)=(a+\xi)I_2(s)-a\xi I_1(s)+sL(s)/\ell.
\tag{3}
\]
For a direct verification of this Legendre equation, the
coefficients \(c_j=(-1)^{8-j}\binom8j\binom{8+j}j\) of \(L\) satisfy
\((j+1)^2c_{j+1}=-(8-j)(9+j)c_j\); the coefficient of \(X^j\)
in \((X(X-1)L')'\) is \(j(j+1)c_j-(j+1)^2c_{j+1}=72c_j\),
including \(j=8\).

With the attempt's \(U,V,W=(I_1,I_2,I_3)(\xi)\) and
\(F,G,H_3=(I_1,I_2,I_3)(a)\), (3) gives
\[
\begin{aligned}
 V^2-UW&=(V-aU)K(\xi)-U\xi L(\xi)/\ell,\\
 (\xi U+V)G-\xi VF-UH_3&=(V-aU)K(a)-UaL(a)/\ell .
\end{aligned}
\]
Substituting in the exact printed \(B\), including its positive
lost-tap compensation, leaves
\[
\begin{split}
 (V-aU)\{&(a-1)[aM_\xi K(\xi)-\xi M_a K(a)]
                  -a\xi M_aR(a)(a-\xi)\}\\
 &+(a-1)Ua\xi[M_aL(a)-M_\xi L(\xi)]/\ell=0
\end{split}
\]
by (2) and (1). In particular the cleared expression is identically
zero without the guard \(U\ne0\). The all-zero result at the existing
prime is not a reason to replay or to try another prime.
