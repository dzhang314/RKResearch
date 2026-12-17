# Stronger full-spread marker countermodels, with a quadratic defect direction

**Scope.** Exact real linear data, not an RK tableau. Both failures of the rank-six marker
argument persist when the full-spread \(F_5\) has the actual
\(5,3,2,1\) successive clock preimage ranks, has a nonzero admissible
quadratic defect at the literal second row, and even the actual paid
proper-tail \(h_{17}/h_{18}\) ratio is imposed. There is still **no
matrix \(A\)** and no assertion of genuine rooted order. Use this only
against a proposed inference from linear marker, rank, or clock data.

### Exact weights, adjoints, and clock ranks

The seven coordinates with nonzero quadrature weights in the model use the
seven-point Lobatto weights on \(0,p_1,\ldots,p_5,1\), where
\(p_1<\cdots<p_5\) are the proper roots of
\(D_5(X)=132X^5-330X^4+300X^3-120X^2+20X-1\).
Take \(T=e_{19}\) at 1, put \(\alpha=p_5\), raw15 and living16
at \(\alpha\), living17 at \(p_3\), and living18 at \(p_4\).
Put the other two proper lives at other earlier positions,
and physical1 at zero. The raw coordinate plane is \(R\).
Physical2 is a raw wholly silent coordinate at clock 2.
The other raw coordinates are:

* **A:** raw15 at \(\alpha\) and ten active raws at \(2,\ldots,11\).
* **B:** raw4 and raw15 at \(\alpha\) and nine active raws at \(2,\ldots,10\).

Here a raw at clock 2 other than row 2 carries that clock's entire
pool; row 2 remains silent for both \(h,\sigma\).
All weights and clock fields are exact reals. The Lobatto
weights can be defined by integration of the six-degree cardinals.

Let \(S\) be the monic product of all distinct nonterminal clocks,
degree 16 in A and 15 in B. Set \(\beta=b(I-C)\), \(Y=I-C\),
\(a=1-\alpha,\ u=1-p_3,\ t=1-p_4\). For each such numerical
clock use totals
\[
 H_x=P(x)/S'(x),\qquad \Sigma_x=x^5 H_x .
\]
There is a unique affine \(P\) giving exactly
\[
 H_{p_4}=-\beta_{18}t,\qquad
 H_{p_3}=\beta_{17}\,t(a-2u)/(2t-a)
\]
at the two independent singleton living clocks. These are the
actual proper mixed inlet ratios for the last two proper lives.
Both values are negative since \(a<t<u\); \(S'(p_3),S'(p_4)\)
have opposite signs since these labels are adjacent in the
ordered nonterminal clock list. Thus the unique zero of \(P\)
lies strictly between them and is not a model label. No clock
pool \(H_x\) is lost. Lagrange interpolation makes the scalar
\(h\)-moments vanish through degree \(\deg S-3\), and the scalar
\(\sigma\)-moments through \(\deg S-8\).

Both terminal reads are zero. At \(\alpha\) split its \(h\)-pool
equally between its physical reads. Give the two reads 15/16
in A \(\sigma/h\) ratios \(\alpha^5+1,\alpha^5-1\). Give raw4,
raw15, living16 in B ratios \(\alpha^5+1,\alpha^5,\alpha^5-1\).
These preserve the displayed \(\sigma\)-total. Outside \(\alpha\)
assign all totals to the named active position of that clock.

Define
\[
 W=hP_3+\mathbb R\sigma,\qquad L=W+WC=hP_4+\sigma P_1,\qquad
 V=R\cap W^\perp,\qquad M=R\cap L^\perp .
\]
On the at least nine active off-grid raws the \(W,L\) rows,
divided by the local \(h\), have the respective disjoint
coefficient forms \(P_3(X)+X^5Q_0(X)\) and
\(P_4(X)+X^5Q_1(X)\), giving exact ranks five and seven.
No nonzero \(L\) row is local: even discarding one singleton
off-grid raw, there are at least eight other such tests for
a degree-at-most-six polynomial.

On \(R\), put \(\rho=\sigma-hC^5\); it is supported at the
proper inlet fibre and nonzero. For one, two or three extra
clock marks of \(L\), the row spans restricted to \(R\) are
respectively \(hP_7+\mathbb R\rho\), \(hP_8+\mathbb R\rho\),
and \(hP_9+\mathbb R\rho\) by the exact identity
\((\sigma C^j-h C^{5+j})|_R=\alpha^j \rho\).
Their ranks are \(9,10,11\). In A \(\rho\) is independent of
\(hP_9\) since it is at \(\alpha\) alone and there are ten
other active raw labels. In B it is independent since it
separates the two \(\alpha\) raws, on which \(hP_9\) sees
only the full sum with equal \(h\). In both models the
clock-label Vandermonde ranks are those just stated.

Thus \(M\) has the successive genuine *linear* erosion ranks
\(5,3,2,1\), \(V\) ranks seven, and \(M+CM=V\); containment
and rank use the clock-increment kernel \(M\cap C^{-1}M\).
The invariant core is \(U=\mathbb Re_2\), since every other
singleton raw axis reads \(h\), and at \(\alpha\) the two raw
columns in B are independent on \(h,\sigma\). Put
\(E_5=P_5(C)\mathbf1+M,\ E_6=P_6(C)\mathbf1+V\).
The living cardinal separation gives the exact dimensions,
\(W=\operatorname{Ann}E_6\), \(L=\operatorname{Ann}(E_5+\mathbb RT)\),
and \(E_6+CE_6=\operatorname{Ann}(hP_2)\). In particular
\(\tau=F_0(C)\mathbf1-T\in V\), \(F_0=XD_5\), is the actual
wholly raw polynomial marker of these data. The literal
15/16 contrast \(v_0=e_{15}-e_{16}\) satisfies
\(h v_0=0,\ \beta v_0\ne0,\ \sigma v_0\ne0\), and the right
suffix restrictions of \(W\) have ranks 1,2,3,4 at 18 down
through 15. The candidate \(d=-2e_2\) is nonzero, matches
the compulsory second-row value at \(c_2=2\), and all
\(C^j d\), \(j\le3\), belong to \(M\); its square is also in
the fourth preimage. These are exactly admissible low
column data, not a claim \(d=Ac-c^{\odot2}/2\) for a specified
matrix.

### Both marker-only implications fail

In A, if \((C-\alpha)f=\tau\) for \(f\in M\), its off-pole raw
values are fixed by \(G(C)\mathbf1\), \(G(X)=F_0(X)/(X-\alpha)\).
The nonterminal live values of \(G\) off \(\alpha\) vanish, and
both adjoints kill \(G(C)\mathbf1,T\).
The tests on \(f\) require
\[
 h_{15} f_{15}=H_\alpha G(\alpha),\qquad
 \sigma_{15} f_{15}=\Sigma_\alpha G(\alpha),
\]
which disagree by the nonzero \(+1\) deviation and simple-root
\(G(\alpha)\ne0\). The silent pivot at 2 cannot change them.
There is no terminal division in \(M\).

In B the raw quotient at \(\alpha\) has rank two; the rank of
\(M|_\alpha\) is precisely two from the full \(E_5+\mathbb RT\)
restriction and the living scalar read. Thus division in
\(M\) holds by the rank-nullity equality
\[
 \ker(M\to M|_\alpha)=(C-\alpha)(M\cap C^{-1}M)
\]
(both sides have dimension three). The usual construction now
does give the local model column
\(G(C)\mathbf1-T/(1-\alpha)-f\). But its three equal-clock
values at raw4, raw15, living16 have to be
\((1,-2,1)G(\alpha)\) by the actual \(h,\sigma\) nulls.
The only invariant core axis is at 2, off this fibre, so no
core correction can erase the earlier raw4 value. The
inference that a local scalar model reduces to the specified
literal 15/16 inlet pair fails even after division is earned.

No row of \(A\), primitive or error product, true \(A d\),
strict adjacent tap, or actual \(D v_0\) is supplied by these
models. In particular matching the two necessary tail ratios,
the full clock preimage dimensions and a nonzero quadratic
candidate is not matching the true inlet moments or the
genuine rooted profiles. The countermodels rule out only the
indicated marker/rank implications, not an ERK12 exclusion.