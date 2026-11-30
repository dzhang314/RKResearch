# Neither arithmetic border can have a pure third stage at strict SDIRK7 width eight

An eight-stage strict SDIRK tableau of ordinary order at least seven with nonzero common diagonal cannot have a cubic-pure literal third stage over any characteristic-zero field. In the all-active remaining A/A chart, this is equivalently \(g_3\ne0\) and, under the balanced weighted-transpose order transfer, \(g_6\ne0\). This is a separate restriction, not an unconditional nine-stage lower bound.

## Literal setup

Use the [one-zero-tap result](../strict-sdirk7-eight-real-one-zero-tap/README.md) and its predecessors: all eight weights are nonzero, both near-edge taps live, and \(\kappa(u)\kappa(v)\ne0\). Here \(B=A/\gamma,\ x=B{\bf1},\ z=1/\gamma,\ g=2Bx-x^2,\ C=\mathrm{diag}(x)\), and \(\kappa(t)=1+2t-t^2\). On the physical head \(x=(1,1+u,1+2u,\ldots)\). The pure cubic space is \(F_3=\langle g,Cg\rangle\); consequently \(g_3=0\) makes row three pure through rooted size four. The [literal pure-row calculation](../strict-sdirk7-eight-real-hidden-head/README.md#1-two-literal-front-rows) then gives
\[
 h(u)=4u^3-12u^2+3u+2=0.
\]
This cubic is irreducible modulo 19 and hence over the rationals. No sign condition or choice of one real root is used.

Use the actual \(Q,P,T,L,M\) crossing equations with two A profiles. At the rear let \(K=H_{\rm A}(v;Y)\), \(G=(J-I)K\), and \(\ell\) be the affine function specified in the one-zero packet by \(\ell(1)=-G(1)\), \(\ell(1+v)=-G(1+v)/\kappa(v)\). That actual rear fourth-row proof did not require the front to be Z: using \(bR\propto D_b g\) and the actual cubic annihilator, it gives
\[
 \ell(z-x_5)g_5/g_8+G(z-x_5)=0
\]
and the literal normalized seed \(g_i/g_8=K(z-x_i)/K(1)\) at \(i=6,7,8\).

## Complete \(z\) projection and true quartic \(v\) fibers

Over \(\mathbb Q[u]/(h(u))\), the exact \(\mathrm{Res}_v(Q,P)\) has degree 78 and is, up to a nonzero constant, precisely
\[
 z^{24}f_2(z)f_1(z)^2 f_0(z)^3 f_{30}(z).
\]
For \(i=2,1,0\), \(f_i\) is the monic degree-four part of \(Q|_{v=i}\) after removing its respective \(z\)-powers \(0,1,2\). The code verifies polynomial division of the complete resultant by the displayed factors and produces the degree-30 quotient. It also checks \(P|_{v=i}=0\bmod f_i\). No factorization assumption about the degree-30 quotient is needed. The only discarded factor \(z=0\) is physically excluded.

On each quartic coefficient algebra reduce the two \(v\) equations exactly. They both have \(v-i\) as a common factor. At the selected prime, the modular gcd in every residue component is exactly \(v-i\); the leading coefficient of the reduced first equation is a unit at every component. To exclude any other finite \(v\), divide both exact equations using the proved common factor, and choose the deflated first equation as a monic equation after the leading-unit check. The two deflated equations have no geometric common root in the residue algebra (their modular gcd is 1). The same finite-free surjectivity argument as below excludes any characteristic-zero common root. Thus actual \(v=i\), not merely reduction to \(i\).

The \(v=0\) branch is impossible. At \(v=2,1\), the scalar \(Q=0\) identity forces \(x_5=x_8,x_7\) respectively: \(K\) is constant when \(v=2\) and linear monomial when \(v=1\), so \(G/K=Y-1\) or \(Y/2-1\) respectively and \(Q=0\) gives \(zM=(z-1)T\) or \((z-2)T\). The modular checks earn \(T\ne0\) and seven distinct labels in either case after omitting this one repeated site. In particular all three front stages are singleton labels.

Degree-six quadrature fixes their grouped cardinal masses uniquely. Write \(W_i=\mathcal I_z(\prod_{t\ne x_i}(X-t))\), taking the other six distinct labels. The weighted seed masses annihilate degrees zero through four, so their numerator after multiplication by the seven-site nodal derivative is affine. The three actual singleton head values are \(W_1,\ \kappa(u) W_2,\ 0\). Their necessary collinearity determinant
\[
 (x_3-x_2) W_1 - (x_3-x_1)\kappa(u) W_2
\]
is nonzero in every tested finite joint fiber for \(v=2,1\). This uses only singleton masses; no split of the repeated rear label is assumed.

## The degree-30 residual

In every modular joint fiber the actual \(T\ne0\), the eight clocks are distinct, and the rear normalization pivots are nonzero. Then the eight-site quadrature gives \(b_iD'(x_i)=W_i+\lambda\) for one scalar \(\lambda\), with \(W_i\) the uniform cardinal numerator through degree seven and \(D\) the eight-site nodal product. Exactly as in the one-zero packet, let \(p_R(X;\lambda)\) (degree at most two) interpolate \((W_i+\lambda)K(z-x_i)/K(1)\) at the three rear nodes. The actual weighted seed numerator is \(g_8p_R\); hence \(g_3=0\) gives the first **linear** relation in \(\lambda\):
\[
 p_R(x_3;\lambda)=0.
\]
The actual rear fourth read gives the second:
\[
 \ell(z-x_5)p_R(x_5;\lambda)+G(z-x_5)(W_5+\lambda)=0.
\]
Their augmented \(2\times2\) determinant is nonzero in every finite component. No leading-affine pivot in \(\lambda\) is ever divided, including at zero slopes.

## Exact lift and replay

For \(v=0\) use prime 43, at which \(h\) splits with roots \(20,34,35\); for \(v=1,2\) and the degree-30 branch use prime 149, with roots \(31,52,69\). The replay recomputes the full exact projections in the cubic coefficient field, checks complete residue factorizations and irreducibility of each component, preserves the exact \(z\) degree and chosen first \(v\) leading degree, and checks linear \(v\)-gcds. On the degree-30 branch the \(z\)-component degrees are \(4,5,21\), \(1,1,3,25\), and \(1,3,4,21\) at the respective \(u\) residues. All necessary nonzero guards and tested obstructions above are nonzero at every joint residue point.

For the lift, work over \(\mathbb Z_{(p)}[u]/(h)\) (make the cubic monic by its unit leading coefficient). The full-degree \(z\) factor and the first \(v\) equation are monic after unit scalings; the algebra on their roots is finite free over \(\mathbb Z_{(p)}\). The other \(v\) equation selects joint points. For any required guard or obstruction, clearing fixed rational denominators, it and the other equation generate the unit ideal modulo \(p\), since there is no joint geometric zero there. Thus multiplication by the list is surjective modulo \(p\), an appropriate full-size minor is a unit, and the ideal over the rational coefficient algebra is also the whole algebra. This covers every characteristic-zero root, without asking the putative tableau to have good reduction. For the quartic uniqueness proof use the exact deflated pair as described above. All actual denominators appearing in the finite gate are included among the nonzero guards.

Run `python3 -B check-clean-third.py` with Python 3 and SymPy, keeping the adjacent predecessor sources. The scalar affine-determinant lemma is also checked in stock Lean. This packet does not claim an assembled kernel HasOrder theorem.

