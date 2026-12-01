# A single raw helper does not suffice with distinct proper weighted clocks

In the specified seven-old-row, one-helper fold, no **real DIRK of
ordinary order fourteen and width 20** has all its proper new weighted
clocks distinct. Both new endpoints may be repeated, with arbitrary
relative placement and live signed weights. No true \(D_0=0\),
\(D_1\) localization, \(D_2\) tie or live endpoint pooling is assumed.
The result does not cover a repeated **proper** clock, a second
zero-weight new row, a different old decoder, or clocks outside
\([0,1]\). It is not an unrestricted lower bound.

## Literal fold and original test budget

Use the [seven old rows and their degree-four decoder](../dirk14-seven-old-two-proper-repeats-p4/README.md).
Only the two old copy endpoints may have old output mass. There
are thirteen new rows: a leading zero-weight helper at \(c=1/5\)
with raw row zero, then twelve individually live rows in \(0\le c\le1\).
The new blocks are the lower triangular \(N\) and \(JD-NED\)
on the old columns, with \(ED\) the evaluated old decoder and
\(JD\) its primitive from the forward origin. Every live new row
restores the three actual size-six input modes by \(NS_j=JS_j\),
where
\[
 S_j(c)=c(c-1)\left(c^j-\frac{6}{(j+2)(j+3)}\right),
 \qquad j=1,2,3.
\]
The raw helper donor is used without dividing by its weight.

For an original tree \(\tau\), let \(z_\tau=\Phi_{\tau,L}-ED(\Phi_{\tau,O})\)
and \(Z_m=\operatorname{span}\{z_\tau:|\tau|\le m\}\).
The replay computes 85 actual low inputs on the old rows
and zero raw helper. The old decoder is pure through size
five, size-six discrepancies lie in the three restores, and
old endpoint profiles are pure through size seven. By the
block formula, all new profiles through size six are pure,
and restoring the three modes makes all live new profiles
pure through size seven. The exact rank-six coefficient check
then gives \(Z_7=\operatorname{ev}(BP_4)+\mathbb R e_{\rm helper}\),
where \(X=1-c,\ U=2X-1,\ B(U)=U^2-1\). This check is independent
of later clocks. The helper entry in evaluated polynomials can
thus be overridden. For \(m\ge7\), original bushes from size eight
through \(m\) extend this to \(\operatorname{ev}(BP_{m-3})\subset Z_m\):
their residuals have the endpoint factor and successive pure
leading terms, as the old decoder is degree four.

Put \(\omega=w_{\rm new}\) and
\(D_j=N^\top(\omega X^j)-\omega X^{j+1}/(j+1)\) with \(X^0=1\).
The true physical adjoint is \((-(ED)^\top D_j,D_j)\) for \(j\le6\).
On every degree-four old coordinate, scalar quadrature and
integration by parts turn \(X^j JD\) into \(X^{j+1}ED/(j+1)\).
This includes the actual two old endpoint rows, which are
zero and full-integral rows. In particular actual order
fourteen gives scalar precision through degree 13 and
\(D_j\perp Z_{13-j}\) for \(0\le j\le6\): compare an original
parent with input \(\tau\) and at most \(j\) leaves to the
actual trees with up to \(j+1\) leaves attached to \(\tau\)'s
root, expanding \(X=1-c\). All sizes are at most \(|\tau|+j+1\),
and integration by parts on the exact monomial target of
\(\tau\) gives equality of the two elementary values.

If \(v\perp Z_m\), \(m\ge8\), then
\[
        N^\top(p(U)v)\perp Z_7\quad(p\in P_{m-8}),
        \qquad N^\top v\perp Z_{m-1}.
\]
The original parent with \(j\) additional leaves has residual
\(c^j Nz_\tau\) plus a decoded polynomial of degree at most
\(5+j\) vanishing at both endpoints. This is in the paid
\(BP_{m-3}\) for \(j\le m-8\). The true input size budget is
\(7+j+1\le m\); for the unpadded action allow \(|\tau|\le m-1\).
Paid sources have zero helper entry by its actual unit.

## Signed cofactor and missing-contact proof

Let \(n\) count the distinct proper labels (in the \(U\)
coordinate) and \(\Omega=B\prod_y(U-y)\). The scalar rule is
on these \(n\) sites and the two endpoints, pooled over all
physical copies. Its weights are \(\kappa(y)/\Omega'(y)\)
with \(\kappa(y)=I((\Omega(T)-\Omega(y))/(T-y))\) and
\(I=\frac12\int_{-1}^1\). Degree \(n+1\le13\) reads every
cardinal. Proper weights are individually live and so
\(\kappa(y)\ne0\) there; no endpoint mass is a divisor.

Let \(a,b\) be the first two proper physical labels, in either
numeric order. For \(q\in B(U)(U-a)(U-b)P_2\) with helper zero,
the first two proper outputs of \(Nq\) vanish by chronology:
also all old-endpoint inputs in this raw vector are zero.
The seven true \(D_j\) placements, scalar precision and
integration by parts give
\[
 \sum_i \omega_i M(U_i)(Nq)_i=I(MJq)
 \quad (M\in P_6),\qquad Jq(U)=\tfrac12\int_U^1q(T)\,dT.
\]
Both polynomial integrands have degree at most 13.

For \(v\perp Z_m\), its proper entries are zero if \(n\le m-2\)
by Vandermonde on \(BP_{m-3}\). Otherwise they uniquely have
form \(R(y)/\Omega'(y)\), \(\deg R\le n-m+1\), by top
cardinal cancellation and rank. For \(n\ge9,m\ge8,R\ne0\),
seek \(p\in P_{m-8}, M\in P_6\) with
\(\kappa(y)M(y)=p(y)R(y)\) at the \(n-2\) proper labels
outside \(a,b\). Suppose additional homogeneous endpoint
conditions ensure the weighted \(M\) action equals an
already-paid action on all \(Nq\). Then no nontrivial match
exists. Indeed \(p\ne0\) for a nontrivial match because
\(n-2\ge7\), and \(M\ne0\) because \(\deg(pR)\le n-7<n-2\).
The paid action makes \(I(MJq)=0\). Subtract the top
Lagrange sum of \(pR Jq\) on \(\Omega\); it is zero by
\(\deg(pR Jq)\le n<n+1\). All terms cancel except
the coefficients of \(I(q),Jq(a),Jq(b)\); at \(U=1\),
\(Jq(1)=0\). These three functionals are independent:
their differences are the three interval integrals cut by
\(a,b\) in \([-1,1]\). The fixed factor \(B(U)(U-a)(U-b)\)
has strict sign on each open interval. A nonzero quadratic
cannot have an interior root in all three intervals.
Thus \(\kappa M=pR\) holds also at \(-1,a,b\).
With \(Q_{n+1}=\Omega/(U-1)\), the degree-13 precision gives
\[
     I((1-U)M^2)
           =-\sum_{Q_{n+1}(y)=0}
                  \frac{(pRM)(y)}{Q_{n+1}'(y)}
           =0 ,
\]
since \(\deg(pRM)\le n-1<n\).
This contradicts strict positivity for \(M\ne0\), regardless
of every quadrature sign.

## Actual last column and all endpoint placements

The nonzero nonnegative square of the proper hull times \(1-U^2\)
shows \(n\ge6\) (if \(n<6\), degree at most 12 and all scalar
values zero). The first three true defects vanish on all proper
sites. For \(n\le9\) this is immediate from Vandermonde. For
\(n\ge10\) apply the cofactor proof to each \(D_j,j=0,1,2\)
not already zero by rank. There are \(m=13-j\) coefficients
in \(p,M\) and at most \(n-2+(12-n)=10\) equations; each
singleton endpoint contributes a match to its **actual**
ratio \(pD_{j,i}/\omega_i\). If both endpoint rows occur at
one label, instead impose \(p=M=0\) there (two equations).
Every match then gives the paid \(pD_j\) action. As \(m>10\),
a nonzero match exists, contradicting any nonzero proper cofactor.

Let \(i_y\) be the last physical proper row, with reverse
clock \(0<Y<1\). Its three vanishing defects require the actual
weighted taps, normalized by \(\omega_{i_y}\), to integrate
\(1,T,T^2\) from \(0\) to \(Y\) at \(Y\) and the later
receivers. At least one later \(X=0\) and one later \(X=1\)
are required. For available \(\{Y,0\}\) and \(\{Y,1\}\) the
respective vanishing tests \(T(T-Y)\), \((T-Y)(T-1)\) have
nonzero integrals \(-Y^3/6\), \(Y^2(3-Y)/6\).
These also cover a sole \(Y\) receiver. Thus \(n=11,12\)
are impossible. Testing \(T(T-Y)/(1-Y)\) gives the nonzero
total actual \(X=1\) weighted tap into \(i_y\),
\[
                 \tau_1=-\omega_{i_y}Y^3/[6(1-Y)].
\]

Take \(v=D_2-D_1\perp Z_{11}\) and \(G=N^\top v\perp Z_{10}\).
After \(i_y\), \(v_i=\omega_i/6\) at \(X=1\) and zero at
\(X=0\) because every later \(X^2-X\) multiplier vanishes.
Hence \(G_{i_y}=\tau_1/6\ne0\). For \(n\le8\), Vandermonde
on \(BP_7\) already forces zero there.

For \(n=9,10\), there are respectively three or two endpoint
rows. There is at most one before \(i_y\) (call it \(e\) if
present). Put \(W_1\) equal to the actual weights on new
\(X=1\) and zero elsewhere. The actual endpoint values give
\(v=W_1/6+\beta e_e\), with absent error if no early \(e\).
Put \(V=G-D_1/6\in Z_{10}^\perp\). Its proper cofactor is
nonzero by \(V_{i_y}=\tau_1/6\), and at endpoints
\(V=W_1/12+\delta e_e\) by
\(V=N^\top(v-\omega X/6)+\omega X^2/12\): except possibly at
\(e\), neither the early row nor any proper receiver can
enter an endpoint column.

* If \(\beta\ne0\), subtract the already-paid action of
  \(\alpha v\) from the \(pV\) action with
  \(\alpha=\delta p(U_e)/\beta\). This makes the endpoint
  entries a pure \(W_1\) ratio \(p(1)/12-\alpha/6\),
  so set \(M(-1)=0,\ M(1)=p(1)/12-\alpha/6\).
  The seven proper equations for \(n=9\) plus these two
  endpoint equations are fewer than the ten coefficients.
* If \(\beta=0\), \(v=W_1/6\) shows that the **weighted**
  \(X=1\) action is zero on every \(Nq\). Impose \(M(-1)=0\),
  plus \(p(U_e)=0\) if \(\delta\ne0\), and leave \(M(1)\)
  unconstrained. This suppresses the complete endpoint
  action of \(pV\). In \(n=9\), at most nine equations
  result. In \(n=10\) there is no early endpoint or \(\delta\),
  so eight proper and one endpoint equation also give nine.

All these nontrivial homogeneous matches contradict the signed
contact proof, including cases where an endpoint pool cancels.
This completes the stated physical repeat-free exhaustion.

## Replay

    python3 -B replay.py                 # SymPy
    sha256sum -c SHA256SUMS

The only executable predecessor is the linked seven-old source.
The replay checks the exact old rank, the degree budgets, and
the endpoint formulas; the arbitrary real matching proof is above.
