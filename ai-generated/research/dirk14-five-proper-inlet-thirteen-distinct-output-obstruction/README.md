# No disjoint six-live-row completion of the five-proper inlet

**Theorem.** Fix the fourteen physical rows of the [seven-measured, through-tenth-profile inlet](../dirk14-degree-nine-five-proper-full-original-profile-inlet/README.md). Suppose the old output weights vanish outside its seven measured rows. Append six real DIRK stages, each with nonzero output weight, whose six abscissae are pairwise distinct and different from the seven old measured abscissae. No such twenty-stage tableau has order fourteen.

The weights on the seven measured old rows need not have prescribed signs, or even all be nonzero. No condition on the diagonal, final abscissa, low stage order of the new rows, decoder, or reverse tableau is assumed. Where the proof calls an abscissa “nonterminal,” it means a stage other than the last stage; the fact that the terminal abscissa must equal \(1\) is proved. The theorem does not cover a zero-weight new helper, a shared support abscissa, nonzero weights on other old rows, or a different inlet. It is not a twenty-stage impossibility theorem.

## Step 1. Reduce the native adjoint identities to thirteen distinct abscissae

For a tree of size \(n\le7\) write \(\mathbf f\) for its stage profile minus its exact scalar profile, a constant multiple of \(\mathbf c^{\odot(n-1)}\). It is zero at the seven measured old rows. Order fourteen gives \(\mathbf b^\top C^j\mathbf f=0\) for \(0\le j\le14-n\): add leaves at the root to both terms. All seven old rough weights are zero. The first six powers are a Vandermonde system on the new coordinates with six nonzero weights. Consequently \(\mathbf f\) vanishes at every new coordinate. This is a *consequence*, not an assumption about the new tableau.

Seven vectors \(C^j\mathbf f\), with \(n\le7\) and \(n+j\le9\), form a basis of the subspace supported on the seven old rough coordinates. The replay computes their actual physical \(7\times7\) determinant in \((2.92,2.93)10^{-23}\) from original rooted trees in the pinned bank. By the preceding paragraph they have no new components. Thus every vector supported on those seven old rough coordinates is a linear combination of genuine stage profiles through size nine.

Write \(X=I-C\), and for \(j=0,1,2\) consider the actual rows
\[
  \mathbf d_j^\top=\mathbf b^\top X^j A-\mathbf b^\top X^{j+1}/(j+1).
\]
They kill all profiles of size at most \(13-j\). Indeed the two terms are linear combinations of original elementary weights through order fourteen, and their exact values agree by
\(\int_0^1(1-x)^j I p(x)\,dx=\int_0^1(1-x)^{j+1}p(x)\,dx/(j+1)\).
Therefore the rows have zero coefficients on all seven old rough coordinates. On the thirteen potential output coordinates they kill the scalar powers through \(12-j\).

Let \(H\) be the monic hull of the thirteen distinct physical \(c\)-abscissae. Cardinal interpolation now gives \(\mathbf d_0=0\) and \((d_1)_i=\lambda/H'(c_i)\). If \(\lambda\ne0\), apply this covector to the vectors \(C^k\boldsymbol\Phi_t(A)\) for \(t\) of size \(n\le12\) and \(k\le12-n\). Leading coefficients of the cardinal interpolants imply that \(\boldsymbol\Phi_t(A)\) on all thirteen sites is a polynomial of degree at most \(n-1\): the highest coefficient vanishes first, then the next one, and so on. Hence any eighth defect is a polynomial \(U\) of degree at most seven there. It vanishes at the physical origin. Its moments through degree six vanish by ordinary order, and the thirteen-node rule integrates all the polynomials involved exactly. Writing \(U=xg\), with \(\deg g\le6\), yields \(\int_0^1xg^2=0\), so \(U=0\). This contradicts the inlet's actual nonzero eighth defects. Thus \(\mathbf d_1=0\).

On the final physical column the two vanishing rows give \(a_{20,20}=1-c_{20}\) and \((1-c_{20})a_{20,20}=(1-c_{20})^2/2\), using \(b_{20}\ne0\) and lower triangularity. Thus \(c_{20}=1\) and \(a_{20,20}=0\). The annihilation of \(P_{10}\) and this final zero force
\[
       (d_2)_i=\alpha(1-c_i)/H'(c_i).
\]
Here \(\alpha\ne0\): the nineteenth column of \(\mathbf d_1=0\) gives \(a_{19,19}=(1-c_{19})/2\), and \((d_2)_{19}=b_{19}(1-c_{19})^3/6\ne0\).

Deleting only \(c_{20}=1\) leaves the full barycentric covector on the other twelve sites, up to a nonzero constant. The same leading-coefficient argument applied to \(\mathbf d_2\) shows every true input of size \(n\le11\) is a polynomial of degree \(\le n-1\) on these twelve sites. Let \(p_t\) denote that polynomial for a tree \(t\). For its defect the ordinary moments with \((1-x)^j\), \(1\le j\le14-n\), vanish under true integration: the endpoint is killed, and the remaining scalar integrand has degree at most thirteen. It follows by Fubini that, for \(n\le9\),
\[
 p_{[t]}-Ip_t\ \in\
 V_{10}=\{q\in P_9:q(0)=0,\ \int_0^1(1-x)^j q(x)\,dx=0,\ 1\le j\le4\}.
\]
The assertion extends to mixed linear combinations through size nine; the elementary scalar profiles cancel under extension. Evaluation at the six nonzero measured old sites is injective on \(V_{10}\), as certified by the inlet's five-row minor.

## Step 2. Two input vectors require incompatible diagonals at the first new stage

Let \(B=x\prod_{i=0}^5(x-z_i)\) be the monic seven-measured-site hull, where \(z_0=s\). In the [affine moment geometry](../dirk14-degree-nine-five-proper-affine-moment-geometry/README.md), set \(Y=1-x\) and \(\omega=a+bY\). Its only zero is \(z_5\), an already used old abscissa. Both \(B(\mathbf c)\) and \((B\omega)(\mathbf c)\) come from scalar corollas through size nine. Subtract the linear combinations of the seven old rough-coordinate vectors that agree with their rough-coordinate entries. This gives two genuine inputs of grade at most nine whose values are zero on *all fourteen* old stages and whose values on the six new stages are still \(B(c)\) and \(B(c)\omega(c)\). In particular on the twelve nonterminal measured sites their polynomial models are exactly \(B,B\omega\).

Their unary outputs vanish on the seven measured old sites by triangularity. The respective models on the twelve nonterminal sites must be
\[
          B\omega/(1-b),\qquad B\omega^2/(1-2b).
\]
Indeed these vanish at the old sites and differ from the exact integrals of \(B,B\omega\) by members of \(V_{10}\). Here is a derivation of the latter fact. Write \(P=B/(x-z_5)\); then \(B=-P\omega/b\). The six defining moments of the inlet say \(\int_0^1 P(\omega Q'-Q)=0\) for \(Q=Y^2,\ldots,Y^7\), where the derivative is in \(Y\). For \(m=0,1\), substitute \(Q=Y^k\omega^{m+1}/(1-(m+1)b)\) for \(2\le k\le5\). Expanding, then applying Fubini and \(B=-P\omega/b\), proves that \(I(B\omega^m)-B\omega^{m+1}/(1-(m+1)b)\) has the four required zero moments. The degree and zero at the origin are immediate. Uniqueness follows by injectivity on \(V_{10}\) at the old sites.

At physical stage fifteen both inputs are zero at every earlier stage. Since \(B(c_{15})\ne0\), the two genuine unary extensions respectively require
\[
 a_{15,15}=\frac{\omega(c_{15})}{1-b},\qquad
 a_{15,15}\omega(c_{15})=\frac{\omega(c_{15})^2}{1-2b}.
\]
The physical \(b\) in these denominators is the scalar moment parameter, approximately \(0.39927\), not an output weight. It is nonzero and \(1-b,1-2b\ne0\). Hence the equations force \(\omega(c_{15})=0\), contradicting the disjointness from \(z_5\).

## Replay

Run python replay.py under python-flint and SymPy. It pins and reruns the original profile inlet and geometry, reconstructs seven original clock-padded trees and their invertible minor, cancels the two scalar inputs on the *actual* old rough rows, and checks the intervals and explicit moment formulas. The arbitrary-completion exclusion is the preceding exact argument, not a numerical survey. No Lean certification is claimed.
