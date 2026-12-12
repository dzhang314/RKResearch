# The third proper-clock condition is a perfect square

## Statement

In the divided reverse scalar/marked bank of the double-quotient argument, let \(a,b,c\) be the first three distinct nonzero scalar-weighted reflected clocks. Suppose the genuine first marked read is paid; the escaped degree-two marked read is not needed. The actual third-clock necessary relation is
\[
                 (-b^2+4ab-a^2)c=ab(a+b). \tag{1}
\]
It holds for any affine-root location admitted by the divided bank. As a consequence the surviving late Radau chart cannot have terminal original clock zero. This does not exclude a private inactive terminal clock, or any terminal proper label without a separate role check.

## 1. Scales and actual pooled tap sums

The synthetic zero row of the double quotient has scalar one and divided head zero. The physical no-independent-prefix theorem implies every other observation at reflected zero prior to the third proper weighted label has divided head zero, even for a nonzero affine root. At each prior weighted proper label the nonzero physical scalar/head observations are proportional to the first there, and there is no prior head-only observation. Thus the marked values on any previous proper label are exactly a fixed ratio times the actual scalar entries. This is why the scalar tap sums in the first three weighted rows may be used in the marked read. It is not division by a numerically pooled ordinary weight.

Normalize \(Y\mapsto Y/a,\ N\mapsto N/a,\ d\mapsto d/a^3\), keeping the scalar column \(v'\) fixed. These are allowed because the first proper \(a\ne0\); \(T(y^2)=1,\ T(y^3)=3/2\) in the normalized scalar error, and \(\deg T(y^4)\le1\). Write \(t=b/a,\ z=c/a,\ g\) for the third-row ratio \(d_i/v'_i\) after scaling. Both normalized labels differ from zero and one and from each other. The characteristic-zero second-row guards and values of the third-clock gate are
\[
 D=2t-1\ne0,\quad E=2-t\ne0,\quad G=-t^2+4t-1,\quad H=t(t+1),
 \qquad g_1=1/6,\quad g_t=t^3E/(6D),\quad
 U_0(y)=\frac12+(y-1)\frac{G}{2DE}.
\]
Here \(2t=1\) violates the scalar read on the actual prefix hull \(y(y-1)(y-t)\) at the second row. The case \(t=2\) forces its head ratio to zero; the first marked read then kills its first proper tap, forcing incompatible linear and quadratic scalar diagonals. Thus these are true real guards, not assumptions on a residue field.

Write \(q=g/E\). The third normalized scalar hull condition is \(\ell q=J_0\), where
\[
 \ell=(-4t^2+13t-4)z-H,\qquad
 J_0=z^3R/6,\qquad R=3z^2-5(1+t)z+10t .
\]
We use the same quadratic \(F(q)\) from the prior gate: it is \(D\) times the marked residual on the actual normalized scalar tap sums. It has no denominators \(D,E\), only unit differences of the distinct nonzero node labels and fixed small integers. Its homogeneous resultant is
\[
 \mathcal R=F_0\ell^2+F_1J_0\ell+F_2J_0^2,\qquad F(q)=F_0+F_1q+F_2q^2 .
\]
Both (3) and (4) of the prior gate were actual row conditions, so \(\mathcal R=0\) even when \(\ell=0\). No reduction or integrality of the auxiliary actual \(q\) is needed.

## 2. The square identity

The interpolant of known head/scalar ratios at \(0,1,t\) is
\[
 G_2(y)=\frac{y(H-Ky)}{6D},\qquad K=t^2-t+1 .
\]
Set \(P_3(y)=y(y-1)(y-t)\). At the third row its actual causal head input is \(v'(G_2(Y)+\alpha P_3(Y))\), where \(\alpha=(g-G_2(z))/P_3(z)\), since the ratios agree on every actual earlier occurrence of these labels and at the current row. Applying the scalar read to this cubic interpolant, the marked residual before multiplication by \(D\) is therefore
\[
 JG_2(z)+g\left(-\frac K{6D}-U_0(z)\right)
          +\alpha\bigl(JP_3(z)-Dg/2\bigr). \tag{2}
\]
This expression equals the definition using the three tap sums, since both evaluate the same actual scalar interpolant. The factor \(P_3(z)\ne0\) by the distinct nonzero label guards.

The following substitutions temporarily take place in the rational function field in \(t,z\), not as divisions at actual roles. Put \(\mu=1+t,\ \Theta=DE,\ A_0=\Theta+2G\) so \(\ell=A_0 z-H\), and substitute \(g=EJ_0/\ell\). A multiplication gives
\[
 \Theta z^2R-(H-Kz)\ell
  =(z-1)(z-t)\mathcal A,\qquad
 \mathcal A=3\Theta z^2-2\Theta\mu z+t\mu^2.
\]
Consequently \(\alpha=\mathcal A/(6D\ell)\). Writing \(S=3z^2-4\mu z+6t\) gives \(JP_3(z)=z^2S/12\). Also
\[
 -K E-3DE-3(z-1)G=t^3+1-3Gz .
\]
Substitute into (2) and clear \(72D\ell^2/z^2\); the resulting polynomial is
\[
 \mathcal P=2(3H-2Kz)\ell^2+
  2zR(t^3+1-3Gz)\ell+
  \mathcal A\bigl(S\ell-\Theta zR\bigr).
\]
It has degree at most five in \(z\). Direct evaluation gives \(\mathcal P(0)=\mathcal P(1)=\mathcal P(t)=0\). At \(1,t\) this can also be checked by \(g(1)=1/6,\ g(t)=g_t\), \(JP_3(z)-Dg/2=0\) at these two labels and the exact second-row interpolation identity for \(U_0\) in the other terms of (2). The remaining quadratic factor is fixed by three coefficients:
\[
 [z^5]\mathcal P=-36G^2,\qquad
 [z^4]\mathcal P=36\mu G^2+72HG,\qquad
 [z]\mathcal P=-36tH^2 .
\]
These follow by collecting the three displayed products, using \(A_0=\Theta+2G,\ \Theta=2G-3t,\ K=3t-G,\ t^3+1=\mu K\). Hence
\[
              \mathcal P=-36 z(z-1)(z-t)(Gz-H)^2.
\]
The original resultant is \(\mathcal R=z^2\mathcal P/72\): (2) is \(F(q)/D\) and substituting \(q=J_0/\ell\) multiplies it by \(D\ell^2\) to obtain \(\mathcal R\). Thus the exact rational identity is
\[
              \mathcal R=-\tfrac12 z^3(z-1)(z-t)(Gz-H)^2 . \tag{3}
\]
Its derivation as a rational-function identity extends to all genuine roles even if their actual \(\ell=0\): the cleared expression for \(\mathcal R\) and the right side no longer divide by \(\ell\), and their only original node denominators are rooted in distinctly nonzero \(1,t,z\). With these guards, \(\mathcal R=0\) forces \(Gz=H\). Restoring the scaling gives (1). Nothing here divides by \(G\).

## 3. Excluding original terminal clock zero

In any remaining late Radau tail, \(c_N=(2+\tau)/3\) where \(\tau=c_r\) is the actual final proper ordinary-bearing debut. If \(c_N=0\), necessarily \(\tau=-2\). The actual hull is \(W_\theta=J_7+\theta J_6\), whose seven simple proper roots interlace the six proper roots of \(J_6\) in \((0,1)\). The root \(-2\) is in the initial outer interval. Since \(J_7/J_6\) strictly increases there, its value at \(-2\) is strictly below its value \(-8/7\) at zero. Thus \(\theta>8/7\). The other six roots are positive by interlacing and the largest is below one because \(\theta>-1\). Hence all six other original proper labels lie in \((0,1)\); there is exactly the one external root, not a premise of uniform interior nodes.

After the genuine double quotient the first real retained earlier representative is still \(r\), with nonzero ordinary pool, so its reflected proper label is \(a=1-\tau=3\). The only potentially scalar-live original-zero group has the literal first representative, last in reverse, so the next two proper weighted reflected labels \(b,c\) are from the other six original proper clocks and belong to \((0,1)\). Therefore \(0<t,z<1/3\). Here \(H=t(t+1)>0\). If \(G\le0\) the equality \(Gz=H\) is impossible. Otherwise
\[
 H-2G=(3t-1)(t-2)>0,
\]
so \(z=H/G>2\), again impossible. This closes the original-zero terminal case for both ordinary-mark branches without using a residue valuation at \(\tau=-2\).

## Direct immutable pins (relative to ai-generated/research)

packet<TAB>manifest_sha256
dirk14-width-twenty-low-nineteen-ranktwo-terminal-one-lobatto-third-weighted-complete	102b8548643fbd9bdf20d8f2bfb29c28be78e9f6a5b4fb08b983274595302c43
dirk14-width-twenty-low-nineteen-ranktwo-late-zero-weight-radau-normalization	373341f97b92cfb429c67480669b6e5929d76fc33df5501657ccb7ec25b60a7b
dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-parametric-chronology	4e4385ad36a17f8b4ba37f692a160ae14456eeffa9e578bfa9bd5ef5c2f30a45

No new arithmetic or Lean run is needed. The unrestricted real DIRK14 interval remains 20–21.
