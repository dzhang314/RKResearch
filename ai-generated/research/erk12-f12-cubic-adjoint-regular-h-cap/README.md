# A guarded F12 old-bank obstruction for a symmetric Jacobi cubic adjoint

This result excludes the **regular high clock and nonzero pulled functional** in one degree-four first-adjoint chart. It is not a lower bound for unrestricted nineteen-stage ERK. The zero pulled functional (the double-pull case), nonsymmetric complementary pairs, changed source profiles, and the singular high clock are not excluded.

## Original source and moment hypotheses

Write \(T=1-X\), \(I(P)=\int_0^1P\), and \(J P(c)=\int_0^c P\). Let \(J_5\) be the monic degree-five Jacobi polynomial for \(XT\), and let
\[
 P_2=X^2-X+p,\quad 66p^2-18p+1=0,\qquad
 Q_3=(X-\tfrac12)(X^2-X+\tfrac3{11}-p).
\]
Then \(P_2Q_3=J_5\). Consider a strict F12 attachment with six distinct old evaluated clocks \(0,\rho,u,x,y,h\) in that chronological order (\(\rho\ne0\)), and put
\[
 K_5=X(X-\rho)(X-u)(X-x)(X-y)=XR_4,\quad
 K_6=(X-h)K_5,\quad
 H=J K_5-K_6/6.
\]
\(H/K_5(h)\) is the high primitive of the original \(h\)-cardinal, reduced on the actual six old clocks. The hypotheses are the first two original \(TQ_3\)-marked bush payments \(I(TQ_3 X^jK_6)=0\) for \(j=0,1\), and the first three original marked payments of *both* low primitive corrections and this high correction. The latter are \(\int_0^1 TQ_3 X^j L=0,\ j=0,1,2\), for each such actual polynomial \(L\) of degree at most five and constant term zero. For an actual adjoint \(\eta_i=\chi\lambda_iT(c_i)Q_3(c_i)\), with \(\chi\ne0\) and seven raw cardinals, these tests of a cardinal actuator equal those moments by exact interpolation of \(X^jTQ_3\) of degree at most six; the old \(K_6\) bush tests through \(j=1\) have degrees at most eleven. This packet does not assume that the high payments follow across other stage charts.

Use the original normalized low derivative source \(P(Y)\) of a primitive correction \(L\). It has degree at most five, vanishes at \(0,1,s=u/\rho\), meets the actual three primitive targets \(\rho J P(c/\rho)=L(c)\) at \(c=\rho,u,x\), and satisfies the original variable-opening contact
\(\Lambda_\theta(P)=P(f)-\omega P(b)=0\), with
\[
 f=\frac{12\theta^2-45\theta+40}{15(\theta-2)^2},\qquad
 b=2/\theta,\qquad \omega=(\theta f)^3(3(\theta f)^2-15\theta f+20)/16.
\]
Here \(\theta\ne0,2\), and two independent low derivatives are required, as for a genuine independent \(x,y\) donor frame. Their common actual source map \(L\mapsto P\) is unique: a difference of primitives has double roots at \(0,1,s\) and the additional root \(x/\rho\), which exceeds degree six. These are literal chronological targets, not model evaluations substituted for the earlier rows.

## Determinant and regular obstruction

The three marked functionals on \(L=XF\), \(F\in\mathbb R[X]_{\le4}\), have rank two. Indeed a relation is a polynomial \(S\) of degree at most two with \(Q_3S\) orthogonal to \(\mathbb R[X]_{\le4}\) under the positive weight \(XT\). Such polynomials of degree at most five form precisely the line spanned by \(J_5\); thus all relations are multiples of \(P_2\). The three-dimensional joint kernel is exactly \(XP_2\mathbb R[X]_{\le2}\), by the same orthogonality and degree accounting. (If a monic cubic does not divide \(J_5\), this argument instead gives rank three.)

In particular \(H\bmod P_2=0\). With monic quartic \(R_4\), the two bush conditions and these two remainder coefficients are four linear equations in the four non-leading coefficients. In row order bush 0, bush 1, constant remainder, linear remainder, and column order \(1,X,X^2,X^3\), the determinant is
\[
 \frac{(66p-4)P_2(h)}{2212987392000}.
\]
The scalar \(66p-4\) cannot vanish. At a regular high clock \(P_2(h)\ne0\), the unique actual quartic is
\(R_4=P_2(X)(X^2-2X/3+p/3)\).
Thus \(K_5\) itself belongs to the three-space of eligible lower corrections. Its three old primitive targets vanish, so its unique derivative source is zero. The image of the old source map has dimension at most two. If \(\Lambda_\theta\) is nonzero **on that very image**, its kernel there has dimension at most one, contradicting two independent literal low sources. This is the claimed exclusion. It intentionally does not discard \(\Lambda_\theta=0\) on the image.

## Exact singular reduction, not an exclusion

At \(P_2(h)=0\) let \(P_2=(X-h)(X-(1-h))\). The compatibility matrix has rank three, audited by the minor in rows \(0,2,3\) and columns \(0,1,2\), with numerator \(-33h^3+54h^2-24h+2\) coprime to \(66h^4-132h^3+84h^2-18h+1\). The full affine family is \(R_4=R_0+tR_1\), where
\[
\begin{aligned}
 R_0&=X^4-\tfrac23X^2(2h^2-4h+3)+X(1-h)
             -(132h^3-246h^2+114h+1)/198,\\
 R_1&=X^3+\tfrac45X^2(h-2)-\tfrac35X(h-1)(h+1)-2h(h-1)^2/5 .
\end{aligned}
\]
Both vanish at \(1-h\). The actual \(h\)-cardinal guard is \(R_4(h)=h(2h-1)^2(5+3t)/15\ne0\). None of \(h=0,1/2,1\) occurs on the four distinct real singular fibres. This does not assign the \(1-h\) contact to a particular early position.

## Replay

With Python 3 and SymPy:
```sh
set -o pipefail
sha256sum -c MANIFEST.sha256
python3 -B replay.py | cmp - replay.log
```
