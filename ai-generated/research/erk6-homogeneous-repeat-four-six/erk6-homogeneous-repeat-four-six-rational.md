# The regular stage-four to stage-six repeat has no rational terminal pair

For a six-stage explicit tableau of formal scalar time-dependent homogeneous order at least six with five distinct clocks \((0,a,b,x,z,x)\), the regular nonzero-tap chart has **no rational pair \((x,z)\)**, even with coefficients in an extension of \(\mathbb Q\). The same proof excludes an admissible \((x,z)\) in \(\mathbb Q_7^2\). It is not an exclusion over \(\mathbb R\). The existing primitive bridge \(B\) and minimized centered norm \(N\) suffice to localize every candidate; only the previously established one-omission identity is added at the remaining residue. There is no resultant or root enumeration.

## Exhaust the projective residue classes

An admissible pair satisfies \(B=N=0\) before reduction. Bihomogenize and choose integral primitive homogeneous coordinates separately for \(x,z\) in \(\mathbb P^1(\mathbb Q_7)\). In the \(\infty\) chart use the inverses \(1/x\) or \(1/z\). The test uses only necessary polynomial equations: it does **not** assume unit clock differences, determinant, pair pivot or singleton masses, or that the tableau itself is integral. In particular it does not restrict either early clock to be different from \(1\).

Direct evaluation on \(\mathbb P^1(\mathbb F_7)^2\) gives exactly the nine centers in the table and the additional residue \((\infty,4)\). At the latter, use coordinates \((1/x,z)\) in \((7\mathbb Z_7,4+7\mathbb Z_7)\); exactly seven pairs survive modulo \(7^2\), and none has a lift modulo \(7^3\). The table gives the common directions of the two *lowest total degree* homogeneous parts after shifting to the exact listed center in its affine chart. Every center is an exact zero of both polynomials.

| Exact center | Reduced pair | Only common direction, if any | Common directions after blowup |
|---|---|---|---|
| \((0,5/6)\) | \((0,2)\) | none | |
| \((0,2/3)\) | \((0,3)\) | slope \(1/3\bmod7\) | none |
| \((0,3/4)\) | \((0,6)\) | slope \(-1/4\bmod7\) | none |
| \((1,0)\) | \((1,0)\) | none | |
| \((1,1)\) | \((1,1)\) | slope \(-1\bmod7\) | none |
| \((1,\infty)\) | \((1,\infty)\) | vertical | none |
| \((1/2,1)\) | \((4,1)\) | slope \(2\bmod7\) | see below |
| \((\infty,2/3)\) | \((\infty,3)\) | none | |
| \((\infty,\infty)\) | \((\infty,\infty)\) | none | |

Indeed, if the deviations \(u,v\in7\mathbb Z_7\) are not both zero, divide them by \(7^{\min(v_7(u),v_7(v))}\). The direction of the nonzero result modulo seven must kill both leading forms. For a finite common slope \(t\), use \(v=u(t+w)\) and divide each polynomial by \(u\) to the power of its original order. Here \(u\ne0\) and \(w\in7\mathbb Z_7\). For the vertical common direction interchange \(u,v\) and take \(t=0\). In the four nonexceptional blowups the new origin is still an exact common zero and the new leading forms have no common direction, so no nontrivial lift covers that residue. Each remaining exact center is forbidden: an infinite clock, a collision with \(0\), or \(x=1\) or \(z=1\).

## The unique remaining residue fails the omitted-path identity

For the exceptional center the blowup gives \(x=1/2+7U,\ z=1+7U(2+7W)\). Divide each transformed polynomial by its scalar power of seven. The unique simultaneous pairs after reduction and lifting modulo \(7,7^2,7^3\) are \((4,6),(4,13),(249,258)\), respectively. These are finite necessary congruences only; no claim about convergence of either solution is needed.

Evaluate the geometry at that last pair with an error of valuation at least three in \(U,W\). It gives \(v_7(\Delta)=2\), \(v_7(S)=0\), \(v_7(V)=-2\), and \(7S\equiv0,\ 49V\equiv6\pmod7\). Thus the monic quadratic for the scaled early roots \(7a,7b\) reduces to \(t^2-1\). Its two simple roots lift in \(\mathbb Q_7\); both orientations are checked using their residues modulo \(7^2\). If a rational pair came from a tableau over any extension, the early roots still generate a field algebraic of degree at most two over \(\mathbb Q\); embed that field in \(\overline{\mathbb Q}_7\) and use the same two roots. It is not necessary to embed all tableau coefficients.

On both orientations the clock differences are nonzero, and the existing pair formulas certify
\[
v_7(m_b)=4,\quad v_7(P)=3,\quad v_7(d)=-1,\quad v_7(W_{bz})\ge3,\quad
v_7(1-z)=1,\quad v_7(W_{xx})=v_7(T)=0,\quad W_{xx}/T\equiv1\pmod7.
\]
Here \(P\) is the stage-three pair pivot and \(d=aW_{ab}/m_b\). In particular all denominators of the **divided** one-omission equation (4), including \(\Delta,P,m_b,d,(1-z),T\) and the separated clock differences, are nonzero on this last residue; none was assumed to be a \(7\)-adic unit in the preceding residue census.

The two terms \((x-b)/(1-z)\) and \((z-b)W_{xx}/[(1-z)T]\) together have valuation \(-2\): their combined numerator has leading term \(-2b\) at valuation \(-1\). The term \(b(a-b)/d\) has valuation \(-1\), the term \(720(1-z)(x-b)dW_{bz}\) has valuation at least \(2\), and the right-hand side \(6(a+2x+z)-14\) has valuation at least \(-1\). Hence (4) cannot hold.

## Replay within the clock-count proof

Append `erk6-homogeneous-repeat-four-six-rational-check.py` (SHA-256 `cd7ebd9be166d295fa8a96b51bf5d4c5439cd53380cce049199fb8bd16a4f2a3`) after the part of the existing pinned clock-count checker that constructs `BB` and `cp` (before its `M=31` line), or after that entire checker. It shares all four existing setup pins and the exact pair circuit. The p-adic calculations are just rational centers with integer valuation precision, and divisions assert the denominator's valuation has been certified. The bound on all algebraic pairs and this local exclusion are independent consequences of the same \(B,N\); retain them in the same proof, not a new chronological branch packet.
