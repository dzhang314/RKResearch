# The finite geometry denominator is a unit at 23

This is one step in the [complete characteristic-zero exclusion](README.md); statements about remaining cases below refer only to this step.

In the regular five-clock adjacent-terminal chart for six-stage scalar homogeneous order at least six, the common polynomial denominator of the early clock sum and product is a 23-adic unit at every place. Consequently the two earlier clocks are integral at 23 as well as the terminal and fourth clocks. This uses the previous integral-\(x,z\) result; it does not assert good reduction of the remaining tableau or exclude the whole chart.

Here \(x\) is the repeated terminal clock, \(z\) the fourth clock, and \(a,b\) the ordered second and third clocks. Use the closed V5 formulas
\[
 S=a+b+z=\frac{B}{L},\qquad
 L=z^2-\alpha z+\gamma,\quad B=z^3+\beta z-\delta,\quad
 (a+b,ab)=\left(\frac{U}{D},\frac{V}{D}\right), \tag{1}
\]
where \(D=150(3x-2)(4x-3)L\) is polynomial and \(U,V\) are the numerators of \(S-z\) and \((\gamma S+\delta)/z\) with this denominator. In characteristic zero \(D\), the early weights, and their chronological reconstruction determinant are nonzero by the earlier chart proof. Let \(R(x,z)\) be its primitive stage-four sextic.

## Residue classification

A nonunit \(D\) requires a common residue root of \(D\) and \(R\). The exact resultant and the gcd in each projected residue field give the following exhaustive list. Equations in the first column specify \(\bar x\); expressions in the second use that same residue. For \(\bar x=1\) the two conjugate values of \(\bar z\) are handled together.

| Residue condition on \(x\) | \(z\) | Class |
|---|---:|---|
| \(x+3=0\) | \(2\) | One pole, finite clocks separated |
| \(x-11=0\) | \(-5\) | One pole, finite clocks separated |
| \(x-1=0\) | \(z^2-z-9=0\) | One pole, finite clocks separated |
| \(x^2+2x+5=0\) | \(3-5x\) | One pole, finite clocks separated |
| \(x^2+5x-10=0\) | \(8x-9\) | One pole, finite clocks separated |
| \(x^2-6x+4=0\) | \(5-x\) | One pole, finite clocks separated |
| \(x-9=0\) | \(-11\) | Integral \(S\) |
| \(x-6=0\) | \(-5\) | Integral \(S\) |
| \(x-3=0\) | \(5\) | Integral \(S\) |
| \(x^3-5x^2-6x+11=0\) | \(-3x^2-2x+9\) | Integral \(S\) |
| \(x-10=0\) | \(0\) | Origin cluster at \(x=4/5\) |
| \(x+5=0\) | \(0\) | Origin cluster at \(x=3/4\) |

In the four integral-\(S\) fibers, \(B\) and \(L\) reduce to zero, but the stage-four tail-factor condition **before elimination of \(S\)** is cubic in \(S\) with unit leading coefficient. Here \(z\) and the scalar denominators of \(\alpha,\beta,\gamma,\delta\) are units. Thus \(S\) cannot have a pole, and the quadratic early clocks are integral. In the cubic residue algebra adjoin their ordered quadratic. Compute the centered and leading residuals without division using the two cleared circuits of the mod-23 check, with clock scale \(1\) (do not multiply by a power of \(D\)). In each of the four fibers the gcd of the tail cubic and both quadratic norms is \(1\). This excludes every residue of \(S,a\), even when a quadratic root repeats or a reconstruction denominator reduces to zero.

## The noncolliding one-pole case

For the six separated fibers \(B\) is a unit. Therefore \(S\) has a pole, and exactly one earlier clock \(y\) has a pole: the sum and product of the two earlier clocks have the same negative valuation, because \(ab=(\gamma S+\delta)/z\) with unit \(\gamma,z\). If both clocks had poles, the valuation of the product would be strictly smaller than that of the sum. The finite earlier clock \(f\) reduces to \(\gamma/z\). The four finite clocks \(0,f,z,x\) have pairwise distinct residues.

Let \(t=1/y\), \(\Pi_0(u)=\prod_{i\in\{0,f,z,x\}}(u-i)\), \(P_i=\Pi_0'(i)\), and \(J_i^0=\int_0^1\Pi_0(u)/(u-i)\,du\). Write \(W_{ij}=m_j A_{ji}\) for \(i\) before \(j\) in the first four stages. The exact singleton pair and quadrature identities imply, with \(M=t^2\mu\), \(Q=t(\mu+\nu y)\),
\[
 \begin{split}
 \overline{W_{ij}}&=\frac{(\bar i-\bar j)^2\bar M-\tfrac12(\overline{J_i^0}-\overline{J_j^0})^2}{\bar P_i\bar P_j}
                  &&(i,j\text{ finite}),\\
 \overline{t^{-2}W_{iy}}&=\frac{\bar i\,\bar M-\bar Q}{\bar P_i}
                  &&(i\text{ finite}),\\
 m_y&=\frac{t^5\int_0^1 u\Pi_0(u)\,du}{\prod_i(1-ti)}.
 \end{split} \tag{2}
\]
In the middle line the pair is symmetric if \(y\) precedes \(i\). For the first two lines, \(\pi_y=t^{-4}\prod_i(1-ti)\), \(\pi_i=-t^{-1}(1-ti)P_i\), and \(tJ_i\) reduces to \(-J_i^0\). The last line uses \(\int (u-y)\Pi_0(u)\,du=0\). Before taking residues, the first two lines arise from affine expressions in \(M,Q\) with integral coefficients, since \(\nu=Q-M/t\) and all \(\bar P_i\) are nonzero. Thus we may prove \(M,Q\) integral by the row equations below before using the reductions.

* If \(y\) is stage two, \(W_{0y}=m_y y\) first makes \(Q\) integral and \(\bar Q=0\). The row for \(f\) has unit coefficient \(\bar f^{\,2}/(\bar P_0\bar P_f)\) on \(M\), making \(M\) integral and determining its residue from \(\overline{W_{0f}}=\overline{m_f f}\). In the centered cube, the paths with \(y\) in the middle have total residue
  \(-\bar x\bar M\sum_{i=f,z}\bar i(\bar i-\bar x)/\bar P_i=0\) by interpolation of this quadratic on the four finite nodes (the summands at \(0,x\) vanish). The \(y\)-source path into \(f\) vanishes after reduction: \(y W_{yf}/m_f\) has positive valuation because \(J_f^0\) is a unit. The remaining centered residual is
  \[
   -\bar x\,\bar f(\bar f-\bar x)(\bar z-\bar x)\overline{W_{fz}}
      -(1/2-\bar x)^3/6. \tag{3}
  \]
  Its values in the corresponding first six table rows are \(11,-10,-z-11,-8x-9,-9x,-7x-1\), all nonzero.
* If \(y\) is stage three, use the finite \(f\) row and the sum of the two \(t^{-2}\)-scaled pairs into \(y\). Before reduction their linear system in \(M,Q\) has unit determinant: the diagonal reductions are \(\bar f^2/(\bar P_0\bar P_f)\) and \(-1/\bar P_0-1/\bar P_f\); the latter is a unit since \(\bar x+\bar z-\bar f\ne0\). This gives the same \(\bar M\) as above and \(\bar Q=\bar M\,\bar x\bar z/(\bar x+\bar z-\bar f)\). The checked \(\bar M\), and the formulas (2), make both \(W_{fy}\) and \(W_{yz}\) have valuation \(2v(t)\). Since \(m_y\ne0\) and \(v(m_y)\ge5v(t)\), the centered terms through \(y\) combine to
  \[
   (y-x)(z-x)W_{yz}(-xy+f W_{fy}/m_y),
  \]
  of valuation at most \(-2v(t)\). The only other path uses finite clocks and has integral value, as does the exact target. Hence the centered equation cannot hold.

## The two origin clusters

At either residue \((x_0,0)\) with \(x_0=4/5,3/4\), \(R(x_0,0)=0\) exactly and the derivative \(R_x(x_0,0)\) is a 23-unit. Thus the unique local root \(x(z)\) is a convergent integral series, obtained recursively by dividing by that unit. The replay lifts the monic early quadratic after multiplying each root by \(t\), using the simple roots of the normalized limit. It reuses the old chronological reconstruction and checks the first nonzero coefficient of its determinant-scaled centered residual.

| \(x_0\) | Parameter and leading early clocks | First term of scaled centered residual |
|---|---|---|
| \(4/5\) | \(z=t\); \(17t,\,-1/(60t)\) | \(-625t^{-2}/24576\) if the small clock is second; \(-1875t^{-2}/65536\) otherwise |
| \(3/4\) | \(z=t^2\); \(\pm\sqrt{-1/60}/t\) | \(20500t^2/9\) in either order |

In the second row the normalized simple roots reduce to \(8,-8\); the exact calculation checks unit leading coefficients for divisions at both embeddings. All terms before the listed ones are exactly zero in the computed Laurent jets. The checked unit leading term cannot be canceled by the higher terms at any \(v(t)>0\). This eliminates both clusters, including the scalar-denominator exception of the \(\alpha,\beta\) formulas at \(x\equiv3/4\).

The resulting unit \(D\) makes both early clocks integral by their monic quadratic. Remaining possible reduction failures include collisions, vanishing masses and pivots, \(r_6\bmod23=0\), and scalar guard failure even with unit \(D\). This is not a characteristic-zero lift of the entire modular saturation and says nothing about existence in the adjacent-double chart.

## Exact replay

Use the saved-byte companion `erk6-terminal-double-padic-finite-geometry-check.py` (SHA-256 `836b634d82858f4a7beed780170909c15d9bee5fb670cb1b33afa8bbf4ab6174`). Run the singleton-clock-1 helper prefix before its “Weight singularities” marker (full tracked helper SHA `f902153b9fc3eed7a207b1cd55a8324a113e6e204729719eeb6547d8ff429e26`), then the V5 checker prefix before “One degree-preserving fiber” (full SHA `f5005b4b2e50e759fbf51cd51b93378cb5821ed1943d141a970a49f0f393bd8b`). Put the exact mod-23 and infinity checker texts in variables `MOD23_SOURCE` and `INFINITY_SOURCE` (full SHAs `1286d42980f4d10a587cad4fb5c69c80d832cd27cdd2888e428594fde6e7aaca` and `737e30dc08942c47a65633fce9d2981bfafe7c61821bace3ee23140fc91bbc31`) and execute the companion. It reuses only their cleared pair circuit and precision-tracking Laurent ring, not their projections or large determinant checks.