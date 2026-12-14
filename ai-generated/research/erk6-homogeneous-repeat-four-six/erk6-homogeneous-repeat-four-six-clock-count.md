# A finite-flat clock count for the regular stage-four to stage-six repeat

There are at most **144 pairs \((x,z)\)**, hence at most **288 ordered clock lists**, for the regular nonzero-tap chronology \((0,a,b,x,z,x)\) of six-stage scalar homogeneous order at least six over characteristic-zero fields. This is a bound, not a list or an exclusion of all remaining tableaux. It uses a finite projective intersection and seven certified modular local exclusions. The replay never computes a global resultant.

## A length budget of 482

Let \(B(x,z)\) be the primitive clock-only normalized bridge from the one-omission note, of bidegree \((9,14)\). Let \(N(x,z)\) be the norm of the minimized centered numerator under \(a\leftrightarrow b\), after the two linear clock-geometry substitutions. Calculate \(N\) by reducing the total-degree-eight centered polynomial in \(a^2-Sa+V\) before taking its norm or substituting the rational \(S,V\). The replay gives primitive bidegree \((19,24)\). Both equations are necessary on the regular chart, including exact zeros of the early mass or pair pivot.

Homogenize these primitive polynomials in \(\mathbb P^1\times\mathbb P^1\) over \(\mathbb Z_{(31)}\). The exact bidegrees survive modulo 31, the two \(z\)-contents are one there, and at \(x=2\bmod31\) the two \(z\)-polynomials retain degrees 14 and 24 and are coprime. Thus the reductions have no common component: a component of positive \(z\)-degree would give identically zero \(z\)-resultant, whereas a vertical component would divide both contents. There is no common component at a projective boundary line, by degree preservation. The same tests imply no common component over characteristic zero. The two field fibers therefore have the same intersection length
\[
 9\cdot24+14\cdot19=482. \tag{1}
\]

The projective intersection over the discrete valuation ring is proper with finite fibers, hence finite. Its coordinate algebra has generic rank 482 and special dimension 482, so the structure theorem for finite modules over a DVR makes it free of rank 482. After completion, the algebra splits into the factors of its special closed points: the idempotents of the finite special algebra lift over the complete DVR. Each factor has generic rank equal to its special dimension, at least the residue-field degree of the corresponding closed point. This gives a length budget for possible generic lifts, not an assumption that all generic points have regular reduction.

## Exclude every lift above seven regular closed points

The checker pins seven explicit irreducible polynomials over \(\mathbb F_{31}\) of degrees
\[
 1,\ 2,\ 12,\ 13,\ 37,\ 55,\ 140.
\]
It proves their irreducibility by Frobenius and a few polynomial gcds, then checks the common \(z\)-gcd of \(B,N\) over each field is linear. These are seven distinct closed points, of total residue degree 260. It is unnecessary to enumerate the rest of the special fiber.

Here is why the test excludes **any actual characteristic-zero lift** at each of these points. In the corresponding valuation ring, \(x,z\) are integral and the clock determinant is a unit. Thus the early sum and product are integral, and the two early roots \(a,b\) are integral by their monic quadratic. The selected residues also have separated clocks and \(x,z\ne1\). A candidate may have a nonintegral tableau even here: the following necessary equations avoid reducing its entries.

The minimized centered equation is a polynomial in the clocks. For the other test, let \(P\) be the actual stage-three pair coefficient on \(\nu\) after the known stage-two combination is substituted, and write \(\widetilde W_{ij}=P W_{ij}\). The standard pair circuit expresses \(\widetilde W\) without dividing by \(P\); it is valid even when \(P=0\), by pair compatibility. Put \(L=(1-z)T\), where \(T=m_z A_{54}=m_x(1-x)-W_{xx}\). In the chart \(W_{xx}=q_1/(720\Pi'(x))\), so \(T\) and \(L\) also have rational expressions in the clocks. Multiplying the one-omission equation by \(d m_b^2 P^3 L\), with \(d=a A_{32}\) and \(d m_b=a W_{ab}\), gives
\[
 \begin{aligned}
0={}&L\left[b(a-b)m_b^2P^3
       +720(1-z)(x-b)(a\widetilde W_{ab})^2\widetilde W_{bz}\right]\\
 &+\left[(x-b)T+(z-b)W_{xx}-(6(a+2x+z)-14)L\right]P^2 a\widetilde W_{ab}m_b .
 \end{aligned}\tag{2}
\]
There is no division by \(P,m_b,T,L\) in (2). Its remaining denominators use only the separated clock differences and paid integers. The minimized centered residual and (2) therefore reduce to necessary equations on the *same* early orientation in each quadratic residue algebra. At every pinned point their two linear-representative coefficient columns have nonzero determinant. No choice of the early root, even in a further residue extension, can satisfy both equations. All actual lifts in these seven special factors are excluded. Their combined rank is at least 260 by the local algebra budget, regardless of their scheme multiplicities.

## Subtract four forbidden generic corners

Four exact characteristic-zero corners of the bihomogeneous intersection cannot be clock pairs on this chart. Their local orders are checked by Taylor expansion, using inverse affine coordinates at infinity:

| \((x,z)\) | Order of \(B\) | Order of \(N\) | Intersection multiplicity at least |
|---|---:|---:|---:|
| \((1,0)\) | 3 | 4 | 12 |
| \((1,1)\) | 5 | 8 | 40 |
| \((1,\infty)\) | 3 | 4 | 12 |
| \((\infty,\infty)\) | 2 | 7 | 14 |

Local intersection multiplicity of two plane curves without a common branch is at least the product of their local orders (equivalently, that product is the first contribution on blowing up the point). Their reductions are the same forbidden corners, outside the seven selected regular supports. This uses at least 78 further length, with no overlap in the subtraction. Hence actual generic pairs number at most \(482-260-78=144\). The early quadratic allows at most two orders of \(a,b\). The generic intersection is zero-dimensional, so clock coordinates are algebraic even when the initial coefficient field is not; counting over an algebraic closure bounds every characteristic-zero field.

## Replay

Use `erk6-homogeneous-repeat-four-six-clock-count-check.py` (SHA-256 `0b3bf88d43b8c5262f67f4d8706ebb813d666d70962deba0f091e5de3fec9caf`). Execute the previously pinned clock-one helper prefix, the (4,6) geometry prefix before `H0=env['H'].exquo(co)`, and the one-omission bridge prefix before `K=s.GF(31);r,t`. Set `MOD23_SOURCE` to the exact old mod-23 saturation checker text; only its generic pair polynomial circuit is used. The full input SHAs are respectively `f902153b9fc3eed7a207b1cd55a8324a113e6e204729719eeb6547d8ff429e26`, `38ad30f44d2e1df3d16f9d2c275691f63dc78a9f17574e50ff65c15218bdb1f2`, `a3f3a0f0fe48b9331cb9628d187a04adf486ecb8f2ca5c7dabe2eee86f748f7f`, `1286d42980f4d10a587cad4fb5c69c80d832cd27cdd2888e428594fde6e7aaca`. No exhaustive modular factor search, large projection, or Lean artifact is needed for the certificate.
