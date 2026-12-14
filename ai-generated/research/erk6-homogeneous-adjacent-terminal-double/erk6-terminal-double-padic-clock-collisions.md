# The five distinct clocks stay distinct at 23

This is one step in the [complete characteristic-zero exclusion](README.md); statements about remaining cases below refer only to this step.

In the regular adjacent-terminal-double chart for scalar homogeneous order six at width six, the five distinct physical clocks have five distinct residues at every place above 23. The earlier 23-adic analysis gives integral clocks and a unit geometry denominator \(D\); this note addresses only collisions. It does not show that all masses, stage entries, or reconstruction pivots are units or integral.

Use \((0,a,b,z,x,x)\) chronologically, with \(R(x,z)=0\), \(a+b=U/D\), and \(ab=V/D\) from the finite-geometry note. Here \(x,z,a,b\) are integral and \(D\) is a unit. The original centered and leading residuals are necessary polynomial equations after denominator clearing, but the clearing itself creates artificial zeros on collisions. Over the rational polynomial ring in four independent clocks, exact polynomial division removes the following factors from the respective cleared numerators:
\[
 \begin{aligned}
 & [ab(a-b)]^2\,bz(a-b)(a-z)^2(a-x)(b-z),\\
 & [ab(a-b)]^2\,bz(a-z)^2(a-x)(z-x)^2.
 \end{aligned}\tag{1}
\]
All factors in (1) are nonzero on a characteristic-zero candidate. Thus the resulting two smaller integral polynomials also vanish on that candidate, and may be evaluated at a collision residue without incorrectly dividing by a residue zero. The replay verifies the two divisions over \(\mathbb Q\), and checks that all coefficients of both quotients are integers. It uses the very same pair circuit as the earlier modular analysis.

## The collision selectors leave one residue

In the table, the first column gives an exhaustive union of collision conditions, and the second is its polynomial selector in \(x,z\) after the two early roots are eliminated. Project \(R\) and this selector by their \(z\)-resultant modulo 23. For every irreducible factor in \(x\), take the gcd in \(z\) and remove only those factors on which \(D=0\) (not the whole \(x\)-fiber). After finding the ordered early clocks from the known colliding clock, evaluate both smaller constraints. For selectors independent of the orientation, use the two quadratic norms as necessary conditions, which suffices for the claimed exclusion. No equality between a norm condition and actual existence is needed.

| Collision | Selector | Resultant degree | Remaining \(z\)-degree, before the two tests | Possible residues after both tests |
|---|---|---:|---:|---|
| \(x=0\) | \(x\) | 6 | 6 | None |
| \(z=0\) | \(z\) | 11 | 4 | \((x,z,a,b)=(5/6,0,0,0)\) |
| \(z=x\) | \(z-x\) | 17 | 5 | None |
| \(a=0\) or \(b=0\) | \(V\) | 34 | 5 | Same |
| \(a=z\) or \(b=z\) | \(Dz^2-Uz+V\) | 56 | 3 | Same |
| \(a=x\) or \(b=x\) | \(Dx^2-Ux+V\) | 42 | 5 | None |
| \(a=b\) | \(U^2-4DV\) | 68 | 4 | Same |

The last column is a residue claim only. For the lone candidate, the \(x\)-factor is \(x+3\) over \(\mathbb F_{23}\), the remaining \(z\)-factor is \(z\), and \(U,V\) reduce to zero while \(D\) does not. Thus there is only one early quadratic root, regardless of orientation.

## The last residue is impossible

The sextic vanishes exactly at \((5/6,0)\) and its \(x\)-derivative there is a 23-unit. Thus the only local root has the integral expansion \(x=5/6-(41/30)z+\cdots\). In that series,
\[
 a+b=-(292/5)z+\cdots,\qquad ab=-(369/50)z+\cdots.
 \tag{2}
\]
Set \(z=t^2\) in an algebraic extension. Then the monic equation for \(a/t,b/t\) has simple, nonzero limiting roots \(u,-u\) with \(u^2=369/50\). These reduce to \(1/2,-1/2\bmod23\). Lift the roots and use the established chronology-scaled reconstruction for the centered cube. With \(a/t\) tending to \(u\), its determinant-scaled centered residual has first term \(-28u\,t^{-7}/136161\); with \(a/t\) tending to \(-u\), the sign is reversed. Both coefficients are 23-units. The exact Laurent replay tracks precision past that term and checks unit leading coefficients at each division in both residue embeddings. Thus higher terms cannot cancel the displayed term at \(v(t)>0\). Both orientations fail.

## One useful consequence for the remaining guards

All reconstructed singleton pair weights in the first four stages are now integral at 23, even if the chronological pair pivot is not a unit. In the existing pair formula
\[
 \pi_i\pi_j W_{ij}=(i-j)^2[\mu+\nu(i+j)]-\tfrac12(J_i-J_j)^2
 \tag{3}
\]
the clock differences are units, and \(m_a,m_b,m_z\) are integral quadrature masses. The stage-two row first makes \(\mu+a\nu\) integral. If \(\nu\) had a pole, the stage-three row implies \(x+z-a\) is a nonunit: after substituting \(\mu+a\nu\), its coefficient on \(\nu\) is a unit multiple of \(x+z-a\). Thus \(b+z-a\) reduces to \(b-x\), a unit. Formula (3) now gives both \(W_{ab}\) and \(W_{bz}\) valuation \(v(\nu)<0\), because \(b\) and \(b+z-a\) are units. In the centered cube, substituting \(A_{31}+A_{32}=b\) separates the single quadratic term
\[
 a(b-x)(z-x)W_{ab}W_{bz}/m_b.
\]
Its valuation is at most \(2v(\nu)\), since the nonzero \(m_b\) is integral. Every other term is at worst linear in \(\nu\) and has valuation at least \(v(\nu)\). The exact target is integral. This is impossible, so both \(\mu,\nu\) are integral. In particular, when \(x+z-a\) reduces to zero the unscaled pair compatibility numerator must reduce to zero too. This does not yet prove all individual tableau entries are integral: dividing a pair weight by a nonunit output mass can still raise a separate guard issue.

## Exact replay

Use the companion `erk6-terminal-double-padic-clock-collisions-check.py` (SHA-256 `dbca0f487a085f20fce4370066986b2416f1f37e9f35531a376679501dc0efe5`). Run the same pinned singleton-clock-1 helper and V5 symbolic prefixes as in the finite-geometry certificate. Supply the three full pinned checker texts as `FINITE_GEOMETRY_SOURCE`, `MOD23_SOURCE`, `INFINITY_SOURCE` (SHA-256 `836b634d82858f4a7beed780170909c15d9bee5fb670cb1b33afa8bbf4ab6174`, `1286d42980f4d10a587cad4fb5c69c80d832cd27cdd2888e428594fde6e7aaca`, `737e30dc08942c47a65633fce9d2981bfafe7c61821bace3ee23140fc91bbc31`). Their polynomial and Laurent routines are reused without rerunning the previous projections. No large selector files, Lean proof, or overall characteristic-zero lift is claimed.
