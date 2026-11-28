# The remaining high singular arithmetic chart is finite over characteristic zero

**Result (2026-11-28).** For the remaining irreducible high \(W\) component of the [D/S distinct-doubled-label singular arithmetic chart](ARITHMETIC-DISTINCT-AXIS-EQUAL-WIDTH.md), actual ten-stage strict SDIRK8 tableaux form a finite possible set over the algebraic closure of \(\mathbb Q\). In any characteristic-zero field their coefficients must belong to the finite algebraic census given by these projections and chronology, after choosing the appropriate embedding. There is no claim that the finite set is empty or that a numerical stage bound changes. The independent reflected-star and other rank/endpoint charts are outside this statement.

The [own-head repeat branch is empty](ARITHMETIC-HIGH-REPEATED-FOURTH.md). If the forward fourth crosses to the other D, the [cross-fourth projection is finite](ARITHMETIC-HIGH-MIDDLE-BRIDGE.md) in either reflected phase, independent of the reflected fourth. The only remaining forward fourth is therefore a new S. We give a separate finite projection for this case using only two quadratics in that unknown S.

## Two small polynomials in the unknown singleton

Use the six measured head labels and motions from the [regular rows](ARITHMETIC-HIGH-REGULAR-ROWS.md): the two observed forward S labels are \(x,z\); the two observed rear S labels are \(b,y\), with the roles \(y,d\) kept literal in A2/A3. Put \(D=(t-a)(t-d)\), \(N=(L_3-fL_4)/D\). The genuine graph reconstruction recovers \(\bar M=\lambda M\) from \(b,y\); then \(\lambda=\ell_N/\ell_D\) from \(x\), with \(\ell_D=N(x)\ne0\). The distinct-axis pivot \(K=T_1R_2-T_2R_1\ne0\) gives
\[
 J=(\lambda a_1-c_1)/K,\qquad
 \bar A_2=\lambda\Phi-JT,
\]
where \(a_1=\Phi_1R_2-\Phi_2R_1,\ c_1=\Psi_1R_2-\Psi_2R_1\). These are identities at genuine singular-rank candidates; no new degree or leading-rank condition is assumed.

The all-singleton graph identity is \(g\bar M=\lambda N\). Write \(K_u(t-a),G_u(t-a)\) for the actual forward primitive polynomials from the [middle bridge](ARITHMETIC-HIGH-MIDDLE-BRIDGE.md). The new S at the first fourth must satisfy the primitive equation
\[
   P_4(t)=2\lambda K_u(t-a)N(t)-\kappa(u)G_u(t-a)\bar M(t)=0.
\]
It vanishes at the two observed forward singleton labels \(x,z\), by their actual prior reads of that same primitive identity. Therefore the monic quotient \(P_2=P_4/[(t-x)(t-z)]\) is of degree at most two and vanishes at the new S. See that proof for the normalizations \(Q_{\rm aff}-1=K_u/(3\kappa D_0)\) and \(\mathcal JT_2-T_2=G_u/(6D_0)\).

All six singleton labels satisfy the paid sextic
\[
 S_6(t)=L_4(t)\bar M(t)^2-\bar A_2(t)\bar M(t)N(t)-J\lambda N(t)^2=0 .
\]
It is the exact singleton nodal polynomial from the eight-clock decomposition, up to a nonzero scalar. At an actual candidate it has degree six and six distinct singleton roots. Its monic quotient \(S_2=S_6/[(t-x)(t-z)(t-b)(t-y)]\) is therefore quadratic and contains the two not-yet-observed singleton labels. Both quotients are defined by monic polynomial division in the rational coefficient expressions even off the genuine chart. Their remainders are zero at an actual candidate, not assumed to vanish off the chart. No leading coefficient of \(P_2\) or \(S_2\) is inverted.

## A nonzero exact projection without expanding the large resultant

The degree-two nominal resultant \(R_S(h,r,s)=\operatorname{Res}_t(P_2,S_2)\) must vanish at a candidate. In writing its polynomial numerator one can clear through the displayed rational circuit: the only denominators are paid rational constants, the reciprocal gaps, literal clock differences in interpolation, the nonzero measured residuals and their arithmetic phase denominators, \(L_4(a)L_4(d)\), \(\ell_D\), and \(K\). Monic polynomial quotient and nominal determinant take no further divisions. In particular, one can define a fixed numerator using only these denominators without removing any of its factors; it is well-defined on every genuine candidate. The product of this numerator in the two ordered assignments \((r,s),(s,r)\) is symmetric, and thus is a polynomial in \((h,p,q)\). This does not require both assignments to satisfy the original equations: the genuine vanishing in one assignment already kills the product.

Use the [genuine affine \(h\) line](ARITHMETIC-HIGH-AFFINE-LINE.md), whose [slope-zero branch is excluded](ARITHMETIC-HIGH-SLOPE-ZERO.md). In the symmetric product substitute \(h=-A_h/B_h\) and multiply by a fixed adequate power of \(B_h\), obtaining a concrete polynomial \(F_S(p,q)\). Choose the common integer scaling of \(A_h,B_h\) together, and make \(W\) primitive integral. The following finite tests certify that \(W\) does not divide \(F_S\) over \(\mathbb Q\):

| True reflected phase | Prime | \((p,q,h)\) | Both ordered reciprocal assignments |
|---|---:|---|---|
| A2 | 17 | \((2,5,2)\) | \((9,10),(10,9)\) |
| A3 | 17 | \((4,5,7)\) | \((6,15),(15,6)\) |

At each base point \(W=0\), \(B_h\) is a unit and the supplied \(h\) is actually \(-A_h/B_h\); \(U=V=0\) is additionally checked. The circuit denominators at both assignments are all units, the two quadratics each retain degree two, and their joint gcd is one; the replay prints all four genuine pairs of residue polynomials. Thus \(F_S\) evaluates nonzero at these points of the reduced primitive \(W\). If \(W\) divided \(F_S\) over \(\mathbb Q\), clearing coefficients using only these integral paid denominators and primitivity would force vanishing at the finite check. These tests show an exact polynomial is nonzero modulo the irreducible component; they do not test algebraic roots for nonexistence.

Hence \(Z_S(p)=\operatorname{Res}_q(W,F_S)\ne0\). The remaining actual \(p\)'s lie in this finite algebraic support. At any such \(p\), \(W(p,q)\) is not identically zero in \(q\), since otherwise the minimal polynomial of \(p\) would divide every coefficient of \(W\), contradicting irreducibility of a positive-\(q\)-degree polynomial. Thus there are finitely many \(q\); the two reciprocal assignments are roots of a monic quadratic, and \(h=-A_h/B_h\) is fixed.

## Exhaustion and the full tableau

The forward fourth's own-repeat, crossing, and new-S cases exhaust the physical possibilities, independently of the reflected fourth. The crossed and new-S projections allow signed weights and zero aggregate D mass; they never divide by an aggregate mass. A fixed \((h,r,s)\) and a fixed literal A2/A3 role determine \(f,N,\bar M,\lambda,J,\bar A_2\), and hence the paid quartic and cubic coefficients. Their complete-intersection physical pairs are finite: there are exactly six singleton roots and two distinct residuals at each doubled root. The rooted ordinary/pure moments determine the weights uniquely on these actual pairs (full \(E_6\)), and the [complete grade flag](ARITHMETIC-HIGH-MIDDLE-BRIDGE.md) makes the strict \(A\) unique for each of the finitely many literal orderings. The original diagonal follows from \(m=1+h\) and \(2m=1/\gamma\). All determining coefficients are thus algebraic over \(\mathbb Q\). This is a finiteness theorem, not a finite exhaustive evaluation of all high algebraic fibres.

## Exact replay

Python 3, SymPy 1.14 and python-flint 0.8:

    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python check_high_new_s.py

The preceding packet's core Lean arithmetical and middle-determinant gates cover the scalar chronology. This supplement uses source proof plus finite exact arithmetic for the nominal two-quadratic projection. No end-to-end Lean assertion for finiteness or absence of candidates is claimed.
