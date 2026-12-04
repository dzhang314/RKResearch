# First nonzero measured stage: complete dispatcher on the same positive scalar geometry

This is the interposition part of the fixed-geometry dossier begun in the SHA-pinned four-rough prefix. It preserves that genuine prefix. For **this** positive nine-node scalar rule, there is no two-hidden regular front of the stated type realizing both order-14 cut conditions, for any placement of its first nonzero-clock measured row. The tests below refer to exact necessary equalities, contradicted by intervals separated from zero in expected.txt. They do not exclude another scalar rule, another support model, or a 20-stage order-14 DIRK method.

## Common assumptions and the first measured row

Use physical abscissae X. Let P be the monic quartic of the four distinct virtual nodes z. On six distinct rough nodes f=αP, g=f/Q, where α≠0 and the affine Q does not vanish on support or on the virtual nodes. The primary cut gives B₆(z)=κ Q(z) R_z with κ≠0, nonzero R_z computed in the pinned scalar packet, and B₆ the monic hull of all six roughs, in whatever order. Roughs are disjoint from virtual and measured nodes; repeated lower-triangular clocks outside this chart are not asserted to be covered. The two pure hidden columns h,Xh span the two hidden coordinates. The required input-image equations are as in the pinned prefix: at roughs, scalar A X^j−J(X^j) lies in fP₁ through j=4 and in gP₃ through j=5; A maps h,Xh into fP₁; Af lies in fP₁ and A(Xf) in gP₃. At any ordinary measured row all these defects and marked images vanish, including Ah and A(Xh). Here P_d denotes polynomials of degree at most d; JF(X)=∫₀ˣ F(s)ds. The origin has f=0.

Let m be the **first** nonzero-clock measured stage, and suppose k roughs occur before it. Before m, the accessible states are the origin, hidden stages and roughs only. Its hidden coefficients are zero, since Ah=A(Xh)=0 there and the two hidden coordinates are separated (if only one is accessible, Ah suffices). Write ω_i for its own row coefficients on the k earlier roughs u_i; do not confuse them with output weights b. They are allowed to vanish. Scalar degree-five exactness at m and Af=A(Xf)=0 give

    Σ ω_i P(u_i) = Σ ω_i u_i P(u_i) = 0.
    Σ ω_i u_i(m−u_i) S(u_i) = ∫₀ᵐ X(m−X)S(X)dX,  deg S≤3.

The endpoint and self coefficients drop out of both equalities. For k≤2 the first pair implies all ω_i=0, whereas the second at S=1 is m³/6≠0. For k≥3 put B_k=∏(X−u_i). Partial fractions and the two vanishing moments give ω_iP(u_i)=N(u_i)/B_k'(u_i) with deg N≤k−3 (write the generating rational function at infinity). N≠0 by the integral at S=1. This representation includes zero individual row coefficients. Applying residues to N(X)X(m−X)S(X)/(P(X)B_k(X)) gives

    B_k(z)=N(z)D_z(m),   D_z(m)=−z(m−z) / ∫₀ᵐ X(m−X) [P(X)/(X−z)] dX.

Indeed the numerator has degree at most k+2 and denominator k+4, so the residue at infinity vanishes; take S to be each cubic cardinal for z. Every displayed denominator, and m−z and D_z, is verified nonzero at each of the four m values in the replay. The three prescribed internal measured nodes suffice for the original chronology; endpoint 1 is checked as well.

Write I[h] for the cubic interpolating the four labelled values h_z. Congruences modulo a monic hull require no assumption on a presentation order. The distinctness and regular cut hypotheses are explicit.

## Three roughs

N is a nonzero constant. Hence B₃ is the monic normalization of I[D], with nonzero leading coefficient verified. The degree-four polynomial X B₃(X) vanishes at the origin and all three roughs. On their available donors its only discrepancy from zero is supported on the two hidden stages. Thus J(XB₃) must equal P times an affine polynomial on the three roughs: the actual image of that hidden-supported column is in fP₁ and the scalar defect through degree four is in fP₁. The coefficient of X² in the representative of J(XB₃)/P modulo B₃ is nonzero for every m. The replay solves the three-by-three multiplication matrix and verifies its determinant before division; it need not assume real roots or a favorable ordering.

## Four roughs

Here N=a+bX. Let R_i=I[z^i D_z], i=0,1. As B₄ and P are monic of degree four, B₄=P+aR₀+bR₁. Put T_i=R_i(0)P−P(0)R_i. The polynomial T=B₄(0)P−P(0)B₄=aT₀+bT₁ vanishes at the origin and matches a fixed multiple of the actual f at all four roughs. Therefore JT equals P times an affine polynomial on B₄, by the actual scalar/hidden/Af equations before m. Consequently JT=P L+B₄H for affine L,H: both sides before dividing by B₄ have degree at most five. On z this says

    a I[JT₀(z)/D_z]+b I[JT₁(z)/D_z]=(a+bX)H.

Call the two cubics on the left H₀,H₁. Their cubic coefficients are nonzero in each case, so the only projective choice is (a,b) proportional to ([X³]H₁,−[X³]H₀). Define K=aH₀+bH₁ (degree at most two). A necessary homogeneous condition is b²K(0)−ab[X]K+a²[X²]K=0. This includes the constant-N case without division by b. Its strict nonzero values in expected.txt exclude this placement.

## Five roughs

Let v be the one remaining physical rough abscissa, so B₆=(X−v)B₅. Before m the column Xf agrees with αXP(X) off the hidden coordinates. Exactly as for six roughs in the preceding packet, Q J(XP)=P D+B₅ H for a cubic D and a polynomial H of degree at most two. Therefore (z−v)J(XP)(z)/R_z lies on a quadratic in z. For C=I[J(XP)(z)/R_z], reduction of (X−v)C modulo the monic P forces

    v=[X²]C / [X³]C − [X³]P.

The replay verifies [X³]C≠0, and v is distinct from all four virtuals. Let E_z=R_z/(z−v) and absorb κ into Q=a+bX, with (a,b) not both zero. Constants and affine degree drops are included. Then B₅(z)=Q(z)E_z; the first-measured-row relation B₅(z)=N(z)D_z with deg N≤2 requires

    a [X³]I[E_z/D_z] + b [X³]I[z E_z/D_z] = 0.

Set R_i=I[z^i E_z], T_i=R_i(0)P−P(0)R_i. Since B₅ is monic, B₅=(X+d)P+aR₀+bR₁ for some d. Hence T=B₅(0)P−P(0)B₅=−P(0)XP+aT₀+bT₁. Its values on preceding donors match a multiple of f, except for the two hidden coordinates. By the prescribed actual equations, Q JT=P D′+B₅H′ with deg D′≤3 and deg H′≤2, so I[JT(z)/E_z] has zero cubic coefficient. The XP term already has that zero coefficient by the preceding equation for v. What remains is

    a [X³]I[JT₀(z)/E_z] + b [X³]I[JT₁(z)/E_z] = 0.

The two homogeneous linear conditions have nonzero determinant for each m. This contradiction divides by neither coefficient of Q, no candidate pole/rough-row weight, and no derivative of a chronological solve. The earlier residue used only the stated simple separated nodes, the cut mass nonvanishing, and the checked nonzero D_z; a zero leading coefficient of H or H′ is permitted.

## Six or more before m, or no nonzero measured donor

The preceding packet applies: the four values J(XP)(z)/R_z would have to be affine, whereas their cubic and quadratic coefficients both exclude zero. Thus all possible positions have been covered within the front model. Replay python dispatcher.py using python-flint with the pinned parent beside this directory.
