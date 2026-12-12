# A fifth-stage condition that strictly sharpens the rank-four fourth obstruction

Consider the [rank-four mask chart](../dirk14-width-twenty-low-fifteen-nineteen-rank-four-mask-fourth-obstruction/README.md) of normalized real width-twenty DIRK14, in the same seven-pair window \((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\). Here assume either eight distinct ordinary weighted clocks **none of which is zero**, or nine distinct ordinary weighted clocks with the weighted literal origin of that chart. Write \(a,t,d,e,g\) for the first five nonzero base-live debuts. In the regular branch \(W=\omega(e)\ne0\) of the fourth proof, there is a further homogeneous cubic condition on the two initial heads. It gives a strict improvement of the **real parameter projection** of the fourth test: there are real eight-weight grid parameters passing the fourth system and its nonzero trace guards but excluded by the fifth test for every possible role.

The formula and witness below do not resolve the singular fourth branch \(W=0\), a separate weighted zero class in the eight-weight case, or repeated nine-weight clocks. No unrestricted bound is claimed.

## 1. There can be no pair completion strictly before the fifth debut

Recall from the fourth proof that on the first three proper debuts the columns \([\widehat{\mathbf h},C\widehat{\mathbf h},\mathbf v]\) are invertible, and that the genuine grade-seven projected trace lies in their span. Let \(\mathcal J p(x)=\int_0^x p(u)\,du\). The parent's three degree-six scalar inputs \(\phi,\psi,\omega\) form a basis of all degree-at-most-six polynomials vanishing at \(0,a,t,d\): their primitive evaluations span the three-dimensional evaluation space through those three proper clocks. With full physical class compensation their projected discrepancies are \(-\widehat{\mathbf h},-C\widehat{\mathbf h},-\mathbf v\).

A member \(u\phi+w\psi+z\omega\) of this space also vanishes at \(e\) exactly when \(u\phi(e)+w\psi(e)+zW=0\). Since \(W\ne0\), its two affine head coefficients \(u,w\) are completely free. Its actual scalar input, after full masking, is zero throughout the strict prefix before \(g\). At a completed unmasked pair the primitive and the \(\mathbf v\) values agree across the pair, and its actual head difference is nonzero. Thus its completion would force \(u+w c=0\) at its clock \(c\) for every \(u,w\). At a masked later raw both the scalar primitive projection and the \(\mathbf v\) value are zero, while the head is nonzero, giving the same contradiction. This excludes every physical pair completion strictly before \(g\), including an origin peer. There is no separate unmasked weighted zero class in the stated scope.

## 2. Two scalar inputs and one marked input give the cubic

Use the notation of the fourth proof and put \(N=\mathcal J\omega(e)-v_e\). From its actual row equations,
\[
 M\coloneqq W[p_0(e)+\mathcal J\phi(e)]-N\phi(e)
       = W[p_0(e)+\widehat h_e].
\tag{1}
\]
Define the two scalar inputs and the scalar part of the marked input by
\[
 \Xi_1\coloneqq W\phi-\phi(e)\omega,\qquad
 \Xi_2\coloneqq W\psi-\psi(e)\omega,\qquad
 p_*\coloneqq W^2p_0-M\omega .
\tag{2}
\]
The marked head part is \(W^2\widehat{\mathbf h}\). On full physical masking the projected discrepancies are respectively
\[
 -W\widehat{\mathbf h}+\phi(e)\mathbf v,\qquad
 -WC\widehat{\mathbf h}+\psi(e)\mathbf v,\qquad
 M\mathbf v .
\tag{3}
\]
Indeed the unmodified mark \(p_0+\widehat{\mathbf h}\) had zero projected discrepancy in the fourth proof. All three compensated inputs vanish throughout the strict physical prefix into \(g\): the scalar inputs vanish at every earlier base-live clock, and the marked input is zero there by its prior calibration and (1). The masked earliest raws are cleared and have zero head, and no masked later peer has occurred. At \(g\) the actual base is live. Its three equations therefore read
\[
 \begin{aligned}
  \delta_g\Xi_1(g)&=\mathcal J\Xi_1(g)-W\widehat h_g+\phi(e)v_g,\\
  \delta_g\Xi_2(g)&=\mathcal J\Xi_2(g)-Wg\widehat h_g+\psi(e)v_g,\\
  \delta_g[p_*(g)+W^2\widehat h_g]&=\mathcal Jp_*(g)+Mv_g.
 \end{aligned}
\tag{4}
\]
Use the following scalar abbreviations only for the evaluation of these equations:
\[
 \begin{aligned}
 S&\coloneqq \Xi_2(g)-g\Xi_1(g),\\
 T&\coloneqq\mathcal J\Xi_2(g)-g\mathcal J\Xi_1(g)
                +[\psi(e)-g\phi(e)]v_g,\\
 R&\coloneqq p_*(g)+W[\mathcal J\Xi_1(g)+\phi(e)v_g],\\
 Q&\coloneqq\mathcal Jp_*(g)+Mv_g .
 \end{aligned}
\tag{5}
\]
The first two equations imply \(\delta_g S=T\). Substitution of the first into the mark gives
\(-W\Xi_1(g)\delta_g^2+R\delta_g-Q=0\).
Multiply by \(S^2\) and use the actual identity \(\delta_g S=T\):
\[
                 -W\Xi_1(g)T^2+RTS-QS^2=0 .
\tag{6}
\]
All expressions multiplied with the head-dependent coefficients in (6) are linear in the two initial heads once the clocks and \(\mathbf v\) are fixed, so (6) is homogeneous cubic in them. There is no division by \(S\). The premise \(W\ne0\) was used to forbid a physical completion before \(g\), not to derive the polynomial consequence from (4).

## 3. An exact strict real witness

Restrict the eight-weight hull to \(L_8+\mu L_6\), and use the rational bracket
\[
  -4.119277070073871906343373318799
   \ \le\ \mu\ \le\
  -4.119277070073871906343373318798 .
\tag{7}
\]
Every parameter in this closed bracket has eight distinct nonzero real roots, one below zero and one above one. For each node \(r\), the replay bounds \(\mathcal JQ_r(1)\) away from zero on the entire bracket, where \(Q_r\) is the product of the other seven node factors. The interpolatory ordinary weight \(B_r=\mathcal JQ_r(1)/Q_r(r)\) is therefore nonzero; there is no weighted zero node. This is an admissible scalar quadrature hull at every parameter in the bracket, not merely a fourth determinant evaluated on a formal grid. Exactness through degree thirteen follows by division by the hull, which annihilates scalar tests through degree five.

Number the roots in numerical increasing order for this witness only. The fourth coefficient determinant changes sign between the endpoints on the role \((a,t,d,e)=(1,6,7,8)\). Thus some real parameter in the bracket makes that determinant zero. The replay certifies the nonzero \(P'(d),W\) and first-three projection determinant on this role, together with a nonzero first equation row of the fourth two-linear-form system. At a zero of the fourth determinant its kernel is a nonzero head line. With \(\delta_e=N/W\) and \(\widehat h_e=\mathcal J\phi(e)-\delta_e\phi(e)\), that line satisfies all four fourth equations in the parent proof. This is a real parameter passing those necessary fourth tests and guards, not an RK tableau.

Uniformly throughout (7), every fourth role not using the unordered set \(\{1,6,7,8\}\) has nonzero fourth determinant. Taking the first two labels unordered, there are \(828\) such roles and \(12\) remaining roles. Swapping \(a,t\) permutes the two initial-head coordinates and the entries of the Hermite calibration, so all its scalar polynomials are unchanged after relabeling the heads. The fourth kernel vector may gain a common sign, which does not affect the nonvanishing of the homogeneous fifth cubic. This is why the unordered initial pair covers both physical orientations. On each of the twelve remaining roles, \(P'(d)\), \(W\), the trace determinant, and at least one coefficient of the first equation row are all nonzero throughout the closed bracket. It determines the only possible projective head pair: if that row is \((u_1,u_2)\), the pair is proportional to \((u_2,-u_1)\). For each of these \(12\) roles and all four remaining choices of the next distinct proper clock \(g\), (6) has a strictly nonzero left-hand side on this pair, uniformly on the bracket. This checks all \(48\) retained fifth orientations. By homogeneity no other nonzero pair on that line can satisfy it.

This excludes every actual fifth continuation at every parameter in (7). Since a parameter in (7) passes the fourth system, the parameter projection really decreases, not merely an intermediate determinant count or a modular special case. The bracket is not asserted to contain a unique fourth root. The remaining two- and three-parameter loci are not classified.

## Replay

Both modes use exact rational root brackets and outward integer interval arithmetic. At each endpoint of (7), signed rational bisection isolates all eight roots. The union of the two endpoint root boxes for each index is checked to enclose a signed root for every parameter in the bracket because the hull is affine in \(\mu\), with signs fixed at the two box ends. The boxes are disjoint. The first mode evaluates Hermite inputs by cardinal derivatives; the direct mode forms and differentiates the coefficient polynomials. Both modes verify the actual endpoint signs, the \(828\) other fourth determinants, the \(12\) guarded kernels and all \(48\) fifth extensions. They make no finite-field inference about a real sign. The proof is written with exact arithmetic, not Lean-native and not an unrestricted new lower bound.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
