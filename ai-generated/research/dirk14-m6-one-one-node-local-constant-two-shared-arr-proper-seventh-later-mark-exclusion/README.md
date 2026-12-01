# Original real DIRK14 M6 (1,1), two shared roots: proper ARR seventh cannot repeat the later mark

**Exact scope.** In the original ordinary real lower triangular width-19 order-14 tableau, full E11 and M6 double gain, use the node-local constant-forward (1,1) cleanless shared chart j=2. In either actual retained bank start with a first proper mark b and actual weighted regulars a,z (ARR), followed by three weighted heads. If the seventh is a pure proper second amplitude, it cannot repeat the later first-debut marked label s. The first amplitude at s is allowed to be anywhere fourth through sixth; no order by numerical values is assumed. Repeating the initial b is a separate question.

## 1. Literal amplitude of the other mark and a polynomial one-parameter ray

Use the [true proper-seventh projection](../dirk14-m6-one-one-node-local-constant-two-shared-arr-proper-seventh-projection/README.md) with target u=s and other mark y=b. In that projection r=a/b, a=br, z=bG/H,

    H=r²−4r+1, G=−r(r+1), K=(r+1)²(2r−1)(5r²−14r+5),
    C=(r−1)(r−2),   rH−G=rC,   H−G=(r−1)(2r−1).

The clock variable x in this note is **unscaled**. Write Λ for the monic missing quartic, D=429(x−b)(x−s)Λ, and Q₀ for the true cubic interpolant of fixed C_d/I_u(d) on the four missing roots. Let λ₃=[x³]Q₀ and use Λ^h(bG,H) and Q₀^h(bG,H) for padded homogeneous evaluations of degrees four and three. The first mark's primitive ratio is known, not fitted afresh: with φ=I[x(x−a)(x−b)], its actual value is

    p_b = φ(b) = b⁴(2r−1)/12.

The true regular model T(x)=κΛ/(x−θ) has a polynomial ray over the r-parameter field. Write V=v₁x+v₀ and

    v₁=[−K H Λ(a)−H Λ^h(bG,H)]/C,
    v₀=[K bG Λ(a)+a H Λ^h(bG,H)]/C,
    U₀=−K b r φ(a)=−K b⁵ r⁴(2−r)/12.

Then V=v₁(x−θ), U₀=v₁κ. This follows from the two actual regular calibrations and φ(z)/φ(a)=−K/H⁴. At r=1,2 the numerators vanish by z=a and K=−H⁴, so C divides both exactly. At the true first three C,H are nonzero; the two distinct actual regular calibrations give v₁≠0 because equality of their two nonzero pole weights would force a=z. In particular the formulas do not assume θ≠s or θ≠b.

Put E_a=−K Q₀(a), E_z=H Q₀^h(bG,H), R=(E_a−E_z)/C. This division is exact at r=1,2 by the same equality. The projection's genuine affine direction and v₁-scaled quartic can be taken to be

    L₀=a H R+br E_z−λ₃ v₁,  L₁=−H R,  L=L₀+L₁x,
    B̃=V L Q₀−[L(a)br E_a + λ₃ L₁ v₁(x−a)]Λ.

Indeed v₁ times the two quantities R_a,R_z used in the previous projection are br E_a, br E_z, by evaluating V at those exact early regulars. Removing the nonzero common factor br C/(H v₁) from its affine direction gives the displayed L. Then B̃=v₁ B in the defining shared scale for B and L. In particular B̃ vanishes at a,z and its roots are the four **actual earlier regulars**, with no order or root choice for the remaining two.

Both v₁ and v₀ have degree at most nine in r, and R degree at most six. The apparent degree-nine term of L₀ cancels: rewrite a H R+br E_z as br[H E_a+(r+1)E_z]/C, since C−H=r+1. Its degree-nine coefficient is −10 λ₃ b⁴, as is that of λ₃ v₁ by the monic Λ. Thus L₀,L₁ have degrees at most eight, and B̃ has degree at most seventeen in r. The H factors in v₁, E_z and the direct definitions make L₀,L₁ divisible by H, so every coefficient of B̃ is divisible by H.

## 2. Exact degree-twelve projection, including an active pole at the other mark

Put J₁(F)=∫₀ᵘ x(x−u)F(x)dx and c_y=y/(429 β_u) where β_u is the fixed quadrature weight, not any actual stage coefficient. The undivided actual amplitude equation of the proper-seventh projection, multiplied by v₁ and using y=b, becomes

    F(r)=p_b J₁(B̃)+U₀ c_y L(b)=0.

This has degree at most eighteen by the preceding bounds. It includes the actual θ=b case; it does not arise from dividing by b−θ. Since L and B̃ have factor H, so does F. The fixed Fubini identity of the projection also gives

    Λ(b) F = p_b B̃(b) J₁(Λ)
              + [U₀Λ(b)−p_b V(b)] c_y L(b).

For the exact remaining ratio factors write P(x)=U₀ Λ(x)−φ(x)V(x). Both P and B̃ vanish at the true old roots a,z as polynomial identities. The factors (x−a)(Hx−bG) are primitive in the ratio polynomial ring (H and bG coprime), and divide both by the field identities and monic/primitive polynomial division. Evaluating at b gives the exact factor (r−1)²(2r−1) in both P(b) and B̃(b). As p_b already has factor 2r−1, the first summand has the requisite square of that factor. For the second summand, P′(b) vanishes modulo 2r−1: U₀ and φ(b) have that factor, and φ′(b)=0 identically by the true cubic p₃. In the local ring at 2r−1, z−b is a multiple of 2r−1 and H is a unit. Taylor's polynomial identity from P(z)=0 gives P(b)=−(z−b)P′(b)+O((z−b)²), earning the second factor 2r−1 exactly. This is a characteristic-zero polynomial argument, not a root deletion at a test prime.

Consequently the parameter quotient F/[H(r−1)²(2r−1)²] has exact degree at most twelve and vanishes at the actual r. All removed factors are forbidden by the actual early distinctness and nonzero measured amplitudes. The quotient, its calibrations and the fixed cardinal coefficients have integral coefficients at each checked place; C is monic, and the other divided scalar factor has unit leading coefficient.

## 3. The actual grade-six quartics fail at every residue phase

The [original diagonal equation and quartic match proof](../dirk14-m6-one-one-node-local-constant-two-shared-arr-proper-seventh-projection/README.md) §§2–3 gives, for Q=J=(x−u)(x−b) and separately Q=J(x−θ), an anchored p=x J S₃ with S₃ obtained modulo B̃ as the degree≤3 representative of respectively κΛ/[x(x−θ)] or κΛ/x. Both actual Q vanish at the proposed pure seventh; neither needs the true initial target ratio at s. Write V_fit=(x−u)W₃ for the actual quartic given by the zero genuine seventh read. The four actual regulars uniquely fix W₃ as the residue representative of (x−θ) D_u(p)/(κΛ), with D_u(p) the divided difference of Ip at u. The **other true marked** read must therefore satisfy

    Ip(b)−(b−u) p_b W₃(b)=0.

There is no advance of a nonexistent row or assertion that the already tautological Ip(u)=0 supplies a new gate. The displayed scalar uses the nontrivial quartic fit and the measured ratio at the actual first mark.

At both 202751 and 202987 the six fixed proper labels split simply. The replay checks every ordered pair b,s, all fixed mass/cardinal units, the full degree eighteen and twelve before and after the exact division, and all earlier real guard polynomials at every residue phase. Every factor is reconstructed with its multiplicity; computing over its own verified field modulus includes all its conjugates under Frobenius. Specifically at each of the 360 projected phases per prime B̃ has full degree four, B̃(0), B̃(u), B̃(b), B̃(θ), κ and its coprimality with Λ are all checked. These are the true quotient denominators. Both indicated paid scalar residuals are nonzero on every phase. Fast mode uses polynomial extended gcd in the clock quotient, direct mode uses a four-by-four multiplication map and independent fixed interpolation and checks the entire alternate Fubini projection identity.

An actual r is integral at a place of its extension over either checked prime by the full unit-leading projection. All subsequent evaluations divide by checked units, and their Galois phases are complete. No residue for the actual fourth or fifth clock, or later target amplitude, is chosen. A true zero scalar residual would reduce to zero regardless of the order or integrality of the unmeasured individual coefficients, contradicting the verified nonzero result. There was no special case discarded at a marked pole or at parameter infinity. This excludes only the proper seventh repeating the later mark s, not the earlier target b or the whole ARR chart.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~

Exact finite arithmetic with python-flint. No native Lean theorem is asserted.
