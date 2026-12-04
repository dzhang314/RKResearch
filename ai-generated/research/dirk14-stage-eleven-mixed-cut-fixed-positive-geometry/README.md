# The stage-eleven order-fourteen cut is not implied by the stage-twelve cut

The pinned twenty-stage method of exact order twelve pays both previously known front-cut scalar identities. At the cut one stage earlier, however, a new scalar obstruction excludes order fourteen for **its entire regular nine-node scalar geometry**, irrespective of the six rough abscissae, pole, or seven-site reverse construction. This applies to the front model and twelve-stage census below; it is not a DIRK stage bound. The previously constructed tableau and its exact order-twelve statement stand.

Assume the first twelve physical stages contain the origin, two independent hidden stages already present before the final stage of the prefix, six distinct nonzero-mark roughs, and the three distinct internal measured sites. The remaining eight contain seven other distinct roughs and the terminal measured site at 1. Let P be the monic virtual quartic, Ω_z the nonzero quadrature masses at its four roots z, M₀ the monic hull of 0 and the three internal measured sites, and Q the affine pole divisor. All required physical/virtual/pole separations are as in the preceding packet. Assume genuine forward columns 𝒫₆+g𝒫₃ and the two hidden coordinates through grade six, and a genuine zero-model adjoint bg of cost three, with g=P/Q on roughs and zero on ordinary measured stages. Thus b times a degree-five scalar polynomial is a context of cost at most five, and bg times a cubic is a zero-model context of cost at most six. Also assume the regular cardinal support identity −κQ(z)²/[P′(z)B₆(z)B₇(z)]=Ω_z. Here B₆ and B₇ are the early and late monic rough hulls.

Let L₀ be the first scalar cut functional of the predecessor and k_z=L₀(P(X)/((X−z)P′(z))). The paid stage-twelve condition on cubics gives B₆(z)=ηQ(z)R_z, with R_z=−M₀(z)/(P′(z)k_z), η nonzero. At the specified branch all four k_z are nonzero and L₀ and its X-shift are independent on quadratics (a nonzero two-by-two minor is printed). These are hypotheses in the general argument. They are earned for the pinned scalar example, not imposed on all DIRK methods.

## Proposition 1: a measured site m at stage twelve

Define a polynomial Π of degree at most five by its four values k_z/[Ω_z M₀(z)], together with Π(1)=Π(m)=0. These six distinct evaluation points uniquely determine Π. The support and paid primary identities imply

    B₇(z)/Q(z)=(κ/η) k_z/[Ω_z M₀(z)].

Consequently ρ=((η/κ)B₇−QΠ)/P is a polynomial of degree at most three. The row b(Π+gρ) vanishes on all seven late roughs, on m, and on the terminal. Thus it is supported on the first eleven physical stages. Its scalar model is Π. In contrast, using only the pure row b(1−X)(P−gQ) misses this mixed row.

Let M=M₀/(X−m) be the hull of the measured sites in the first eleven rows. Seek a forward vector with scalar model M S, S of degree ≤3, that vanishes on those eleven coordinates. Remaining hidden entries may be canceled by the two independent hidden columns. On the six early roughs one must interpolate −Q M S/P by a cubic; the two top coefficients of six-point interpolation vanish exactly when the two corresponding cardinal sums vanish. Taking residues transfers the sums to the four virtuals with zero residue at infinity, since even for XS the numerator has degree at most eight against the degree-ten denominator P B₆. Using the primary hull values reduces them, up to nonzero scaling, to

    μ(S)=Σ_z k_z S(z)/(z−m),    μ(XS).

The converse matters: when both vanish the required cubic exists. Therefore every cubic S in that joint kernel supplies a genuine right vector supported strictly after stage eleven, with grade at most six. The cut forces its evaluation against b(Π+gρ)A to be zero. The left row costs ≤6 and the single extension and right vector cost 1+6, so rooted order fourteen identifies that zero with

    Λ(S)=∫₀¹ Π(x) ∫₀ˣ M(t)S(t)dt dx.

It follows that Λ must be in the span of μ and μ∘X on cubics. This is scalar-only: neither the later physical rough clocks nor their fitted adjoint coefficients appear. The useful identity μ(XS)=mμ(S)+L₀(S) follows by cubic cardinal interpolation.

For each of the three possible last measured sites, **all four** three-column minors of these three functionals are strictly nonzero. cut11.py checks every minor and independently recomputes μ as the ordinary integral of Π M S using the exact positive scalar rule, and Λ by the nine-node quadrature as well as by direct primitives. No normalization by a possibly zero minor is used.

## Proposition 2: a rough site u at stage twelve

This is a different obstruction; none of the preceding mixed-row minors is used. Now all three internal measured sites are among the first eleven. The row b(1−X)(P−gQ), of cost at most five and scalar model (1−X)P, is supported on those eleven. Write B₅=B₆/(X−u) for the five roughs in that prefix and take p=M₀ S for quadratic S. To cancel p on five sites by g times a cubic requires just the vanishing of the top coefficient of five-point interpolation. Denote the resulting functional by ν₅; similarly ν₆ is the stage-twelve cardinal functional. Directly, B₆′(t)=(t−u)B₅′(t) at these five sites, and the sixth summand vanishes, so

    ν₅(S)=ν₆((X−u)S).

For every S in ker ν₅ the hidden entries can be canceled too. The supported row and grade-six vector then force L₀(S)=0, already at rooted order thirteen (costs 5+1+6, plus the output root). Thus L₀ on quadratics lies in span(ν₅). The *stage-twelve order-fourteen* condition also asserts L₀ proportional to ν₆ on cubics, with a nonzero multiplier. Together these facts make L₀ on quadratics proportional to L₀∘X−uL₀, contradicting the verified independence of L₀ and its X-shift. This also handles ν₅=0, which would force L₀=0 on quadratics. We do not claim that the stage-eleven argument by itself excludes order thirteen.

Under this census and the stated placement of the hidden stages and origin, propositions 1 and 2 cover every possible stage twelve. The result concerns genuine order-fourteen conditions only under the indicated graded and residue assumptions. Moving an internal measured stage outside the first twelve, changing the scalar rule, or abandoning this regular support model is not excluded. Run python cut11.py with python-flint and the pinned sibling packets; compare expected.txt.
