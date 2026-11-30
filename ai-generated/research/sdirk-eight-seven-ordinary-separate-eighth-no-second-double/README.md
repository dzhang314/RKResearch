# The unique ordinary double cannot be physical second

In a strict ten-stage order-at-least-eight tableau with only the ordinarily/reversely silent first quadratically defective, let physical eighth be the other ordinarily silent row, situated at a separate clock, with eight individual nonzero ordinary weights on seven distinct occupied sites. Assume the named sites 2–5 and 9–10 are pairwise different. Then **physical second is not the ordinary double**, whether its other occurrence is physical 6 or 7. The algebraic result holds in characteristic zero. It neither assumes nor proves the corresponding result at the other fixed early clock, and changes no unconditional stage bound.

## True independent chronological calibration

Use the [six-peg signed singleton and kernel identities](../sdirk-eight-seven-ordinary-separate-eighth-no-terminal-double/README.md#the-six-pegs-and-two-necessary-simultaneous-interpolations) and [marked fifth-slope construction](../sdirk-eight-seven-ordinary-separate-eighth-no-fourth-double/README.md). The first ordinary pegs A,B are kept in their physical order throughout: A=2+2v, B=2−2v or 3+4v, and the literal tap m=0 or (1+6v)/2. The actual head amplitudes are h_A=(A−1)/2 and h_B=(B−1−m)/2. In **this** proof the kernel evaluates at d=A/U, while the two singleton anchors are the *other* initial peg p=B and the actual fourth peg s. The actual fourth singleton amplitude is H(s), not a normalized or necessarily nonzero value. The remaining calibrated singleton is y (physical fifth), with true e h_y=n and un-divided fifth graph Q=0. The ordinary ninth and last peg c,x are two genuine singletons with 2h(c)=κh(x). None of the singleton formulas are applied to the doubled A or to the separate eighth.

To state every division, put g=s−p, E=(y−p)(y−s), U=1+θ. Extend the two-anchor Vhat,Bhat,J definitions to these singleton anchors with h_p,H(s), retaining chronological head/tap data from the original H. The numerators of F,T,C are respectively
```
g n W_y − e Vhat(y),
2 Vhat(c) W_x − κ Vhat(x) W_c,
g Bhat(c) W_c − J Vhat(c)².
```
Their exact divisors are U E g, U²g, U²g³(s−c)(c−p), respectively. In particular neither the fourth amplitude nor the A-type fifth slope e is paid: losing either does not lose a true solution.

For M=L,K let l(M)(z)=(s−z)H(s) M_p+(z−p)h_p M_s, D(M)=g h_p H(s)e M_y−n l(M)(y). Let Z=D(K)L−D(L)K. The actual pencil B satisfies l(B)(z)=g h_p H(s)V(z) as a **polynomial identity**, since B=hV at both singleton anchors and V is affine. This identity is still true when H(s)=0 without any division. Hence D(B)=0; Z is proportional to B or zero. The terminal identity 2Z(c)l(Z)(x)−κZ(x)l(Z)(c)=0 is therefore necessary also at the full row-rank loss, at a zero fifth slope, or at H(s)=0. Its exact divisor E²g³ gives the parent S. All divided clock gaps are genuine units under the six-distinct-peg assumption, and every division multiplies back in the original coefficient ring. The (θ,s,y) source degrees of Q,F,T,S,C are (4,2,2),(14,4,2),(21,4,4),(28,13,6),(29,6,4).

## Original nested degree, earned factors and specialization

The [fourth-peg packet](../sdirk-eight-seven-ordinary-separate-eighth-no-fourth-double/README.md#separate-original-inner-grade-proof-and-complete-outer-heights) explains the nested height and finite-place implication, but its numerical dimensions and receipts are not assumed here. In this run the original arithmetic planes f,t,b,c₀=Resᵧ(Q,F/T/S/C) have (θ,s) grades (36,11),(58,16),(80,36),(74,20). This conclusion is proven in the original coefficient order: the coefficient bit bounds 146,224,359,272 for the four inner Sylvesters are smaller than the 361-bit product of 12 completely split primes, with all six conjugate pairs at each. This separately detects both the missing upper s coefficients and the retained top coefficients.

For each star law, specialize the actual fifth Q into either y=(3s−1)/2 or h(θ)(s+y)=n₀(θ) with gcd(h,n₀)=1, as in the preceding proof; h is the monic quartic θ⁴−16θ³+126θ²−536θ+1001. In all cases define H=Resₛ(f,t), J₁=Resₛ(f,c₀), J₂=Resₛ(t,b). Their common physical zero implication needs neither a unique y nor a nonzero fifth slope.

| law | nominal / true θ degree H | paid factor and degree | reduced grades J₁,J₂ |
|---|---:|---|---:|
| star alternate | 217 / 211 | none; 211 | 279, 563 |
| star cubic-clock | 361 / 355 | h²⁰, giving 275 | 439, 1027 |
| arithmetic | 1214 / 1202 | none; 1202 | 1522, 3324 |

No U factor is canceled from the univariate height here. All coefficients through the nominal bound, including every leading zero, are recovered in the original degree-six order Z[2v,u] by the complete split-conjugate interpolation/CRT with twice the proved integral coefficient bound. For arithmetic the bound is 27! N(f)¹⁶ N(t)¹¹, 4888 bits versus a 4891-bit modulus from 163 primes. For alternate/cubic star, the corresponding bounds are 692/1097 bits and the moduli 721/1111 bits (24/37 primes). Every coordinate divides and multiplies back by the stated monic physical factor. Each paid leading coefficient is nonzero at each proof place (1031,279,316) and (5023,849,3020); the reduced paid H and J₁+J₂ have gcd one. Only θ must specialize there because its normalized original monic relation is integral. In particular this covers all real embeddings without assuming any physical tableau entries reduce.

Run `python -Bu certify.py`, `python -Bu direct.py`, and `python stock.py LEAN EMPTY_DIRECTORY` with python-flint 0.9.0. The direct control repeats literal stage taps and omitted/full-node quadrature at both signs of v at two other primes, 65521 and 65519, then uses held-out trivariate interpolation, independent original-minor constructions, and scalar fixed-grade Sylvesters to reconstruct all three full heights and the exact paid remainder. The [stock Init module](../../lean/RKCert/ReviewedNative/SDIRK8SevenOrdinaryNoSecondDouble.lean) checks six bounded packed Bézout identities including a separate public importing consumer in the replay. The Lean scope is the arithmetic receipts, not the full tableau implication.
