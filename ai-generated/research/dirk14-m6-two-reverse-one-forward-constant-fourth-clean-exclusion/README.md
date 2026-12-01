# Original real DIRK14 M6: the first proper clean cannot be the fourth regular-constant scalar debut

**Exact conditional exclusion.** For the original real order-14 ordinary lower triangular width-19, full-E11 M6 gain with (k,z)=(2,1), nonzero numerical q pool, f5=3, constant forward factor, nonzero q coefficient of bw, and zero local e read of the true w², the sole proper clean cannot occur as the fourth nonzero compensated forward scalar site. Thus the first four such sites are heads. This does not exclude a later clean, a nonregular shared root, another core dimension, or unrestricted width 19. Raw repeats of the proper clean and zero-clock clean are not erased or assumed absent.

Use the [actual finite first-three proof](../dirk14-m6-two-reverse-one-forward-constant-first-three-finite/README.md). It gives the causal compensation by the single actual h mask, earliest representatives of the tested linear class profiles, and first three distinct nonzero head clocks u,v,z. The sole proper clean clock a is a fixed root of shifted-Legendre derivative D, and the head value has fixed quintic profile P proportional to D/(x−a). Use its literal scalar clock units for the primitive Jp. The first-three proof binds r=v/u, H=1+r²−4r, g=−r(1+r), z/u=g/H with u,H nonzero and r≠0,1, and its genuine equations F₁(r,u)=F₂(r,u)=0. These equations are about the actual physical quotient bank, not an unconstrained numerical fit.

## 1. An additional true scalar primitive at the fourth clean

Write p₄=x(x−u)(x−v)(x−z). In the compensated bank it vanishes on every scalar input coordinate strictly before a possible fourth clean: at all three earlier nonzero head labels, at clock zero even if repeated, and on the compensated masks. The same is true of x p₄. The actual primitive errors for degrees four and five are in the projections of F5 and F6, respectively, including the lower compensating A H term. They are zero on the clean because its genuine head and mask profiles are zero. Only true F6=U_f+wP₃ is used at the second degree; no grade-eight commutator is asserted.

Therefore at the candidate fourth clean the only possible tap in each advance is its own diagonal entry: the two outputs are δ p₄(a)=Jp₄(a) and δ a p₄(a)=J[xp₄](a). Eliminate δ **without dividing by p₄(a)** to obtain

    J[(x−a)p₄](a) = 0.

Hence this necessary gate also holds if the clean clock repeats one of the head labels. If s₁,s₂,s₃ are the elementary symmetric sums of u,v,z, direct integration gives the left side as

    −a³/60 · [2a³−3a²s₁+5a s₂−10s₃].

Using a≠0, substitute v=r u, z=g u/H and multiply by H. The resulting independent polynomial equation is

    F₃(r,u) = 2a³H − 3a²((1+r)H+g)u
              + 5a(rH+(1+r)g)u² − 10rg u³ = 0.

## 2. The guarded characteristic-zero lift

Use the exact polynomial definitions of F₁,F₂ from the first-three packet, not evaluations of a rounded real sextuple. Set R=Res_u(F₁,F₂), S=Res_u(F₁,F₃), with padded u degrees (5,5) and (5,3). Their r degrees are bounded by 85 and 33: the respective coefficient degree bounds are 6,11,3. Any actual common finite u kills both determinants even if a leading coefficient drops at that r.

Over the characteristic-zero fixed field, S has the exact divisor r⁶(r−1)³, in the sense that division gives a polynomial, not necessarily a squarefree quotient. The (r−1)³ factor follows from F₁(1,u)=0 identically and the three F₁ rows of its Sylvester determinant. For r⁶, the coefficient lower valuations in ascending u are (0,1,2,3,3,3) for F₁ and (0,0,2,2) for F₃: in particular rH+(1+r)g=−6r² and −10rg=10r²(1+r). In the 8×8 padded Sylvester determinant the three F₁ lists have shifts 0,1,2 and the five F₃ lists have shifts 0,…,4. A term picks one entry at each row and column. The minimum total valuation of the possible assignments is 6, as verified by the transparent recurrence in the replay (missing entries have weight above all eligible minima). This is a lower bound in characteristic zero, not a guess based on modular factorization. Put S₀=S/[r⁶(r−1)³]; division by these monic integer factors preserves integrality at the chosen places. Our actual r is neither 0 nor 1, so it would kill S₀.

Use P=D/(x−a) for the arithmetic; rescaling P multiplies determinants by nonzero scalars and does not change any required zero. Each listed prime has six distinct roots of D in its residue field, leading 429 a unit, and the exact P coefficients are integral at every place over it. For each of these six reduced choices, the computed degree of R is **85, the maximum possible before reduction**. This certifies that its characteristic-zero leading coefficient is a unit at that place. Divide by it to obtain a monic polynomial integral at the place. If an actual real r killed R, it would be algebraic and integral at an extended place, so its residue would kill the reduced R. If it also killed S₀, the residue would kill the reduced S₀. On all six choices the two reduced polynomials are coprime. This rules out every allowable characteristic-zero r, even if its reduction is 0 or 1. We do not infer a lift or exclusion merely from common-root counts in a split field before removing the exact divisor.

## 3. Consequence for the next genuine boundary

The necessity F₃=0 is impossible, so a fourth clean is excluded. Taken with the first-three packet, the first four nonzero scalar sites really are heads. This exactly identifies a useful later condition but does not yet settle it. If the sole proper clean is the fifth nonzero scalar site and t is the fourth actual head clock, use p₅=(x−t)p₄ and its degree-six clock multiple. The same ordinary pure grade budget, now F6,F7, gives

    J[(x−a)(x−t)p₄](a)=0.

The denominator J[(x−a)p₄](a) is nonzero for every admissible first triple by the exclusion above (before making any fifth assumption). Thus the **fourth head clock** in that fifth-clean case is forced to be the exact ratio J[x(x−a)p₄](a)/J[(x−a)p₄](a). Whether that forced t satisfies its own true fourth head advance and the rest of the later tableau is not claimed here.

## 4. Replay

The default stdlib backend evaluates fixed-degree Sylvester determinants and reconstructs their degree-bounded polynomials by exact finite-difference interpolation in each split field, including the sampled degree drops. The optional FLINT backend builds the bivariate polynomials directly and extracts their resultants. In both mode the full coefficient vectors are compared for each a and each prime; both checks verify gcd(R,S₀)=1. The replay's observed deg S₀=22 is diagnostic only and is not used as an unproved lift hypothesis.

~~~sh
bash replay.sh
bash replay.sh both       # with python-flint in this environment
sha256sum -c SHA256SUMS
~~~

The direct pin is the true first-three source. No new Lean theorem or unrestricted stage result is asserted.
