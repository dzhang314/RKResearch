# At least six distinct ordinary clocks, and a seventh physical clock at a silent eighth

In characteristic zero, let a strict ten-stage SDIRK tableau have order at least eight with its sole nonzero quadratic defect at the ordinarily and reversely silent first stage. Suppose precisely eight stages have nonzero individual output weights and physical eighth is the other ordinarily silent row. **At least six different clock values occur among those eight ordinary stages. If exactly six occur, the silent eighth has a seventh, genuinely different clock.** A count here is a count of occupied sites with an individually nonzero original weight; we do not first discard sites whose aggregate weight cancels.

Together with the separate [eight-distinct ordinary coincidence result](../sdirk-eight-repeated-silent-eighth-eight-distinct-ordinary/README.md), [physical detected distinct-nine result](../sdirk-eight-low-reverse-degree-mixed-quintic-entire-eighth/README.md#a-physical-corollary-the-eighth-weight-cannot-vanish-in-the-detected-chart), and [undetected lower-support proofs](../sdirk-eight-undetected-five-active-silent-fourth-eighth/README.md#physical-scope-after-adjoining-the-known-counts), an ordered-field one-dirty-first tableau with b₈=0 must have eight nonzero ordinary weights on **seven** distinct ordinary clocks, or on **six** with c₈ separate. This packet proves the lower site count independently of the eight-site results or numerator shape. It does not exclude either surviving case or change the unrestricted real **10–11** stage interval.

## Three genuinely different ordinary sites require cubic amplitude

Use the [physical support argument](../sdirk-eight-silent-one-eight-reverse-vanish/README.md#physical-support-without-a-distinct-active-clock-assumption), [original-weight corrected suffix](../sdirk-eight-silent-eighth-entire-arithmetic-closed/TERMINAL-WEIGHT-ERRATUM.md#what-the-actual-reads-give), and the [two actual head laws](../sdirk-eight-silent-oneclock/README.md). They use actual matrix entries, not distinctness of all clocks. Write g=γ, z²=2 and

    a=gA,  b=gB,       A=2+z,  B=2−z (star) or 3+2z (arithmetic);
    x=1−g, c=x−gu,     r=c₈=x−2gu,       u³−4u²−u+2=0.

In particular w₁=0, w₈≠0 and u≠0. To recall the last genuine nonvanishings: with α=A₉,₈, the degree-one dual row gives A₁₀,₈=−(b₉/b₁₀)α, A₁₀,₉=(b₉/b₁₀)gu. The strict successor taps α and A₁₀,₉ cannot vanish by observability; the actual reverse read at eight is −2b₉guα. The genuine inverse-column and reverse comparison give the displayed r and cubic before fitting any reverse scalar. In particular k=1+2u−u²≠0. The actual affine reverse row is bᵢhᵢ=μ(cᵢ−r)wᵢ with μ≠0, as its root is r and a literal active nonzero front prevents the zero polynomial. Both actual front amplitudes are nonzero, and both terminal amplitudes are nonzero since their original w/b ratios are −g²k,−g² and their clocks differ from r. All four physical weights are ordinary in this placement.

Let q count the **distinct** ordinary site labels at which at least one active h is nonzero. Then **q≥3**. Otherwise the two-element sets {a,b} and {c,x} coincide. Comparing differences gives u=±(A−B) in Q(z). The irreducible cubic for u (rational-root test) has no root in this quadratic field. This argument permits one genuine head/end coincidence. None of a,b,c,x is r, since every ordinary site copy at r has h=0.

## Six or fewer occupied site values

Let m be the number of ordinary clocks. At least four are needed by the nonsingular 4×4 ordinary Hilbert Gram. If the number of *all* nonfirst clock labels is ≤6, the six paid zero moments Σwᵢcᵢʲ=0, j=0,…,5, make every grouped w mass zero by Vandermonde, even with signs or canceling ordinary masses. Because w₈≠0 this forces r to occur at an ordinary stage. At each ordinary site e≠r one then has Σₑ bᵢhᵢ=μ(e−r)Σₑ wᵢ=0. Thus each of the q nonzero-h sites must have **at least two** individually ordinary copies. There are only 8−m copies beyond one per occupied label.

* At m=6 with r ordinary this would require at least three extra copies, but only two are available.
* If m≤5, even a putative separate r gives at most six all-nonfirst labels, so the argument forces r ordinary. For m=5 there are only three extra copies, hence q=3. For m=4 there are at most three nonzero-h labels because r is one of the four and cannot contribute; again q=3.

Consequently when m≤5, the four actual front/end pegs a,b,c,x occupy exactly three locations: precisely one of the two heads p∈{A,B} coincides with the last or with the ninth peg. (Two coincidences were already excluded.) Along with r these give **four distinct ordinary labels**. Every remaining ordinary label, if any, is a single new *clock value*, regardless of the number of physical rows there.

## Signed masked rank one fails in the original field

Set j=0 when g p=x, j=1 when g p=c. The actual overlap gives gδ=1 where δ=1+p+j u; there is no division by an unproved clock difference. Write q* for the other normalized head. The four known labels, in units of g, are

    q*, δ−1−u, δ−1, δ−1−2u.

Let N(Y) be the product of their four original linear factors, and I(Xᵏ)=1/(k+1). For i=0,1,2 put Mᵢ=420 I(XⁱN(δX)). By ordinary quadrature the integrands have degrees only 4,5,6. They vanish at all four known sites. On at most one further site the three weighted values have the form t,zt,z²t. Therefore necessarily M₀M₂−M₁²=0, even if there is no further site or its signed mass vanishes. Neither a masked moment nor an individual or grouped output weight is inverted.

In fact this determinant is nonzero in **every one of the eight full algebraic cases** (two head laws, two head choices, two physical termini). With coefficient order 1,u,u²,z,zu,zu² it belongs to the integral quotient by z²−2, u³−4u²−u+2. For instance on arithmetic, B coincident with the ninth peg, its coefficients are

    [9036580, −1348186, −913416, 6144992, −890736, −141554].

Its norm to Q is −262650184633482227086512075622400. The [complete original-field receipt](full-exact.txt) gives all eight nonzero norms, not just a numerical or modular sign. These statements hold for every conjugate of either literal sign and every root u; no chosen real roots or reductions of tableaux occur.

## What survives at exactly six ordinary labels

The only possible remaining six-label case has separate r. On the resulting seven distinct labels, D₇=(X−r)D₆, the true w aggregate is nonzero at r. Its six vanishing moments force a **nonzero constant** cardinal numerator. Therefore there is a single λ≠0 with

    D₆′(e) Σ_{cᵢ=e} bᵢhᵢ = λ

at every one of the six ordinary labels e (the nonzero scale μ has been absorbed). In particular each has at least one nonzero ordinary h, even if some ordinary masses cancel. This necessary condition does not solve that remaining branch.

## Reproduction

Run `python -Bu certify.py` using python-flint 0.9.0. It expands the actual normalized quartic; forms each scaled moment and determinant in the original integral algebra; computes the norm independently by a six-dimensional multiplication determinant and iterated exact resultants; and constructs and checks a polynomial inverse identity det·adj=Norm. Run `python -Bu direct.py` with the standard library alone for an independent reconstruction in the primitive element t=z+u. In that sextic field the second program computes the *physical* (unscaled-clock) four-node mask at seven rational sample points, integrates it with the seven-point closed Newton–Cotes rule (verified through degree seven), and restores the known nonzero scale 420 δ⁴ to each moment. All tensor-to-primitive coordinates, unit identities and exact rational norms agree.

The [Init-only, module-first Lean file](../../lean/RKCert/ReviewedNative/SDIRK8SilentEighthLowerOrdinaryClockCount.lean) verifies the eight actual integer quotient multiplications M₀M₂−M₁² and the eight products with their inverse-norm witnesses. All eight theorems are publicly imported by a separate consumer using `python stock.py LEAN EMPTY_DIRECTORY` on 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1. These are characteristic-zero arithmetic receipts, not a claim of an end-to-end RK flag formalization.
