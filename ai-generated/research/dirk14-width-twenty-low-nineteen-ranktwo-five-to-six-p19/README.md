# DIRK14: the non-Lobatto 5→6 chronology is impossible in the eight-clock rank-two chart

## Necessity and exact scope

Use the real width-twenty last-double equal-support f5=3 zero-ξ-pool, eight-active-clock rank-two chart. The scalar θ parametrizes the seven distinct nonzero active nodes as roots of W_θ=J7+θ J6, even when the ordinary origin pool vanishes. Keep only θ≠−1. Assume the first observable proper clock r (actual zero-u group appearance or true completion of both different-u groups) has exactly five distinct proper active classes present by its event, and the second distinct observable proper clock is present in a prefix with exactly six proper active classes. The two endpoints are nonzero. The first event need not be the debut of clock r itself. The phrase 5→6 describes the distinct proper-class counts at the two physical events, not their stage indices.

At the first event let a,b,c,d be the other four already-present proper clocks. Clear both full true F6 mask classes from the scalar polynomial
    P(x)=x(x−r)(x−a)(x−b)(x−c)(x−d).
After clearing, all original physical inputs and outputs of A are zero through that first prefix. The genuine F7 discrepancy is head u times a polynomial of degree at most three on active coordinates; a zero-u raw or both members of a completed active pair force its scalar evaluation to vanish at r. Thus J_r(P)=0 is necessary, with exact degree six and no stage diagonal division.

At the second event there is one omitted proper class τ. Its full active class indicator equals the degree-seven scalar cardinal on the eight active clocks with both genuine masks cleared. For its F8 primitive error, the active paired signed profiles annihilate P2 by M5=L+ξP2(C); they are exactly the nonzero Γ profile times P4 (Γ annihilates P6). Subtract those actual uP4 lifts to leave a pair-constant remainder, The pair-constant remainder has zero value at the origin: both the pure grade-eight input and the subtracted actual u terms vanish at the literal first row. Its ordinary moments through degree five therefore constrain its seven proper values to the scalar v line, with the proper ordinary pools nonzero. At each observable endpoint the actual one- or two-row readout kills the u part and has zero taps into the absent class τ by the actual physical prefix. Hence the usual scalar comparison role ({r,s},τ) vanishes. On the proper hull v_r is proportional to rJ6(r) by the checked scalar cardinal identity, where adjacent J6 and J7 have no common root. Therefore Π(θ)=0, and θ≠−1 gives Q(θ)=0 for the canonical irreducible degree-120 Q, not just a special reduction.

The exact calculation checks all 105 roles and finds no zero, excluding this precise non-Lobatto 5→6 chronology. It does not justify excluding first event at six, second at seven, exact θ=−1, a general tableau from a scalar role, or the remaining live signed-pool chart. It applies to λ=0 zero-u events and λ≠0 completed-pair events in the stated normalized chart. This uses exact finite-field arithmetic, not Lean.

## Exact p19 ancestry and enumeration

The pure comparison proof gives a place of the field Q(θ) for any characteristic-zero Q root, with integral θ reducing to t=14+4u, where u²−u+2=0 over F19. This comes from the simple local root of Q and irreducibility; extend that place to the field of the actual proper roots. It does NOT transport the real physical order. The fixed leading coefficient 6435 of W_θ is a unit at 19; all seven actual proper roots are integral and reduce to seven distinct nonzero roots of W_t, because the pinned relative factorization is squarefree of type (1,1,2,3) over F19². Its splitting field has degree lcm(1,1,2,3)=6 over F19², hence absolute degree 12. The replay chooses one base embedding into F19^12; the other is related by Frobenius, so a zero of an F19-defined endpoint polynomial cannot be lost by that choice.

Reduce J_r(P)=0 in this field. It is polynomial in the selected five distinct clock values, with denominators only 1 through 7, all units. The five-role choices are an endpoint index and an unordered four-subset of the other six indices, exactly 7 binomial(6,4)=105. Enumerating all means there is no further assumption on which actual selected labels fall in which residue factor or on chronology surviving reduction. No enumeration of field elements, factorization of a new characteristic-zero norm, field lifts, or arithmetic at other places is needed. A zero role would be a residual rather than an exclusion. The replay identifies the seven field roots and reports every zero role, so the successful result can be checked without relying on root order.

For a direct check against the primitive evaluate the exact homogeneous polynomial
    H(r,e1,e2,e3,e4) = −10r^4 + 14e1 r^3 − 21e2 r² + 35e3 r − 70e4,
where e_i are elementary symmetric functions in a,b,c,d. Integration gives J_r(P) = r³ H/420. Thus compute P by polynomial multiplication and compare its coefficientwise primitive with the expanded form in every role. No division by r is introduced, even though distinct and nonzero roots are verified.

## Pinned inputs

packet<TAB>manifest_sha256
dirk14-width-twenty-low-nineteen-eight-ranktwo-groups-and-first-five	63e41cf10ba99aa4ba54b27ce3ae18a618ccd9dafebd8c39ccec2a604e58fb97
dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-parametric-chronology	4e4385ad36a17f8b4ba37f692a160ae14456eeffa9e578bfa9bd5ef5c2f30a45
dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-comparison-norm	b0f149426965e78bd56daa3d39c60937237b21c5a8ff8a37fbe5db6c00f361c5

The group's pure scalar comparison argument above is self-contained for these pins. If the separate causal chronology note is published, its matching theorem may be pinned instead of reproving its F8 paragraph. The replay is bounded to one process for at most 12 seconds and uses only the field and factorizations above. Coordinates of roots depend on the chosen field generator; the zero list does not depend on the generator except for relabeling.


## Replay

Run from this directory with Python and python-flint:

~~~sh
set -o pipefail
sha256sum -c SHA256SUMS
sha256sum -c JOIN_INPUTS.sha256
python3 -B ../../tools/verify-inputs-v1.py .
timeout 12s python3 -B replay.py .. | sed '/^lift-compatible distinct roots:/d' | diff -u replay.expected.txt -
~~~
