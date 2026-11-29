# A true quartic contact excludes the balanced multiclock sole-ghost branch

Over any characteristic-zero field, the [balanced four-pair survivor](../ERK10-INVISIBLE-GHOST-BALANCED-REVERSE-FOUR-PAIRS.md) is impossible. In particular, in a hypothetical fourteen-stage strict explicit order-ten tableau with exactly one zero weight and entirely invisible original quadratic defect, if the actual reduced-reverse quadratic seed has at least two clock labels, then its pooled signed measure is **nonzero** (in fact it needs at least nine clock labels). One-clock reverse seeds and unbalanced multiclock seeds are not excluded here; the unconditional real interval remains 14–15.

## 1. Shared forward reduction, independent of balance

Write `e=e₂` for the true old grade-two ghost-axis indicator, `r=Ae` for its true grade-three outgoing column, and `u` for the actual quadratic defect of the restricted weighted transpose on the thirteen live coordinates. The [one-clock outgoing exit](../erk10-single-invisible-one-clock-exclusion/README.md) and [two-clock exit](../ERK10-GHOST-TWO-CLOCK-CROSSOVER-EXCLUSION.md) leave at least three active clocks for `r`.

In fact original `f₄=3` in every remaining sole-invisible candidate. If it were four, the [rank-four reverse cap](../ERK10-INVISIBLE-GHOST-RANK-FOUR-MULTICLOCK-EXCLUSION.md) allows only one or two clocks for `u`. With two, the exact live plane is `W₂=span(u,Cu)` and contains `r`; so at most two clocks could carry `r`. With one, `u,r` are independent, and `W₂=span(u,r)` cannot be clock invariant: an identity `Cr=ar+bu` would allow only the clock `a` outside the unique carrier clock of `u`. The [rank-four moving-plane exit](../ERK10-INVISIBLE-GHOST-ONE-CLOCK-NONINVARIANT-EXIT.md) applies. The [old cubic rank](../ERK10-SOLE-INVISIBLE-GHOST-CUBIC-RANK-TWO.md) and the genuine physical [early fourth/fifth contact](../ERK10-ZERO-INJECTIVE-INTERNAL-EXCLUSION.md#3-genuine-fifth-contact-and-use-of-the-pure-ghost-direction) now give
\[
 F_3=\langle e,r\rangle,\qquad F_4=\langle e,r,Cr\rangle,
\quad c_3=t\ne0,\quad c_4=c_5=p=2t,\quad r_3\ne0,\quad r_4=-4r_3,\quad
 \theta(r_5-r_4)=3p A_{54}\ne0,\qquad \theta=c_2.
\]
The calibrated coefficient in `Ar=γ(C−t)r` on the live rows is `γ=t/(3t−2p)=−1`. Moreover `F₅=e+r P₂+Kz`, where `z=A(C−t)r`. The first four listed vectors are independent since at least three distinct clocks carry `r`. The last vanishes through physical row 4 and is nonzero at physical 5: any multiple `rP(c)` vanishing at row 4 also vanishes at row 5, even if `r₅≠0`, since the clock is the same. Rank five is the paid old equality, not an extra premise.

For a multiclock `u`, `r=L(C)u` for a nonzero affine `L` by the exact live dual plane. If the clock masses `bu` pool to zero, the [balanced four-pair ledger](../ERK10-INVISIBLE-GHOST-BALANCED-REVERSE-FOUR-PAIRS.md) now gives exactly three uniform opposing active pairs at clocks `t,p,w`, with equal nonzero `r` within each; all other stages have `r=0`. A fourth, exceptional, two-row `u`-pair at `ζ` has `r=0` on both rows and nonzero total ordinary weight. Its label together with the clocks of the five single `u`-dormant stages are the **six distinct effective nodes**
\[
  0,1,\quad \text{four roots of } L_4(X)=42X^4-84X^3+56X^2-14X+1 .
\]
Here “effective” never deletes the uniform pairs from actual stage reads. Physical 14 is the unique effective row at 1; at 0 the effective origin may be the exceptional pair. Old 5 is a single dormant row at `p`, an interior node, and has genuine Simpson taps to old 1,3,4 of `p/6,2p/3,p/6`, with no ghost tap. The doubling certificate in the same ledger implies `t` is not a Lobatto interior node; also `t≠0,1` (if `t=1` then `L₄(2)≠0`).

## 2. Two actual primitive inputs force a second interior overlap

For the local calculation only, normalize `x=c/t, k=r/r₃, M=A/t`. Then old 3,4,5 have normalized clocks `1,2,2` and amplitudes `1,−4,0`. A tilde on a polynomial vector subtracts its true ghost reading times `e`: its model is unchanged, its numerical ghost entry is zero. Write `Jf(x)=∫₀ˣf(v)dv` and `Z=M(x−1)k`; optionally rescaling `A,c,r,z` here does not assert normalized order conditions on the fixed interval [0,1].

For `h=X(X−1)(X−2)`, the true primitive error on the live rows lies in `k P₁(x)`: this is the old `F₄` and the correction by `Me` is proportional to `k`. Its affine coefficient is fixed by the actual values at 3 and 4, as the ghost-zero input vanishes before and at 4. Thus
\[
 M\widetilde h = Jh(x)+(x-2)k/4,\qquad Jh(X)=X^2(X-2)^2/4
 \quad\text{on the live rows}.                                      \tag{1}
\]
Take the **first chronological live** clock outside the numerical set `{0,t,p}`; it exists since the effective nodes include the other three interiors. The actual input in (1) vanishes at every earlier stage, so (1) forces this stage to be active with normalized amplitude
\[
                 k_w=-s^2(s-2)\ne0,\qquad s=w/t.
\]
In particular `w∉{0,t,p}`. This equation applies to *both* members by the uniform-pair premise.

Let `P=X(X−2)(X²−6/5)`. For any monic quartic the true error on the live rows of its ghost-zero primitive is `k P₂ + αZ` by the exact old `F₅`. At the dormant Simpson row 5 its quartic error is `4/15` (the lower terms have no error); the genuine `Z₅=(1/3)(2−1)(−4)=−4/3`. Hence `α=−1/5`. As `Mk` is in `kP₁` on live rows and `M(x−1)k=Z` by definition, the corrected input
\[
                      g=\widetilde P+(x-2)k/5
\]
has true primitive `Mg=JP(x)+k P₂(x)`. Its grade-four input is zero at the ghost and at all earlier types: the origin, both uniform pairs at normalized 1 and 2, and the dormant node at 2. At the uniform `w`-pair, and for the model primitives, polynomial multiplication gives
\[
    P(s)+(s-2)k_w/5=\tfrac25(2s+3)h(s),\qquad
    JP(X)=\tfrac25(2X+3)Jh(X).                                     \tag{2}
\]

Consider the first **live r-dormant** clock outside `{0,p}`, with normalized value `v`. Until it, the only possible nonzero entries of either input `g, h̃` are at the uniform `w`-pair. Their ratio there is (2), including when just one member has occurred. At this dormant stage their actual primitives are `JP(v),Jh(v)`, and `Jh(v)≠0`. Comparing (2) forces `v=s`. Thus the first new dormant clock is itself `w`, after at least one uniform `w`-stage. It is a **single** dormant stage because `ζ` differs from all three uniform labels. It is nonterminal: otherwise at least two other interior effective clocks would already have to occur. Therefore `p,w` are distinct interior Lobatto roots. The remaining two are called `d,e₀`; in the origin-exceptional case we order them by first chronological occurrence.

## 3. Two strict seams have no algebraic Lobatto assignment

Return to the physical clock `X`. The actual normalized amplitudes on the three uniform labels are
\[
 k_t=1,\quad k_p=-4,\quad k_w=-w^2(w-p)/t^3 .
\]
For a polynomial `Q` of degree at most four put
\[
 \ell(Q)=(p-w)Q(t)/k_t+(w-t)Q(p)/k_p+(t-p)Q(w)/k_w .
\]
Then `ℓ(Q)=0` exactly when `Q(x)/k_x` is affine at the three uniform labels. Subtracting that affine multiple of `k` and the ghost reading times `e` gives a **genuine old grade-at-most-four** vector with model `Q`, zero on all three pairs and the ghost, and equal to `Q(c)` on every other live row, including both exceptional peers. In particular the quartic
\[
                       B=X(X-t)(X-p)(X-w)
\]
has precisely this type of lift, with no amplitude correction. Its only possible nonzero inputs are at `d,e₀,1` (including both peers of an exceptional interior).

There are two genuinely different strict cuts. If `ζ≠0`, it is one of `d,e₀`: choose a masked `Q` vanishing at `d,e₀,1`. Its only possible live support is at the three earlier single effective stages `0,p,w` from §2. If `ζ=0`, choose a masked `Q` vanishing at `0,e₀,1`, with `d` the earlier of the two remaining interior stages. Its only possible support is at `p,w,d`, through and including that first `d`. This covers a delayed second origin reading even after `d`. In both cases the true primitive of the lifted `B` is zero through every possible live support stage of the lifted `Q`, by strictness. Their weighted product costs `4+1+4=9`, hence
\[
                          I(Q):=\int_0^1 Q(X)JB(X)\,dX=0.          \tag{3}
\]

Let `F` be the monic cubic vanishing at the assigned three cut nodes. In particular `Q=ℓ(F)XF−ℓ(XF)F` is masked and vanishes there. Thus it is necessary that
\[
                      \Delta=\ell(F) I(XF)-\ell(XF)I(F)=0.          \tag{4}
\]
The two products of (4) over **all 24 ordered** assignments of the four distinct Lobatto roots to `p,w,d,e₀` are nonzero rational numbers. Here is a short exact proof, with no assumption selecting a special real or modular root. Work in the splitting ring of the characteristic-zero monic quartic `L₄/42` over the integers localized at 251 (invert the elements prime to 251). Its four roots are integral there. The only additional denominators of (4) are formal primitive integers through 10, numeric scales and `t,k_w`; they are units in each reduction above 251 because the degree-preserving split quartic has four distinct nonzero roots and all required gaps are nonzero. The permutation product is symmetric and rational and thus belongs to the localized rationals integral at 251. Reducing the full product, regardless of the labelling, gives respectively **156 and 157 modulo 251**, on split roots `15,94,158,237`. Neither can therefore vanish in characteristic zero, where all root specializations arise from that separable splitting field. In particular (4) is impossible in both cases.

[replay.py](replay.py) computes both complete 24-row determinants by finite polynomial arithmetic. The [stock Lean receipt](../../lean/RKCert/ReviewedNative/ERK10SingleGhostBalancedExit.lean) separately verifies (2)'s ring factorizations, the complete split and both full assignment sweeps by kernel reduction; the three finite checks have no axioms. The rooted flag, chronological and lifting reductions are the mathematical proof above, not a full tableau Lean formalization. The argument uses no order or positivity. Nonzero pooled `bu` costs at least nine distinct active clock labels by its eight paid scalar moments.
