# Three exact active-repeat patterns at nine reverse clocks

In the [sole-invisible, unbalanced multiclock branch](../erk10-single-invisible-balanced-exclusion/README.md) of a strict fourteen-stage, order-ten explicit tableau over a characteristic-zero field, suppose precisely **nine** distinct physical clocks carry the actual reduced-reverse quadratic seed `u`. Let `r=Ae₂`, `z=A(C−t)r`, `I` be the thirteen live physical indices, `N=I∖{14}` the twelve nonterminal live indices, and use `t=c₃≠0, p=c₄=c₅=2t, r₃≠0, r₄=−4r₃, r₄≠r₅, z₄=0, z₅≠0`. Exactly the following **necessary** alternatives remain; no one of them is asserted realizable.

1. Nonzero coefficient of `z` in the terminal trace: either all nine u-active labels are active singletons, or precisely three are nonuniform physical active pairs and the other six are singletons. In the latter case all twelve nonterminal live rows are active, one pair is physical 4,5, and `r=λC u` on the live set. In the singleton case physical 5 is dormant, and all three nonterminal dormant rows have distinct numerical clocks with nonzero cubic-response values.
2. Zero coefficient of `z`: exactly one **triple of three distinct nonzero r readings at p**, including physical 4 and 5, and eight active singleton labels. The sole nonterminal dormant row is at a second marked root `a` of `H=XL₄`, distinct from the interior root `p`. If `a=0`, this dormant is physical 1; if `a` is interior then the origin is active, and `r=λC u`. An additional localized old pure axis of grade five exists at the p-triple.

Here “active singleton” permits a separate dormant row sharing its clock; in particular the doubled old `p` is not silently discarded. The one-clock reverse alternative, other numbers of active labels and other zero-weight topologies are separate.

## 1. Rank and variance at the actual stage fibres

Write `r=L(C)u` with `L` a nonzero affine-or-constant polynomial. The old `F₅` and the [terminal indicator](../ERK10-FOURTEEN-STAGE-EQUALITY.md) give on **every** row of `N`
\[
                        H(c)=T(c)r+\beta z,\qquad \deg T\le2.        \tag{1}
\]
All true ghost components have been removed; `H=XL₄`, `L₄=42X⁴−84X³+56X²−14X+1`. Since the ghost and terminal numerical axes both belong to old `E₅`, the ordinary annihilator on `N` is exactly `bu P₂(c)`, not a projected row with nonzero discarded coefficients. No such nonzero row can be supported just on one clock fibre: its quadratic multiplier would vanish on the eight other active labels. Consequently the restriction of `E₅` to every single nonterminal fibre has **full local rank**. Its columns there lie in `span(1,r,z)`. If `β≠0`, (1) reduces them to `span(1,r)`.

Let `D` be the monic hull of the nine active labels. As in the [unbalanced reconstruction](../erk10-single-invisible-unbalanced-singletons/README.md) the local pools have the form
\[
   \nu_x=\sum_{c_i=x}b_i u_i=P/D'(x),\qquad
   \eta_x=\sum_{c_i=x}b_i u_i r_i=P R(x)/D'(x),\qquad \deg R\le3,
\]
where the **constant** `P≠0`. Hence every pooled active mass is nonzero, and at every active singleton the actual `r_i=R(c_i)`. On all nine labels the discrepancy masses
\[
                    V_x=\sum_{c_i=x} b_i u_i(r_i-R(x))^2
\]
annihilate `1,X`: expand the square, use the local means and the paid `bu r²,bu C r²` tests, and note that `R²,XR²` have degrees at most seven. At an active pair with differing `r`-amplitudes, `V_x≠0`: multiplying by its nonzero sum `ν_x` gives the product of the two nonzero `bu` weights and the squared difference.

If `β≠0`, a nonterminal fibre has at most two rows and any double must differ in `r`. Thus the local variance is nonzero at every active pair. There cannot be just one or two such pairs by the two pooled tests; no more than three fit in twelve rows at nine labels. Three active pairs consume all twelve, so the origin is active, `L(0)=0`, and old 4/5 form a pair. No pair can occur at clock zero in that case as its two `r`-values would agree there.

If instead all nine are active singletons, `E₅|_N=P₅(c)+r P₂(c)` by (1) (here `P_j(c)` denotes the vector space of clock polynomials through degree `j`, not the nonzero constant `P` above). On the active rows `r=R(c)` and these evaluations are precisely polynomials through degree five. Every vector zero on these nine rows is therefore `(R(c)−r)S₂(c)` on all of `N`: after substituting `R`, the resulting degree-five-or-less polynomial has nine roots. Such vectors span all three nonterminal dormant coordinates since `dim E₅|_N=9` and the active restriction has dimension six. The three dormant labels must thus be distinct with `R(c_i)≠0`.

## 2. Zero terminal coefficient: one compulsory triple

Assume now `β=0`. From the different actual `r₄,r₅` at `p`, (1) implies `H(p)=T(p)=0`, so `p≠0` is an interior Lobatto root. Write `G=H/(X−p), U=T/(X−p)`. The case `T=0` is impossible: nine distinct nonterminal active labels cannot all be roots of `H`. Multiplying (1) by the local `bu` masses gives `TR=H` at the nine labels and hence polynomially by the degree bounds. Thus `UR=G`. The degree-four `G` and degree-at-most-three `R` force the affine `U` to be genuinely linear, proportional to `X−a` for another simple root of `H`. Therefore up to a nonzero scale
\[
                 R(X)=H(X)/[(X-p)(X-a)] .
\]
Outside `p,a` the actual `r=R(c)` on every nonterminal live row. The nonzero clock `t=p/2` is not any `H` root by the fixed Lobatto doubling certificate, so `r₃=R(t)`.

The exact inequality `R(p)+4R(p/2)≠0` holds for every one of these sixteen assignments. For monic `R`, let `p` range over all four interior roots and `a` over the other three and zero. The product of this expression over the sixteen ordered choices is rational and integral at 37, since the quartic is monic after scaling by the 37-unit 42. In the complete degree-preserving split at 37 the four residues are `6,8,30,32` and the product is **7 modulo 37**. It therefore cannot have a zero factor in characteristic zero. The [stock Lean receipt](../../lean/RKCert/ReviewedNative/ERK10SingleGhostNinePatterns.lean) checks the full split and the sixteen-factor product by kernel reduction without axioms.

In particular `r₄≠R(p)` by `r₄=−4r₃`. Only the two labels `p,a` can support a nonzero variance discrepancy, so each has `V_x=0` independently. At `p` one or two active rows could not have a nonuniform amplitude, by the variance identity, and if uniform their value must be `R(p)`. Thus at least three active rows occur at `p`. The full local rank in §1 gives at most three **physical** rows there, hence all three are active. At this point one must not yet discard a two-value triple by a two-row variance argument. More explicitly, if the distinct values are `v,w`, apply the first two centred moments to `(r−v)(r−w)=0` to get `(R(p)−v)(R(p)−w)=0`. The off-mean value group has zero `bu` mass, so must have two rows. This two-value possibility is in fact impossible by **full local rank**: on `p`, `E₅` spans `1,r,z`; its three physical rows require `z` independent of `1,r`. The final argument below proves `z` is a quadratic function of `r` on `p` without assuming three different amplitudes, so it rules this possibility out. We defer that exact point until then.

The nonzero card-inal mass at `a` guarantees an actual mismatch there. Indeed `(C−p)(R(c)−r)` with its ghost value cleared is genuine grade four with model `(X−p)R`, supported only at the nonterminal `a`-fibre and terminal. Testing against `1−X` localizes to `a` with nonzero integral: the six-node Lobatto rule evaluates it as its nonzero weight times `(1−a)(a−p)R(a)≠0`, also for `a=0`. Here `R(a)≠0` since `H` is squarefree. There are at most two further active rows at `a` from the budget (the triple at `p` already spends two of three spare positions). If there are two, the two-row variance and nonzero `ν_a` make both literal `R(a)`; a singleton does likewise. Therefore a **u-dormant** row is required at `a`. It consumes the final spare position, so exactly that one nonterminal row is dormant, and all other active labels are singletons. If `a=0`, old 1 must be this row: if active, it would give `L(0)=0` and every active reading there would be `r=0`, disagreeing with its nonzero mean `R(0)`. If `a≠0`, old 1 is active and `L=λX`.

## 3. Proof of the localized axis and the three distinct readings

Put `T_R=R(c)−r` on the live set, clearing the ghost with `e₂` whenever used as an old input. This is a genuine grade-three input with model `R`. The tests against `z,Cz` vanish, since `z` has old pure grade five. If `a=0`, the only possible `T_R z` masses are at `p` and the terminal (the sole dormant is physical 1 with `z₁=0`), so `R(1)z₁₄=0` by the two tests and `p≠1`. Here `R(1)≠0`. If `a` is interior, put `K=R(c)/c−λu`, using the **polynomial** `R(X)/X` even at the true origin. This is quadratic minus a constant multiple of `u` and agrees with `T_R/c` away from zero; only the possible old origin has a free reading at zero. For `k=0,1,2`, `bK C^kz=0` by precisely the paid old-degree-four / dual-`W₃` argument of the [singleton exit](../erk10-single-invisible-unbalanced-singletons/README.md). Its only possible masses are at `p,a,1` since `z₁=0`; they are distinct, so again `z₁₄=0`.

The terminal-zero kernel of the old pure `F₆` has rank six: `f₆=7` and `JH(c)` is an actual pure grade-six vector with nonzero terminal value (the zero advance of the old terminal indicator). It contains `e₂,rP₃,z,Cz`. The first five are independent and `z` is independent of them by its actual 4/5 readings: if it were `rB(c)` on the live set, row 4 would force `B(p)=0` and row 5 would contradict. There are at least four distinct nonzero-amplitude `r` labels, since among nine `u` labels the affine `L` can kill at most one. Thus the seven displayed columns are dependent in exactly the required direction: `(C−v)z=rB₃(c)` on the live set. Row 4 forces `B₃(p)=0`, then row 5 gives `v=p`. Cancelling away from `p` yields a genuinely grade-five pure column
\[
                         s=z-rB₂(c),\quad Cs=ps ,
\]
supported on `p`, independent of `1,r` on that triple by the full local rank in §1. On `p`, both `s` and `r(r−R(p))` have zero pairings with `b` and `br`: for `s` these are paid old pure tests, and for the second use the local mean and zero variance with `bu=br/L(p)`. The weights there are live, and the two test rows are independent since `r₄≠R(p)` and the local mean is `R(p)`. Their common kernel in the three-row block is one-dimensional. The second column is nonzero at row 4. Therefore `s` is a nonzero scalar multiple of `r(r−R(p))` there (and of `r(r−R(c))` on all live rows, as `r=0` at the only dormant). In particular `z` is a quadratic function of `r` on `p`. The full rank of `1,r,z` now forces **three distinct** readings. None is the mean `R(p)`: a single zero centred difference would leave two differing nonzero differences whose first two centred moments cannot both vanish with nonzero weights. This settles also the possible two-value triple left open in §2, without assuming weight positivity.

This is not an exclusion of either remaining coefficient branch. All tableau, rank and localization steps are the mathematical argument; only the fixed finite collar gate is Lean-checked.
