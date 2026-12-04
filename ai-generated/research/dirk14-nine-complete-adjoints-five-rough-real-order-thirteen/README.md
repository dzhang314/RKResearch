# Nine complete adjoint identities on a real twenty-stage order-thirteen DIRK tableau

On the [new five-rough geometry](../dirk14-five-consecutive-rough-real-order-thirteen/README.md), the last two adjoint conditions were restricted to size-seven inputs. They can both be made **complete physical row identities**. The required sixth rough clock is a root of a quartic; adjusting the scalar redistribution then realizes it in an actual tableau. The previously separated original order-fourteen error now vanishes. A different original order-fourteen error remains nonzero. We also characterize the linear freedom left when the new geometry, low action, and nine adjoints are all held fixed; even all three available causal changes cannot reach order fourteen here.

Use the normalized reverse coordinate x=(1−c)/d, d=(1−m)/v, X=diag(x), g=P_b(x)/Q_b(x) on the roughs, ℓ=bᵀdiag(g), and the same five measured and one hidden physical stages as in the predecessor. Describe the normalized adjoints for A/d; their vanishing is unchanged by a nonzero rescaling. In addition to the seven previously complete rows, now require

    bᵀX⁵ A/d − bᵀX⁶/6 = ℓ R₅(X)/Q_b(X),
    ℓX² A/d              = ℓ R₂(X)/Q_b(X),                            (1)

where R₅,R₂ each have degree at most four. On the chart where the size-eight space includes all measured and hidden axes and is the simple-pole space on the fourteen roughs, these are exactly the allowable high errors by cardinal interpolation. We impose (1) explicitly rather than presuming that rank property of the new order-thirteen tableau. The five previously fixed rough columns, each uniquely determined by the seven lower tests, fix all coefficients by interpolation. Both upper identities already hold on the intervening measured column and the terminal column by the preceding five-site construction.

## A quartic selects the sixth rough stage

A linear combination of the nine rows tested on the left evaluates at a rough x as K(x)+g(x)L(x), where deg K≤5, deg L≤2. On the seven terminal physical sites (including the two measured) the evaluation rank is seven, so take two independent pairs Kᵢ,Lᵢ vanishing there. Their required target on a new rough column is J Kᵢ+g Eᵢ/Q_b, where Eᵢ has degree at most four, formed from all nine fitted error polynomials. Here J denotes integration from zero in the reverse coordinate.

Let H be the five-site rough hull. On the five known rough sites the evaluation and its target vanish: every output contributing to each of these columns is one of the seven terminal sites. Thus

    Fᵢ = (Q_b Kᵢ + P_b Lᵢ)/H,             deg Fᵢ ≤ 1;
    Uᵢ = (Q_b² J Kᵢ + P_b Eᵢ)/H,         deg Uᵢ ≤ 3.

At a new distinct rough clock x the only new unknown surviving either relation is its own diagonal. If the two symbols F₁,F₂ are not both zero there, exact solvability requires and suffices that

    F₁(x)U₂(x)−F₂(x)U₁(x)=0.                                         (2)

Indeed the shared diagonal divided by d is Uᵢ/(Q_b Fᵢ); then the nonsingular seven-by-seven terminal system solves all other entries of the column. In the certified example the Fᵢ are independent affine polynomials, and (2) is genuinely quartic. Choose the simple real root in a sign bracket at x≈0.58965789261, which gives the physical clock c≈0.50742974220. A second sign bracket near x=1.07583104 also passes the local test but is not needed for the tableau.

The predecessor’s scalar construction left the nonzero scale κ of the four compensating roots free. Set κ=−P(c)/C₃(c) using the cubic interpolant there; then c is one of those four real roots. The other three are near −.1221625, .75175311, .92378049 and are placed at stages nine, ten, eleven. The new sixth rough clock is at stage thirteen. The nine-row weighted matrix on stages twelve through twenty is invertible; the seven-site proof and (2) give all its triangular compatibility conditions (the twelfth stage has nine allowable output positions). Therefore the nine rows can be imposed on the last nine physical rows without any forbidden future entry. They preserve the nine low forward inputs, since the scalar and marked moments already give exact primitive action on those inputs. For the high correction, ℓP₄(X)/Q_b(X) vanishes on the complete size-seven model P₆(c)+gP₃(c)+ℝh: on the fourteen distinct rough sites the two cardinal numerators have degree at most eleven. This proves the full nine-row solution still satisfies the two restricted conditions of the order-thirteen proof and is of order at least thirteen.

The earlier bad condition bᵀ C⁵ A c⁷=1/112 now holds exactly, since c⁷ is likewise annihilated by ℓP₄/Q_b and the lower error rows. Independently, all 20,299 original rooted trees through order thirteen replay below 1.11·10⁻²⁰⁰. The different original size-fourteen residual bᵀ C⁶ A c⁶−1/98 lies in (−3.91287,−3.91285)·10⁻⁷. A true size-eight rank-seventeen minor remains. This is a real twenty-stage tableau of exactly order thirteen, not an unrestricted stage bound.

## The remaining linear completion, without any guessed high tableau entries

For the next test, fix literally the scalar geometry, nine low forward inputs and their prescribed images, and the nine complete weighted rows and their targets. The first nine forward coordinates and last nine adjoint coordinates each have rank nine. Let Uₖ be the output vector supported at physical stage k and the last nine stages, normalized to one at k, in the common kernel of the nine weighted rows. Dually let Vⱼ be the input functional supported at stage j and the first nine stages, normalized to one at j and annihilating the nine forward inputs. The cleft between these blocks is only two stages wide. Every permitted change of the physical matrix is uniquely

    ΔA = h₁₀,₁₀ U₁₀ V₁₀ + h₁₁,₁₀ U₁₁ V₁₀ + h₁₁,₁₁ U₁₁ V₁₁.                 (3)

To see completeness, unrestricted changes preserving both sides have the independent basis UₖVⱼ for k≤11,j≥10: evaluation in that rectangular submatrix reads their coefficients directly. Lower triangularity kills all terms with k<j, and the remaining three outer products are themselves lower triangular.

There are three additional necessary restrictions on the size-seven space:

    (bᵀX⁶ A − d bᵀX⁷/7) V₇=0,        ℓX³A V₇=0,        (ℓ/Q_b)A V₇=0.   (4)

The scalar transfer follows directly from order fourteen. Also d₂ is a **nonzero** multiple of ℓ, so order fourteen forces ℓV₁₁=0, and hence ℓX³AV₇=0 and ℓP₃(X)V₈=0. Divide R₅ by Q_b in (1); its scalar remainder is nonzero (the replay also separates the remainder for R₂). Since order fourteen requires the left side of the first equation (1) to annihilate V₈, this forces (ℓ/Q_b)V₈=0 and yields the third restriction. The twelve-dimensional V₇ used here is witnessed by twelve original independent tree vectors; fixing the low action keeps it unchanged.

All three residuals already vanish on the nine low inputs. Evaluate their targets minus their current action on three complementary size-seven inputs, namely c⁶, g, gc³ (the computed basis indices are zero-based 6,8,11 in [1,c,…,c⁶,h,g,gc,gc²,gc³]). Write the resulting matrix as T. If (3) could finish (4), then T would factor through the two output directions U₁₀,U₁₁ and the two input directions V₁₀,V₁₁, and in particular would have rank at most two. Instead det T is between 2.49403·10⁻²⁸ and 2.49404·10⁻²⁸. Thus *no* upper-row repair with these fixed low data and these complete row identities gives order fourteen. This test retains all three lower-triangular free entries, not just the tableau chosen for the example.

Run `python -B replay.py` and `python -B completion.py` with python-flint and the adjacent pinned predecessor. This packet uses mathematical derivations and outward real arithmetic, not Lean. The fixed-geometry obstruction does not rule out changing the earlier clocks, scalar weights, or low stage action.
