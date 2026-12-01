# Depth eight: a paid two-ended test and a real negative-diagonal restriction

Assume ordinary RK order ≥8, lower triangular A with common nonzero diagonal g, characteristic zero and at most ten physical stages. If active depth is exactly eight, nine forward heights 0–8 are nonempty and all ten stages are output ancestors (the nonsingular floor prevents trimming). Suppose the unique doubled height is **3, 4 or 5**. No nonzero individual weights are assumed at the interior stages. We prove four joint moment constraints below, including an order-seven scalar bilinear read on two explicit quadratics. Over the reals at g<0, at least one of the two genuine end step ratios must be strictly between 1 and 2 and make its quadratic change sign at a point strictly inside (0,1). There is no conclusion that the three layouts are empty. The unrestricted real stage interval is still 10–11.

## An extra height for two operator slots, at both real physical ends

Let c=A1, C=diag(c), N=A−gI. The first three forward levels consist of single original stages. Put t=c₁−g (here subscript 1 is height, so c₀=g), x=g+t and u=t/g. The actual edge t is nonzero. At the other end reverse the **fixed forward cover** by 8−height, and use M=Nᵀ on the signed starting column z=bᵀ, clock Y=I−C and terminal row 1ᵀ. Its first three fixed levels are also singletons. Any genuine eight-hop path traverses all levels, so the two required neighbor edges and the original top weight are nonzero individually. The sum of all eight-hop paths need not be nonzero. The signed pivot gives a nonzero end step t' from the top reversed stage; put v=t'/g. This is not a normalization of a silent physical weight.

Write k(u)=4u−(1+2u−u²)(2−u). The [original singleton-first equations](../sdirk-eight-saturated-first-two-heights/README.md) imply that the grade-two column
```
V_u = 2(3u−2)(C−xI)N1 − 2k(u)N²1
```
vanishes through physical height 2. Indeed the two level-2 entries before taking this combination are 2t² and st, with s the live tap from height 1, and s k(u)=2t(3u−2). The levels below were already zero. Define the corresponding signed reverse column V'_v by replacing (C,x,N,1,u) with (Y,g+t',M,z,v), and let V*_v be its transpose. The [signed suffix equations](../sdirk-eight-saturated-signed-reverse-heights/README.md) imply it vanishes through reverse level 2: at that level the two entries are 2(t')²b₂ and w t', where w=b₁M₂₁≠0 and w k(v)=2t'(3v−2)b₂. Original b₂ can be zero. Thus V*_v is supported at original heights ≤5, while V_u is supported at original heights ≥3. No division by either filtered norm 8! bᵀN⁵V_u or 8!1ᵀM⁵V'_v is used. If a norm is zero the genuine one-sided scalar equation holds there as well; all the two-ended statements remain valid.

In the continuous model (integration J from zero, clock multiplication by y), V_u represents the polynomial 2P_u(y), where
```
P_u(y) = ((u−1)²(u−2)/2)y² − g u(2u−1)(u−2)y + g²u²(u−1).
```
This follows by expanding the two integrals (J−g)1 and (J−g)²1. The true output-side row represents 2P_v(1−y) by reflected scalar integration J* at the original end. Neither polynomial is identically zero for any end ratio over characteristic zero and strict g: at u=1 and 2 the values are respectively gy and 4g²; outside those two ratios the leading coefficient is nonzero.

## Three middle slots and their four true zeros

A strict hop increases the minimum forward height by at least one. For either singleton level j among 3,4,5, the mark C−c_j I also increases the minimum height from ≥j to ≥j+1. In three slots, numbered 0,1,2 from the input, use either N or the indicated mark at **slot j−3**, always N at the doubled level. Each of these four words sends V_u into heights ≥6, which the true row V*_v kills. This proves, in particular,
```
∫₀¹ P_v(1−y) (J−gI)³ P_u(y) dy = 0 .
```
The total grade is 2+3+2=7 for all the words; no order-nine condition is assumed. For clarity, let D be the common scalar read replacing *one* of the three strict operators by I, let U_i be the read with C at singleton i's slot, and denote two substituted slots by T_CC,T_IC,T_CI,T_II in increasing order i,j. The single-mark zeros give D c_i=U_i, D c_j=U_j. Without paying D as a unit, their two-mark companion gives
```
D² T_CC − D(U_i T_IC + U_j T_CI) + U_i U_j T_II = 0.
```
When D=0 the original U_i=U_j=0 still hold. No rank or finite fiber assertion follows just from these equations.

## A real obstruction for g<0

If g<0, J−gI is the sum of integration and a strictly positive multiple of the identity. It maps a function of one sign, nonzero on the interior apart from isolated points, to a function of that strict sign on (0,1). If both P_u and P_v had one sign throughout (0,1), the displayed integral could not vanish, even if their signs were opposite. Hence at least one must change sign there.

Classify the possible sign change. Use r=y/g<0 for y∈(0,1) and the polynomial 2P_u(y)/g² in r. For u<0, all three terms are nonpositive and the constant is negative. For 0<u<1/2 the discriminant factors as
```
4u³(u−2)(2u²−6u+3) < 0
```
(the last factor is positive on this interval), with negative leading coefficient. For 1/2≤u<1 all three terms are nonpositive and the constant is negative; u=0 and u=1 also give strictly negative values in the interior. For u≥2 every term is nonnegative and the constant is positive. Thus only 1<u<2 can change sign. In that interval the constant is positive, the quadratic coefficient in y is negative and the linear coefficient in y is negative, so P_u is strictly decreasing for y≥0. It changes sign in (0,1) exactly when P_u(1)<0; equality at the endpoint is not enough. Apply the same criterion to whichever actual end ratio changes sign. No sign assumption on original b or tableau taps enters.

## Two exact constructions

`python3 -Bu model.py` with python-flint 0.9.0 computes all 27 middle ternary words over ℤ[g,u,v] and the raw eliminated companions. In divided powers y^i/i!, (1−y)^j/j!, their terminal integral times 8! is 8!/(i+j+1)!, an integer throughout. `python3 -Bu direct.py` uses only the standard library: it expands the true grade-two words at *both* ends in their original order and signs, then uses the older literal tree-factorial reader to compare against an independent monomial integral. Every word has degree ≤(7,3,3) in (g,u,v), so the full 8×4×4 integer grid proves equality of the original polynomial tensors, not just sampled numerical agreement. `python3 -Bu stock.py LEAN EMPTY_DIRECTORY` checks the [portable normalization and discriminant](../../lean/RKCert/ReviewedNative/SDIRK8AcceleratedQuadratics.lean) and public imports. The fixed-cover support and real integral arguments are given here, not claimed as fully formal native tableau theorems.
