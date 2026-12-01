# The exact-eight first receiver pays order seven

Status: separately frozen written argument, not yet an end-to-end Lean certificate. Assumptions: a strict original width-18 order-12 ERK tableau over a characteristic-zero field, all original pure sextic vectors vanish on the actual nonzero output weights, and exactly eight original nonorigin weights are zero. No alignment, sign, ordering, or original stage-coordinate axis premise. Conclusion: all eight original nonorigin raw rows must precede the first nonzero living abscissa; the exact tracked normalized first prefix has width nine and ordinary order at least seven. Its pure cubic rank, and the original pure cubic rank, are both two.

## Restriction spaces and normalization

Let x=c_i be the first nonzero living abscissa in original physical chronology. Normalize polynomial arguments by x, and write ℓ(P)=(JP)(1), with J the scalar zero-constant primitive. Let E_d,F_d denote the original numerical rooted profile and pure spaces of grade d. Every original vector in E5 or E6 has a unique polynomial model of degree at most its grade modulo F_d, by midpoint separation (with original order 12). Its evaluation at every original living stage l is the model value at c_l/x, and its original origin evaluation is its model value at zero regardless of whether that origin weight is zero: the actual pure spaces vanish at the physical strict origin.

Let O be the selected original physical origin and all nonorigin raws strictly before i. The formally verified exact-eight first-count theorem restricts the count m to 7 or 8. The entire-raw exact-eight polynomial-kernel analysis proves restriction from E5 to the origin plus all eight nonorigin raws is surjective: its kernel has dimension two, because E5 has dimension eleven, and the actual first two living evaluations inject the kernel by the three-clock Hermite proof. Hence restriction from E5 to O is also surjective. Let U6 be the kernel of the E6 restriction to O. We claim that the scalar model of every vector in U6 is in ker ℓ.

### Seven older raws, no pure singleton at the one later raw

The separately frozen three-plane argument identifies the scalar model S' of U5 with the two-moment subspace: all its members P are anchored, of degree ≤5, and satisfy ℓ(P)=ℓ(XP)=0. The other cases were ruled out by polynomial left witnesses applicable at every y≠0,1. The actual old-mask kernel U6 has an injective scalar model and dimension five in this branch. Its scalar image contains S'+XS'+JS', by the genuine graded mark/advance on the older raw mask. All three subspaces lie in the five-dimensional anchored degree-≤6 space ker ℓ; for JS' use ℓ(JP)=−ℓ(XP) because ℓ(P)=0. Also dim(S'+XS')=5, as checked by the finite Cauchy rank in the three-plane proof. Therefore scalar U6 is exactly this anchored ker ℓ. In particular the assertion does not depend on the more detailed y=4/7 late-derivative calculation.

### Eight older raws, or seven older raws with a pure singleton

Let K_d be the kernel of restriction to the origin and all eight raws, and S its two-dimensional grade-five scalar image. In the eight-older case K6=U6. In the seven-older case with the genuine pure singleton e_k∈F6, subtract the actual k-th evaluation times e_k from any U6 vector; this places it in K6 without changing the scalar model. These two cases have the same scalar U6 model image as K6. Similarly the previously verified actual advance on K5, with the same optional pure correction at k, puts JS into model(K6). Diagonal multiplication puts XS there without correction.

The first-two-clock classification eliminates all six generic two-planes. In any remaining exceptional plane, use the normalized basis
  P=G'', Q=(1−β)XP+β(n−1)G', n=deg G,
where G has zeros of order at least three at zero and two at one. Thus ℓ(P)=ℓ(XP)=0. Integration by parts gives
  ℓ(XG')=−(1/2)ℓ(X²P),
  ℓ(XQ)=[1−β(n+1)/2] ℓ(X²P).
When the only roots of G are zero and one, β=2/(n+1), so ℓ(XQ)=0. In the remaining case G is proportional to X³(X−1)²(X−4/7), and its integral vanishes because the beta weighted mean for X³(X−1)² is 4/7. Twice integrating by parts then gives ℓ(X²P)=2ℓ(G)=0, again ℓ(XQ)=0. Thus S,XS,JS all lie in ker ℓ, using parts for JS once more. The included S+XS has dimension four: P, XP and Q are independent because Q has nonzero coefficient of F=JP, which cannot lie in span(P,XP) for a nonmonomial with ℓ(P)=0; XQ has a strictly higher degree. The all-raw kernel K6 has dimension four, so this fills its scalar model image. In both branches scalar U6 lies in ker ℓ.

## The matching argument pays actual tree inputs at the first receiver

Take any original u∈E6 with scalar model P. Choose a genuine v∈E5 with the same evaluations as u at every member of O, by the original coordinate surjectivity just established. Write Q for its scalar model. Then u−v∈U6, so ℓ(P)=ℓ(Q), and equality at the original physical origin gives P(0)=Q(0). At *every* earlier living physical row, the abscissa is zero by the choice of i, so the original evaluations of u and v are P(0) and Q(0), hence equal there. This includes all repetitions of the earlier living zero-clock profile without any cancellation argument. At every earlier raw physical row they agree because the row is in O. Thus u and v have identical evaluations at all actual original physical predecessors of i.

Let A_i/x denote the original first receiver's normalized row. Strictness therefore gives (A_i u)/x=(A_i v)/x. The genuine graded primitive defect for the grade-five input v lies in F6, so at the original living i its value is (A_i v)/x=ℓ(Q). Consequently
  (A_i u)/x=ℓ(P)  for every original u∈E6.
This pays all true grade-six inputs. It does not presume the first receiver is F7-clean or identify two unsupported higher primitive profiles.

## Exact tracked transport through tree size seven

For every rooted tree t with n=|t|≤7, the original Butcher weight vector Φ_t(A) is in E6. Its scalar model is x^(n−1) X^(n−1)/γ_f(t), where γ_f(t) is the forest factorial. To see the model directly, compare the original normalized weight γ_f(t)Φ_t(A) with the normalized clock tree of equal size: their difference is in F6 by the exact rooted definition of that pure space. The grade-six first-row identity therefore gives
  (AΦ_t(A))_i = x^n/[n γ_f(t)] = x^n/t!.
The ordinary uncompressed first prefix consists of the physical predecessors of i, with coefficient matrix divided by x and first receiver row divided by x as weights. The rooted prefix identity and homogeneity (pinned GradedPrefix.lean, Φ_prefix and Φ_smul) make its elementary weight exactly x^(−n)(AΦ_t(A))_i=1/t!. Hence the actual uncompressed first prefix has order seven.

For the rooted copy condition, at each earlier original living zero-clock row l, if n=1 the leaf vector is constant one. If 2≤n≤7, compare the normalized t and equal-size clock tree again. Its original pure grade-six difference vanishes at the living l, so γ_f(t)Φ_t(A)_l=c_l^(n−1)=0; the nonleaf strict origin evaluation is also zero. Thus each omitted living physical row has every required rooted profile, through and including size seven, equal to the actual origin. All original raw representatives and the literal origin remain. Scaling the raw prefix multiplies both evaluations in each copy by the same x^(−(n−1)). Applying Φ_tracked_profileMatrix and tracked_profile_hasOrder with q=7 to these exact copies preserves all order-seven equations. The tracked strictness check is unchanged: each representative index is no later than any member of its fibre and the chronological selection is monotone. The tracked prefix is therefore strict, of width m+1 rather than merely at most m+1, and HasOrder 7.

## Width and cubic rank

In the pinned ai-generated/lean/RKCert/ReviewedNative/ERKUniform.lean (SHA-256 9f612b1637d088e70df3bd595f104fa9c475e5f2973ba7b99c5180051eea725b), HasOrder.erk_uniform_stages specializes at p=7 to max(7,(3·7+1)/2−2)=9; the 7th entry of the through-twenty receipt is likewise nine. Therefore width eight is impossible in both seven-older branches, leaving m=8 and tracked width nine.

For that width-nine order-seven tableau, erk_odd_midpoint_budget of the same pinned source at q=3 gives 7+dim F3≤9. The ordinary forward lower bound zeroSpace_finrank at n=2 gives dim F3≥2, so the normalized pure cubic rank is exactly two. The normalized numerical cubic space then has dimension six by erk_midpoint_tree_rank. The original F3 rank agrees: the tracked cubic generators are exactly restrictions of the original homogeneous normalized tree differences (sizes ≤4) multiplied by their nonzero common within-order factors, and every original F3 vector is supported on raw coordinates all of which were kept, so restriction is injective. This is an exact rank transfer, not a general fact for masks that omit a raw coordinate.

One further genuine corollary: the last retained normalized output weight cannot be zero, because prefix_hasOrder_of_suffix_zero would give a strict order-seven method of width eight. Thus the actual last-active normalized index is its physical last retained index, corresponding to the latest original raw before the first receiver. It is a nonorigin singleton and its original first-row tap is nonzero. The previously verified exact-eight normalized terminal E3 off-axis property still holds; the proof here does not infer a literal terminal E3 axis.

## Remaining question

This excludes seven-older entirely, not the whole width-18 chart. In the surviving all-eight-before-first case one must still test order-seven width-nine normalized prefixes *with the forced original two-plane and exact raw trace conditions*, rather than simply asking whether generic order-seven width-nine ERK tables exist.
