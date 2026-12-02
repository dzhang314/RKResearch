# Even ERK at width at most 3q: a conditional cyclic clock census and a literal core

**Written theorem.** Let q≥6. Let (A,b) be a strict explicit Runge–Kutta tableau over a characteristic-zero field satisfying actual ordinary rooted order 2q, with s≤3q. Put C=diag(c), Y=I−C, and let the true first adjoint residual be

    ℓᵀ ≔ bᵀA−bᵀY.                                           (1)

Assume it is nonzero, not an eigenrow of C, and the actual second adjoint space L2 is not invariant under C. Then s=3q, there are at least 2q distinct clocks with nonzero pooled residual, and at most 2q+2 nonzero physical residual coefficients. At most two of those physical coefficients are repetitions beyond one per clock. The true forward midpoint core is the literal span of the nonorigin raw ℓ-null coordinates. Either the whole pure F_q is raw, or the raw pure mask is stable from F_{q−1} to F_q.

The theorem does not infer either nonalignment or the two clock-escape assumptions. It does not give a new universal numerical lower bound. The proof packages existing native rank and nodal facts with a separate written finite pairing lemma; it is not itself an end-to-end Lean certificate.

## 1. True midpoint equality and the complete cyclic flag

Use E_j and F_j for the usual original numerical and homogeneous-defect spaces at grade j (rooted size j+1). Let L_k be the actual subspace called back(k−1). The genuine early surplus gives dim F5≥5. Strict pure growth at native midpoint separation then gives dim F_q≥q. The generic even midpoint budget is

    2q−1 + dim F_q + dim L1 ≤ s.                           (2)

Since dim L1=1 and s≤3q, equality forces s=3q and dim F_q=q. As the preceding step is strict and owes the same surplus, dim F_{q−1}=q−1. Native midpoint separation adds the complete scalar degree ranks, giving dim E_{q−1}=2q−1 and dim E_q=2q+1.

The true measured reverse capacity saturates at grade q with n=q−2, since q+(q−2)+2=2q and dim E_q+1+(q−2)=3q. Thus L_{q−1}=Ann(E_q), and back(n)=primitiveBack(n) of rank n+1 through n=q−2. The first two escapes at back(0),back(1) are hypotheses. For each 2≤n<q−2, a stable clock would force the true primitive next-rank increment at least floor((n+2)/2)≥2 by the paid reverse Hermite theorem; its cost n+2≤2q is available. That contradicts the measured one-increment budget. Since the actual reverse recurrence contains the clock mark, each increase is exactly the preceding space plus its clock mark. Successive shifts of ℓ therefore give

    Ann(E_q) = L_{q−1} = ℓᵀ P_{q−2}(c).                   (3)

The whole annihilator in (3) cannot itself be clock-invariant. The generic reverse incoming annihilator gain with j=q−1 and gain three is paid because j+2·3+1=q+6≤2q. Invariance would imply dim E_q≥dim E_{q−1}+3, whereas the actual difference is two. This theorem is named actual_reverse_clock_invariant_annihilator_forces_gain in the pinned source; despite its enclosing namespace it is parameterized by s,p,j and the gain. C and Y invariance are equivalent because their sum is the identity.

Thus at least q actual distinct numerical clocks carry nonzero ℓ entries: with at most q−1 clocks, interpolation would make (3) invariant. A degree-at-most-(q−2) multiplier of ℓ cannot be localized to one numerical fibre, since it would vanish on at least q−1 other active clocks. Consequently E_q restricts onto each whole physical single-clock fibre, by extending any obstructing local functional by zero to (3).

## 2. The general pairing lemma gives the count

The true minimum forward pure step is a one-clock escape. Indeed if F_{q−1} were clock-invariant, its outgoing Hermite gain would be floor(q/2)≥3, contrary to its rank-single step. The genuine flat clock-head theorem therefore gives a C-invariant U and head w with

    F_{q−1} = U+wP_{r−1}(c),       F_q = U+wP_r(c),
    dim U+r=q−1.                                          (4)

The same outgoing theorem applied to U gives dim U+floor(q/2)≤q, so r≥floor(q/2)−1≥2. In particular both w and Cw genuinely lie in F_{q−1}. It also follows that F_q=F_{q−1}+CF_{q−1}. The scalar-plus-pure decomposition of E_q and E_{q−1} has constant scalar read on a single numerical fibre. Consequently those spaces have the same restrictions there, and E_{q−1} is onto each such fibre.

Take V=E_{q−1}. E_{q−1} contains the true scalar powers P_{q−1}(c); its codimension is q+1; and (4) supplies the eligible clock-head generation in the pinned pairing lemma. Its genuine coordinatewise products lie in E_{2q−2} and hence are killed by ℓ. The required nonzero local weighted pairing holds because some ℓ-active coefficient exists and the whole physical fibre restrictions are onto. Applying the abstract lemma gives all asserted physical and pooled counts. It needs no sign assumption or ordering of the coefficient field.

For example, the order-14 width-21 extension gives true ranks (f6,f7)=(6,7), at least fourteen distinct nonzero pooled first-residual clocks, and at most sixteen nonzero actual first-residual entries under these guards. This is outside the existing width-twenty exclusion and supplies a structural restriction, not an exclusion of width twenty-one. The corresponding conditional order-16 width-24 result is formally harmless: that width already has a separate native theorem forcing firstSeed=0, so these nonaligned hypotheses cannot hold there where that result applies. No claim is made about aligned methods at any width.

## 3. Literal core and stable-or-wholly-raw alternative

For every u∈U, its restriction to each numerical clock extended by zero belongs to U by invariance. The product pairing with E_{q−1} shows the ℓ-weighted localized column annihilates E_{q−1}; its actual local restriction is onto, so u vanishes at every ℓ-active physical coordinate. Independently the genuine ordinary product F_{q−1}·E_q is pure of grade at most 2q−1, so b·F_{q−1}⊂Ann(E_q)=ℓᵀP_{q−2}(c). Hence F_{q−1} vanishes at all b-live ℓ-null rows, and U, being pure, vanishes at the strict origin. Thus U can be supported only on the nonorigin raw ℓ-null positions.

Conversely, the original literal axis of each such position belongs to E_q by (3). It has zero origin and all q original moment probes vanish because its b is zero. The native anchored detector at q=j puts it in F_q. The installed flat-clock head has strictly more than r+1 effective head labels; the polynomial degree in F_q is at most r. Thus every single-clock-supported F_q column belongs to U, by isolating its mask and comparing the other effective roots (equivalently the native localized_mem theorem). This adds back every stated axis and identifies U exactly.

Finally, each actual paid column c^a w in F_{q−1}, 0≤a<r, gives a polynomial P_a of degree≤q−2 satisfying

    b·(c^a w) = ℓ·P_a(c).                                  (5)

On at least 2q distinct active residual clocks, P_{r−1} and X^{r−1} P_0 agree. Their degree is at most 2q−4 using r≤q−1. Hence they are equal polynomials, so deg P_0≤q−1−r=dim U when P_0≠0. If P_0=0, the literal core is wholly raw and b·w=0, so (4) makes all F_q raw. Otherwise P_0 is nonzero at at least 2q−dim U>r distinct active residual clocks. At each of those clocks some original living weight and w read are nonzero by (5). No nonzero scalar multiplier of degree≤r can then turn the head into a raw column. Therefore F_{q−1}∩ker diag(b)=F_q∩ker diag(b)=U, the actual stable raw mask.

No estimate for positive ordinary b signs, maximum ordinary support, or tableau existence follows from this argument alone.
