# Original real DIRK14 M6 (1,1): exact cleanless menu and formal proper lifts

**Scope.** Use the original real width-19 node-local constant-forward M6 (1,1) chart of the [tight Gram theorem](../dirk14-m6-one-one-node-local-constant-gram-clean-exits/README.md), now with **no actual proper clean**. There are fifteen actual headed classes. For the true endpoint profile P of degree at most three and genuine reverse factor L of degree at most one:

* If gcd(D,P) is constant, there is one amplitude per headed label. Either P and L are both constant; or P is affine and L is proportional to P; or P is cubic and L is constant. Quadratic P is impossible in this fork.
* If gcd(D,P) is nonconstant of degree j, then P is cubic, L is constant, and all j common proper fixed roots literally have two **distinct nonzero** headed amplitudes, each with nonzero ordinary and q class masses. Each such double clock carries a grade-six lifted *formal* clean with a positive fixed mass and true support at both amplitudes. When j≥2, the support intervals of these actual vectors pairwise interleave; no raw side is identified with an actual zero-headed clean.

This is a necessary classification, not an exclusion of the cleanless chart.

## 1. The actual numerical moments and possible exceptional labels

Use the literal endpoint sum e_0+e_s=D(c)+u_0+wP(c), with u_0 in the mask line. The only clean classes are the origin and terminal, whose ordinary masses are 1/56 each. Actual q is zero on both and on the mask. Every headed class has individually nonzero q and ordinary class masses, with numerical class-summed bw=qL because the local d axis sums to zero in its duplicate class. In particular L is nonzero at any actual headed label. The true moments of numeric q and qw hold through degrees 10 and 7 respectively, and there is one extra numerical q moment through degree 11 if L is affine and P cubic.

Let J be the monic gcd(D,P) of degree j, D=J D₀, P=J P₀, and p=deg P₀. D₀,P₀ are coprime. A numeric clock with two actual nonzero amplitudes must be among the proper roots B of J. If there are h such twice-headed labels among the fifteen head classes, the actual simple numerical head hull K has degree m=15−h. Include a label even if a pooled signed measure happens to cancel there. Interpolating K′ times the numerical q and qw masses gives their numerator polynomials V,W, with deg V≤m−12 and deg W≤m−9 by the paid moments and leading Lagrange coefficient. Outside B, every actual head has w=−D₀/P₀ with nonzero P₀, so P₀ W+D₀ V vanishes there. Its degree is strictly less than m−j (use p+j≤3). Thus

    V=P₀ U,      W=−D₀ U,      U≠0.

At any simple-amplitude head this forces the same regular ratio, even at a common root: a lone q mass is nonzero, and if P₀ vanished there, V would have to be zero, contradicting that mass. At any double label a with P₀(a)≠0, numerical q mass cannot be zero because the first-moment identity would then force two opposite q masses on distinct amplitudes also to cancel their first moment. The second deviation from the regular amplitude is therefore the nonzero signed variance q₁q₂(w₁−w₂)²/(q₁+q₂). At an actual repeated polynomial pole P₀(a)=0 on a double, q has opposite nonzero masses, and its first moment is nonzero, so U(a)≠0 by the same polynomial identity. We do not assume an ordinary or q pooled nonzero at a general double clock.

## 2. Complete regular fork

First suppose there is no twice-headed label. If j>0 this is impossible. To see it, subtract the fixed Lobatto rule from the actual ordinary measure, after the clean endpoint masses cancel. All proper roots of D₀ are missing, because head amplitudes are regular and nonzero. Let B_abs be those J roots not in K. The combined simple support hull is

    M = K D₀ · product over a in B_abs of (x−a).

The difference measure has zero moments through degree thirteen, so its numerator relative to M′ has degree at most deg M−15≤6. At a head not in B, the actual head b mass from bw=qL is −L U P₀²/[D₀ K′], so the difference numerator there equals −L U P₀² times the polynomial over B_abs. This candidate polynomial has degree at most seven (deg U≤3−p), and agrees at at least twelve heads. Hence it is the exact numerator. If B_abs contains a label the formula spuriously vanishes at a missing strictly positive fixed weight. If B_abs is empty, at an active common label the formula matches the head mass without subtracting the nonzero fixed rule mass there. Both contradict the exact difference measure. This proof also includes zero residual mass at an active common label without dropping that label from the interpolation list.

Consequently in the no-double fork j=0. Then m=15, D₀=D has degree six and deg W≤6 forces U=κ constant nonzero. For p=0, the actual two q L w² moments include degree one; if L were affine the numerator L D² x has degree 14 with nonzero leading coefficient, so its K-leading sum could not vanish. Thus L is constant.

For p=1 or 2, write A=L D², deg A≤13. Reduce A/K modulo P₀ to R with degree below p, and put Q=(A−K R)/P₀. This is a polynomial of degree at most fourteen and agrees with A/P₀ at all K roots. The actual qL (1,c) square reads of w² kill the coefficients 14 and then 13 of Q by leading Lagrange interpolation, so deg Q≤12. Therefore deg(A−P₀ Q)<15 forces R=0 and P₀ divides A, hence divides L by coprimality. This gives the affine match for p=1 and excludes p=2. For p=3, an affine L would pay the additional numerical q moment and force deg V≤2, impossible for V=κP₀ cubic. Thus L is constant. This completes the no-common-root menu.

## 3. Every common root must physically double

Now j>0, so from the regular fork there is a double (h≥1). In all cases we use only the actual two q L w² moments in degrees zero and one: q L (1,c) is in M5, w² is in E8.

If p=0, the regular expected square weight is the numerical q measure multiplied by the polynomial L D₀²/P₀². Its two moments vanish by the degree-ten q read whenever j≥2. If j=1, h=1 and m=14, so deg W≤5 with D₀ degree five gives U constant; the numerical q numerator is constant, paying moments through 12 and giving the same conclusion. The difference between expected and actual is supported just on the h twice-headed labels with masses L(a) times the nonzero second deviations in §1. With h≤2 their first two zero moments are impossible. Thus p=0 forces j=h=3.

If p=1 and h=1, let a be the doubled label, m=14. Write P₀=λ(x−θ) and A=L U D₀². Its degree is at most eleven since deg U≤j−1. If θ≠a, there can be no head at θ (a singleton there would have nonzero q mass and V=0). The regular expected two moments reduce to one common scalar times (1,θ): divide A/P₀ into its polynomial part and a constant multiple of 1/(x−θ), use the zero K-leading coefficient for the polynomial part, and the exact simple-pole Lagrange identity for the latter. The actual two moments add the nonzero mass L(a) times the second deviation at a, along (1,a). They cannot both vanish. If θ=a, instead the genuine q L(c−a) read of w² eliminates its unknown local square value. Off a the read is the sum of A/(λ K′). Its full K-leading sum is zero and the omitted term at a is nonzero: L(a)≠0, D₀(a)≠0, and U(a)≠0 by the actual first-moment guard in §1. Thus h=1 is impossible also at an actual repeated polynomial root. With p=1 one has j≤2, so j=h=2 follows.

If p≥2 with j>0, the only possibility is p=2,j=1 and then h=1. In all three survivors p+j=3 and h=j. Thus U is a nonzero constant by deg V≤m−12=p. An affine L would give the extra numerical q moment, bounding deg V≤m−13=p−1, so L is constant. In particular every common fixed root genuinely has two nonzero headed classes rather than an unused formal root. These arguments assumed no simplicity of P₀ and left its repeated or coincident poles allowed in the final menu.

## 4. True physical formal-clean lifts and chronological payment

In the remaining shared fork write U=κ and L=λ₀. Subtract the fixed Lobatto ordinary measure as before. All common fixed labels are actual doubled heads, and all roots of D₀ are missing. The combined hull K D₀ has degree 21−2j and no repeated roots. A degree-thirteen zero measure on it has numerator degree at most 6−2j=2p. At each head outside the common labels it equals −κ λ₀ P₀², as follows from the actual bw relation. There are at least 15−2j such heads, so this is the complete numerator, including at each actual common double clock.

At such a clock a let b,w denote ordinary class masses and amplitudes on its two headed classes. There may also be a mask at that clock, which is not included. Using the actual q/qw numerator identities and that fixed difference gives these real signed identities:

    sum b     = β_a − κ λ₀ P₀(a)^2/[K′(a) D₀(a)],
    sum b w   = κ λ₀ P₀(a)/K′(a),
    sum b w²  = −κ λ₀ D₀(a)/K′(a),

where β_a is its strictly positive fixed Lobatto mass. Define the actual localized vector Z_a on its headed classes by 1+P₀(a)w/D₀(a), and zero elsewhere. It lies in V by the actual class algebra, is B-orthogonal to w at that block, and B(Z_a,1)=B(Z_a,Z_a)=β_a. In particular it is orthogonal to all genuine F7. Also q(Z_a)=0 by the q/qw numerators, not literal q silence of those rows. The tight Gram argument then gives the genuine grade-six lift

    Z_a + P_a(1)e_s = P_a(c)+f_a,        f_a∈F6,

where P_a is the fixed degree-six cardinal on the nonterminal Lobatto nodes. This follows exactly as for the clean projection: its B evaluations against S₀ are β_a times scalar evaluation at a, hence the same modal projection as a clean class. No artificial stage is substituted into the tableau.

The vector Z_a is nonzero at both actual headed amplitudes. If P₀(a)=0 this is literal (Z_a=1 there). Otherwise the displayed three ordinary moments agree with two formal atoms at 0 and w₀=−D₀/P₀, the former mass β_a. If either actual amplitude were w₀, the union of real supports would have at most three labels and moment equality through two would force equality of the measures, contradicting absence of an actual zero ordinary-headed amplitude. Thus Z_a has its full support on the two genuine amplitude groups, including either raw duplicate.

For two distinct shared double clocks a,r, if all physical support of Z_a precedes all support of Z_r, then the actual advance A(Z_r+P_r(1)e_s) vanishes on the entire support of Z_a by lower triangularity and literal last terminal. But its grade-seven model yields

    B(Z_a, A(Z_r+P_r(1)e_s)) = β_a J P_r(a),

since Z_a is orthogonal to actual F7, and its scalar read localizes at a. The right side is nonzero by the pinned fixed clean cross-primitive check. The same reasoning rules out the opposite strict ordering. Thus the physical support intervals of these formal vectors overlap pairwise. This is a genuine chronology restriction, not the at-most-one theorem for actual zero-headed clean classes.

~~~sh
bash replay.sh
sha256sum -c SHA256SUMS
~~~

The replay checks the canonical input and all integer degree budgets; exact fixed cross-integral nonvanishing is part of the verified Gram input. No new native Lean proof or unrestricted real bound is asserted.
