# Original real DIRK14 M6: fixed hull residues in the regular constant quintic chart

**Necessary conditions only.** Work in the original real ordinary order-14 width-19 full-E11 M6 double gain with actual (k,z)=(2,1), nonzero numerical q pools, f5=3, constant forward factor, nonzero q coefficient of bw, and zero local e read of w². Under the [regular fixed-quintic theorem](../dirk14-m6-two-reverse-one-forward-constant-regular-fixed-quintic/README.md) the degree-thirteen head hull satisfies five fixed residue equations. If no nonzero ordinary weight on the clean origin/proper classes occurs after the **first physical proper clean row**, a genuine forward/reverse prefix pair gives a fixed quartic factor relation. This last timing guard is not assumed for the hull equations. Neither calculation excludes a new width or the whole regular chart.

Use P proportional to D/(x−a), where a is the sole proper numerical clean and P has five fixed simple roots. Write K for the monic hull of the thirteen distinct actual head labels, none a root of P. The full numerical trace B∞=Ann U_r is the class-constant space of actual head, clean and mask classes; the clean labels are 0,a,1 and the terminal is literal and separate. The core mask H is genuine F3 at clock σ. Every head class has constant nonzero amplitude w=P(c), and the true grade-five contrast R=P(c)−w−P(σ)H is supported precisely on the clean classes.

## 1. Exact interpolation residue on the five omitted fixed labels

The nonzero numerical q measure on the thirteen head labels kills every polynomial through degree eleven, so its unique sharp coefficients are η/K′(r) with η nonzero. The actual raw equality bw=λ d+B(q+αe) has B nonzero. Pair it with each head class indicator, which belongs to B∞ and therefore kills both true reverse cores. Since the q sum on clean and mask classes is zero, this gives the actual **pooled ordinary mass on the head class at r** as

    γ / (P(r) K′(r)),     γ=Bη≠0.

No assumption on an individual sign or on distinct physical copies is made. Let β⁰_p denote the positive weight of the fixed eight-node Lobatto rule at p. The true grade-five R paired with fixed degree-seven scalar cardinals gives ordinary pooled weights β⁰ on the three clean classes: at each one its R value P(c) is nonzero, and all other classes have R=0. The mask has total ordinary mass zero by its genuine pure test. Subtract these three clean weights from the actual degree-thirteen ordinary quadrature and its fixed degree-thirteen Lobatto target. This gives the same moments, through degree thirteen, for the actual thirteen-head ordinary measure above and the positive fixed masses β⁰_p at the five roots p of P.

The distinct root set of KP consists precisely of those thirteen and five sites. For every scalar polynomial f of degree at most sixteen, taking the top coefficient in its Lagrange interpolation on these eighteen distinct sites gives

    Σ_{K(r)=0} f(r)/(P(r)K′(r))
         = −Σ_{P(p)=0} f(p)/(K(p)P′(p)).

This identity also holds if P is not monic: its leading coefficient is common to every highest-coefficient read and cancels. The fixed five-root cardinal moments then yield the five exact equations

    K(p) = −γ/(β⁰_p P′(p))     for every root p of P.

In particular K(p) has alternating signs on those ordered fixed five points, because β⁰_p>0 and the derivatives of the simple real-root polynomial P have alternating signs there. Thus there is at least one real head between each adjacent pair. These sign and residue statements are valid even when one clean class has several raw copies.

## 2. Actual early/late primitive hulls, with the required clean-support guard

Let i be the first physical row in the proper clean class at a. The actual E6 input C R is supported on its clean copies and on the literal terminal; the origin is cleared. On each physical row strictly before i its advance is zero by lower triangularity. The true output A(C R) lies in E7⊂B∞, so its value is common to all raw members of any head class. Write T(x)=∫₀ˣ tP(t)dt. The genuine pure error lies in F7=U_f+wP₄; the mask does not participate at any head. Hence there exists a polynomial Q₄ of degree at most four such that

    M_f(x)=T(x)+P(x)Q₄(x)

vanishes at every head label with **some actual row strictly before i**. This allows a head class to straddle i: its earlier raw output forces the whole class read.

Independently take the genuine E6 input (1−C)R. Its ordinary covector b(1−C)R is supported on actual clean rows at 0 and a, not the literal terminal. Define V(x)=∫ₓ¹(1−t)P(t)dt. The actual transpose read obeys

    Aᵀ(b(1−C)R) − b V(c) ∈ M7⁰ = U_r+qP₃.

Indeed pair it against any true E6 stage vector. The two exact ordinary scalar integrals are Fubini mates, because the first product has grades 6+7 and the second 7+6; the literal terminal component is zero because Ae_s=0 and V(1)=0. This earns the terminal-zero flag on the genuine primitive and does not extrapolate Aᵀ applied to an arbitrary degree-seven vector.

Let j be the last physical row of nonzero b(1−C)R. The positive proper clean mass ensures there is such a row at or after i. At a head class all of whose raw members are after j, the entire transpose read there is zero by causality. Summing covectors against its actual class indicator kills U_r. The ordinary head mass is B times its q pool divided by P, by §1, and that q pool is nonzero. Therefore every such later head is a zero of

    M_r(x)=V(x)+P(x)Q₃(x)

for some real Q₃ of degree at most three (absorb B into Q₃). No support at a repeated clean origin was erased: the use of the last **nonzero** input includes every b-live physical copy at c=0 or a.

If j=i, these two sets cover all head classes: each has either a raw member before the first proper clean or all raw members after that row. Then the exact product relation is

    M_f M_r = K W,          deg W≤4.

The two factors are nonzero: if P divided T or V, it would have five roots in common with that primitive and its derivative; the degree-at-most-seven primitive would have five double roots and be zero, which its explicit derivative excludes. The degree bound for W is 9+8−13. The quartic W is thus fixed up to the single scale γ by its five exact values

    γ W(p) = −β⁰_p P′(p) T(p) V(p)     at all five roots p of P.

In particular the number of distinct head classes with some earlier raw member is between five and nine, and the number entirely later is between four and eight. This is a test on an actual causal e/duplicate-supported chronology, not a new tableau obtained by deleting physical rows. The guard j=i holds, for example, when the sole proper clean is a physical singleton and all later numeric-zero clean copies have zero individual b. If j>i, only the separately stated early and late vanishing conditions are asserted; a middle head class cannot just be declared covered.

~~~sh
bash replay.sh
sha256sum -c SHA256SUMS
~~~

The exact replay pins the original flag arithmetic and regular constant structure; no new Lean or numerical root fit is claimed.
