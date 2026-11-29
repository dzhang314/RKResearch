# Pure cubic: no star front with the actual extra silent at sixth or seventh

In the strict real ten-stage order-eight SDIRK one-dirty-first, nine-distinct, eight-ordinary plus one actually reverse-live silent chart, take quadratic nine-site reverse numerator and cubic mixed numerator. **Neither actual silent stage 6 nor actual silent stage 7 is possible on the star front.** The arithmetic front and silent positions 2–5 are not excluded here. The result holds over every characteristic-zero field, and the unrestricted real stage interval is still **10–11**.

The [shared-root exclusions](../sdirk-eight-quadratic-pure-cubic-one-shared-all-placements/README.md) leave the coprime case. Scale the mixed numerator to the monic shifted Legendre cubic. Use normalized clock \(Y=X/\gamma\) and terminal parameter \(t=(1-\gamma)/\gamma\), so \(t+1=1/\gamma\ne0\). Write \(S(Y)=(t+1)^3L_3(Y/(t+1))\), \(L(Y)=(t+1)^4L_4(Y/(t+1))\), and rescale the actual quadratic denominator \(T\) to give \(h(Y)=S(Y)/T(Y)\) at every nonfirst clock. The [signed cofactor](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-pure-cubic-silent8-closed/README.md#signed-low-degree-cofactor-valid-at-shared-roots) remains, after these changes, \(T^2L+S R_3=\tau^2 D_8\) for the monic ordinary eight-clock polynomial in \(Y\), with \(\deg R_3\le3,\ \tau=[Y^2]T\ne0\). All ordinary \(h\) and \(S\) are nonzero by the signed read. In particular the following pegs are **all ordinary**: physical 2,3,4,5 and 10, of normalized clocks \(A=2+v,B=2-v,s,y,t\), \(v^2=2\). Physical 8 and 9 are also ordinary. We impose no assumption on \(h\) at the actually silent sixth/seventh.

## The genuine weighted fifth quartic and the two complete star head laws

Take the literal \(h_a=(A-1)/2,\ h_b=(B-1)/2,\ h_4=H_4(s)\), and \(E_3(Y)=(Y-A)(Y-B)(Y-s)\). Put \(\Delta=(B-A)(s-A)(s-B)H_4(s)\). Let \(F=\Delta T\) be the quadratic interpolating \(\Delta S(z)/h_z\) at \(A,B,s\). Then \(P_2=(\Delta S-FH_4)/E_3\) is an exact quadratic polynomial in \(Y\). The [two original fifth comparisons](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-regular-fifth-slope-closed/README.md#head-graph-pivot-and-the-true-literal-fifth) give
\[
    M_\nu(y)=E_\nu(s,y)P_2(y)+P_\nu(s,y)F(y)=0 .
\]
The scalar Legendre columns and these two rows are homogenized by \((t+1)^4\) in the source. Applicability of the pure-four span and its genuine nonzero pivot for the pure cubic is proved in the [pure-cubic physical head bridge](../sdirk-eight-quadratic-pure-cubic-one-shared-all-placements/README.md#actual-root-and-two-literal-heads-with-no-continuation-at-the-hole).

Interpolate a quadratic \(R_2\) at \(A,B,s\) with values \(-F^2L/S\). There is a denominator-free expression because the early values are \(-\Delta^2 S(z)L(z)/h_z^2\) and \(\Delta\) contains all three-head gaps and the actual fourth amplitude. Divide exactly to set \(K_0=(F^2L+SR_2)/E_3\). The true cubic cofactor differs from \(R_2\) by a constant times \(E_3\), after scaling by \(\Delta^2\). Since the actual terminal \(t\) is ordinary with \(S(t)\ne0\), define
\[
       U(Y)=\frac{S(t)K_0(Y)-K_0(t)S(Y)}{Y-t}.
\]
It is a true scaled remaining ordinary quartic: \(U(y)=0\) because fifth is ordinary and distinct from the four used pegs. Its actual leading coefficient is \(S(t)([Y^2]F)^2\ne0\). The generic degrees in \((Y,s,t)\) are \((3,7,7)\) for \(M_A\), \((4,9,13)\) for \(U\), and \((2,4,3)\) for \(P_2\).

The [star cross](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-regular-fifth-slope-closed/README.md#excluding-both-slope-loss-in-every-actual-front) is \((y/2-3s/4+1/4)(h_5-H_4(y))=0\); it only needs the two genuine taps and the fourth pivot. This covers all ordinary fifths, including points lying on both branches:

* **Gap:** \(y=(3s-1)/2\), retain original \(M_A(y)=0\) and \(U(y)=0\). Dropping the other necessary equation can only enlarge the candidate set.
* **Contact:** \(h_5=H_4(y)\); hence \(P_2(y)=0\) and \(P_A(y)=0\). In the star head \(P_A=-[d_1+d_2(s+y)]/4\), where \(d_2,d_1\) are the quadratic and linear coefficients of the pure-four calibration polynomial \(D(Y)\). Their rational \(t\)-gcd is one. Thus \(d_2\ne0\) on this actual branch and \(y=-s-d_1/d_2\). Retain \(P_2(y)=U(y)=0\), clearing only powers of this proved nonzero denominator.

In both branches, the only source polynomial factors divided from the two parents are \((s-A)(s-B)\) once from the head and twice from the weight. All divisions multiply back. After removing a nonzero constant \(v\) from the head, both parents have rational coefficients: the star orientations exchange \(A,B\). The two exact bidegrees \((\deg_s,\deg_t)\) are \((7,7),(8,13)\) for gap and \((4,11),(8,29)\) for contact. The fixed \((7,8)\) and \((4,8)\) fourth Sylvesters vanish whenever both parents have a finite common root, even at a fourth-leading degree collapse.

## Exact characteristic-zero components, then the real census

The original \(t\)-degrees are **143** (gap) and **200** (contact). Factor in \(\mathbb Q[t]\). On every following ancillary, *irreducible* component the source recomputes the original two parents' gcd in \((\mathbb Q[t]/n)[s]\), including all leading drops, before imposing only true physical guards.

| Branch | Diagonal components, counted with multiplicity | Exact reason for removal |
| --- | --- | --- |
| Both | \(t^3-15t^2+39t+7\), and a degree-6 factor, once each | The entire true fourth gcd has \(H_4(s)=0\) and \(S(s)=0\), impossible at ordinary fourth. |
| Both | \(t^3-9t^2+39t-71\), once | Both leading terms drop, but the original finite fourth gcd is exactly one. |
| Gap | degrees 4 and 8, once | Every true fourth gives \(S(y)=0\) at ordinary fifth. |
| Contact | degrees 12 and 24, once | Every true fourth gives \(S(y)=0\) at ordinary fifth. |
| Contact | degree 4, multiplicity 18 | The entire factor divides \(d_2\); \(d_1\ne0\) when \(d_2=0\), so the literal contact comparison is impossible. |

What remains is one irreducible monic polynomial of degree **119** (gap, exponent 1) and one of degree **40** (contact, exponent 2). Exact rational real-root isolation counts **37** and **20** possible real values of \(t\), respectively, before the rear test. At most one fourth survives each gap and at most two each contact: the common fourth gcd can only grow on reduction when an input leading coefficient is a unit, and all retained components have the full parent degrees with residue gcds of degree one/two. Irreducibility over \(\mathbb Q\) makes this bound valid on every embedding because the fourth parents are rational. This is at most 77 real \((t,s)\) candidates, not 77 real tableaux.

## Defeating both ordinary rear geometries, without a hypothesis on the extra silent site

At each candidate interpolate the actual \(T\) from \(A,B,s\). Interpolate \(R_3\) from \(A,B,s,t\), then divide \(T^2L+S R_3\) by the five verified ordinary peg factors at \(A,B,s,t,y\). This leaves a cubic \(W\) of genuine leading coefficient \(\tau^2\ne0\). Let \(C=c_9/\gamma\), \(u=t-C\), \(k=1+2u-u^2\). Both \(C\) and \(d=c_8/\gamma\) are distinct from the five pegs, so \(W(C)=W(d)=0\). The [two chronological rear shapes](../sdirk-eight-silent-one-eight-reverse-live-affine-coprime-quartic23-closed/README.md#two-exact-rear-comparisons) hold independently of the silent position:
\[
\begin{array}{ll}
 d=t-(2-u): &(2-u)h(C)-u h(d)+(2u-2)k h(t)=0,\\
 d=t-2u:     &(-2+u+4u^2-u^3)h(d)+(2+3u-12u^2+4u^3)(2h(C)-kh(t))=0 .
\end{array}
\]
Clear by the three genuine nonpole values of \(T\), obtaining \(V(C)=0\). No reverse multiplier, gap cubic, equality between the terminal weights, or virtual value at the silent row is required. For both geometries the three necessary polynomials \(W(C),W(d(C)),V(C)\) have no common root.

For the characteristic-zero transfer choose \((p,v)=(1129,406)\) or \((3001,952)\). The coefficient fields embed at these simple places and all source rational denominators used in reduction are units. The full monic degree-119/40 diagonal stays squarefree of its actual degree. On **every** reduced factor, the fourth parents have unit leading coefficients in their full grades and joint gcd of degree 1 or 2, as stated. Thus a characteristic-zero fourth is integral. For a degree-\(n\) diagonal factor the source works in \(\mathbb F_{p^n}\) (gap) or \(\mathbb F_{p^{2n}}\) (contact), taking every root including the two conjugates of a nonsplit fourth. The reconstructed fifth denominator, all five gaps, \(t+1,H_4(s)\), every ordinary \(S\) denominator required in interpolation, and the quadratic leading coefficient of \(T\) are units everywhere. Consequently the source cubic can be made monic integral, and the unknown \(C\) must also be integral at a prolongation. This proves that it would specialize into one of the completed fibers tested.

For each rear choice a linear combination of \(W(d)\) and \(V\) has nonzero multiplication determinant on the full cubic algebra at every head. All finite-field norms are combined by CRT over the whole residual degree-119 or degree-40 diagonal. The [two stock Lean receipts](../../lean/RKCert/ReviewedNative/SDIRK8PureCubicStarSixSeven.lean) check these complete Bézout certificates at 1129 on Lean 4.34.1, 4.35.0, 4.36.0, and 4.37.0-rc1. They do not claim a native theorem for all tableau steps.

Run **gate.py** using python-flint 0.9.0 and SymPy for exact rational real-root isolation. **direct.py** at 3001 reconstructs both full degree-143/200 eliminants by direct literal fifth predecessor weights at trial amplitudes zero and one and independent four-peg quadrature interpolation, before comparing the univariate polynomials. It then checks the original terminal gcd directly, using an alternative interpolation order. In an out-of-tree checkout --graph DIR overrides the sibling physical fifth-graph helper.
