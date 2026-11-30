# The actual silent eighth forces full four-peg shape rank on the arithmetic head

On the real ten-stage strict order-eight one-dirty-first, nine-distinct nonfirst, eight-ordinary plus one reverse-live silent chart, suppose the true silence is physical **8**, the literal head is arithmetic, the reverse denominator T is genuinely quadratic, and the numerator S is genuinely mixed in the shifted cubic C and quartic L, coprime to T. The four actual readings 2–5 determine a unique projective shape: the four linear rows in its five coefficients have rank four. This is not uniqueness of a tableau, or an unrestricted lower bound. The global real **10–11** interval is unchanged. The algebraic elimination is over characteristic zero after the uses of the stated physical head geometry.

## Hypotheses and original fourth/fifth data

Put X=c/γ, t=1/γ−1, A=2+v, B=3+2v, v²=2, s=c₄/γ, Y=c₅/γ. All four ordered clock pegs A,B,s,Y and both terminal pegs are ordinary on this support, and they are distinct. Their responses are nonzero: S=T h and the signed law with coprime S,T preclude a zero h at an ordinary peg. The [original two paid fifth equations](../sdirk-eight-quadratic-pure-cubic-one-shared-all-placements/README.md) in the arithmetic geometry give the actual polynomial Q(Y,s,t)=0 and the fifth response h₅=hN/J. The [weight-independent exceptional fifth-cross proof](../sdirk-eight-coprime-mixed-quartic-arithmetic-cross-weight-independent-eighth/README.md) excludes J=0. The true fourth response H(s) is nonzero. There is no use here of an ordinary reflected eighth, or of equality of the original terminal weights.

Interpolate T_C,T_L of degree at most two through Z/h for Z=C,L on A,B,s. These first three rows are independent by nonzero peg responses and the Vandermonde. A fourth rank loss forces both original fifth slopes
[
 F_Z=(JD Z(Y)-h_N(DT_Z)(Y))/((Y-A)(Y-B)(Y-s))=0,qquad D=H(s)(s-A)(s-B).
]
The stored forms have (Y,s,t) grades Q (2,2,4), F_C (3,7,3), F_L (3,7,4). The source verifies the quotient identities before cancellation.

Write U,V for the two original Sylvester resultants of Q against F_C,F_L in Y, and H for the determinant of Q,YQ,F_C,F_L in the four coefficient slots. Any finite common Y kills all three, including simultaneous leading drops. Their original common pure-s content over Q(v) has degree 7, with rational norm
[
(s^2-4s+2)^3(s^2-6s+1)^2(17s^4-204s^3+542s^2+196s-943).
]
Test every removed fourth in both literal orientations on the original rows. Two orientations collide with an early peg. In the other four, remove an exact Y-factor only if its defined peg is a true collision or the separately rejected J=0 seam. After those removals the three terminal norms have degrees (22,24,24), (36,40,36), (44,48,48) or (72,80,72), always with original rational joint gcd constant. In particular nontrivial numbers of complex roots do not get discarded on sign grounds.

Off this content the three divided parents have (s,t) bidegrees (11,18),(11,20),(9,14). The rational literal norms of the fixed-s-grade fourth resultants of the first against the second and third have exact terminal degrees 790 and 608. Their exact common primitive polynomial G is squarefree of degree 324 (irreducible degrees 8,16,72,84,144). The source checks finite common-root implications at coefficient drops by using full homogeneous Sylvester grades for all bounded integers, verifies checks outside the interpolation boxes in t and the temporary formal literal, and verifies every original content division by multiplication. These are inputs to, not substitutes for, the new terminal law.

## The quadratic that must inherit the actual repeated gap

With B₄=(X−A)(X−B)(X−s)(X−Y), rank loss makes
[
 P=(C T_L-L T_C)/B₄
]
a quadratic of degree at most two. The computed version is D P; before specialising, its last division subtracts the value of the cubic at Y, a remainder which is zero at true rank loss. Write S=λ C+L, T=λT_C+T_L; the true cubic coefficient λ is nonzero. The four pegs are ordinary. At each the cubic interpolated for the ordinary cofactor takes the value −T²L/S=−T T_L. Its degree-three representative is thus the remainder of −T T_L modulo B₄. The missing ordinary polynomial W=(T²L+S R₃)/B₄ consequently satisfies
[
 W=kappa S-lambda T P,quad kappa=[X²]T,[X²]T_L.
]
Both terminal clocks t,t−u are zeros of this same W. The [paid inverse-column gap and amplitude](../sdirk-eight-silent-eighth-entire-arithmetic-closed/TERMINAL-WEIGHT-ERRATUM.md) give φ(u)=u³−4u²−u+2=0 and 2h(t−u)=(1+2u−u²)h(t), without setting b₉/b₁₀=1. At both nonhole clocks T≠0. Subtracting the two W/T identities gives
[
 2P(t-u)-(1+2u-u²)P(t)=0.
]
This uses λ≠0, but not a nonzero P, leading quadratic coefficient, or κ. For A₀=P(t), B₀=P′(t), C₂=[X²]P the left side is (1−2u+u²)A₀−2u B₀+2u²C₂. Its original gap norm against monic φ and its fifth norm against Q have respective (Y,s,t) degrees (6,12,15) and (0,36,54); the source forms both over the original Q(v), including all actual denominators.

The fourth resultant of the last norm against the proper U would have to vanish at t. At 65537 and 65521 both literal signs give the original s-grades 36 and 11, so direct bivariate determinants compute an actual reduction of that fixed-grade resultant. They have finite terminal degree 1218. The full-degree G reduces to degree 324, and in every sign the two modular t-polynomials are coprime. Consequently the original common t cannot exist: the leading coefficient of the primitive G is a unit at the selected place, so a common height is integral at every extended place, and its reduced residue would be a common finite zero. No leading-degree assertion about the original third terminal projector, and no inference from a bare modular common divisor, is needed.

## Checking

With python-flint 0.9.0 and SymPy run `python -Bu certify.py` and `python -Bu direct.py`. The former regenerates the public module and verifies all source groupings; set RK8_EMIT=1 only to write a fresh generated copy. The latter independently evaluates both exact primary projectors coefficientwise at three split primes and reconstructs the actual nodal fit, missing quartic and quadratic gap identity for several free shapes at each of nine algebraic rank-loss triples. `stock.py LEAN EMPTY_DIRECTORY` checks the Init-only module and a separate consumer of every public theorem. The four Lean gates certify the complete modular Bezout coefficients of G and the third terminal remainder, not the physical-to-source argument. The only computational imports outside this packet are the published two-paid-fifth and [four-head source utilities](../sdirk-eight-quadratic-coprime-mixed-quartic-star-gap-reflected-reconstruction/README.md).
