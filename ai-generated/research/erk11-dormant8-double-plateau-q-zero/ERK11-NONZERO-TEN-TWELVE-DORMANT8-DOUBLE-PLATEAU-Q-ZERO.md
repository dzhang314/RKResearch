# The two actual plateau second pools cannot both be zero

**Scope.** Keep the regular all-live ordered-field ordinary ERK11 equality problem at seventeen stages with two half-clock carriers, both seventh boundaries genuine, unequal nonendpoint widths, \(q=10,n=12\), both active plateau pairs full, dormant physical 8 sharing \(s\) with active 9, and distinct nonendpoint active 10. Both temporal contents, the primitive cofactor vector, and the actual endpoint-profile and slope guards are live. This excludes the simultaneous actual reads \(Q(a)=Q(d)=0\), where \(a,d=1-b\) are the two plateau clocks. It is **not** an exclusion of either individual zero, the rest of this topology, or any numerical stage count. No terminal exactness or nonzero affine-rank slope is assumed in this result.

## 1. The double-zero mask is rank-safe and forces a positive dormant weight

The actual normalized second pool \(Q\) is a nonzero degree-at-most-four polynomial. If its two distinct plateau values vanish, write \(Q(X)=(X-a)(X-d)R(X)\) with \(\deg R\le2\). The already paid three corrected ordinary moments are, for \(j=0,1,2\),
\[
 \int X^j X(1-X)(X-a)(X-d)Q(X)=\rho s^jQ(s),\qquad
 \rho=b_8s(1-s)(s-a)(s-d).
\]
Apply their linear combination with coefficients of \(R\). The result is
\[
 \int X(1-X)Q^2
  =b_8s(1-s)(s-a)^2(s-d)^2R(s)^2 .
\]
This uses the **actual dormant physical 8** which does not contribute to the active response pools at its clock. It cancels no plateau \(Q\) value. The left side is positive in an ordered field: the rational Jacobi Gram on degree at most four has LDL pivots \(1/6,1/120,1/2100,1/35280,1/582120\), as exactly checked by the replay, and \(Q\ne0\). Since \(s\) is interior and distinct from both widths, this earns \(b_8>0\) (and forces \(R(s)\ne0\)). The arithmetic exclusion below is stronger and does not divide by a signed weight as an ordinary inequality.

## 2. Exact bivariate anchors and their cost

Use the actual normalized primitive cofactor \(q_X=\sum_{i=0}^4 q_iX^i\); it is proportional to \(Q\) by a live scalar on this chart. Let \(A\) and \(B\) be the characteristic-zero width numerators of \(q_X(a)\) and \(q_X(d)\) after removal of only the previously earned live geometry, slope, derivative-cross and temporal-content factors. They have bidegrees \((20,16)\) and \((18,18)\), respectively. Thus any actual double-zero width pair satisfies \(A=B=0\), as well as the measured first-pool equation \(\Pi_{98,84}=0\). We do not solve the ordinary shape by dividing by either of \(Q(a)\) and \(Q(d)\). In particular no constant-hull or zero-affine-slope subchart is omitted.

The exact primitive integer norm \(\operatorname{Res}_b(A,B)\) has degree 642, against bound 648. Its cache-free CRT computation uses 55 primes (3301 modulus bits against the 3245-bit height bound), with an independent modular comparison. Its full rational factor degree/multiplicity ledger is
\[
 1^{12},\quad4,\quad4^2,\quad8^{25},\quad12^2,\quad14,\quad18,\quad57,\quad305 .
\]
The sole linear factor is the prohibited \(a=0\); the two degree-four factors are distinct.

## 3. Exact guard saturation, leading drops, and the two slope migrations

Each reduction in the first table is made over the exact field \(\mathbb Q[a]/F\), **before** checking any residue. Remove only the specified common factors with a live guard from the actual \(A\) anchor. In the degree-four multiplicity-one field the original \(b\)-degrees are already \(15,17,81\) for \(A,B,\Pi\); thus its leading loss is genuine, not a dropped affine solution.

| Exact field | Removed linear factors from \(A\) | Simple \((p,a,F'(a))\) | Retained residue \(b\)-degrees \(A,B,\Pi\) |
|--|--|--|--|
| degree 4, multiplicity 1 | none, exact leading drops | \((23,4,18)\) | \(15,17,81\) |
| degree 4, multiplicity 2 | \(b\), twice | \((17,16,14)\) | \(14,18,84\) |
| degree 8 | \(H\), five times | \((17,8,16)\) | \(11,17,84\) |
| degree 12 | \(z_D\), once | \((23,8,20)\) | \(15,18,84\) |

Every retained anchor keeps its exact \(b\)-degree, and the complete residue triple gcd of it with \(B,\Pi\) is 1. In the degree-twelve field the pair gcd prior to \(\Pi\) has degree one and must not be discarded merely from its residue guard. In the others the pair already has gcd 1. For degrees 14 and 305, the places \((23,7,17)\), \((43,19,1)\) likewise keep full degrees \(16,18,84\); the pair gcd has degree one and the full \(\Pi\) triple gcd is 1. Exact algebraic \(b\) must be integral at each selected full simple \(a\) place because the retained anchor is full degree. Thus the whole unit gcd excludes all its embeddings, even extension residue roots.

Two remaining factors use exact auxiliary migrations:

| Exact field | Live slope tested | Auxiliary resultant degree | \((p,a,b)\), derivatives \(F'(a),A_b\) | Full \(b\)-degrees \(A,B,\Pi,\text{slope}\) |
|--|--|--:|--|--|
| 18 | original left \(\ell_0\) | 344 | \((59,54,38)\), \(16,46\) | \(16,18,84,9\) |
| 57 | original right \(r_0\) | 300 | \((29,20,3)\), \(2,1\) | \(16,18,84,6\) |

In each case the exact auxiliary norm with anchor \(A\) is divisible by the indicated entire irreducible width factor. At the listed place the **whole** triple primary and whole pair auxiliary gcd are both the same linear \(b-b_0\). Bring any proposed physical \(b\) into that full simple local width place, where it is integral; the primary equations force its reduction to \(b_0\). Exact auxiliary divisibility and the checked leading units also give an actual auxiliary common root reducing to that same value. The derivative of \(A\) is a unit there, hence its simple local root is unique. The actual width must therefore satisfy the corresponding forbidden exact slope loss. This is not an inference from a modular slope zero.

The complete factor ledger is exhausted. The result is restricted to the two simultaneously zero plateau values and retains all rank-safe individual fallback formulas.

## Replay and formal scope

Run **python3 -B replay_erk11_dormant8_double_plateau_Q_zero.py** with python-flint 0.9.0 and its bundled FLINT library. The cache-free exact replay took 15.9 seconds. The adjacent Lean scalar file checks the double-zero moment right-hand side over arbitrary commutative rings and the exact degree ledger on 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1. The ordered Jacobi positivity, true plateau measurements, exact arithmetic and field transfer are mathematical/exact-computation arguments, not a full Lean stage theorem.
