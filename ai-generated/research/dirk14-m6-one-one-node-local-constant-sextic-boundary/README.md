# Original real DIRK14 M6 (1,1): exact two-sided fixed-sextic early fibres

**Scope.** In the real width-19 original M6 (1,1) node-local constant-forward, cleanless chart of the [raw boundary packet](../dirk14-m6-one-one-node-local-constant-raw-boundaries/README.md), assume the true endpoint profile P is a nonzero constant. Then in either actual retained orientation there are at most twelve ordered, or six unordered-first-two, algebraic fibres for the first three nonzero headed clocks. A scalar-zero head cannot intervene before the fourth; the fourth physical head is the next raw row (forward 6, inverse 14), with an explicit necessary degree-thirteen contact over the first-three fibre. This is not a proof that those fibres have a continuation, nor yet a full exclusion.

## 1. Actual ternary pivot and fixed-sextic equations

The raw boundary proof locates the first three actual heads in each true compensated bank. Its true degree-three commutator gives the zero third diagonal, and the actual degree-three/four primitive errors give the same cubic determinant as the pinned reverse-cubic ancestor, now in either bank. Let a,b,z be the literal nonzero clocks in bank order (forward clocks c, or inverse clocks y=1−c), and p3=x(x−a)(x−b). With φ=Jp3 and U=J[xp3], all three true R/β values are in the ratio of φ, and U/φ fits a single affine ℓ. The exact determinant of those three scalar columns gives

    z(a²+b²−4ab)+ab(a+b)=0.

All three φ values are nonzero because each actual R/β is a nonzero multiple of the corresponding head amplitude. In particular a,b are distinct nonzero, b≠2a, a≠2b. Put u=a, r=b/a, H=1+r²−4r and g=−r(1+r). Then z=g u/H. Here H≠0: otherwise the homogeneous gate also implies r(1+r)=0, which does not solve H=0. Also r≠−1 by z≠0.

Since P is constant, all heads have w proportional to D in each bank, using fixed symmetry D(1−x)=D(x) in reverse. The two actual φ ratios give the following integer-coefficient polynomial equations:

    G(r,u) = (2r−1) D(r u) − r³(2−r) D(u) = 0,
    F(r,u) = (2r−1) H⁶ D(g u/H) − Λ D(u) = 0,
    Λ = 3g⁴ H² − 4(1+r)g³ H³ + 6r g² H⁴.

These equations do not suppose either first head clock is a fixed D root; in fact actual headed clocks cannot be any proper fixed root in this chart. The formulas follow from φ(a)=a³(2b−a)/12 and explicit φ(z).

## 2. Exact univariate reduction and real census

The padded (6,6) resultant in u has r-degree at most 120: the ascending-u coefficient degrees of the two polynomials are at most 7 and 13 respectively. Its exact degree is 120. Remove the exact factor

    (r+1)²(r−2)⁶(2r−1)¹² r¹⁸(r−1)²⁰,

which uses only already forbidden r values. The primitive degree-62 quotient is squarefree, coprime to these removed factors and to the two degree-six leading coefficients in u, and has exactly twelve real roots in the replay's disjoint rational brackets. For each such r a common u, if the actual guards hold, is unique: both specialized polynomials keep their full degree in u, and a simple resultant root has Sylvester nullity at most one, since nullity two would force order of vanishing at least two. This last fact follows by a constant nonsingular row change at the root to produce that many zero rows and multilinearity of the determinant. With full degrees the nullity is the degree of the common divisor. Any ordered actual triple in either chronology falls in this finite set. Swapping the first two in the equations preserves the ratio conditions and primal cubic gate and pairs r with its reciprocal; the fixed r=±1 are excluded. Thus at most six fibres up to that interchange are possible, without reversing or equating the physical order of the first two rows.

The replay first uses exact integer multivariate elimination, then compares the entire resultant independently at 121 distinct integer r by an exact padded 12-by-12 Bareiss determinant. Equality at all 121 points certifies equality of degree-bounded polynomials even if the u degrees drop in the samples. Exact division/gcd and rational real-root counts certify the guards and real bracket counts. No rounding of unknown tableau taps is used.

## 3. A genuine fourth contact, with the scalar-zero row first removed from the queue

Normalize the true head R so R/β=φ at the first three sites, and put p4=(x−z)p3. Its exact degree-four scalar error is −R(ℓ−z), where ℓ was calibrated by the actual U/φ ratios. Indeed p4=xp3−zp3 and both true error multipliers are paid in projected grade four/five. If a pure head at scalar zero occurred before the fourth nonzero debut, the input βp4 would be zero through it, and its nonzero R would force ℓ(0)=z. There is no other possible early pure class in this regular chart: the only same-clock collision in either initial bank can be a head with the corresponding earlier literal scalar-zero clean endpoint (the other clean endpoint is physically last, and the only identical-class duplicate is stage 18 or already removed).

Write F_ab=(2b−a)(2a−b)≠0 and H_ab=a²+b²−4ab. Direct integration at a,b gives

    ℓ(0)=ab(a+b)/(5F_ab),    ℓ′=−6(a−b)²/(5F_ab).

Since z=−ab(a+b)/H_ab, the equality ℓ(0)=z with nonzero ab(a+b) would give 3r²−7r+3=0. The exact degree-62 quotient is coprime to that polynomial by the replay. Hence no such intervening pure head exists. The next physical head really is forward raw row 6 or inverse raw row 14.

At the fourth clock x, put r_x=η D(x), with η=φ(a)/D(a)≠0, and k=[r_x−φ(x)]/p4(x), which is guarded by the distinct nonzero heads. Then through that entire actual prefix R matches β W for W=φ+k p4, including the anchored clean endpoint. Compare N′R (or A′R) with the matched scalar advance βW. The true affine pure errors and Jφ=xφ−U give the necessary fourth equation

    p4(x) [Jφ(x)−r_x(x−ℓ(x))]
       + [r_x−φ(x)] [Jp4(x)−r_x(ℓ(x)−z)] = 0.

Both operands are actual matched through the row; no grade-six head refund is invoked. As a polynomial in x it has degree thirteen, with nonzero leading −(η·429)² ℓ′. Thus it is a genuine finite further boundary on each of the first-three fibres. No claim is made that a real surviving root gives a valid later tableau, or that opposite orientations partition the heads in any chosen numerical order.

~~~sh
bash replay.sh            # python-flint and SymPy, no Lean or pinned native build
sha256sum -c SHA256SUMS
~~~

The original triangular proof is mathematical. No unrestricted real DIRK14 interval change is asserted.
