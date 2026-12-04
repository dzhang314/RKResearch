# No rational sixth-to-third clock ratio of height at most 100,000

**Theorem.** Let \(z=c_6/c_3\) for a real nineteen-stage order-twelve ERK tableau in the late-surplus full-spread, one-adjoint-escape chart with head lengths \((2,3)\). If \(z=a/b\) is reduced, \(b>0\), then
\[
                         \max(|a|,b)>100\,000 .                          \tag{1}
\]
More generally, the exact residue exclusions in the transcript forbid whole congruence classes of \(p\)-integral ratios, without a height bound. They also apply at a place of an algebraic inlet where \(z\) has the indicated prime-field residue. The result does not rule out all rational or all real \(z\), does not bound the heights of arbitrary tableau coefficients, and does not change the unrestricted ERK12 stage interval.

## An entire residue class, not one numerical choice

Use the [original inlet equations](../erk12-late-surplus-two-three-formal-root-exclusion/README.md). Put \(r=c_8/c_3,\ t=c_3,\ x=c_{10}/c_3,\ y=c_{11}/c_3\). The inlet belongs to the component \(M_{135}(z,r)=0\). It also satisfies \(f_r=R_3=0\) and \(A_2=Z_q=0\). These are the actual integer polynomials reconstructed from the pinned original source, not interpolations from this sieve. Their degrees in \((z,r,t,x)\) are respectively \((135,85,0,0),(4,4,5,0),(34,18,10,0),(8,4,0,2),(5,3,5,3)\). The earlier component proof has already treated the possible competing components and vertical specializations; we do not divide a resultant by a factor merely because that factor drops degree modulo a prime.

Fix a prime \(p>12\) and an integral \(z\) at a place above \(p\). We accept its residue as **excluded** only when every possible residual \(r,t,x,y\) is excluded:

1. The specialized \(M_{135}\) must retain its full degree 85 in \(r\). Its leading coefficient is then a unit, so any actual \(r\) is integral at every extending place. Factor the **whole** polynomial over the prime field, including multiplicities. The replay checks irreducibility, the product with its actual leading scalar, the total degree, and that each finite-extension generator is the asserted root. Conjugate roots of an irreducible factor give Frobenius-conjugate calculations. Multiple residue roots are not assumed to lift uniquely.
2. At each such \(r\), at least one of \(f_r,R_3\) retains its full \(t\)-degree (5 or 10), hence \(t\) is integral. A constant gcd excludes that fibre. Otherwise this implementation proceeds only with a **linear** gcd, so the residue of every possible \(t\) is forced. Apply the same rule to \(A_2,Z_q\) for \(x\), with full degrees 2 and 3. A dropped degree in one equation is harmless only if another unit leader establishes integrality.
3. Test the noncollision guards and every denominator used by the [original scalar fits](../erk12-late-surplus-two-layer-q-first-both-fits-regular/README.md), including \(z(z-2)(3z^2-15z+20)\), the calibrated slope, \(F(\xi)\), the marker at \(r,x\), and \(M_rE(x)D(r)D(x)\). Losing a guard leaves the fibre **undecided**, not excluded. With these units, compute the original stage-eleven charge, divide by the five known distinct monic clock factors, and test the remainder. A nonzero remainder violates the original necessary divisibility. Otherwise demand that the resulting polynomial \(\Upsilon(y)\) retain its full degree two. The actual \(y\) must then likewise be integral, even when its reduction is repeated or lies outside the residue field used so far.
4. At this inlet form the [sextic Hermite determinant](../erk12-late-surplus-two-three-two-clock-pole-filter/README.md#1-the-two-new-clean-abscissae-give-a-bilinear-interpolant), in the same variable \(y\). The entries use only the six-known-knot interpolation, polynomial operations, and unit moment denominators. Its zero is necessary independently of the unknown physical \(c_{12}\); **neither \(c_{12}\) nor any other free tableau coefficient is assigned a residue**. A constant gcd with \(\Upsilon\) excludes every algebraic extension of the residue field. A nonconstant gcd is left undecided.

If any irreducible \(r\)-factor is undecided, the whole class is **not certified**. For example, at \(p=101,z\equiv6\), the \(r\)-factors are squarefree of degrees \(3,6,29,47\); all four pass the unit-leader tests and give a constant final gcd. Thus every \(z\in\mathbb Z_{(101)}\) of residue 6 is excluded, not just the integer 6. At residue 3 there is a degree-one factor of multiplicity 35 where the full \(t\)-leader test fails; the congruence class of 3 is not excluded. As a separate characteristic-zero theorem the **exact** value \(z=3\) is impossible. This distinction applies equally to denominator collisions and the other unproved residue classes.

## Covering all reduced fractions in the height box

The full prime-field sweeps and numbers of certified excluded residues are:

| prime | 101 | 103 | 107 | 109 | 113 | 127 | 131 | 137 | 139 | 149 | 151 | 157 | 163 | 167 | 173 | 179 | 181 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| excluded | 75 | 62 | 75 | 69 | 72 | 95 | 89 | 95 | 110 | 120 | 112 | 121 | 125 | 134 | 124 | 130 | 130 |

These are 1,738 certified classes, covering 8,504 irreducible \(r\)-fibres in the excluded classes. The exact replay lists the complementary residues for each prime. For each denominator \(1\le b\le100\,000\), a prime \(p\nmid b\) permits only the numerator residues \(a\equiv bs\bmod p\) for \(s\) in its complementary list. If \(p\mid b\) no restriction is imposed at that prime. The replay repeats this \(p\)-bit pattern across the entire signed interval \([-100\,000,100\,000]\), intersects it for all 17 primes, then keeps only numerators prime to \(b\). Thus no assumption about density or independence is involved.

The seven remaining reduced fractions are exactly
\[
              -42333/23252,\quad 0,\quad 1,\quad 2,\quad 3,\quad4,\quad5/3 .
\]
The first reduces to \(79\bmod193\). Its two \(r\)-factors of degrees 1 and 84 both give constant final gcds; this whole additional class is excluded. The six small values are excluded by the [previous characteristic-zero theorem](../erk12-late-surplus-two-three-nodal-moment-obstruction/README.md), which includes the exceptional branches at 3, 4 and \(5/3\). This proves (1).

Run: `python3 check.py` with SymPy and python-flint. A cold source-only run, reconstructing the five inlet polynomials and all residue factors rather than loading factor or output caches, took 129.3 seconds on the research executor. This is an exact arithmetic certificate and written proof, not a native Lean theorem.
