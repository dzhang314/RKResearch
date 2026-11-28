# 2026-11-28: D/S (2,1), rear sees the other doubled label

Use the [oriented D/S (2,1) assumptions and reconstruction](FRONT-ENDPOINT.md): all-dirty strict ten-stage SDIRK8, exactly eight distinct clocks, characteristic zero, front endpoint D \(a=-h\), rear endpoint S \(b=h\), and the other doubled label \(d\). The front sees both D, while the rear sees exactly one. This packet excludes the remaining orientation within that count: the visible rear D is **\(e=d\)** rather than \(a\). It covers constant and nonconstant affine \(F\) without any parity assumption, and both possible degrees of \(M\). No fourth-row fact is needed.

The front D phase uses the actual offset \(d-a\); the rear D phase uses \(b-d\). At either end A2, A3, and star are the literal phase roles; star carries both physical orders with identical observed scalar defects. The visible D at \(d\) fixes \(J=B\lambda=-L_4(d)/(g_d r_d)\), where both measured values are nonzero. The other D's unseen copy at \(a\) has defect \(-2\lambda L_4(a)/J\) from the product and the measured first \(1/2\). It must differ from \(1/2\) but its chronology is not assumed. The two actual rear S fix \(\bar M=\lambda M\), and the front S \(x\) fixes the scale via \(g_x\bar M(x)=\lambda N(x)\). The true all-dirty \(N(x)\ne0\) is the only scale pivot used. The front U observations give the quadratic \(\bar A=\lambda A_2\); the visible repeated D U follows automatically from \(J\). Both actual rear S U and the [uniform trace](../sdirk-eight-all-dirty-uniform-trace/README.md) on \(\bar D_3=D\bar M+f\bar A\) are necessary, producing the three scalar polynomials in \(h,d\) from the common `phase_core.py`.

As before, exact nominal resultants in \(d\) imply the following irreducible degree census for \(h\). All removed factors are genuine units. An \(h\)-only scalar equation is kept directly if needed, never replaced by a degree-zero resultant.

| Front, rear | Irreducible \(h\) factor degrees (power shown above 1) |
|---|---|
| A2, A2 | \(2,6,8^{[2]},16,30^{[2]},58\) |
| A2, A3 | \(4,4,6,8^{[2]},12,16,34,44\) |
| A2, star | \(8^{[2]},16,34,48\) |
| A3, A2 | \(2,3,4,4,6,8^{[2]},12,16,44,52\) |
| A3, A3 | \(2,2,3,4,6,8^{[2]},12^{[2]},16,18^{[2]},27\) |
| A3, star | \(1,2,2,8^{[2]},12,16,33,36\) |
| star, A2 | \(6,8^{[2]},9^{[2]},48,66\) |
| star, A3 | \(6,8^{[2]},9^{[2]},12,36,39\) |
| star, star | \(2,4,8^{[2]},8^{[4]},9^{[2]},35\) |

The exact field checks in the [front-endpoint packet](FRONT-ENDPOINT.md) cover constant, linear and small direct exact gcds. For the additional degree-two or degree-four common d possibilities, the replay uses the following exact proof. First take a simple good residue place in the irreducible \(h\) field, with one true d equation at full nominal degree. Its common residue gcd gives a bound of two or four on the degree of the exact common polynomial, as before. A candidate polynomial of that degree is taken from a genuine guard or a subresultant and verified in the exact field: nonzero leading coefficient, and zero pseudo-remainder in every necessary scalar row. Pseudo-remainders only multiply by powers of that verified nonzero leading coefficient, so vanishing is checked without a dense field inverse. Finally, the product of some **genuine nonzero guards** has zero remainder modulo the exact common candidate (the checker may use their squares). This is an exact assertion that all roots lie on some forbidden guard, not a rejection of roots merely because a residue guard vanished. The degree bound precludes additional roots over any splitting extension.

In the A2/A2 degree-30 \(h\) field and the A3/A3 degree-12 and degree-18 fields, the quadratic supports are entirely in \(L_4(d)=0\). The star front produces three more degree-two supports, all forced to zero by true phase or clock/residual guards, and star/star has a degree-four support on the exact \(L_4(d)\) polynomial. The deterministic driver prints each successful proof receipt; it never treats an unproved good-place search result as a closure.

Run **`python check_visible_d.py`** with SymPy 1.14 and Python-FLINT 0.8. This is a source proof and exact coefficient certificate. No other count or new unrestricted stage floor is asserted here. Together with [visible front D](FRONT-ENDPOINT.md) this exhausts D/S (2,1); [D/S (2,2)](../sdirk-eight-all-dirty-eight-clock-asymmetric-endpoints-two-two/README.md) and [D/S (1,2)](../sdirk-eight-all-dirty-eight-clock-asymmetric-endpoints-one-two/README.md) are separate established counts in the same endpoint orientation. After these exclusions the unclosed D/S counts are \((2,0),(1,1),(1,0)\).
