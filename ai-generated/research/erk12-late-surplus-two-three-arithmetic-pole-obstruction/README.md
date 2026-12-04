# Arithmetic restrictions on the pole without assuming any forward clock ratio is rational

**Theorem.** On the real nineteen-stage ERK12 late-surplus full-spread, one-adjoint-escape chart with head lengths \((2,3)\), the calibrated monic forward marker \(Q(X)=X-\xi\) cannot have any of the prime-field residues certified in the accompanying transcript, at any place where \(\xi\) is integral. No rationality or prescribed residue is imposed on the initial scale \(t=c_3\) or on the forward ratio \(z=c_6/c_3\). In particular:

* The marker cannot vanish at the **terminal abscissa**, \(Q(1)\ne0\). Indeed the entire class \(\xi\equiv1\bmod103\) is excluded.
* The exact [open-family example in the reverse reconstruction](../erk12-late-surplus-two-three-three-clock-reverse-reconstruction/README.md#4-why-additional-forward-information-really-is-needed) cannot occur in an actual tableau, even when the two unspecified interpolation scalars and all forward clocks may vary: the simultaneous normalized moments \(d=1/4,\ \eta=m_1/m_2=7/8\) are impossible. Their only possible poles were \(1/2\), already excluded by coprimality, and \(5/6\), which belongs to the newly excluded residue \(85\bmod101\).
* These are restrictions on this chart, not an exclusion of all poles, rational tableaux or nineteen-stage order-twelve tableaux. The true terminal weight-vector entry remains its original value; a finite evaluation of \(F/Q\) at 1 is not a claim that the exceptional terminal row equals that evaluation.

## A uniform elimination is necessary before reducing a whole pole class

The [original inlet components](../erk12-late-surplus-two-three-formal-root-exclusion/README.md) and scalar fits give the necessary integer equations \(M_{135}(z,r)=f_r(z,r,t)=R_3(z,r,t)=A_2(z,r,x)=Z_q(z,r,t,x)=0\), with \(r=c_8/t,\ x=c_{10}/t\). The undivided affine calibration at the two distinct early clean abscissae \(2t,zt\) gives, for \(E=\xi\),
\[
 S(z,t;E)\coloneqq
 \frac{z^2(3z^2-15z+20)(zt-E)D_5(2t)-8(2t-E)D_5(zt)}{z-2}=0.          \tag{1}
\]
The numerator is polynomially divisible by \(z-2\), and the physical \(z\ne2\). No division at the pole or at a root of \(D_5\) is made. The degrees in \(z,E,t\) are \(4,1,6\), respectively.

Reconstruct the integral projection
\[
 N(z,t)\coloneqq \operatorname{prim}\operatorname{Res}_r(f_r,R_3)/
                                    [z^{29}(z-2)^{17}].                 \tag{2}
\]
All stripped factors are controlled: \(z=0,2\) are inadmissible, the pure \(z\)-factors \(z-3,3z-5\) are [independently excluded](../erk12-late-surplus-two-three-nodal-moment-obstruction/README.md), and \(9z^2-46z+60\) has no real roots. The other three irreducible factors \(N_n\) have bidegrees \((n,\deg_t N_n)=(3,5),(26,10),(81,85)\). We use each without shrinking it by an unproved saturation.

For each component eliminate \(z\) and let
\[
                      V_n(E,t)\coloneqq\operatorname{Res}_z(S,N_n).
                                                                         \tag{3}
\]
The Sylvester determinant has degree at most \(n\) in \(E\), since only the \(n\) rows from \(S\) depend on \(E\), all linearly. This bound applies to **every coefficient in \(t\)**. At \(E=0,\ldots,n\), the replay checks that \(S\) retains \(z\)-degree four and computes the entire exact integer resultant in \(t\). Every evaluated polynomial lies between the two listed \(t\)-exponents, inclusively:

| \(n\) | number of exact integral specializations | lowest possible exponent | highest possible exponent | degree after removing the common power of \(t\) |
|---:|---:|---:|---:|---:|
| 3 | 4 | 3 | 28 | 25 |
| 26 | 27 | 2 | 178 | 176 |
| 81 | 82 | 25 | 643 | 618 |

Thus each coefficient at a power outside the range vanishes identically: it has more than \(n\) distinct roots. Some individual specializations **do** lose endpoint coefficients; equal degree at every sample is not assumed. The charge scale \(t\) is a physical nonzero abscissa, so dividing by the certified universal power of \(t\) does not remove a method. This step is what licenses reducing a whole congruence class, rather than one selected rational or algebraic pole.

## Exclude every scale and every clock compatible with each accepted residue

At \(p=101,103,107\), fix a candidate \(\overline\xi\) in the prime field. Both polynomials in (3) must retain full \(z\)-degree before we use their usual modular resultant. For each deflated scale projection **both** of its extremal coefficients must be nonzero modulo \(p\), using the exact universal exponent bounds. A putative \(t\ne0\) and its inverse then satisfy monic equations over the valuation ring. Thus every extending place gives a finite nonzero residue for \(t\); no scale can escape through zero or infinity. Factor the entire reduced polynomial, check irreducibility and multiply back with the actual leading scalar and multiplicities. All irreducible factors and therefore all 25, 176 or 618 residue roots with multiplicity are treated. Repeated roots are not assigned a unique lift.

For each candidate \(\bar t\), recover \(\bar z\) if the original \(S,N_n\) have a linear gcd, using a full leading coefficient in \(z\); a constant gcd already excludes the fibre. The original \(f_r,R_3,M_{135}\) similarly control \(r\) with at least one unit top coefficient. A nonzero value of \(M_{135}\) at a forced linear candidate is a valid exclusion even if some later formula would have an unusable denominator there. Apply the full-degree and gcd checks to \(A_2,Z_q\) for \(x\). Check every denominator needed in the slope, pole reconstruction, physical fits and original charge. With those units, the [stage-eleven quadratic and compact Hermite determinant](../erk12-late-surplus-two-three-two-clock-pole-filter/README.md#1-the-two-new-clean-abscissae-give-a-bilinear-interpolant) have no common root on the remaining accepted fibres. The quadratic retains its original degree, so \(c_{11}/t\) is integral before its candidate roots are compared. No other free tableau coefficient or twelfth abscissa is assigned a residue. An uncontrolled leader, nonlinear gcd or lost guard does not certify that fibre; a class is accepted only if **every** fibre is excluded.

For example, for \(\xi\equiv85\bmod101\) the residual degrees are \(1,3,3,3,15\) on the first component, \(1,4,6,10,18,24,31,82\) on the second, and \(1,2,2,20,82,82,429\) on the third. Thus the impossibility of the real \(5/6\) example is not inferred from sampling rational forward clocks. At \(1\bmod101\) this sieve leaves a quadratic \(z\)-gcd unresolved; the **independent** successful full sweep at \(1\bmod103\), not deletion of that quadratic, proves the terminal result.

Run `python3 check.py` with python-flint and SymPy. A complete cold source-only run took 450.1 seconds on the research executor. The transcript gives the complete positive certification list at each prime; a missing residue is not an existence assertion. This is an exact polynomial and finite-place certificate with a written proof, not a native Lean theorem.
