# The first actual reverse proper weight excludes eight anchor factors

> **Withdrawn: normalization error.** The literal first weighted sample gives
> the value of the raw commuting cubic. If its leading coefficient is
> \(\alpha\ne0\), the monic cubic has first-clock value
> \(j^3/(6\alpha)\), not \(j^3/6\). No argument here forces
> \(\alpha=1\). The computations and Lean identities below are kept
> for the research record; they do not exclude these factors for actual
> tableaux. The two-pre-fourth case remains open. The unrestricted real
> DIRK11 interval remains 13–14.

In the [normalized invisible two-pre-fourth ghost chart](../dirk11-thirteen-invisible-pointwise-zero-z1-two-pre-fourth-finite/README.md),
the [expanded anchor](../dirk11-thirteen-invisible-two-pre-fourth-expanded-anchor/README.md)
gave three regular factors of degrees \(24,60,60\) and
eight exceptional factors of degrees \(12,12,24,36,40,48,60,60\).
Here **all three regular factors** and **five exceptional
factors** (the degree \(24,36,40,48\) ones and the first
sorted degree \(60\) factor) are excluded over characteristic-zero
fields using an independent first actual reverse clock.
This uses neither the later mixed chronology nor any ordering.
It leaves the two degree-12 exceptional factors and the second
exceptional degree-60 factor untouched here. No unrestricted DIRK11
stage interval changes.

## Physical condition

In the established reverse gauge \(X=(1-c)/z\), let \(j\)
be the first physical proper weighted reverse clock. The literal
forward terminal is the actual reverse initial row at \(X=0\),
so it contributes zero to the positive-power weighted states.
Before \(j\) there is no other nonzero proper weight and the
literal forward origin is reverse last. Since \(j\ne0\) is
proper with live \(w_j\), the paid first reflected identity
\(NW(X)=W(X^2/2)\) makes its diagonal \(j/2\). Consequently
the true cubic reverse defect satisfies
\[
  G_j/w_j=(j/2)j^2-j^3/3=j^3/6 .
\]
The actual commuting cubic \(V=G-W(P)\) has zero through
all three old pure weights, \(P=X(X^2+pX+u)\), including
this first one. Thus \(S(j)=0\) and
\[
            (5/6)j^2+pj+u=0.
\]
This independent read was not used by the amplitude or
expanded anchor calculation. It does not select the first
root merely by its numerical ordering. For reuse: the true
primitive \(IP(j)=B(j)P(j)\) also gives \(B(j)=-j-p\);
its denominator-free identity is checked in Lean.

## Whole-factor proof and exact replay

The exact irreducible factors are kept in the order
(degree, ascending rational coefficient tuple compared as
strings) used by the checker. For a fixed monic irreducible
factor \(f\), work over \(K=\mathbb Q[z]/(f)\). Keep the
full monic ordinary quartic for \(a\), the full monic amplitude
cubic for \(\mu\), and finally the full monic old cubic \(S\).
Their ranks are \(4,3,3\); no individual tableau embedding,
stage choice, or irreducibility of those upper algebras is assumed.

Choose the specified prime and irreducible factor of the
exact reduction of \(f\). Rational coefficients are regular
at this place, and the exact monic quartic's leading divisor
\(132z^5 J_4(z)\) is live. Over the full residue tower the
amplitude leader, the affine slope-cofactor leader,
and \(\mu\) all have invertible multiplication maps, as
checked by explicit adjugate inversion. These are all
the nonconstant guard operations in this calculation.
There is no division by \(C_g,K_0(1),r-q,U_1\), any
ordinary calibration determinant, or any later physical tap.
The residue computation proves that the absolute multiplication
norm of \((5/6)X^2+pX+u\), acting first in the old \(S\) quotient,
is nonzero at the given place. Therefore the exact norm in
\(K\) is nonzero and the companion polynomial is a unit
in the entire exact rank-36 tower. In particular no
evaluation homomorphism corresponding to an actual tableau
over any characteristic-zero field can send it to zero.

The proof does **not** require actual tableau coefficients
to be integral at the tested prime. Any inverse used in the
model is a unit over the local integral base because its
multiplication determinant is nonzero in the chosen residue
field. The residue nonzero determinant certifies an exact
characteristic-zero unit in the clock algebra itself.

From this directory run:
- **python3 check.py --regular-verified**
- **python3 check.py --exceptionals-verified --candidate ../dirk11-thirteen-invisible-two-pre-fourth-expanded-anchor/exceptional-physical.txt**

The optional **--projection** and **--candidate** paths
allow isolated replay. This uses SymPy and python-flint.
It imports the exact small amplitude projection and checks
both compact pseudo-division identities before attempting
any residue evaluation. The pinned good places and nonzero
norm coordinates appear in **exact.txt**.

The companion **RKCert/ReviewedNative/DIRK11TwoPreFourthFirstClock.lean**
kernel-checks the three scalar identities over commutative
rings. The clock-algebra norm and actual tableau ingress
are the exact math and replay above, not end-to-end Lean.
