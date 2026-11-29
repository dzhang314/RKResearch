# Every grade-four ordinary pure is supported on genuine zero-weight/zero-adjoint ghosts

For a hypothetical real 17-stage order-13 ordinary DIRK, put D₁=0
by the true clock-preserving surgery. Call i a *clean atom* when
its D₂ component is zero and b_i≠0; a *ghost* has b_i=D₂,i=0.
In this normalized chart there are at most TWO clean atoms; if
two, the earlier one has physical forward clock 0. Every forward
pure through grade four vanishes off the ghosts. In particular
there are at least two physical ghosts. No individual sign
assumption is made; the terms 'clean' and 'ghost' here refer to
the normalized second adjoint, not presumed low-order tree roles.

The [Radau slice proof](../dirk13-real-seventeen-radau-clean-slices/README.md)
gives Ann E₆=dP₄, d=D₂, and for each clean physical atom j a
true e_j∈E₆ with scalar polynomial profile the seven-point left
Gauss–Radau cardinal ℓ_j(X) at c_j. To check that last identification
directly, its profile is b_j K₆(c_j,X); ordinary degree-12
Radau exactness and its positive weights imply this equals the
degree-six cardinal by testing against every P₆. Different clean
atoms are at distinct numerical nodes. Every F₆ vanishes there
by pairing a pure with the actual e_j.

The scoped ordinary ranks are f₆=5, f₇=6. If F₆ were C-invariant,
the outgoing two-detector Hermite gain at grade six would be at
least two, not one. Consequently F₆+CF₆ is a strictly larger
subspace of F₇ and equals it. In particular every F₇ still
vanishes at every clean atom, including one whose forward
abscissa is zero. For ANY ordered pair of clean physical atoms,

    A_ij=(A e_j)_i=(J ℓ_j)(c_i),       Jp(z)=∫₀ᶻp.

Indeed Ae_j has available grade seven and polynomial profile
Jℓ_j, so its difference from that evaluation is a genuine F₇
which vanishes at i. This is an equality for a FIRST physical
tap, not an averaged output or a merely scalar quadrature rule.
The exact fixed-node certificate below says (Jℓ_j)(c_i)≠0
for **every** nonorigin c_i and every Radau node c_j (the
diagonal nonzero values are not needed). If i<j and c_i≠0,
triangularity gives A_ij=0, a contradiction. Therefore at most
one proper clean atom can exist, and any clean origin must precede
it. No hypothesis that the true last stage is at a Radau node
was used, and a clean atom at numeric zero need not here be
assumed the original physical stage one.

With at most n=2 clean atoms, at least five reference Radau
atoms are missing. For any f∈F₄, the genuine one-mark product
d f lies in M₆=dP₄, so f=Q(1−c) on supp d for some deg Q≤4.
All F₄ vanish on clean atoms and b is zero on ghosts. By
subtracting the n whole clean atoms from scalar order, the
quadrature on the d-support equals through degree twelve the
positive discrete measure on the 7−n omitted Radau nodes.
The pure output bᵀ f T vanishes for each degree-≤6 scalar T,
a true 4+6=10≤12 test; scalar Q times T likewise has degree≤10.
Choose each omitted-node cardinal of degree ≤6. Each omitted
Q-value must vanish, so Q has at least five distinct zeros and
is identically zero. Thus F₄ is supported entirely on genuine
physical ghosts. Since f₄≥f₃+1≥2, at least two are needed.
No conclusion that all higher pure spaces are ghost-supported
is made here.

## Exact all-conjugates arithmetic

H=X[1716X⁶−5544X⁵+6930X⁴−4200X³+1260X²−168X+7] is the
fixed left-Radau hull. At prime 40849 it has seven distinct
roots X=[0,30310,20819,9891,8685,8419,435], with nonzero leading
coefficient. For each omitted z, form the monic six-root
H_z=∏_{s≠z}(X−s) and its exact primitive. Every one of its 42
values at a nonzero displayed x is nonzero mod 40849, and H_z(z)
is a unit there. These are exactly the numerator/denominator
components of Jℓ_z(x). They cover all ordered assignments of
algebraic roots, not just a common rational numbering of nodes.

For rigor, work in the splitting field of the characteristic-zero
H over the integers localized at the leading coefficient and
1,…,7. The algebraic roots are integral over this ring and can
be reduced in the residue field of any prime above 40849 (lying
over). Their reduced set is the seven distinct displayed residues,
since the leading coefficient survives and no two factors coincide.
A zero characteristic-zero integral would reduce to a zero at
one of the checked ordered assignments, impossible. Run
`python3 -B replay.py` or the stock Lean arithmetic file; neither
depends on a polynomial library or floating point.
