# Jacobi divisibility of the two cubic reverse gates

This is a scalar equivalence inside the signed-origin direct flag,
not a sufficient condition for a complete DIRK tableau. It applies
to real quartic physical ghost amplitude H and seven distinct
nonzero physical ghost clocks x_i with H(x_i)≠0, in the regular branch
indicated below. Neither high causal action nor ordinary order is
inferred from the two gates.

Use J_n(X)=P_n^(1,1)(2X−1), and the normalization L(0)=1 of the
degree-six origin Christoffel polynomial from [README](README.md).
The weighted pencil is

    Q_alpha = J_7 + (23/9) J_5 + alpha (J_6−(7/8)J_5).

The nine weighted abscissae are 0,1 and its seven distinct real roots
different from 0 and 1. Its cardinal rule has b_origin=1/49 and
b_terminal=(10/21)/(70/3+7 alpha/4). These formulas are exact whenever
the prescribed abscissae are distinct. As before, b_terminal L(1)≠0
and the eight off-origin barycentric values of bU prove all the
off-origin weights and U-values nonzero. No root isolation is
claimed for every alpha; it has to be supplied for a moving member.

The decisive polynomial identities are

    J_6−(7/8)J_5 = (49/4)L,
    Q_alpha(X)−Q_alpha(0)L(X) = (80/21) X J_6(X).

The second expression is **independent of alpha**. In particular
the earlier Q, obtained at alpha=4 by multiplying Q_alpha by 3,
gives the same normalized Q/Q(0).

## Equivalence and the exceptional pure J_5 member

From [the reverse cubic tests](ADJOINT.md) the seven values
X L(X)/H(X) must be values of a cubic P. After using this first
gate, the three remaining scalar tests in that note are equivalent
to the assertion that (Q_alpha/Q_alpha(0)−L)/H is also cubic on
the ghosts. Indeed, for powers X^k with k=1,2, the X^k L sums have
already vanished, and k=0 is exactly the third displayed scalar
test. The same barycentric dimension-four calculation applies.
By the two identities, the pair of cubic fits is equivalently
the pair for X J_5/H and X J_6/H.

Write B_g for the monic hull of the seven ghost clocks and put
N = X L−H P. Assume N is not identically zero, as is explicitly
checked in the tuned branch. It has degree at most seven and
vanishes at all seven distinct clocks, so N=κ B_g with κ≠0.
In particular H(0)≠0: evaluating at 0 gives
−H(0)P(0)=κ B_g(0)≠0.

If the second fit holds with cubic R, the degree-at-most-seven
polynomial Q_alpha/Q_alpha(0)−L−H R is also a scalar multiple,
possibly zero, of B_g. Subtract its multiple of N and use the
polynomial identities. For some real μ,

    X [ (80/(21 Q_alpha(0))) J_6 − μ L ] = H (R−μ P).

Because H(0)≠0, H divides the bracket, which is a nonzero
member of span(J_6,J_5) not proportional to L. Normalizing the
J_6 coefficient gives J_6+theta J_5, **except** if it is zero,
in which case the member is a nonzero multiple of pure J_5.

Conversely, suppose the first fit and N≠0 hold and that the
quartic H divides a nonzero member of span(J_6,J_5). That member
cannot be proportional to L: otherwise X L/H would be an
actual degree-three polynomial, its cubic values would force
P=X L/H, and N would be zero. Hence the member can be rescaled
to the displayed bracket for a suitable μ. Its quotient by H
has degree at most two. Add μ X L/H to X times that quotient;
on the ghosts this gives a cubic fit for (Q_alpha/Q_alpha(0)−L)/H.
Thus the divisibility and the first fit are equivalent to the
two cubic gates in the regular quartic branch. The guard N≠0
is essential. In normalized coordinates z=X/a the divisor is
H_norm(z) and the pencil is evaluated at a z, not at z.

## Strict real-root geometry

The exact rational sign brackets in jacobi_gate.py give all
five roots of J_5, all six roots of J_6, and their strict
interlacing. Let t_1<…<t_5 be the J_5 roots. At t_j any pencil
member a J_6+b J_5 with a≠0 has the sign of aJ_6(t_j), which
alternates. Since the degree is six, its signs at both infinities
are the sign of its leading coefficient, opposite the signs
at t_1 and t_5. There is one root in each of the six intervals
cut out by t_1,…,t_5. Degree six then makes them distinct and
simple and leaves no more roots. The alternative pure J_5
member has its own five simple bracketed roots. It follows
that H must have four simple real roots and can have at most
one root below the first J_5 root.

The precisely isolated fifth-clock repair in ADJOINT.md provides
a direct example of this new check. The normalized H has one
root in (−0.472,−0.470) and another in (0.026,0.027), by exact
opposite signs. After multiplying by the guarded positive anchor,
both physical roots lie below 0.084, hence below t_1. This
violates the necessary pencil divisibility, independently of
the previously computed strict X Q scalar moment.

Run `python3 -B jacobi_gate.py` with SymPy, after the earlier packets.
