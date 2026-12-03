# Seven actual reverse rows with three repeats and two canceled scalar pools

This is a positive **partial** real instance of the disjoint
degree-eight \(13+7\) experiment. It gives all seven literal
lower triangular reverse rows and a signed degree-thirteen
quadrature, with **every physical new weight nonzero**.
The three proper new labels each occur twice. Two proper
numerical pools cancel, but neither physical row in either
pair is omitted. There is no old stage matrix or decoder
attachment in this packet, no claim of ordinary order 14,
and no change to the width bound.

## Real scalar support and individual weights

Let \(J_6\) be monic shifted Jacobi for \(X(1-X)\,dX\), and
let \(a\) be its smallest root. The eight-node Lobatto rule
on the six \(J_6\) roots and \(0,1\) is exact through degree
thirteen: division by \(X(X-1)J_6(X)\) gives a quotient of
degree at most five, killed by orthogonality, and the
cardinal interpolation remainder. The replay constructs the
actual cardinal masses and verifies the six orthogonality
moments. Write \(m\) for the Lobatto mass at \(a\).
The normalized reverse clocks are in the *physical* order
\[
            T=(0,1,-1,8/15,1,-1,8/15),\qquad X=aT .
\]
Put the full scalar mass at \(X=0\) at the first reverse
new row, and from the six other non-new Lobatto nodes put
the full mass at their prospective old evaluation rows.
The six proper new individual weights in reverse order are
\[
                   m(1/2,1/3,1/5,1/2,-1/3,-1/5).
\]
Thus the scalar mass at \(a\) is split into two positive
weights, and the extra \(-a,8a/15\) labels have exactly zero
pooled mass from opposite nonzero physical weights. These
two labels are never deleted from the reverse block.
The latter positive label is strictly below \(a\);
the negative label and all old values are distinct.
The outward replay isolates every \(J_6\) root and checks
all fourteen scalar moments with the physical weights.

## Literal rows and the extra high tap

The replay gives the entire rational lower triangular
matrix \(R\), in normalized reverse units. The physical
weighted transpose is \(M_{ij}=w_i a R_{ij}/w_j\).
For the local normalized scalar defects put
\[
 d_j=RT^j-T^{j+1}/(j+1),\qquad
 h=d_1=(0,-1/4,25/4,2/27,1/4,25/4,2/27).
\]
The exact literal reads give \(d_0=0,\ d_2=h/3\), and
\(d_3/h\) and \(Rh/h\) are each the specified affine
functions on the six proper physical rows.
The two unequal heights at \(T=1\) are actual, not
assigned to a virtual average. The later copy there has
true self zero, with genuinely nonzero taps into each
earlier proper label. Each canceled group's later row
has a nonzero self and a distinct literal tap to its
first copy.

Writing \(H_i=w_i a^2 h_i\), the numerical sums of
all true weighted \(D_0,\ldots,D_4,MH,M(XH)\) are zero
at each of the four different new labels. On the other hand
the numerical sums of the actual \(M(X^2H)\) are zero
except at the live proper label \(a\), where the value is
\[
                         -5m a^5/144 \ne 0 .
\]
The three vectors \(H,XH,X^2H\) are independent and
span the three physical pair-difference axes. This is
an actual weighted high direction in this local block,
not an assertion of a global rooted equality with an
old decoder.

To see where the numbers come from, work at \(a=1\) and
write \(x=1,y=-1,z=8/15\). The first \(x\) row's
height \(h_x=1/[6(\lambda-1)]\) is determined by
\(d_2=\lambda h\) and genuine causality. At \(y\), use
the two available proper scalar reads; they determine
the two affine mark targets from \(x,y\). At \(z\), use
its three available proper scalar reads. In the later
live \(x\) row, the scalar reads fix the three numerical
taps and the unequal \(x\) heights then fix their physical
split by \(Rh\). The additional actual pooled \(R(Th)\)
equation on its two rows reduces to \(h_z=(8/675)h_y\);
its eliminated coefficient is \(675(\lambda-1)/368\).
With that relation the first \(z\) row's remaining
\(Rh\) residual is exactly
\[
           -23(6h_y\lambda-6h_y+25)^2/
                       \bigl(2551500(\lambda-1)\bigr).
\]
Use \(\lambda=1/3\), so the square is zero with all
three heights live. The late \(y,z\) rows can split
same-clock taps because the corresponding normalized
weights are opposite and the two normalized heights
equal. The replay evaluates both individual rows and
all their raw weighted reads, not just their pools.
All scalar and mark coefficients above have their
literal exact rational reconstruction; the outward
weights and raw reads are independent cross-checks.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
