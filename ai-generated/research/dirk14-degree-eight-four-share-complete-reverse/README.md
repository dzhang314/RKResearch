# A four-proper-share reverse block and its signed-transpose scalar rule

This is a positive **partial** real instance of the 13-old / 7-new
degree-eight experiment. It constructs all seven physical reverse rows and
a positive split scalar rule, with four proper overlaps on the prospective
old measured support. There is no old Runge–Kutta block in this packet, no
decoder match, and no claim of ordinary order 14 or a 20-stage upper bound.

## Real support and masses

Write \(J_7\) for the monic shifted Jacobi polynomial orthogonal for
\(X(1-X)\,dX\) on \([0,1]\), with roots
\(\xi_0<\cdots<\xi_6\). The reverse order is
\[
  0,\quad s=\xi_5,\quad t=\xi_4,\quad u=\xi_1,\quad v=\xi_3,\quad
  y=\xi_6,\quad z=\xi_0 .
\]
The prospective old measured support is
\(1,s,t,u,v,\xi_2\). The global nine-site cardinal integration masses
are positive (outward lower bound \(0.0138\) before splitting). At each
of the four proper shares, give half the mass to each physical side.
At all other sites give the entire mass to the sole side. The rule is
exact through degree 15: divide any such polynomial by the nodal
polynomial \(X(X-1)J_7(X)\); the quotient has degree at most six and
the remainder is integrated by the cardinal weights. Every one of
the sixteen monomial moment differences is independently enclosed.

## Exact physical reverse construction

Use a lower triangular matrix \(R\) on the seven listed coordinates.
Let \(d_j=R X^j-X^{j+1}/(j+1)\). In particular the actual stage
defect \(d_0\) is zero. The marker \(h=d_1\) is supported on the four
shared coordinates, and the next defect is \(d_2=(s/3)h\). The
construction enforces \(d_3\) and \(Rh\) each in
\(\langle h,Xh\rangle\), and puts \(d_4,R(Xh)\) on the four shares.

For the first off row, set the self to zero and use the cardinal
\(P_4\) integral at \(y\) on \(0,s,t,u,v\). Write \(F_i\) for its
proper taps and \(L_4=\prod_{i\in\{s,t,u,v\}}(X-i)\).
Set \(g_i=(1+\theta i)/(F_i L'_4(i))\) on the shares. The two actual
marked off reads vanish for any \(\theta\): the sums involve
numerators of degrees one and two over the four \(L'_4(i)\)'s, whose
sums are zero by cardinal interpolation. The physical height will
be \(h_i=\nu g_i\), with \(\nu=-s^2/(4g_s)\).

The rows at \(s,t,u\) are chosen in order. The scalar reads on
\(X,X^2\) set the first two nonconstant defects to \(\nu g\) and
\((s\nu+s^3/(6g_s))g\); the row at \(u\) also matches the affine
\(d_3/g\) dictated by \(s,t\). Set the tap at zero by \(d_0=0\).
The remaining equation is that \(Rg/g\) is affine at these three
sites. Its residual \(G_0\) is independent of \(\nu\): increasing
\(\nu\) by \(a\) adds the tap \(a g_i/s\) at \(s\) to proper row
\(i\) (and compensates its constant at zero). This changes both
\(d_3/g\) and \(Rg/g\) by constants, respectively \(a s^2\) and
\(a g_s/s\). At \(\nu=0\), each second-row proper tap is a sum of a
constant and a constant times \(g_t/g_s\); each third-row proper tap
is a linear combination of \(1,g_u/g_s,g_u/g_t\). Thus
\(g_s g_t g_u G_0\) is a polynomial of degree at most three. Its
coefficients are determined by the four interpolation values in the
replay. The strict endpoint signs and derivative on
\((-1.48669541019,-1.48669541015)\) give one simple, guarded real
root; the replay refines that bracket and checks all height factors.

At \(v\), solve the four proper reads \(X,X^2,X^3,h\) and again
set the tap at zero by the constant read. The last row \(z\) is
the full seven-column solve on \(1,X,\ldots,X^4,h,Xh\); all
outward pivot tests in the actual rows are nonzero. In the
normalized coordinates, the determinant of
\([h,Xh,d_4,R(Xh)]\) on the four shares is strictly between
\(-6.510\cdot10^{-7}\) and \(-6.508\cdot10^{-7}\).
This is a statement about the proposed local flag; no assertion
that an attached tableau has an earned global rooted flag is made.

Finally, with the above actual new weights \(w_i\) let
\(M_{ij}=w_iR_{ij}/w_j\) and \(H_i=w_i h_i\).
The replay reconstructs \(M\) and independently compares the raw
weighted \(D_0,\ldots,D_4,MH,M(XH)\) with the constructed
normalized actions. The exact equations are definitions from
nonsingular solves, the cubic root, or the interpolation identities
just described, not inferences of equality from small intervals.

## Replay

From this directory, run `python -B replay.py` with SymPy and
python-flint installed. Compare its output with `expected.txt`
and check `sha256sum -c SHA256SUMS`. There are no other repository
dependencies.
