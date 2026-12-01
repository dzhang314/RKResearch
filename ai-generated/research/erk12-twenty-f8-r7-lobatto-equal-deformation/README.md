# The same new old clock cannot rescue the seventh-row ERK12 Lobatto splice

Retain exactly the
[unequal-deformation packet](../erk12-twenty-f8-r7-lobatto-unequal-deformation/README.md)
up to its last case split, including \(r\ne a\),
\(d_6=d_7=0\), and the genuine cubic low relations.
Take both old rows six and seven at the **same**
nonmidpoint interior Lobatto clock \(r\). No assumption
of their physical row equality is made. This concerns
ordinary order twelve in that chart; an active \(d_6\)
on the old starter clock \(r=a\) is separate.

Use the same actual zero-model word spaces
\(\mathcal K_4,\mathcal K_5\) and genuine tail vectors
\(U,V,G_*\). By the full-rank-five carrier veto in the
sibling proof, \(\dim\mathcal K_5\le5\) is necessary;
its subspace supported on the last two rows has dimension
at most one. This time no clock-prefix determinant
forces that line onto a coordinate, because the two
new clocks really are equal.

If \(U\) or \(V\) is nonzero, its one-dimensional
tail line lies in \(\mathcal K_4\); the **actual**
first scalar receiver \(b_\ell\) kills that line.
But \(G_*\) lies in the same line and is exactly
\[
 (r-\tfrac12)(r-1)\,(0,0,0,0,0,f_6,f_7)^{\mathsf T}.
\]
The displayed multiplying factor is nonzero. Thus \(b_\ell\)
kills the \(f\)-tail, whether or not that tail is itself
nonzero. Its clock multiple is just \(r\) times the
same tail and is also killed. The two true \(\mathcal K_4\)
reads on \(f,Cf\) now kill old physical rows three and
four separately because their respective \(f\) entries
are nonzero and their clocks are \(\tfrac12,1\).
The \(d\) read kills row two. The only possible
contributing actual clocks are therefore \(\{0,1,r\}\).
An exact row through \(c^4\) there would give zero to
\(Y(Y-1)(Y-r)^2\), whose integral on the true interval
\((0,\ell)\), \(0<\ell<1\), is strictly negative.

So \(U=V=0\). Row six is the same exact guarded
five-by-five solve of determinant \(-a^2(r-1)/64\)
as in the unequal packet and restores the conventional
old six rows. The
[true fifth-rank obstruction](../erk12-twenty-f8-r7-lobatto-fifth-lock/README.md)
already includes every seventh row at this equal clock.
This closes the equal-clock subcase under the stated
low defects, not arbitrary repeated scalar clocks or
the active starter-defect case.

## Replay

Run the exact symbolic replay of the
[unequal-deformation identities](../erk12-twenty-f8-r7-lobatto-unequal-deformation/verify.py);
all actual grade identities and guard determinants also
apply with the shared clock. The additional argument
above is a linear-tail implication with the same factor,
not a numerical scan.
