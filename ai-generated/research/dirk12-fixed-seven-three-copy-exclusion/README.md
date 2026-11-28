# Three whole copies with only three proper heads: the fixed-clock case

Let \(S=\mathbb Z[1/12!]\). This note excludes one proposed
18-stage construction, not general 18-stage DIRK12. Keep the
old ten-row forward bank and its three whole copies at
\(r=1/3,z=1/2,u=2/3\). Save the proposed fourth stage by using
only three proper heads in the reverse block. The actual width
would be \(10+11-3=18\) if this worked.

The fixed nontraps are
\[
C=\{d,g,k,r,z,u,m\}
 =\{1/18,1/6,1/4,1/3,1/2,2/3,5/6\}.
\]
There are twelve distinct scalar sites \(0,1,C,h_1,h_2,h_3\),
with clocks and scalar weights in \(S\), exact through degree 11.
Allow arbitrary signs and zero weights. The reverse order starts
with \(1,h_1,h_2,h_3\) in some proper-head order, then the seven
nontraps. Read the two earliest nontraps \(a,b\) from
\(\{d,g,k,m\}\). This holds when the three whole copies remain
the first forward suffix rows. We assume the same five low
reverse conditions and the two paid top tests as in the 19-stage
construction. The argument below does not need the proper head
weights, the terminal weight, or any individual reverse taps to be
units. It even allows rational \(K\) before redirecting the copies.

## The literal two-nontrap gate

Write \(I(P)=\int_0^1P(X)\,dX\), \(Y=1-X\), and
\(B_0(X)=X\prod_{c\in C}(X-c)\). If \(\ell_c\) is the cardinal
polynomial of the seven nontraps, set
\[
\Delta_c=-I\big(XY^3\ell_c(X)\big)/(6c).
\]
All head offsets, including the terminal offset, are zero. This
fixed \(\boldsymbol\Delta\) satisfies
\(\sum_{c\in C}c^j\Delta_c=-I(X^j Y^3)/6\) for \(1\le j\le 8\);
the last degree uses \(I(B_0Y^3)=0\). All four candidate earliest
offsets are units. On the reverse rows use the vectors
\(\mathbf W_j=\mathbf w\odot\mathbf y^j\),
\(\mathbf G=\mathbf W_3/6+\boldsymbol\Delta\). The literal transpose
block \(\mathit K\) is lower triangular and its low actions are
\[
\begin{split}
\mathit K\mathbf W_0&=\mathbf W_1,&
\mathit K\mathbf W_1&=\mathbf W_2/2,\\
\mathit K\mathbf W_2&=\mathbf W_3/3+\mathbf G,&
\mathit K\mathbf W_3&=\mathbf W_4/4+(3/2)\mathbf y\odot\mathbf G,\qquad
\mathit K\boldsymbol\Delta=\mathbf y\odot\boldsymbol\Delta/4.
\end{split}
\]
These are the hypotheses on \(\mathit K\); no upper-order
condition is being asserted for an arbitrary DIRK method.

For the actual old bank the degree-six forward defect polynomial
space is the four-dimensional space \(f(0)=f(z)=0,\ f(u)=-2f(r)\)
described in the 19-stage proof. In particular it contains
\(f=B_0/((X-a)(X-b))\), which vanishes at all five late nontraps.
The two top tests are
\(\langle\mathbf f,\mathit K\mathbf W_4\rangle=I(fY^5)/5\)
and \(\langle\mathbf f,\mathit K(\mathbf x\odot\mathbf G)\rangle=0\).
The missing mode depends only on the first two actual nontraps,
not on an arbitrary scalar quadrature analogy.

Put \(Q_H(T)=T\prod_{j=1}^3(T-(1-h_j))\) and
\(P_H(X)=Q_H(1-X)\). Then
\(\boldsymbol\Xi=\mathbf w\odot Q_H(\mathbf y)\) and
\(\mathbf x\odot\boldsymbol\Delta\) vanish on the first four rows.
They keep doing so after application of the triangular
\(\mathit K\). At the first nontrap the actual diagonal is forced
to be \(y_a/4\) by \(\mathit K\boldsymbol\Delta\), since
\(\Delta_a\ne0\). At the second nontrap subtract the baseline
diagonal \(y_b/4\). The two remaining coefficients on \(a,b\)
annihilate \((\Delta_a,\Delta_b)\). Hence the change on
\(\boldsymbol\Xi\) is \(\beta\) times the change on
\(\mathbf x\odot\boldsymbol\Delta\), with
\[
\beta=\frac{\Xi_b/\Delta_b-\Xi_a/\Delta_a}{b-a}.
\]
This identity holds even with a zero proper head weight or an
unpaid bare reverse coefficient. The late rows do not enter the
pairings because \(f\) is zero there.

Writing \(J\) for the zero-constant antiderivative, the two top
tests now require
\[
\mathcal T(Q_H)=
 I\big(f(JQ_H)(Y)\big)-\frac14 I(fY P_H)
 +\frac{\beta}{120}I(fY^5)=0.
\]
For the second test this uses
\(\mathbf x\odot\mathbf G=(\mathbf W_3-\mathbf W_4)/6+
 \mathbf x\odot\boldsymbol\Delta\); the required change in the
\(\mathbf f\)-pairing on \(\mathbf x\odot\boldsymbol\Delta\) is
\(-I(fY^5)/120\). For the first test, \(Q_H\) is monic, so
\(\mathbf W_4-\boldsymbol\Xi\) is a combination of the four
low power vectors, whose defect pairings are paid and zero by
the offset moments. Exact degree-11 Lagrange quadrature on the
twelve distinct sites gives
\(\Xi_x=I((B_0/(X-x))P_H)/B_0'(x)\) for each \(x\in C\).
In particular the two baseline terms
\(\sum_{x=a,b}f(x)(1-x)\Xi_x\) equal \(I(fY P_H)\):
substitute \(B_0/(X-a)=(X-b)f\) and the reflected identity.
All integrals in the top argument have degree at most eleven.

The gate is linear in \(Q_H\). More generally, even for varied
\(C\) having the same paid nodal condition \(I(B_0Y^3)=0\), it
vanishes automatically on \(T^3\) and \(T^4\). For \(T^3\) the
two baseline terms cancel and \(\Xi_x=-6\Delta_x\). For \(T^4\),
the nodal condition gives \(\Xi_x=-6y_x\Delta_x\), hence
\(\beta=6\); the baseline difference is \(-I(fY^5)/20\).
Thus this is not a numerical coincidence at the chosen mesh.
At the fixed \(C\), in all six cases \(\mathcal T(T^2)\ne0\).
Expanding the three proper head factors of \(Q_H\) therefore
gives exactly
\[
t_1+t_2+t_3=L,\qquad
t_i=1/(1-h_i),\qquad L=\mathcal T(T)/\mathcal T(T^2).
\]

## Why the reciprocal clocks form finite lists, without a height cutoff

Use \(B=(X-1)B_0\). The three exact paid moments of
\(B,BY,BY^2\) are \((-5/279936,-5/6158592,0)\);
the second is a unit in \(S\), and their first-to-second
ratio is 22. At any unpaid prime \(p\), the effective
head scores are \(w_iB(h_i)\). They give these three moments
modulo \(p\), since \(B\) kills the fixed base clocks. The
two-by-two Hankel determinant is \(-I(BY)^2\ne0\) modulo
\(p\). Thus there are at least two distinct effective heads
not colliding with any fixed base clock. In particular at
most one proper head can have \(1-h_i\) divisible by \(p\).
If one reciprocal has a \(p\)-pole, its order equals the
pole order of \(L\); the other two are local units. This
bounds the unpaid part of each denominator by that of \(L\),
and does *not* assume each reciprocal is factorial-paid.

More generally if \(h_i-c\) is divisible by \(p^e\) for a
fixed base clock \(c\), the other two heads are effective
and their \(1-h_j,1-h_k\) are local units. Apply degree-11
quadrature to \(B(Y-(1-h_j))(Y-(1-h_k))\). On the fixed
base and at those two heads every term is zero. The remaining
term is divisible by \(p^e\), so
\[
t_j+t_k\equiv22\pmod{p^e},\qquad
t_i\equiv L-22\pmod{p^e}
\]
in the local sense (the second expression is a congruence
of the difference, not a claim that \(t_i\) is a local
integer when \(c=1\)). If \(c\ne1\), let \(t_c=n_c/d_c\)
be reduced. For the listed \(L\), its unpaid denominator
has no prime in common with the unpaid denominator of \(t_c\).
Consequently an unpaid prime dividing the primitive gap
\(d_c n-n_c d\), for \(t_i=n/d\) reduced, divides neither
\(d\) nor \(d_c\); it measures the same valuation as \(h_i-c\).
Its full power therefore divides the numerator of \(L-22-t_c\).
All these rational constants are nonzero.

There are ten nonzero integer linear forms in \(n,d\): \(n\),
\(d\), and the eight \(d_c n-n_c d\). Their allowed unpaid
parts divide respectively \(1\), the unpaid part of the
denominator of \(L\), and the unpaid parts just derived.
The gcd of any two forms divides the absolute determinant
of their primitive coefficient rows, because \(\gcd(n,d)=1\).
For each of the five paid primes, at most one form exceeds
its maximum valuation over all its pair determinants.
Consequently among any seven forms at least two divide their
fixed bounds in absolute value. Each bound is the allowed
unpaid part times the least common multiple of the paid parts
of its pair determinants. Enumerating signed divisors on
pairs of seven forms therefore covers **every** possible
\((n,d)\), not just a chosen height range. The replay uses
two different seven-form sets and requires identical output.

## Exact result

| Earliest nontraps | \(L\) | Possible individual \(t_i\) | Distinct unordered triples with this sum |
|---|---:|---:|---:|
| \(g,k\) | \(1514421/64205\) | 16 | 0 |
| \(g,d\) | \(101527/4810\) | 17 | 0 |
| \(g,m\) | \(-10541/1420\) | 13 | 0 |
| \(k,d\) | \(261/11\) | 14 | 0 |
| \(k,m\) | \(21\) | 12 | 0 |
| \(d,m\) | \(29/2\) | 14 | 1 |

The only triple is \((-15/2,4,18)\), giving
\((17/15,3/4,17/18)\) as proper heads. Its unique scalar
degree-11 rule has terminal weight \(37361/2356200\);
the reduced denominator has the unpaid prime 17. Thus all
six chronological cases of this fixed-clock, three-copy
architecture fail, even allowing signed/zero scalar weights.
Other clocks, different old/copy banks, and different
mixed condition choices are not excluded.

From this directory, run \(\mathtt{python3\ -B\ check.py}\)
and compare with \(\mathtt{check.txt}\). This is an exact
mathematical argument with a standalone arithmetic replay,
not a native proof of the full chart.
