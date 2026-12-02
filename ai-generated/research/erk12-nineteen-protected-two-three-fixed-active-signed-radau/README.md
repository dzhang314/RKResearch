# The shared fixed pole forces a signed Radau triple on the actual first nine

**Result.** Use the unchanged protected real strict width-nineteen
ordinary ERK12 \((r,q)=(2,3)\) scope of the
[fixed active Jacobi fifth cut](../erk12-nineteen-protected-two-three-fixed-active-jacobi-fifth-cut/README.md).
In its remaining shared fixed active pole \(\xi\), with physical
12 quiet and physical 13 active on that clock, the first three
nonzero clean clocks \(a_1,a_2,a_3\) occur by physical 9 and are
the three roots of an exact monic cubic over \(\mathbb Q(\xi)\).
They are simple, nonzero, nonunit and not roots of the fixed
quintic \(D_5\) in \(F=XD_5\). Their four-site signed quadrature,
including the literal origin, has four nonzero coefficients.
In addition, the original taps satisfy
\[
                  A_{12,11}\ne0,\qquad A_{11,10}=0.
\]
These are necessary constraints, not exclusion of the two-layer core.

## 1. The genuine weighted-eight commutators

Use grade equal to rooted size minus one and the numerical
quiet isolation of the preceding packets. It is a unit lower
triangular same-clock change of the original numerical
profile spaces and old model pairings, not a new RK method.
Use \(r=Y/(1-\xi)\), \(N=A/(1-\xi)\); write matrix entries
in these transported coordinates until transferring the
first subdiagonal back. Let \(R=A^2+AC-CA\).
The genuine weighted order-nine row \(\lambda\) with density
\(\rho_0(r)=r(1-5r+5r^2)\) ends at 13, and the weighted
order-eight row \(\mu=\lambda N\) ends at quiet 12 with
nonzero coefficient. Set \(\nu=\lambda(r-1)\); it is weighted
order eight with density \(\chi=(r-1)\rho_0\) and support through
11, since both 12 and 13 have \(r=1\). These identities mean
model pairings on real \(E_7\), not assumptions on tableau
weights or positivity after isolation.

The [Jacobi cut, §2](../erk12-nineteen-protected-two-three-fixed-active-jacobi-fifth-cut/README.md#2-a-genuine-weighted-eight-commutator-rules-out-full-fifth-rank)
proved that the two literal zero taps \(A_{12,11}=A_{13,11}=0\)
are impossible by the two sole-source primitives; that part
of its proof did not use rank eleven. If \(A_{12,11}=0\),
the original \(\lambda R=0\) at column 11 forces \(A_{13,11}=0\),
because the 12 contribution vanishes, the only two-step
term uses \(A_{12,11}=0\), and \(c_{11}\ne c_{13}=\xi\).
Thus \(A_{12,11}\ne0\).

Since \(R E_5\subset F_7\) after two genuine rooted operations,
\(\mu R,\nu R\) both annihilate \(E_5\). The former is supported
through 11, with last read
\(\mu_{12}A_{12,11}(c_{11}-\xi)\ne0\).
The preceding exact rank \(\dim(E_5|_{1:11})=10\)
makes it a basis of the first-eleven annihilator.
Since \(\nu R\) is supported through 10, \(\nu R=0\).

The coefficient \(\nu_{11}\) is nonzero. In the exact
weighted-eight primitive at column 11, only 12, 13 and 14
are possible sources. On \(\chi\), the direct reads at 13 and
14 vanish because \(\nu\) ends through 11. Write
\(\mathcal D f=(rf)'\). The \(\mathcal D\chi\) reads at both
active sources also vanish. At 14 the functional is a nonzero
multiple of \(\int_0^1(1-r)f(r)\,dr\).
At 13 it is a linear combination of this functional and its
composition with \(\mathcal D\), by the actual one-source
primitive and \(r_{13}=1\). The identities
\[
 \int_0^1(1-r)\chi=0,\quad
 \int_0^1r\chi=0,\quad
 \int_0^1r\,\mathcal D\chi=0,\quad
 \mathcal D\chi(1)=1
\]
give the asserted vanishing at 14 and 13 on
\(\mathcal D\chi\) (integrate by parts, using \(\chi(1)=0\)).
The quadratic correction of the primitive is zero because
the direct 14 read is zero. The only surviving right source
is thus the quiet 12 coefficient of the decoder for
\(\mathcal D\chi\), equal to the nonzero quiet folded weight
times \(\mathcal D\chi(1)\), and its nonzero tap \(N_{12,11}\).
Consequently \(r_{11}\nu_{11}\ne0\).
Now the true zero \((\nu R)_{10}=0\) and the
distinct active 10/11 clocks force \(A_{11,10}=0\).
Both subdiagonal statements hold in the original matrix,
since unit lower triangular conjugacy fixes the first
subdiagonal of a strict lower triangular matrix.

## 2. An actual first-nine signed row and its cubic

The actual advance \(\nu N\) is supported through 9, by the
last zero tap and strictness. It has weighted order seven
(on \(E_6\)), with density
\[
 \sigma(r)=J\chi(r)=r^2(r-1)^2(r-1/2).
\]
Here \(J\) is primitive from zero in the reflected variable;
Fubini gives the genuine density through the next lower
grade, just as in the earlier weighted-eight decoder.
In particular \(\nu N\) kills \(U\subset F_6\).
The support and read statements are original: the isolation
only adds later coordinates to a scalar column, and the
original row supported through 9 is unchanged when transported
back.

All five core blocks are seen strictly before the third
distinct nonzero clean label by the
[actual early clean cut](../erk12-nineteen-full-spread-r2-last-core-reveal/README.md).
The preceding Jacobi cut gives no comparison redundancy
before 15 and no new pole feature before 12. Consequently
the first nine independent comparison reads consist of the
literal origin, exactly one representative of each of five
dirty core blocks, and the first three distinct nonzero clean
clocks. Indeed, before the third clean clock there are at most
eight independent reads, while the five separate core
features, origin and these three clocks require nine; the
third clean clock is therefore physical 9. Killing each
original core indicator kills its unique first-nine score.
Thus \(\nu N\) is supported on the literal origin and these
three actual clean sites. No order is assumed for their
numerical values, and no later peer was merged into this row.

Scale its genuine weighted moments by \((1-\xi)^5\).
In original \(X\) units the density becomes
\[
 S_\xi(X)=(1-X)^2(X-\xi)^2\big((1+\xi)/2-X\big).
\]
Write \(m_j=\int_0^1S_\xi(X)X^j\,dX\), \(0\le j\le6\).
If \(H_3=X^3+c_2X^2+c_1X+c_0\) is the monic hull of
the three actual nonzero clean clocks, then the moments
of \(X^{1+i}H_3\) vanish, \(i=0,1,2\). Thus
\[
 (m_{1+i+j})_{0\le i,j\le2}
       (c_0,c_1,c_2)^{\mathsf T}
             =-(m_4,m_5,m_6)^{\mathsf T}.
\]
The accompanying exact replay shows this matrix invertible at
every fixed \(\xi\), and the resulting \(H_3\) is squarefree
and coprime to \(XD_5(X)(X-1)\). The origin coefficient is
\(\int S_\xi H_3/H_3(0)\). At a root \(a\) of \(H_3\), the
coefficient is
\[
 \frac{m_3+(c_2+a)m_2+(c_1+c_2a+a^2)m_1}{aH_3'(a)}.
\]
These follow by degree-three cardinal polynomials. The replay
also proves that all these numerators are nonzero.

For the transfer from the two prime checks, use the monic
quintic \(D_5/132\) over rationals localized at the selected
prime. All rational moment denominators and \(132\) are
units. At each of the five distinct split residues the
Hankel determinant is nonzero, so it is a unit in the
localization of the free quintic algebra at those primes.
The same holds for the monic cubic tests by their nonzero
multiplication determinants (or gcd tests) on all residues.
Thus each indicated determinant is nonzero over \(\mathbb Q\)
and at every original fixed place. A real ordering of the
three actual stages need not be compatible with numerical
order and does not enter this lift.

Run the exact check with `python -B replay.py` (SymPy).
The grade, support and commutator steps are written, not native Lean.
