# The row-eight/nine/eleven distinct quadratic chronology is impossible

**Real result.** In the maximal all-live rank-two nonhalf \(N=10\)
quadratic ERK11 chart with seven distinct active clean clocks, the
chronology with \(s,u,v\) at physical rows \(8,9,11\) is impossible.
This includes both possible placements of the first nonzero clean
\(r\). It closes this chronology, **not** the other maximal quadratic
chronologies or the overall real 17–18 stage interval.

The [mixed gates](../erk11-quadratic-s-eight-u-nine-mixed/README.md)
already close \(E=0\) and \(t=3/4\). The
[small cross factor](../erk11-quadratic-s-eight-u-nine-small-factor/README.md)
and the [zero-first-slope branch](../erk11-quadratic-s-eight-u-nine-zero-slope/README.md)
are treated separately. Here the reduced \((39,38)\) cross factor is
\(C_{39}\), the first and second paid mixed norm numerators are \(G\)
and \(H_n\), and the first actual affine gate in the chronological
\(s\) is \(\Gamma_0+\Gamma_1s=0\). The literal eleventh-row law gives
\(v=c_{12}=1-ty\); \(\theta=1-y\).

## 1. Lower-degree constraints and the paid null-line test

Throughout the remaining live slope chart \(s=-\Gamma_0/\Gamma_1\),
\(u=S/D-s\). The exact ordinary pivot \(D\ne0\) follows from the
two active charges at \(s,u\). On \(E\ne0\), the model uses the
usual nonzero scales on \(Q,X-v,W_d\); notably the scaled affine
coefficients keep exactly the same chronological ratio. The replay
checks equality of the cleared norm numerator
\(D\Gamma_0^2+S\Gamma_0\Gamma_1+T\Gamma_1^2\)
with \(G\) up to the allowed nonzero scale.

Use the distinct nine effective coordinates (seven actual clean and
two virtual) with the nondegenerate signed form from the
[carrier quotient](../erk11-nonhalf-five-clean-carrier-quotient/README.md).
Its inertia is necessarily \((8,1)\) or \((7,2)\). In particular a
strict negative-weight count other than one or two is sufficient for
rejection. An individual virtual sign is not a physical carrier sign.
For the full finite hull \(F_9\) and its Lagrange weight numerator
\(\mathcal L\), the weights on that effective form are exactly
\(\mathcal L(x)/F_9'(x)\).

For the other strict test use the same paid null-line identity as in
the [u=10 regular closure](../erk11-quadratic-consecutive-regular-closure/README.md).
Its proof only uses the first two nonorigin clean rows
and the last three distinguished clean values; no adjacency or
row-ten chronology is needed for this identity. More precisely, the
actual grade-five forward pure vector
\(f=A(C^2U)-\mathcal I(X^2Q)(C)\) has zero square (grade \(5+5=10\))
and has exact clean values \(0,-I_2(r),rI_1(s)-I_2(s)\) at \(0,r,s\),
where \(I_j=\mathcal I(X^jQ)\). The nonzero weighted backward residual
\(g\) lies in \(P_5^\perp\); the actual mixed product with \(f\)
vanishes by transposing the grade-four selector against the
grade-six primitive. This gives
\(g(\theta)=1,\ g(v)=c=t^3(6t^2-15t+10),\ g(1)=0\) after the
live \(4t-3\) normalization. No reverse tableau order is assumed.
The projected origin vector \(p_0=e_0-b_0\mathcal K_5(0,C)\) is
orthogonal to \(f\) and is independent of \(g\), since
\(p_0(1)=6b_0\ne0\). Thus if \(f\ne0\), the two-dimensional
orthogonal plane of this null vector in \(P_5^\perp\) contains
\(f,g,p_0\); if \(f=0\) their dependence is immediate.

Set \(U_0=F_9'(0)-36\mathcal L(0)\). Write \(R_g\) for the
barycentric numerator of \(g\), multiplied by the nonzero factor
\((1-\theta)(1-v)(v-\theta)\). Its explicit formula is
\[
R_g(X)=(1-X)\bigl[\mathcal L(\theta)(1-v)(v-\theta)+
  \{(1-\theta)\mathcal L(v)c-\mathcal L(\theta)(1-v)\}(X-\theta)\bigr].
\]
The determinant at actual clean sites \(0,r,s\) then gives
\[
0=f(r)\mathcal L(r)\bigl[U_0R_g(s)+R_g(0)\mathcal L(s)\mathcal K_5(0,s)\bigr]
 -f(s)\mathcal L(s)\bigl[U_0R_g(r)+R_g(0)\mathcal L(r)\mathcal K_5(0,r)\bigr].
\]
This homogeneous test retains the \(f=0\) case and does not divide
by \(U_0\) or any individual forward read.

## 2. Certified two-axis calculation and ordinary real rejection

The padded exact resultants of \(G\) and \(C_{39}\) have respective
degrees 2060 and 2054 in \(r,y\). The inputs have bidegrees
\((34,36)\) and \((39,38)\), so explicit degree bound **2696** applies
on either axis. For primitive cleared integer inputs \(A,B\) with
eliminated degrees \(m,n\), the coefficient absolute-value bound is
\(\|A\|_1^n\|B\|_1^m\): the submultiplicative polynomial coefficient
norm and the sum over Sylvester permutations give at most the product
of row sums. The actual bounds have bit lengths 10889 and 10747.
The CRT uses only primes preserving both eliminated degrees; the
products after 179 and 177 such 61-bit primes exceed twice the
respective proven bound, certifying every centered integer
coefficient. The [reused CRT implementation](../erk11-quadratic-consecutive-regular-closure/crt.py)
also supports independent exact identity verification of an archive
at **2697** distinct integer specializations on each axis, with no
leading drop counted.

The \(r\)-axis has the exact boundary factors
\((r-1)^2(r-3/2)^6(r-3/4)^{210}(r^2-8r/3+2)^{96}\), and
irreducible degrees 6, 89, 135, 240, 950 with multiplicities
2, 2, 2, 1, 1. The \(y\)-axis boundary factors are
\((y-1)^2y^{204}(y-3/4)^{210}\), and its remaining degrees are
89, 135, 240, 950 with multiplicities 2, 2, 1, 1.
The strictly positive \(r\)-quadratic and forbidden \(r=1\), \(y=0,1\)
are removed exactly. Direct specialization of the two equations at
\(r=3/4,3/2\) gives respective gcds \((y-3/4)^{14}\) and 1,
so neither gives an allowed \(E\ne0\) fiber. The possible
\(y=3/4\) at other \(r\) is explicitly retained.

At 768 directed bits there are 140 real \(r\) boxes and 139 real
\(y\) boxes, including the two real degree-six \(r\) roots and the
distinct \(y=3/4\) box. In the complete 19,460-pair sieve:

| Exact test | Real pairs rejected |
|---|---:|
| Strict \(G\) or \(C_{39}\) enclosure | 19,322 |
| Strict second norm \(H_n\), degree-135 family | 11 |
| Incompatible inertia, degree-950 family | 33 |
| Strict paid null-line determinant, degree-950 family | 61 |
| Exact forbidden ordinary pivot \(D=0\), degree-89 family | 17 |
| Exact forbidden virtual contact at chronological \(u\), degree-240 family | 16 |

The degree-950 rejections are all strict (not projection overlap or
small residual heuristics). The code records the signs of the second
norm and determinant, and the exact negative-weight counts used.

## 3. Exact finite guard existence and uniqueness

Define \(a_j=\int J_dQH X^j\) for \(H=X(X-r)\) in the same cleared
scales, and \(F_0=Da_1^2-Sa_1a_0+Ta_0^2\). Construct the small
auxiliary guard pairs \((D,a_0T-a_1S)\) and
\((F_0,C_Q)\), where \(C_Q\) is the reduced numerator of
\(Q(s)Q(u)\). Their degrees on each exact elimination axis are 238
and 768. These are auxiliary guards, not an assertion of the
consecutive-clean chronological slope in this schedule. The
relevant irreducible physical factors (degree 89 and degree 240)
divide the guard projections on **both** axes, and the leading
\(y\)-coefficients of both guard polynomials are coprime to their
respective \(r\) factor. Thus at each such \(r\) root an actual finite
common complex \(y\) exists.

It is also unique as an exact algebraic fact. Over the number field
of the corresponding primitive irreducible \(r\) factor, a common
\(y\)-gcd of degree at least two would force every Sylvester minor
of size \(m+n-1\) to vanish, where \(m,n\) are the two eliminated
degrees. Clear rational denominators, which are units at the
specified prime. By Gauss's lemma each such integer coefficient
polynomial would be divisible by the primitive \(r\) factor, and its
modulo-prime reduction would vanish at any root of that factor.
Here the exact preserved-degree witness \((p,r_0)=(37,21)\) has
\((m,n)=(10,16)\) and gcd \(y+32\). The witness \((23,22)\) has
\((m,n)=(22,24)\) and gcd \(y+17\). These certify a nonzero minor in
each case and rule out degree two. Since the unique finite solution
for real \(r\) is invariant under conjugation, it is real. This use of
finite characteristic proves a characteristic-zero rank bound; a
modular root is not treated as a real root.

The full opposite-axis guard catalogs have 31 and 60 real isolated
boxes respectively, including the nonphysical factor families and
forbidden boundary roots. For each \(r\) candidate, the guard pair
rejects all boxes except exactly the corresponding physical box.
That box is the same exact irreducible \(y\) factor and root used in
the physical sieve, so uniqueness and finite existence identify an
actual common guard pair. All 17 first pairs have \(D=0\). At each
of the 16 second pairs the physical reconstruction has live
\(D,\Gamma_1\) and the directed enclosure gives \(Q(s)\ne0\);
therefore the exact equation \(Q(s)Q(u)=0\) means **chronological**
\(Q(u)=0\), which is forbidden. No guard is inferred from nearby
roots of different projection polynomials.

## Replay

Run `python replay.py` with Python FLINT 0.9.0 and SymPy 1.14.0,
assertions enabled and the preceding research folders as siblings.
The primary wheel path uses the official FLINT 3.6 exact real-only
[isolator](https://github.com/flintlib/flint/blob/v3.6.0/src/arb_fmpz_poly/real_roots.c)
with outward dyadic export. On unsupported installations the code
falls back to fully isolating all complex roots with Python FLINT
and selecting exact real boxes, which can be much slower.
`--write-axes PATH` archives the two exact resultants externally;
`--verify-axes PATH` gives the full deterministic degree-bound
verification before the same directed box audit. The archives are
not committed. Stock Lean checks the cleared scalar reconstruction,
origin kernel and calibrated numerator, not the exact bivariate
resultants or directed real isolation.
