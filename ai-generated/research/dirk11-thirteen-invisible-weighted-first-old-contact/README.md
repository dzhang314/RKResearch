# The immediate first later ghost cannot use an old proper clock

**Result.** In the normalized characteristic-zero no-local/no-early
pointwise-zero one-physical-dirty DIRK11/13 weighted-first chart,
the \(h\)-only ghost physically immediately after the fourth proper
reverse weight cannot share the number of any of the three old
proper weights. Together with the distinct
[fixed-contact exclusions](../dirk11-thirteen-invisible-weighted-first-fixed-contacts/README.md)
and the earlier forbidden \(r=1\), a first ghost immediately
after \(b=1\) is numerically different from all seven ordinary
numbers. This does not address a first ghost **after** the fifth
proper weight, or a ghost's equality with the sole dirty clock.
The generic weighted-first chart is not excluded, and unrestricted
real DIRK11 remains 13–14.

## 1. Two exact projections of the same actual old contact

Use the [actual weighted-first shape](../dirk11-thirteen-invisible-pointwise-zero-z1-live-G-fourth/README.md)
and the [scale-aware leading-coefficient proof](../dirk11-thirteen-invisible-weighted-first-lost-leader/README.md).
The common *monic* \(P,G,V\) scale is retained without fixing the
raw cubic leader. In fourth gauge \(X=(1-c)/z\), let
\(S=X^3+s_2X^2+s_1X+s_0\) be the three old proper numbers,
\(B=\ell X-\mu,\ d_0=10(2p+3)\), and
\(F=C(B+X-1)-(X-1)B^2\). The literal first later ghost
\(r\) satisfies \(F(r)=0\). An old contact also has \(S(r)=0\).

For the raw projection, clear with the true live
\(H=12[p^2(s_2-p)-(p+6)s_0]\) and \(d_0\),
so \(\widehat F=d_0 H^2F\) is a polynomial in the ordinary
\(a,p\) parameters, explicitly from the fixed-contact paper.
Adjoin the whole old \(r\)-cubic \(S\) and take the exact
absolute norm of \(\widehat F\) in total rank \(4\cdot3\cdot3=36\).
Its reduced numerator/denominator degrees are 588/876.
After ordinary forbidden factors, its physical support is
exactly irreducibles of degrees 30 and 276.

For a complementary projection, the exact first primitive
\(IP-BP=\lambda XS\) gives the polynomial
\(S^\#=12(p+6)\lambda S\). With
\(P=X(X^2+pX+p^2/(p+6))\), its four coefficient terms are
\[
 \begin{aligned}
 S^\#={}&3(p+6)(1-4\ell)X^3\\
  &+[4(p+6)(1-3\ell)p+12(p+6)\mu]X^2\\
  &+[6(1-2\ell)p^2+12(p+6)\mu p]X+12\mu p^2 .
 \end{aligned}
\]
The universal rational symbolic Sylvester resultant, in
\(X\) before specializing any clock, is
\[
 \operatorname{Res}_X(S^\#,d_0F)
    =-4(4\ell-1)\mu^2(2p+3)^2 J(p,\ell,\mu),
\]
where \(J\) is a 77-term polynomial with maximal combined
degree four in \(\ell,\mu\). The factors removed here are
**actual units**: \(4\ell-1=-4\lambda\), \(\mu u=\lambda s_0\),
and \(2p+3\ne0\) from the actual weighted-first rank shape.
There is no drop of a factor solely because a residue has
a nonunit. Hence an actual contact satisfies \(J=0\).
Homogenize with \(H^4\) using
\(H\ell=3L_*-p^3,\ H\mu=p(p+6)s_0\) and take its exact
rank-12 ordinary norm. This yields reduced degrees 388/580
and physical support of degrees 16 and 276.

In both projections the only denominator factors are
powers of the actual \(z\) and \(J_4(z)\). Both remove
the ordinary endpoint contact quartic in \(J_5+J_4\).
The first additionally removes the eighth-degree
ordinary Wronskian \((J_5'J_4-J_4'J_5)/2\). Its vanishing
at proper \(z\) would make \(z\) a repeated root of the
actual ordinary pencil, contradicting its distinct proper
clock support. Concretely the exact removed numerator
multiplicities are \(36,6\) for endpoint and Wronskian
in the raw computation, and \(24\) for endpoint in
the deflated computation. No other ordinary factor
is suppressed.

The exact \(\mathbb Q[z]\) gcd of the two independently
necessary physical supports is **one irreducible degree-276
polynomial**, explicitly saved in **physical.txt**. Thus
the D30 and D16 factors vanish from the intersection
for a mathematical reason even if one of their standalone
projection tableaux would have a singular rank.

## 2. Whole D276 field and both actual continuations

Over \(K=\mathbb Q[z]/D_{276}\) use the raw element
\(\widehat F\) in the full old \(S\) quotient. Its inner
norm gives the relevant equation for \(a,p\), and
taking one more norm gives the equation on the whole
\(a\) power basis. The good place is \(103,\ z^2+84z+63\),
an irreducible factor of the reduction of the exact D276.
The first three multiplication rows in rank-four \(a\)
and first two rows in rank-three \(p\) have a live
zeroth cofactor, proving exact unique \(a,p\) by the
[rank-safe method](../dirk11-thirteen-invisible-weighted-first-lost-leader/README.md#3-exact-d16-and-d60-projection-and-rank-safe-recovery).
At that pair the first two rows for \(F\) in monic
old \(S\) again have live zeroth cofactor, recovering
the actual old alias \(r\). This is independent of
the physical ordering of the three old weights.
Neither recovery uses division by any difference
between \(r\) and an old clock.

Now apply the true
[two continuations](../dirk11-thirteen-invisible-pointwise-zero-z1-live-G-finite-clock/README.md#2-the-three-actual-branch-towers-over-qz).
If a second ghost is next, remove only the true known
root \(r\) of the two marked cubics. Their second ghost
is numerically distinct by the physical census.
Keep the full first quadratic; the second is a unit.
If \(a\) is next, the genuine fifth weighted and marked
equations are the two pure quadratics in its ratio.
Since an old proper clock differs from \(a\), this is
not the separate same-fifth-number degree drop. Keep
the full first quadratic; the second is again a unit.
The two exact nonzero residue norms are printed by
**check.py**, which checks every used denominator and
monic leader in the full power basis. No integrality
of actual tableau coefficients at prime 103 is required:
this is good reduction of the exact clock algebra.

To replay with SymPy and python-flint, use:
1. **python3 project_raw.py --output RAW**
2. **python3 project_deflated.py --output DEFLATED**
3. **python3 intersect.py RAW/physical.txt DEFLATED/physical.txt**
4. **python3 check.py**

The companion Lean lemma kernel-checks the cleared
old primitive scale over commutative rings; the
rooted ingress and exact field proof are separate.
