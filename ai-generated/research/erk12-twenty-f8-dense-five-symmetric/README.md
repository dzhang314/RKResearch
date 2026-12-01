# No symmetric eight-site real mesh can pay the squared-endpoint old plane

This is a further exact obstruction in the
[dense-five F8/R6/S8 chart](../erk12-twenty-f8-dense-five-regular/README.md).
It covers a scalar mesh invariant under reflection
\(Y\mapsto1-Y\), with two endpoints and six distinct
live nonendpoint rows. The other real scalar labels
can be exterior and either sign of a weight is allowed.
All actual scalar chronologies are covered.
Asymmetric meshes are not excluded by this packet.

The proof needs only the actual source/endpoint hypotheses
of the preceding scalar reduction, a genuine size-six
space \(H\subseteq B_5=X(X-1)\mathbb R[X]_{\le3}\)
of dimension at least three, and the full actual
size-six/prime-seven span \(B_6\). It does not assume
the variable head's contact parameter, a late evaluation
minor, or the nonzero gauge divisor from the constructive
regular reduction. Assume the actual old plane
contains \(S=Y^2(Y-1)^2\) and obeys the true meanful
common-primitive condition (forced in the guarded
dense-five chart by the earlier two rank exclusions).
At the first actual nonendpoint reverse clock \(l\),
the common ratio is
\[
 \nu(l)=30I_l S=l^3(6l^2-15l+10),\qquad
 V=\{\sigma\in B_4:I_l\sigma=\nu(l) I_1\sigma\}.
\]
The original paired scalar identity applies at \(S\)
even if \(A_h\) happens to vanish for some \(h\),
because \(I_lS\ne0\).

## Exact reduction in the first two reverse clocks

Let \(G=G_5,G_4\) be the monic Jacobi pair for
\(Y(1-Y)dY\). A symmetric six-nonendpoint nodal
polynomial is
\[
            N(Y)=(Y-\tfrac12)G(Y)+\epsilon G_4(Y).
\]
This follows directly by parity of \(G,G_4\);
the general form comes from actual precision eleven.
At a live nonendpoint \(G(l)\ne0\).
Also \(G_4(l)\ne0\): otherwise \(N(l)=0\)
would force \(l=1/2\), which is already excluded
by liveness. Thus
\[
              \epsilon=-(l-\tfrac12)G(l)/G_4(l).
\]
At the true second reverse clock \(t\), its only
earlier active donor is \(l\). On \(B_4\) expand
\(I_t=\alpha I_1+\beta I_l+\gamma\operatorname{ev}_l\),
as in the [old-plane certificate](../erk12-twenty-eight-site-cubic-old-plane/README.md).
The actual \(\delta\) profile equals
\(-G(Y)I_l\sigma/G(l)\) for \(\sigma\in V\).
Hence the actual second row gives
\[
           \nu(l)[G(t)-G(l)\beta]-G(l)\alpha=0 .
\]
Neither of the last two terms was divided out.
Clear rational denominators and remove the
known \(t-l\) factor, leaving a bidegree
\((5,4)\) polynomial \(F(l,t)\).
Similarly \(N(t)=0\), after substituting the
displayed \(\epsilon\), clearing and removing \(t-l\),
gives a degree-five polynomial \(B(l,t)\) in \(t\).
Their exact resultant is a nonzero rational factor
times
\[
 (2l-1)^4(66l^4-132l^3+84l^2-18l+1)^4P_5(l)P_{20}(l).
\]
The first two factors exclude live \(G(l)\ne0\).
Here \(P_5=60l^5-150l^4+120l^3-30l^2+1\);
both remaining factors are irreducible over the rationals.
If \(t=1-l\), its exact \(F\) read is the same
guarded quartic times \(P_5\), so a reflection
coincidence is explicitly included.

## A head-independent actual late determinant

Let \(q,p,s\) be the final three **primal** abscissae
in reverse nonendpoint chronology. Since \(\dim H\ge3\),
there is \(0\ne h\in H\) with \(h(p)=h(s)=0\).
The actual final three \(C_h\) values then vanish,
and paid \(K_h=(A_h+B_hX)G\) gives
\[
             D(h)=[q,p,s](I_Xh/G(X))=0 .
\]
For the same \(h\), the true paired size-twelve
identity plus the actual last two primitives gives
\[
       Q(h)=(1+\tau p)I_s h/G(s)-(1+\tau s)I_ph/G(p)
                            +(p-s)I_1h/g=0 ,
\]
with \(g=G(1)\) and
\(\tau=G(l)/(g\nu(l))-2\), since at this mesh
\(u_0/u_1=-1\).
Thus the two linear functionals \(D,Q\) have a
nonzero joint kernel on
\(P(X)(X-p)(X-s)\mathbb R[X]_{\le1}\),
where \(P=X(X-1)\). Its dimension is two and no
contact equation has been divided out. Their true
two-by-two determinant on \(P(X)(X-p)(X-s)\)
and its \(X\) multiple must vanish.
The replay uses the cleared second divided
difference
\[
 (p-s)I_qh/G(q)+(s-q)I_ph/G(p)+(q-p)I_sh/G(s);
\]
its nonzero scalar multiplier is harmless at
distinct \(p,q,s\).

## Exact finite characteristic-zero contradiction

For each irreducible base factor above, the indicated
place preserves the genuine degrees of \(F,B\) and
gives a linear gcd, with the displayed actual \(t\).
It also splits the four remaining nodal roots and
makes all denominator and discriminant guards units.

| Base degree | \(p,l,t\) | Remaining reverse roots modulo \(p\) |
| ---: | --- | --- |
| 5 | \(197,57,141\) | \(47,79,119,151\) |
| 20 | \(109,95,82\) | \(15,28,48,62\) |

In both cases all **24** ordered choices of distinct
tail indices \(q,p,s\) among those four reverse
roots (reflected to primal clocks) make the true
late determinant nonzero. The fourth root is the
only remaining chronological slot. Checking the
ordered choices includes both orders of the two
last clocks; the determinant is unchanged by that
swap up to the clearing convention. No numeric
real sorting or positivity restriction is used.

For characteristic-zero transfer, use the local
ring of the exact irreducible base field at the
displayed safe place. The primitive equations
retain their degree, so an actual common \(t\) is
integral after dividing by a unit leading
coefficient and must reduce to the linear gcd's
root. The remaining actual roots solve a monic
nodal polynomial with unit denominators and
squarefree reduction. Thus their ordered choices
reduce to distinct members of its split residue
roots, and the original cleared determinant
cannot vanish. This excludes every real branch
of both irreducibles, not only the two sampled
finite places.

Run **SYMPY_GROUND_TYPES=flint python3 -B verify.py**
and **sha256sum -c MANIFEST.sha256**.
This is an exact symmetric-mesh exclusion and
does not assert a different unrestricted upper
or lower bound.
