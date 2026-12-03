# The activated seed-only row is polynomial, divided, or confined to one fibre

Let an original strictly explicit 25-stage Runge–Kutta tableau
have ordinary rooted order sixteen. Use original rooted grades
(size minus one), \(c=A\mathbf1,\ y=1-c,\ N=A^{\mathsf T}\),
\(s=Nb-yb,\ d=2N(yb)-y^2b\), and clock mark \(Y\).
Assume \(f_8=9,\ s=0\), and at least fifteen distinct
numerical seed labels on the physical nonzero \(d\)-rows.
Suppose \(E_8^\perp\) is entirely seed-supported. Over
characteristic zero or \(103\), the
[ordinary fifth-fit exclusion](../erk16-width25-eighth-nine-seed-only-sixteen-physical/README.md)
forces at least seventeen physical seed rows and a
genuinely activated extra seed row in \(dF_5\).

Among these survivors the extra row has one of three
forms: a degree-six polynomial multiplier of \(d\);
an unshared linear-pole multiplier modulo degree-five
polynomials; or a row supported inside one original
physical seed fibre. The first two require at least
sixteen numerical labels with nonzero signed \(d\)-pool.
Thus at **exactly fifteen numerical labels**, only the
localized extra row remains, and its fibre contains at
least three original nonzero-\(d\) rows. This is a
necessary-case theorem, not an exclusion. The algebraic
classification and pool restrictions below are all-paid
once actual activation is supplied; the automatic
activation above is stated only in the two proven domains.

## 1. The actual one-rank step constrains the extra multiplier

Let \(P_j\) denote degree-at-most-\(j\) scalar polynomial
evaluations on the original physical seed rows. Repeated
clock sites are not identified in the ambient seed
coordinate space. Set \(D_6=dP_5\), viewed as rows
extended by zero outside the seeds. By the
[backward census](../erk16-width25-eighth-nine-backward-census/README.md),
\(E_8^\perp=D_6+K\ell\), where \(D_6\) has rank six
and the extra \(\ell\) is seed-supported.
Write \(v_i=\ell_i/d_i\) pointwise on each physical
seed. Then \(v\notin P_5\) by independence of the extra.
For the true seed restriction \(S_j=F_j|_{\rm seed}\),
the paid product \(dF_5\subseteq E_8^\perp\) gives
\[
                                S_5\subseteq P_5+Kv .
\]
Activation says \(S_5\not\subseteq P_5\).
The literal terminal is already in \(E_8\) because the
annihilator is seed-only and \(d_t=0\). As in the
[paid literal fit argument](../erk16-width25-eighth-nine-literal-offseed-fit/README.md),
\(f_5=5,\ f_6=6,\ f_7=7\) and \(F_6=F_5+YF_5\)
by the actual single step. Thus \(S_6=S_5+YS_5\) and
\(\dim S_6-\dim S_5\le1\).

If \(v\in P_6\), then it is an actual degree-six
polynomial, since \(v\notin P_5\) and evaluation
through degree six is injective on the distinct
labels. This is the polynomial alternative.

Otherwise \(v\notin P_6\). Work in the ambient
physical seed space modulo \(P_6\); this quotient
is used only for comparing the classes of specific
vectors, not as a purported action of \(Y\).
If the classes of \(v,Yv\) were independent there,
the image rank increases from one on \(S_5\) to
two on \(S_6\). Indeed the mark of the \(P_5\)
part stays in \(P_6\), and activation supplies a
vector with nonzero \(v\)-coefficient. The actual
rank step therefore gives
\[
                            S_6\cap P_6=S_5\cap P_6 .
\]
Every vector in the latter intersection is in
\(P_5\), since \(v\notin P_6\). Its mark is
in \(S_6\cap P_6\), so this common subspace is
\(Y\)-invariant in the original seed coordinates.
A nonzero invariant subspace contained in \(P_5\)
is impossible: choose a polynomial of maximum degree
in the subspace; its mark increases that degree and
the comparison through degree six is injective.
Thus the common intersection is zero, giving seed
ranks one and two at \(F_5,F_6\). Their nested trace
kernels would then be the same four-dimensional
subspace, invariant because \(Y\) preserves zero
seed reads. But the
[paid outgoing gain](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean)
from an invariant grade-five subspace puts at least
\(4+3=7\) ranks in \(F_6\), contrary to six.
Therefore the two quotient classes are dependent.

It follows that there is a unique \(\xi\in K\) and
a polynomial \(R\) of degree at most six such that
\[
                                (Y-\xi)v=R(y)
\]
on the actual physical seeds. Write
\(R=(Y-\xi)P+\rho\), \(\deg P\le5\).
If \(\xi\) is outside all numerical seed labels,
then \(\rho\ne0\) or \(v\in P_5\). In this case
\(\ell-dP=\rho\,d/(y-\xi)\) on the original seeds,
and the denominator is nonzero at every one of
them. If \(\xi\) is a seed label, then \(\rho=0\)
by the actual equality at a seed row with that
label. No division at those rows is needed:
\(\ell-dP\) is zero on all other fibres and nonzero
inside the physical \(\xi\)-fibre. This is the
localized alternative. The stated degree bounds
follow from the one comparison modulo \(P_6\),
not from interpolation at a repeated physical site.

## 2. The two extended bands force sixteen nonzero pools

In the polynomial alternative the full
annihilator is \(dK[Y]_{\le6}(y)\); its degree-six
row paired with the scalar eighth power gives the
signed \(d\)-moment through degree fourteen. Lower
moments through thirteen already follow from the
usual paid \(d\in E_{13}^\perp\).

In the unshared divided alternative let \(g\)
be the seed-supported row \(d/(y-\xi)\).
The full annihilator is \(gK[Y]_{\le6}(y)\),
because \(d=(Y-\xi)g\) and adjoining \(g\)
to \((Y-\xi)gK[Y]_{\le5}(y)\) spans all
such polynomials. In particular \(g\) annihilates
the scalar powers through degree eight.
The same relation extends its scalar moments
through degree fourteen from the signed \(d\)
moments through thirteen. The nonzero numerical
pools of \(g,d\) occur at exactly the same labels,
since they differ by the nonzero factor
\(\alpha-\xi\) at each seed label \(\alpha\).

In either extended alternative, there has to be
a nonzero pool: the weighed row is nonzero at
every physical seed site, so all-zero pools on
fifteen or more labels would require at least
thirty physical sites. Since scalar moments through
degree fourteen vanish, interpolation on the set
of nonzero pools then forces that set to contain
at least sixteen labels. This argument uses no
claim that a specified large numerical fibre
has two physical rows.

## 3. At fifteen labels the localized exceptional fibre has at least three rows

At exactly fifteen labels the two extended
alternatives are impossible. All fifteen actual
\(d\)-pools are nonzero: some must be nonzero by
the physical count, and if at most fourteen were
nonzero their individual isolators of degree
at most thirteen would kill each one separately.

Let \(\ell'=\ell-dP\ne0\) be the localized extra
and \(v'_i=\ell'_i/d_i\) in its original
\(\xi\)-fibre. It has zero total pool because
\(\ell'\in E_8^\perp\). An actual \(F_5\) column
with extra coefficient \(\lambda\ne0\) has
\(w_i=Q(\xi)+\lambda v'_i\) on that fibre.
Pairing \(w\) with \(\ell'\) and using the zero
pool gives
\[
                              \sum_{i:\ d_i\ne0,\ y_i=\xi}
                                      \frac{(\ell'_i)^2}{d_i}=0.
\]
One physical seed at that label could not support a
nonzero zero-pool row. If there were exactly two
physical seeds there, their \(\ell'\)-entries would
be \(a,-a\) with \(a\ne0\). The displayed sum would
then be \(a^2(d_1+d_2)/(d_1d_2)\ne0\), because the
true \(d\)-pool at \(\xi\) is nonzero. Thus the
localized fibre has at least three physical
nonzero \(d\)-rows. In particular its multiplier
cannot be constant on the fibre: a constant
nonzero multiplier would give a nonzero total
\(\ell'\)-pool. The localized chart itself has
not been excluded.
