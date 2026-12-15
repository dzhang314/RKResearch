# The sixth and seventh gains cannot be paid by a single extra direction

The [unified continuation proof](DIRK-EARLY-GAINS.md) is the
shorter route for the current stage count. This file and its
replay preserve the independently checked overlap argument.

**Result.** Either pure-word filtration of a lower triangular
tableau at order \(p\ge12\) over a field with \(p!\ne0\) satisfies
\[
                      f_7\ge f_3+6 .
\]
Indeed, the [shared-source obstruction](DIRK-GRADE-SEVEN-SHARED-SOURCE.md)
gives \(f_7\ge f_5+3\), and the
[grade-six surplus](DIRK-SIXTH-SURPLUS.md) gives \(f_6\ge f_3+4\).
By strict growth, the only way to fall short is
\[
 (f_4-f_3,f_5-f_4,f_6-f_5,f_7-f_6)=(1,1,2,1).
\]
We exclude this case by using the actual scalar interpolants two
grades below the projection. This is a written proof with an
[exact scalar replay](dirk-six-seven-overlap.py), not a Lean certificate.

## A rank constraint on the two errors

Use the same chronological projection as in
[the shared-source proof](DIRK-GRADE-SEVEN-SHARED-SOURCE.md#the-shared-source-supplied-by-the-true-filtration).
Write \(Y,N,v\) for the diagonal clock, triangular primitive and
constant column in the chosen direction. Let \(I\) interpolate
into \(F_6\) on the earliest independent rows of \(F_6\), let
\(\pi\) subtract \(I\) and delete those pivots, and write
\(\pi F_7=\mathbb F u\). For \(z\in F_6\) write
\[
 \pi Yz=u\omega(z),\qquad \pi Nz=u\alpha(z).
\]
Both functionals kill \(F_5\). For \(\ell_j=I(Y^jv)\) write
\(w_j=\omega(\ell_j),\ a_j=\alpha(\ell_j)\).
The compressed clock \(X\) and primitive \(B\) are diagonal and
lower triangular, respectively. With \(p_j=\pi(Y^jv)\),
\[
 p_{j+1}=Xp_j+w_j u,\qquad
 p_{j+1}/(j+1)=Bp_j+a_j u\qquad (1\le j\le5).
\]
At \(j=6\) these equations still hold with potentially different
\(a_6\) because the primitive defect is now in \(F_7\).
Also \(p_1\in\operatorname{im}X+\mathbb F u\).

We claim that the following matrix has rank at most three:
\[
 \left(w_j,\ a_j,\ w_{j+1},\ a_{j+1},\
       \frac{w_{j+1}}{j+1},\ \frac{a_{j+1}}{j+1}\right)_{j=1}^4.       \tag{1}
\]
The first four columns evaluate \(\omega,\alpha\) on
\(\ell_j,IY\ell_j\), because \(\ell_{j+1}=IY\ell_j\).
The last two evaluate them on \(IN\ell_j\), as we now verify.

Take the first retained row \(i\) with \(u_i\ne0\). Every
\(p_1,\ldots,p_6\) vanishes before it. Otherwise at the first
nonzero row among these inputs, clock advances are exact, so the
first input is nonzero there and its clock is nonzero by the
anchor. The first two primitive advances would then require the
same diagonal to equal both half and one third of this clock.
Consequently \(Y^jv-\ell_j\) vanishes on the whole physical prefix
before \(i\), including the pivots. Its \(N\)-image also vanishes
there. The interpolant of that image vanishes **through** \(i\),
since \(i\) itself is not a pivot and the interpolation is causal.
Hence both functionals kill that interpolant, by reading \(\pi Y\)
and \(\pi N\) at \(i\). Finally
\(NY^j v-Y^{j+1}v/(j+1)\in F_5\) for \(j\le4\), proving the claim
about the last two columns. All six functionals on \(\ell_j\)
kill \(F_4\), and \(f_6-f_4=3\), proving (1).

Restrict to the earliest six independent rows of \(p_1,\ldots,p_6\),
reconstructing skipped inputs from earlier ones as in the
shared-source proof. The required independence follows from
the shifted Cauchy pairing through grade eleven.
The equations and anchor persist; \(X\) remains diagonal and
\(B\) lower triangular. The first retained entry of \(u\)
is nonzero by the same leading-row argument. Set it to one,
rescaling both error lists accordingly. Put
\[
 s_j=(p_j)_1,\qquad t=X_{11},\qquad d=B_{11}.
\]
Then \(w_j=s_{j+1}-t s_j,\ a_j=s_{j+1}/(j+1)-d s_j\)
through \(j=5\) and the two advances give
\[
 n\widehat Bp_{n-1}=Xp_{n-1}-t s_{n-1}u,\qquad
 \widehat B=B-du e_1^{\mathsf T},\qquad 2\le n\le7 .             \tag{2}
\]
Even \(n=7\) only uses the two congruences on the sixth input.

Two elementary observations will be useful.

* Any zero clock must be unique and have nonzero entry in \(u\):
  a row annihilating \(X,u\) kills the entire basis by the anchor
  and clock advances.
* No three consecutive \(s_j\) can vanish. Otherwise the latter
  two inputs are positive powers of \(X\) on the first and have
  the same leading nonzero entry position at a nonzero clock.
  Equation (2) imposes distinct diagonal values there. When \(t=0\)
  even two consecutive zeros are impossible: the first of their
  inputs already starts at a nonzero clock, since the unique zero
  clock was first.

## A polynomial continuation for successive rows

We record the short row argument used twice below. Suppose that
\(v_1,\ldots,v_6\) are scalars (not the constant column above)
with
\[
 n v_{n-1}=(\gamma+\delta n)v_n\quad(2\le n\le6),
 \qquad s_{n-1}=L(n)v_{n-1}\quad(2\le n\le7).
\]
Suppose further that the first \(q+1\) rows of \(p_{n-1}\) are
\(v_{n-1}\) times a basis of polynomials of degrees at most \(q\),
where \(\deg L\le q\). For the next row of clock \(y\), assume
at least \(q+3\) of \(v_2,\ldots,v_6\) are nonzero, and assume
\(L(0)\ne0\) if \(y=0\). Then this next row has the form
\(R(n)v_{n-1}\) with \(\deg R=q+1\) and
\[
 y\delta=1,\qquad
 n(R(n+1)-bL(n+1))=(\gamma+\delta n)(yR(n)-tb L(n)),
                                                               \tag{3}
\]
where \(b\) is its entry of \(u\).

Indeed, denote the new row of \(p_j\) by \(z_j\), its diagonal in
\(\widehat B\) by \(h\), and its previous taps applied to the
polynomial basis by \(Q\), of degree at most \(q\). By (2)
\[
 D(n)z_{n-1}=F(n)v_{n-1},\qquad
 D(n)=y-nh,\quad F(n)=tbL(n)+nQ(n).
\]
The polynomial \(D\) is not identically zero: otherwise \(F\)
vanishes on at least \(q+3\) samples, contradicting
\(tb L(0)\ne0\) by uniqueness of the zero clock and the anchor.
Substitution into the clock advance, clearing \(D(n),D(n+1)\)
and cancelling only the nonzero sample \(n\), gives
\[
 (F(n+1)-bL(n+1)D(n+1))D(n)
   =(\gamma+\delta n)(y Q(n)+tbh L(n))D(n+1).
\]
Both sides have degree at most \(q+2\), and equality holds
wherever \(v_n\ne0,\ 2\le n\le6\), hence identically.

If \(h\ne0\), evaluation at \(n=y/h-1\) gives \(F(y/h)=0\).
Thus \(R=F/D\) is polynomial of degree at most \(q\) and satisfies
the identity in (3) by cancellation. The predicted and actual rows
can differ only at a root of \(D\), but their difference propagates
by multiplication by \(y\) via the clock relation. When \(y\ne0\)
a single exceptional entry is impossible; when \(y=0\) the root
is outside the samples. This contradicts independence. Thus \(h=0\),
\(y\ne0\), and \(R=F/y\) has degree exactly \(q+1\). Comparing
leading terms gives \(y\delta=1\). In particular if \(t\delta=1\),
then \(y=t\) and comparing the next terms for \(R-bL\) gives
\(\gamma/\delta=q+1\).

## A first-row sequence that cannot occur

There are no \(\gamma,\delta\) such that
\[
             n s_{n-1}=(\gamma+\delta n)s_n\quad(2\le n\le6).   \tag{4}
\]
If \(\gamma\ne0\), then
\(\gamma a_j+\delta w_j=(1-d\gamma-t\delta)s_j\).
Replace \(B\) by \(B+(1-d\gamma-t\delta)u e_1^{\mathsf T}/\gamma\).
This triangular matrix now has primitive errors proportional to the
clock errors through \(j=5\). The last congruence and anchor are
unchanged. This is exactly the excluded
[common-source six-row system](DIRK-GRADE-SEVEN-SHARED-SOURCE.md#the-six-row-obstruction-with-a-common-source).

If \(\gamma=0\), then \(\delta\ne0\) by the zero-triple exclusion,
and all \(s_j\) are nonzero. Apply the preceding row argument with
\(v_j=s_j,\ L=1\), first at \(q=0\) and then at \(q=1\).
The second application would give a quadratic \(R\) with
\(R(n+1)-R(n)\) constant by (3), impossible.

## Nonzero first primitive diagonal

Suppose \(d\ne0\). For \(P\) in the span of \(x,\ldots,x^6\)
write \(s(P)\) for evaluation by the moments \(s_j\), and let
\(J x^k=x^{k+1}/(k+1)\). By (1) there is a nonzero
\(P=\sum_{j=1}^4\lambda_j x^j\) whose coefficient row kills all
six columns. Thus
\[
 s(xQ)=t s(Q),\qquad s(JQ)=d s(Q)
             \quad\text{for }Q=P,xP,JP .
\]
Since \(xJP=J(xP)+J^2P\), this implies \(d^2 s(P)=0\).
Consequently \(s\) kills
\[
                  P,\ xP,\ JP,\ x^2P,\ J(xP),\ J^2P .            \tag{5}
\]

All four coefficients of \(P\) must be nonzero. Otherwise the
last three equations force \(s_{j+2}=0\) on its support:
multiplication by \((j+1)(j+2)\) gives a quadratic Vandermonde
system. With at most two terms the second and third equations
also give \(s_{j+1}=0\) on that support. With three terms either
the support is consecutive, already impossible, or one of the
shifted entries in the second and third equations is zero,
reducing to two terms. This always gives a triple of consecutive
zeros (use the first equation for a singleton), except at support
\(\{1,4\}\). There \(s_2=s_3=s_5=s_6=0\), and the
[broken-chain argument for \(m=3\)](DIRK-GRADE-SEVEN-SHARED-SOURCE.md#a-broken-chain)
applies directly: \(p_3=Xp_2,\ p_6=Xp_5\), and (2) acts
with four distinct ratios \(1/3,1/4,1/6,1/7\) on the four inputs.
Hence \(p_2,p_5\) must both start at the unique zero clock.
Cancel their first entries by a linear combination. At the
first later nonzero entry of either column, if both are nonzero
use the two ratios on \(p_3,p_6\); if just one is nonzero use
the combination and that column's clock successor. In either
case two incompatible diagonals are required.

Rescale the variable and \(P\) to write
\(P=x+x^2+c x^3+h x^4\), changing the moments by a geometric
factor, which preserves the existence of a relation (4).
The determinant of the six coefficient rows in (5) is
\(h(18h-9c^2+c)/21600\), so \(h=c(9c-1)/18\).
The last three equations solve for \(s_3,s_4,s_5\) given \(s_6\)
by the same Vandermonde argument. In particular \(s_6\ne0\);
normalize it to one. Then the second and first equations give
\(s_2,s_1\), and the unique solution satisfies (4) with
\[
                 \gamma=12c-10/3,\qquad \delta=2/3-3c.
\]
The replay checks this by starting at \(s_6=1\), using (4)
backwards and verifying all six equations, so no possibly
vanishing intermediate moment is divided out. This excludes \(d\ne0\).

## Zero first primitive diagonal

Now \(d=0\). Write \(z_j=(p_j)_2,\ x=X_{22},\ b=u_2,\
c=B_{22},\ e=B_{21}\). By (2)
\[
            (x-nc)z_{n-1}=(tb+ne)s_{n-1}\quad(2\le n\le7).
\]
We need just one minor of (1), namely the determinant of the
columns \(w_j,a_j,a_{j+1},a_{j+1}/(j+1)\), denoted by \(M\).

**Independent affine factors.** If \(K=xe+tbc\ne0\),
the two factors have no common zero. For unique scalars \(v_j\),
\[
 (s_{n-1},z_{n-1})=(x-nc,tb+ne)v_{n-1}.
\]
Substitute into the second-row clock recurrence to get
\[
 n v_{n-1}=(\gamma+\delta n)v_n,\qquad
 \delta=(e+bc)/K,\qquad \gamma=\delta+b(t-x)/K .
\]
Thus \(v_6\ne0\); normalize it to one by scaling all inputs.
None of \(\gamma+k\delta\), \(k=4,5,6\), may vanish, or
\(s_1=s_2=s_3=0\). Hence \(v_3,\ldots,v_6\ne0\).
The first two rows span affine polynomials times these scalars.
Apply (3) with \(q=1,\ L(n)=x-nc\) (if the next clock is zero
then \(x\ne0\)). Thus \(\delta\ne0\). Also \(t\delta\ne1\):
otherwise \(\gamma=2\delta\) forces all six \(v_j\ne0\),
and (3) at \(q=2\) would give \(\gamma=3\delta\).

But the [minor calculation](dirk-six-seven-overlap.py) now gives
\[
 0=M=\frac{c^3\delta(\gamma+4\delta)(\gamma+5\delta)^2
       (\gamma+6\delta)^3(t\delta-1)(c\gamma-c\delta+\delta x)}
        {77760000}.
\]
The final factor is a unit: from the definitions,
\[
 c(\gamma-\delta)+\delta x
 =\bigl(cb(t-x)+x(e+bc)\bigr)/K=1.
\]
Thus \(c=0\). Now \(s_j=xv_j\) satisfies (4), impossible.

**Dependent affine factors.** If \(x=c=0\), then \(tb\ne0\)
by the zero-clock condition, and \(s_j\) is supported in at most
one position, impossible. Otherwise \(K=0\) gives a scalar
\(\lambda\) with \(tb=\lambda x,\ e=-\lambda c\). Then
\(r_j=z_j-\lambda s_j\) is supported only at a single index
\(k\), where \(x=(k+1)c\ne0\); that entry must be nonzero by
independence. The clock recurrence gives
\[
              r_{j+1}-xr_j=(b-\lambda)s_{j+1}\quad(1\le j\le5).
\]
Here \(b\ne\lambda\), since a nonzero geometric sequence cannot
have singleton support. Thus \(s_j\) is supported in
\(\{1,k,k+1\}\), and only \(k=3,4\) avoid three consecutive
zeros. In either case \(s_k=C,\ s_{k+1}=E\) are nonzero.
For \(k=3\), \(M=-CE^3t/288\); for \(k=4\),
\(M=s_1CE^2t/1200\) with \(s_1\ne0\).
Both require \(t=0\), which forbids the remaining consecutive
zeros. This proves the result.

## Count

Together with strict growth, this gives \(f_7-f_2\ge7\).
For a cutoff ending at six use the earlier \(f_6-f_2\ge5\).
For a cutoff reaching seven use the new cumulative gain,
and thereafter the existing individual steps. Thus the
[balanced two-sided count](DIRK-LINEAR-WORD-BOUND.md#count-the-same-residual-layers-from-both-ends)
can use second threshold **six** for both filtrations. Nothing
is added again for the rooted grade-six surplus. The word-only
stage floors at orders 12–20 are respectively
**15, 18, 20, 23, 25, 28, 30, 33, 35**, and at order 256
the floor is **1,320**. Passing to a maximal residue field
gives the same stage bounds over every nonzero commutative
unital ring admitting the method. All sample indices, differences,
denominators and determinant constants used above require only
prime units at most \(p\).
