# Ordered-field no-go: the distinct-site eight-old plus nine-new Hermite architecture cannot attain DIRK order 13

**This excludes an architecture, not every 17-stage DIRK. The real
minimum is still between 17 and 18.** There is no assumption on the
signs of RK weights, or on the order of abscissae as real numbers.

## Exactly what is assumed

* An old bank (eight physical rows in the application) has a degree-five
  decoder D and three real copy clocks 0,a,b, pairwise distinct. At those
  clocks D evaluates to the corresponding physical coordinate and its
  primitive gives the corresponding physical row. Only those old rows
  can have nonzero output weights; none of those weights need be nonzero.
* There are nine new physical rows with mutually distinct abscissae x_i,
  including the true terminal clock 1 as the last forward row. They all
  have nonzero output weights w_i and all avoid the three old copy clocks:
  B(x_i)≠0, B=X(X−a)(X−b). The physical row extension is
  (Az)_new=E J(D z_old)+N(z_new−E D z_old), with N lower triangular,
  E evaluation on the new sites, J integration from 0.
* The true size-seven input residuals
  Z(Phi)=Phi_new−E D Phi_old span B times all degree-≤3 polynomials
  on the new sites. This is a **physical image assumption**, not a
  count of rooted trees. It holds for the exhibit with the two-clock
  eight-row bank and cancelled Hermite mode; see
  [the symbolic old-bank packet](../dirk13-two-free-copy-eight-bank/README.md)
  and [the fixed Hermite packet](../dirk13-eight-plus-nine-hermite/README.md).
  The present no-go does not separately *assume* N sigma=F when the
  physical image is already known.
* The coefficient field is ordered (in particular the reals). All
  elementary algebraic identities in the reverse lemma below already
  hold over fields of characteristic zero; ordering is needed only for
  the final scalar positive-square test.

**Derived, not assumed:** exact scalar moments, the first two exact
adjoints, a nonzero cubic defect at every proper new site, all the
higher polynomial adjoints, and the positive contradiction. A general
17-row real DIRK need not have this form, old weight support, true band,
distinctness, or terminal clock. In particular this theorem does not
cover overlapping new/old labels, a 9+8 allocation, or arbitrary
fully dense old weight support.

## Order 13 forces a finite reverse flag

Write y=1−x for now and W_j=w y^j on the nine new entries. Scalar order
gives quadrature exact through degree 12. For any actual physical input z,
the full defect L_j(Az)−L_(j+1)(z)/(j+1), L_j(z)=sum b(1−c)^j z,
equals D_j dot Z(z), D_j=NᵀW_j−W_(j+1)/(j+1), for all j used here.
Indeed the scalar polynomial D z_old and its primitive cancel by exact
integration by parts, **including every old output** by the three copy
identities. At order 13 this defect vanishes on rooted inputs of size
m whenever m+j+1≤13: expand the clock powers into sums of leaf grafts.

Consequently D_j annihilates B P_(8−j) for 0≤j≤5. Start with the
actual size-seven span B P3. Successively include the genuine stars
c^k: Z(c^k)=x^k−E D(c_old^k) is monic for k≥6 and vanishes at
all three old copies, so their quotients by B extend the degree by
one at a time. For j=0 this covers all nine coordinates, hence D₀=0.
Its terminal equation gives N_tt=0. Each remaining D_j then vanishes
at the terminal; D₁ kills B P7 on the eight proper sites, so D₁=0.
Set G=D₂. If h=1−x_* at the last proper forward site, the first two
adjoints uniquely determine the reverse two-tap row there, giving
G_*=w_* h³/6≠0. Since G kills B P6 on eight distinct proper sites,

    G_i B_i product_(l≠i, proper)(x_i−x_l) = nonzero constant.

Vandermonde now identifies every terminal-zero annihilator of B P_k
(k=3,4,5,6) with G P_(6−k). In particular D₃,D₄,D₅ belong respectively
to G P1,G P2,G P3.

The three nested adjoints are forced as well. Put H_m=Nᵀ(y^m G) for
m=0,1,2. Z((1−c)^m A z) minus y^m N Z(z) is the evaluation of a
polynomial of degree ≤6+m vanishing at all three old copies; it is
killed by G. Apply D₂ to that physical input: at order 13 this shows
H_m annihilates the actual size-seven band and the successive stars
up to B P_(5−m). Its terminal coordinate is zero. Hence H_m belongs
to G P_(m+1).

Reverse the new-row chronology and normalize Y=y/h so the first proper
site equals 1. The reverse causal operator is
Ahat=diag(1/w) Nᵀ diag(w)/h and g=G/(w h³) entrywise, so g(0)=0,
g(1)=1/6 and every proper g is nonzero. The preceding conclusions give

    Ahat 1=Y,   Ahat Y=Y²/2,   Ahat Y²=Y³/3+g;
    Ahat Y^k = Y^(k+1)/(k+1) + g times a polynomial of degree ≤k−2,  k=3,4,5;
    Ahat(Y^m g) = g times a polynomial Q_m of degree ≤m+1,  m=0,1,2.

Below a polynomial denotes its values on the reverse sites. The reverse
lemma forces g to be Y/6, Y²/6, or Y³/6. Then B g has degree ≤6, so
G perpendicular to B P6 gives zero for the signed quadrature of B²g².
The three old-copy outputs vanish because B does, and on new sites
G/(w h³)=g. But scalar exactness gives the polynomial integral of
B²g², which is strictly positive: its square root B g is a nonzero
polynomial of degree ≤6. Over any ordered field use shifted Legendre
coordinates, whose exact squared norms are 1/(2j+1)>0. This is the
contradiction.

## Independent fifth-proper-site reverse lemma

Let the first six reverse ordinates be 0,1,t,u,x4,X, all distinct,
with g nonzero away from 0, and suppose the displayed reverse flag
holds on the causal tableau. At each prefix a polynomial Q_m, or
the error polynomial of Y^k, is fixed by interpolation at the first
m+2 or k−1 proper sites, respectively, since g is nonzero there.

Here is a short elimination procedure without assuming invertibility
of a nonlinear feature matrix. At the next proper stage n=3,4,5 let
S be the nodal hull of its n previous sites, p their degree-<n
interpolant of g, beta=(g(X)−p(X))/S(X), and T the linear map with
T1=TY=0, T(Y²)=1 and higher T(Y^k) the prescribed degree-(k−2)
corrections. For each already determined Q_m divide Y^m p=k_m S+p_m
with degree p_m<n. Define

    K=T S, E=(J S+p K)/S,
    L_m=Q_m−T p_m, M_m=(J p_m−p L_m)/S.

These divisions by S are exact: S and Y^m g−p_m vanish on all
previous entries of the causal prefix. If d_* is the new diagonal
coefficient then the two physical reads are

    d_* = E(X)+beta K(X),
    d_* [X^m beta+k_m(X)] = beta L_m(X)−M_m(X).

For m=0 this is the quadratic K beta²+(E−L₀)beta+M₀=0 at X.
Subtracting X^m times the m=0 equation gives beta U_m=C_m, with

    U_m = K k_m−L_m+Y^m L₀,     C_m=Y^m M₀−E k_m−M_m.

In particular on the fifth proper site the necessary eliminant is
V(X)=0 for V=C₁U₂−C₂U₁. **No division by U_m or beta is used to
deduce this necessary condition.**

Parameterize the first three proper nodes by the second divided
difference a=[0,1,t]g and third divided difference d=[0,1,t,u]g;
these local variables are unrelated to the forward copy clocks.
Thus g(t)=t/6+a t(t−1) and the interpolant on all four sites is
p=Y/6+aY(Y−1)+dY(Y−1)(Y−t). Use the following short names:

    J0=1+6a(t−1),   A=1−6a+6dt,   H=dt+d−a,
    B0=−12a²+12adt−6ad+2a+dt+d,
    F=−24a²+24adt−12ad−2at+10a+2dt²−2dt+2d−1,
    P=a²−2adt+4ad+d²t²−4d²t+d²−d,      W_k=kP+dA.

The exact checks in `reverse-gate.py` use polynomial recursion only.
At n=3 the equation for u is **linear**:
3 d F u=A B0, with unsimplified denominators involving only J0≠0
because t and g(t) are nonzero. If dF≠0, evaluation at u also yields
54 d²F³ g(u)=−J0 B0 W₄ A³; hence W₄≠0.
At n=4 eliminate beta from its single linear and quadratic equations.
With R=K C₁²+(E−L₀)C₁U₁+M₀ U₁² the exact identity is

    3600 J0 W₄² R(Y) = d F Y² (6P Y+A H)².

Thus for P≠0 the forced fourth proper time is x4=−AH/(6P);
in particular A,H≠0. The equal-root structure explains why an
ordinary nonsingular Newton search can miss the algebraic obstruction.
The linear equation there has
120 J0 P W₄ C₁(x4)=−d H A F W₆.

**Ordinary fourth-slope pivot.** If W₆≠0 then C₁(x4)≠0, so the
linear equation forces U₁(x4)≠0 and beta₄=C₁/U₁≠0. In the full
field Q(t,a,d) the fifth eliminant has the verified identity

    V(Y)=Y²(Y−x4)² V₄,       30 W₄ W₅ V₄=P² beta₄.

It cannot vanish at the distinct fifth proper site. The cross-multiplied
form needs no a priori nonvanishing of W₅. The recurrence evaluating
the left and right sides has only true nonzero node gaps, earlier g,
and the already justified pivots, so the identity specializes to every
point in this chart, not merely algebraically independent parameters.

**Exceptional fourth-slope pivot.** If d,F,P≠0 but W₆=0, put k=a/d−t.
Then d=5/[6(k²+3k+1)], x4=1−k. At this site both U₁ and C₁ vanish.
The remaining quadratic q beta²+l beta+m has identically zero
discriminant. Its constant is nonzero, not an assumed pivot:
put e=k²+3k+1, b=5tk+5t+3k²−k−2, j=5t²+5tk−5t+k²−2k+1.
Direct identities are

    3 e² F=−(k−1)² b,   6 e g(t)=t j,    72 j e² m=−5 b(k−1)².

Here k≠1, F≠0 and g(t)≠0, so m≠0. At a solution q≠0 and the
only possible beta₄=−l/(2q) is nonzero. On this chart Q(t,k),
V(Y)=Y²(Y−x4)²V₄ again, now with 60V₄=beta₄. This closes the
simultaneous-zero fourth pivot without division by it.

## Time-pivot exceptions and propagation of low-degree profiles

* If d=0, the interpolant p on the first four sites has degree ≤2,
  p=AY²+BY. The identity Jp=p(Q₀−Tp) holds at all four; both sides
  have degree ≤3 so it is identically true. Comparing coefficients
  gives either p=Y/6 or p=Y²/6, since a nonzero quadratic and linear
  coefficient would require the same affine slope to be 1/3 and 1/2.
* For d≠0, if F=0 then A B0=0 by the third equation. With A=0,
  F=−t(6d−1)²/3, yielding d=1/6, a=(t+1)/6. With B0=0 use
  resultant_d(F,B0)=(t+1−6a)J0; as J0≠0, a=(t+1)/6 and then
  F=t²(6d−1). In either case p=Y³/6.
* For dF≠0 but P=0, the fourth square forces AH=0. At A=0,
  P=(6d−1)²/36; at H=0, P=d(6d−1). In either case d=1/6 and
  a=(t+1)/6, which is the same cubic initialization.

Finally any of these three low-degree initial profiles extends to
every reverse row, irrespective of pivot choices. Write
delta=g−Y^j/6, j=1,2,3. On the first three proper sites delta=0.
The known affine Q₀ and quadratic Q₁, and the corresponding scalar
reads, imply on *all* sites

    Ahat delta = Y delta/(j+1),       Ahat(Y delta)=Y² delta/(j+2).

For j=1 the interpolants are Q₀=Y/2, Q₁=Y²/3+1/6.
For j=2 they are Q₀=Y/3+1/6, Q₁=Y²/4+T(Y³)/6.
For j=3 the first two proper rows have their endpoint trapezoidal
taps by their monomial moments; hence T(Y³)=3Y/2 and Q₀=Y/2.
At the third proper site those four moments still fix the trapezoidal
row, so T(Y⁴)=9Y²/5 and Q₁=Y²/2 everywhere by interpolation.
Substituting proves both displayed identities in each case.
At any first proper row with delta nonzero, causality would force
its one diagonal simultaneously to be Y/(j+1) and Y/(j+2), impossible.
This proves the reverse lemma and completes the ordered-field theorem.

## Reproduce

Python 3, python-flint and SymPy, with no external data:

    python -B reverse-gate.py

`calc.py` implements polynomial interpolation/integration and exact
multivariate fraction-field arithmetic with FLINT. The three-variable
and exceptional two-variable identities are checked independently.
The proof does not count finite-field samples or near-zero interval
residuals as identities. The preceding regular near-miss with all
twelve live labels is [a distinct literal result](../dirk13-twelve-live-label-real12/README.md).
