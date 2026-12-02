# Exact real order ten with a genuinely quartic old correction and late active origin

This is a real, strict 20-stage Runge–Kutta method of ordinary
order **ten, not eleven**. In the physical reverse chronology,
three nonunit scalar receivers precede a separate transmitting
zero with a nonzero true quadratic excess. A pure-old direction
first occurs at genuine grade four, not at grade three. This is
distinct from a zero scalar quadratic excess, an old-aligned
quartic, and the ordinary-11 construction with the active origin
first. It changes no overall real ERK11 or ERK12 stage bound.

## The original late-zero constraints

Use the rational forward half of the
[separated control](../erk12-f8-separated-endpoint-ten), including
its nonliteral last stage at physical primal one. In the raw
reverse half, one true origin and one old Euler donor at local
clock \(Y=1\) have matched copies with opposite output weights.
The chronological primitive is \(\mathcal L\); \(Y=T/a\), where
\(a=4/5\) and \(T\) is the physical reverse clock.
Let \(\gamma_i\) be the scalar cardinal numerator divided by
that of the first genuine scalar clock. We prescribe
\[
 (s,t,w)=\left(\tfrac16,\tfrac15,\tfrac14\right),\qquad
 \gamma_s=1,\qquad\delta=-\tfrac16,\qquad
 d_i\coloneqq(\mathcal LY)_i-Y_i^2/2=\delta/\gamma_i .
\tag{1}
\]
This prescription is for the ten active scalar positions only.
At the true old Euler donor \(d=-1/2\).

For \(e=\mathcal LY^2-Y^3/3\), \(f=\mathcal Ld\), write
\(E=\gamma e,F=\gamma f\) on the active scalars. To align
the genuine cubic words with the old Euler, use the affine
functions determined by
\[
 E(1)=2\delta/3,\quad F(1)=0,\quad
 E(s)=\alpha-s^3/3,\quad F(s)=-\alpha/2,\qquad
 \alpha=s^2/2+\delta .
\tag{2}
\]
The first \(s\) uses its single nonzero donor with tap \(\alpha\).
On the old Euler and \(s\), the *actual* input \(d=A Y+B Y^2\),
with \(B=(\delta/s+1/2)/(s-1)\) and \(A=-1/2-B\).
The original three equations at \(t\) are thus solved on its
two actual nonzero donors exactly by taking
\[
 \gamma_t=\frac{F(t)-A\delta-BE(t)}{At^2/2+Bt^3/3}
          =\frac{415}{459}.
\tag{3}
\]
The numerator, denominator, and actual donor determinant are
all nonzero. At \(w\), original readings of \(Y,Y^2,d\) fix
its three real nonconstant taps. We take \(\gamma_w=604/765\).
These first three genuine scalar rows uniquely define the
quadratic interpolants
\[
 G(Y_i)\coloneqq\gamma_i\big((\mathcal LY^3)_i-Y_i^4/4\big),
 \qquad
 J(Y_i)\coloneqq\gamma_i(\mathcal L(Yd))_i
 \quad(i=s,t,w).
\tag{4}
\]
No old Euler value of either interpolant is imposed.

The actual fourth scalar row is the separate origin \(Y=0\).
Before it the four real nonzero donors are \(1,s,t,w\).
Let \(p\) interpolate \(d_i/Y_i\) there, and let \(D\)
be the degree-at-most-three remainder of \(Yp\) modulo
\((Y-1)(Y-s)(Y-t)(Y-w)\). The genuine cubic coefficients
are
\[
                  [Y^3]p=124498/12533,\qquad
                  [Y^3]D=3718/12533 .
\]
The first one proves \(Y,Y^2,Y^3,d\) are a basis on these
four donors, and the second proves \(Y,Y^2,Y^3,Yd\) are
also a basis on the same four nonzero donors. Set
\(\beta=[Y^3]D/[Y^3]p,\ q=D-\beta p\).
The exact *input* relation \(Yd=Yq(Y)+\beta d\) holds
on all five older histories, also at the old origin(s).
Writing \(U(Y)=\int_0^Y u q(u)\,du\), its true effect on
the first three scalar outputs is
\[
 \gamma\,\mathcal L(Yd)=\gamma U
      +[Y^0]q\,\delta+[Y]q\,E+[Y^2]q\,G+\beta F .
\]
The last four terms already have degree at most two.
The missing receiving-zero compatibility is therefore
exactly that the quadratic interpolant of the first
three actual values \(\gamma_i U(Y_i)\) vanish at zero.
It is zero over the rationals for the stated \(\gamma_w\).
This check pays the fifth actual read \(\mathcal L(Yd)\)
at the separate origin after solving the first four true
reads there on its four genuine nonzero donors. It does
not divide by the origin clock or assume an arbitrary old
quartic value.

For later active rows use the five true inputs
\(Y,Y^2,Y^3,d,Yd\) on the same four nonzero donors plus
the separate zero. They are independent because its
\(\delta/\gamma_0\ne0\); row sums are paid at old origin.
The chosen rows therefore pay (1), (2), and (4) exactly.
The actual quartic defect
\[
           \mathcal LY^3-Y^4/4-G(Y)d/\delta
\]
vanishes at every active scalar and the old origin, but
is \(-5873/100980\) at the actual old Euler, also its
signed copy. This is an earned pure-old input. In contrast,
\(e=E(Y)d/\delta\) and \(f=F(Y)d/\delta\) on both old and
active histories. The genuine nonconstant through-three
span lies in \(Y,Y^2,Y^3,d,Yd\); its scalar restriction is
injective by the nonzero outgoing-origin defect and the
live divided difference of \(d\) on four nonzero scalar
receivers, checked outward. Thus no lower pure-old direction
was assumed or introduced. The active origin truly
transmits into a later scalar receiver via a nonzero
original tap.

## Exact real mesh and fold

Fix the four nonendpoint physical clocks
\(as,at,aw,a=(2/15,4/25,1/5,4/5)\).
Let \(E_4(T)\) denote their monic nodal and \(K=T(T-1)\).
The genuine five remaining scalar clocks are the roots
of \(W_5=J_5/132+\epsilon Q_4\), where \(J_5=-1+20T-120T^2+
300T^3-330T^4+132T^5\) and \(\epsilon=10^{-7}\).
The rational \(Q_4\in P_4\) is the unique solution of
\[
  \int_0^1 K(T)Q_4(T)f(T)\,dT
         =\sum_i\gamma_i f(T_i)/E_4'(T_i)\qquad(f\in P_4),
\tag{5}
\]
where \((\gamma_s,\gamma_t,\gamma_w,\gamma_a)\) have the
specified ratios, including \(\gamma_a=1\).
The Gram matrix is definite because \(-K\) is positive on
the open unit interval. The unperturbed \(J_5\) annihilates
\(K P_4\) by its exact moments. Taking the four cardinal
quotients of \(E_4\) in (5) gives the required original bare
scalar ratios. Taking \(E_4\) makes the full degree-eleven
nodal integral zero by the leading sum. Thus the distinct
eleven-site scalar rule integrates degrees 0 through 11
exactly, including the separate origin and terminal \(T=1\).
Five rational sign brackets isolate the five real simple
\(W_5\) roots. The transcript checks all live scalar weights,
clock separation, and physical attachments with outward
bounds, not approximate claims about signs.

The eight forward rows and fifteen raw reverse rows have
three literal receiving-row equalities. The silent reverse
\(T=1\) column is the forward origin in primal coordinates.
The old negative Euler column and its actual last \(T=a\)
mate are silent and match. For the remaining fold, give the
negative old origin the exact normalized later-column tap
of the receiving/transmitting scalar origin and subtract
the same raw tap from the identical earlier positive old
origin. Both old origins precede the scalar zero and all
affected rows. No receiving history is changed. After the
weighted transpose \(a\lambda_j\mathcal L_{ji}/\lambda_i\)
these equal-clock rows coincide literally, including
\((I-TE)D_F\). The positive old origin still remains as
a separate physical row. Combining all taps and full output
weights leaves \(8+4+11-3=20\), with strict lower triangularity,
twenty distinct rows and the separate active primal-one
receiver. The replay verifies the full incoming rows,
all row sums and a nonzero physical origin tap and mass.

## Exact order claim

All 31 original words of reverse primitive and clock through
length four have genuine scalar cofactors of degree at most
length minus two, with length one exact, after multiplying
the actual excess by \(\gamma\). Algebraically, the only
new primitive words at length four beyond multiplying
already paid lower inputs are \(\mathcal LY^3\) and
\(\mathcal L(Yd)\), since (2) holds on actual donors and
reduces any cubic excess to affine multiples of \(d\).
They are exactly (4); no other word is presumed through the
scalar approximation alone. The signed old pairs cancel on
the original profiles, and the gauge leaves those profiles
unchanged.

For an ordinary rooted condition through order ten there is
at most one child of size at least six at any vertex.
Use the original [one-large-child telescope](../erk12-f8-separated-endpoint-fifth-contact).
A bottom factor of size \(n\ge6\) has its actual primal
\(X=0\) factor and remaining degree at most \(n-2\).
Its reverse word length \(j\) above it is at most \(10-n\);
its genuine cofactor degree is at most \(j-2\), or the excess
is zero. The product is killed by the ten-site leading
functional, whose degree limit is eight. A paired intermediate
source, after removing the same \(X\) factor, has degree at
most \(4+m\) with side size \(m\); its primitive length
\(\ell\) satisfies \(\ell+m\le3\), so it too is killed.
All nominal terms are paid by Fubini and the scalar rule.
Thus the tree equalities follow exactly from the rational
identities and the real algebraic mesh, not from inclusion
of zero in an interval.

Two independent literal tree enumerations/evaluations verify
all 1,205 ordinary conditions through ten outward. They
separate 700 true size-eleven residuals from zero. The first
is the original tree \(\texttt{[[][][][][[][][][][]]]}\) with
positive residual approximately \(0.00014768268416734534\).
This proves failure at order eleven. No assertion about a
different fifth continuation follows from that failure.

## Replay

Requires Python 3 and python-flint.

    python3 -B after3_low.py | cmp - mesh.log
    python3 -B after3_physical.py | cmp - physical.log
    python3 -B after3_trees.py | cmp - trees.log
    sha256sum -c MANIFEST.sha256

For isolated replay, set RK_RESEARCH_DIR to canonical
ai-generated/research for the pinned earlier forward sources.
