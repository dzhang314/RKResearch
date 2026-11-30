# The sixth-row obstruction in the last passive-overlap Boole chart

This closes the
[remaining passive-overlap geometry](../dirk14-repeat-free-boole-passive-overlap/README.md)
of the literal eight-old Boole bank. The actual reverse-second
overlap at \(\rho=-5/3\) has a local \(D_2\), and the first two
raw scalar defects vanish. Its required low reverse laws admit
no sixth physical row. The proof covers both original zero
scalar pivots, not only the regular rational parametrization.
It assumes neither a fixed high completion nor nonnegative
weights or clocks.

Together with the preceding exact Boole bank rank arguments,
this excludes the fully live repeat-free **8+12 topology of that
bank** (late clocks distinct from the three weighted old copies),
even allowing arbitrary old taps in the causal suffix. It is not
an unrestricted DIRK14 lower bound. A different old bank,
coincidence with an integrated old copy, zero late weights or
actual late repeats are outside the statement.

## 1. Six actual low rows would obey these tests

The true predecessor cap is \(W_8=\mathbb R G+H P_2\),
where \(G=D_2\) is local and \(H=N^T G\in W_{10}\)
has at least seven nonzero values off the overlap.
For \(j=3,4,5\), pad \(D_j\in W_{13-j}\)
through degree \(5-j\) into \(W_8\). Coefficient
comparison on those live values gives off-overlap scalar
ratios \(T_j\in P_{j-3}\).
Likewise \(N^T H\in W_9\) and
\(N^T(XH)\in W_8\) give true marked ratios
\(R_0\in P_1,R_1\in P_2\) off the overlap.
At the overlap itself those laws can have arbitrary local
coefficients; none of the proof below sets them to zero.

Normalize the nonzero overlap clock to \(1\) by dividing
the reflected clock and the normalized reverse action by
the same old overlap clock. Write \(Y\) for this clock and
\(Jf(x)=\int_0^x f(Y)\,dY\). Normalize the scalar heights
by the corresponding powers of that clock.
The actual chronological labels begin \(0,1,a,t,u,x\).
Here \(a,t,u,x\) are normalized new labels, **not**
the original physical old scale. The first row is zero,
the second is trapezoidal, and physically
\(g=G/b=1/6\) at \(1\), zero elsewhere. The true
\(h=H/b=\widehat A g\) is one-sixth the tap from label
\(1\); at \(1\), \(h=1/12\), and at the origin \(h=0\).
Consequently each off-overlap row pays the scalar and marked
laws
\[
\begin{aligned}
   L_z f&=Jf(z)+h_z \mathcal T_z f &&(f\in P_5),\
   L_z h&=h_z R_0(z),& L_z(Yh)&=h_z R_1(z),
\end{aligned}
\]
where \(T_j=\mathcal T(Y^j)\) for \(j=0,\ldots,5\)
has \(T_0=T_1=T_2=0,T_3=\lambda\) constant, \(T_4\)
affine and \(T_5\) quadratic. The lower three reads
give the literal row at \(a\), hence
\[
 h_a=a^3/[36(a-1)],\qquad\lambda=3(a-1)(a-2).
\]
At \(t\), test the true cubic \(Y(Y-a)(Y-t)\),
which is zero on all donors except \(1\).
It gives
\[
  3(a-1)(2t-a) h_t=t^3(2a-t)/12 .
\]
Thus \(2t-a\ne0\) on the true separated rows. The height
\(h_t\) is live: if it were zero, the tap from \(1\) would
vanish, and the true \(L_t h=0\) would also force the tap
at \(a\) to vanish. Origin and self cannot integrate
\(1,Y,Y^2\) at a nonzero clock. Thus also \(t-2a\ne0\).
The literal scalar rows at \(a,t\) calibrate the affine
\(T_4,R_0\) with these two live heights.

## 2. The fifth gate, including its zero scalar pivot

Set \(S=a+t, P=at, K=S^2-6P\).
For a separated proposed fifth clock \(z\), put
\[
 D(z)=(4S^2-21P)z+PS,\quad C(z)=Kz+PS.
\]
The test \(M_z=Y(Y-a)(Y-t)(Y-z)\) sees only label 1
among the five donors. Its scalar equation is
\(\Delta_z h=J M_z(z)\), where
\(\Delta_z=-3(a-1)D(z)/[5(t-2a)]\).
Let \(r_0+r_1 h+r_2h^2\) be the true marked residual,
computed from the row determined by the five scalar
powers and the proposed height \(h\). The exact,
**undivided** identity is
\[
 r_0\Delta_z^2+r_1\Delta_z J M_z+r_2(J M_z)^2
 =-\frac{3(a-1)z^3(z-a)(z-t) C(z)^2}
               {100(t-2a)^2(2t-a)} .
\]
It proves \(C(z)=0\) whether or not \(\Delta_z\)
vanishes. Distinct nonzero clocks force \(K\ne0,S\ne0\),
and the fifth clock is exactly \(u=-PS/K\).

For \(D(u)\ne0\), the scalar equation gives, after
cancelling polynomial factors,
\[
             h_u=-\frac{u^3 (t-2a)(5S^2-24P)}
                             {36(a-1)S K}.
\]
If \(D(u)=C(u)=0\), subtract the two linear expressions.
Since \(u\ne0\), this gives \(S^2=5P\), equivalently
\(t^2-3at+a^2=0\), and \(u=S\). At this true zero
pivot the replay reduces the **literal** marked polynomial
in the independent height (not the regular quotient)
modulo that quadratic. It is exactly
\[
    -\frac{3(2t-3a)(a-1)}{5a^3}
       \left(h-\frac{S^2(t-2a)}{36(a-1)}\right)^2 .
\]
Its leading term is live: \(2t=3a\) is incompatible with
the quadratic and \(a\ne0\). Thus the actual height is
the same guarded continuation as in the display above.
The original scalar Vandermonde now proves the fifth row
has zero self: the replay constructs its row on the first
four donors and verifies all five original scalar reads.

The true height \(h_u\) cannot be zero. Otherwise the tap
from 1 is zero; the true \(h,Yh\) equations force both
taps from \(a,t\) zero by their two live heights and
distinct clocks. This again leaves impossible scalar
degree-two exactness on origin and self. It follows also
that \(5S^2-24P\ne0\).

## 3. The sixth gates before any scalar division

Use the three true live off-overlap heights at \(a,t,u\)
to calibrate \(T_5,R_1\), each quadratic. At the
proposed new separated clock \(x\) use
\(M_x=Y(Y-a)(Y-t)(Y-u)(Y-x)\) to isolate the tap
from 1. The true scalar equation has the form
\(\Delta_x h=J M_x(x)\), with no assumption on
\(\Delta_x\). Interpolate the actual previous five
donor profiles \(Y^j h\) for \(j=0,1\).
Their difference from the new self value is supported
only on that self. Its literal tap from the scalar reads
is \(L_x(M_5)/M_5(x)\), where
\(M_5=Y(Y-1)(Y-a)(Y-t)(Y-u)\). These formulas
give the two true marked residuals as quadratics in the
uneliminated height. Clear each by the same substitution
\(h\Delta_x=J M_x(x)\) used for the fifth. The
replay checks both exact polynomial identities: after
the live scalar factor \(x^3(x-u)^3(x-a)(x-t)\),
and live nonzero constants proportional to
\[
           \frac{(a-1)K}{(t-2a)^2(2t-a)(5S^2-24P)^2},
\]
the two required numerators are, with \(Z=S^2\),
\[
\begin{aligned}
 N_0&=3K(Z-4P)(5Z-24P)x
           +2SP(2Z-9P)(7Z-33P),\\
 N_1&=10K(Z-4P)(2Z-9P)x^2
           +SP(35Z^2-309ZP+684P^2)x
           -2ZP^2(2Z-9P).
\end{aligned}
\]
In particular **both** must vanish even if the original
sixth scalar pivot is zero. Their exact resultant is,
up to sign,
\[
  10 a^2t^2(t-2a)^3(2t-a)^3(t-a)^2(a+t)^2 K^3 .
\]
Every factor is live by the earned chronology and
height identities. No sixth row exists in this topology.

## Replay

    python3 -B replay.py
    sha256sum -c SHA256SUMS

The executable only uses SymPy rational functions and
exact remainder/resultant operations. Its algebra is
standalone; the folded necessity of these low tests is
the linked predecessor theorem.
