# The first four nonzero clean clocks belong to a finite algebraic set

Consider the real, nineteen-stage, explicit order-twelve problem on
the aligned late-surplus full-spread one-adjoint-escape chart with
rank pair \((2,3)\). Assume the **three-layer** forward alternative
\(U=d\mathcal P_4(C)\) of the
[clean-carrier theorem](../erk12-nineteen-late-surplus-two-three-clean-carrier/README.md).
The first four distinct nonzero clean clocks occur at physical stages
**5, 7, 9, 10**. The possible ordered quadruples of their actual
abscissae form a **finite subset of the real algebraic numbers to the
fourth power**. This includes vanishing or constant head readings,
coincident clean and dirty clocks, and occupied roots of the affine
marker. It is not a count or exclusion of all tableaux: no finiteness
claim is made for the earlier dirty clocks or for the unknown rows.

## The three genuine stage equations

Use the [ninth-stage theorem](../erk12-three-layer-uniform-ninth-clean-clock/README.md)
and its normalization by \(t=c_5\ne0\). The three nonzero clean labels
so far are \(1,r,s\), with normalized true head values \(1,R,W\);
\(R=r^3(6r^2-15r+10)\ne0\). Write \(P(r,s)=0\) for its quadratic
clock equation. For fixed \(r\) it has at most two solutions.
Recall its three actual inputs, with scalar parts \(P_A,P_B,P_C\)
and head coefficients \(0,0,1\), its primitives \(J_i=\int_0^y P_i\),
and its affine functions \(L_i\) interpolating \(J_i(1)\) and
\(J_i(r)/R\) at \(1,r\). The two functions \(L_A,L_B\) are independent.
For clarity, with \(H=y(y-1)(y-r)\), \(D=(4-2r)y^2-3y+r\),
\(M=y^3(6y^2-15y+10)\), their scalar parts are
\[
   P_A=HD,\qquad
   P_B=H(y-\tfrac12)(y-s),\qquad
   P_C=-M+\frac{30(s-r)}{r-1}H(y-\tfrac12).
\]
All three actual inputs vanish on the first eight stages. On clean 9
their genuine values are \(v_A=P_A(s)\ne0,\ v_B=0,\ v_C=P_C(s)+W\).
Here \(D(s)\ne0\) because dirty 8 has that same clock. At any stage
the actual advances are \(J_i(c)+d S_i(c)-\omega L_i(c)\) with
\(S_i\) of degree at most four. Hence \(J_i(s)=W L_i(s)\) for all
three. On 10 the only possible donor for the three inputs is 9.

### No previously seen clock-and-status pair is possible at stage ten

All five dirty clock values have appeared. Suppose 10 has the same
normalized clock \(x\) and the same clean/dirty status as an earlier
stage. Its value of \(d\) is the same there. Subtract the three
zero primitive readings at that earlier stage. If \(\Delta\) is the
difference of the two true head entries, strict triangularity gives
\[
          A_{10,9}v_i=-\Delta L_i(x)\qquad(i=A,B,C).                \tag{1}
\]
The normalized tableau is used here. If \(\Delta=0\), then
\(A_{10,9}=0\) since \(v_A\ne0\). The two incoming rows agree on
the eight fourth-grade columns whose restrictions to the first
eight stages are independent: their primitive discrepancies are in
\(d\mathcal P_3+\mathbb R\omega\). They have equal padded incoming
rows, contrary to the existing real lower bound of nineteen stages.

If \(\Delta\ne0\), the affine terminal marker
\(F(c)=e_{19}+u_0+\omega Q(c)\), with
\(F(z)=z(132z^5-330z^4+300z^3-120z^2+20z-1)\), forces \(Q(tx)=0\).
In fact the invariant vector \(u_0\in U\) has equal entries at the
two matching stages, neither of which is 19. Equation (1) forces
\(L_B(x)=0\) and \(L_C(x)v_A=L_A(x)v_C\).
For affine functions use \([L_i,L_j]=L_i(1)L_j(r)-L_i(r)L_j(1)\).
The independent pair \(L_A,L_B\) has nonzero bracket, so necessarily
\[
        W=W_*\coloneqq v_A\frac{[L_B,L_C]}{[L_B,L_A]}-P_C(s).
                                                                    \tag{2}
\]
Write \(g_i\) for the reduced numerator of \(J_i(s)-W_*L_i(s)\),
for \(i=A,B\). Both must vanish. The gcd of their two resultants
with \(P(r,s)\) in \(s\), made monic, is the monic associate of
\[
 r^4(r-1)^4(2r-1)^2(6r-5)^2 U_{11}(r),
\]
where \(U_{11}\) is irreducible of degree eleven. The first three
zeros are already excluded. At \(r=5/6\), \(P=-s(57s-55)/18\);
\(s=0\) is inadmissible and \(g_A(5/6,55/57)\ne0\). These calculations
do not divide by either \(L_A(s)\) or \(L_B(s)\).

In \(K=\mathbb Q[r]/(U_{11})\) the pseudo-remainder of \(g_A\) by
\(P\) in \(s\) is linear with nonzero leading coefficient. Thus \(s\)
and \(W_*\) are determined in \(K\). Put \(u=L_B(1),v=L_B(r)\).
Since \(L_B(x)=Q(tx)=0\), and \(Q(t)=F(t)\), \(Q(tr)=F(tr)/R\),
their affine endpoint values satisfy \(vR F(t)-uF(tr)=0\).
The ninth-stage marker supplies the other equality. After dividing
only by the nonzero scale, the required polynomials in \(t\) are
\[
 \frac{vR F(t)-u F(tr)}{t},\qquad
 \frac{(r-1)R F(ts)-W_*[(r-s)R F(t)+(s-1)F(tr)]}{t}.
\]
They are quintics with gcd one **over \(K\)**. The replay reconstructs
\(s,W_*\) and takes the exact Euclidean remainders; the divisor degrees
are \(5,4,3,2,1,0\). Thus no varying old profile exists. Physical
10 must be a fourth distinct nonzero clean clock \(x\); it can still
numerically match an earlier dirty stage.

### At most two fourth clocks for each normalized pair

At a new clean stage the three equations are
\(J_i(x)-\omega_{10}L_i(x)=A_{10,9}v_i\). Eliminating the two
stage coefficients gives \(\mathcal T(x)=0\), where
\[
 \mathcal T(y)\coloneqq
 v_A(J_C L_B-J_B L_C)(y)-v_C(J_A L_B-J_B L_A)(y).                 \tag{3}
\]
The degree is at most seven. It has the factor
\(y^2(y-1)(y-r)(y-s)\): at zero all three \(J_i\) vanish with
their first derivatives, and the three endpoint vectors are
proportional at each of \(1,r,s\).

It matters that (3) cannot vanish identically, even for a singular
clock pair. Write \(\theta=v_C/v_A\), \(J_E=J_C-\theta J_A\) and
\(L_E=L_C-\theta L_A\). If \(J_E L_B-J_B L_E=0\) identically,
take its derivative at \(1,r\). There \(P_B=P_A=0\),
\(P_C(1)=-1,\ P_C(r)=-R\); the \(J\) values equal the \(L\)
values at 1 and \(R\) times the \(L\) values at \(r\).
Consequently both \(L_B(1)\) and \(L_B(r)\) equal the constant
\(L'_B L_E-L'_E L_B\). The affine \(L_B\) is therefore constant
and nonzero, and the same identity of constants gives \(L'_E=-1\).
But \(J_B\) has degree six while \(J_E\) has degree at most six.
Thus \(J_E L_B=J_B L_E\) is impossible. After removing the known
five factors, (3) is a nonzero polynomial of degree at most two.
A fourth distinct clean clock must be one of its zeros.

### The two physical scales yield a finite projection in \(r\)

For all real candidates set
\[
 W=\frac{J_A(s)L_A(s)+J_B(s)L_B(s)}{L_A(s)^2+L_B(s)^2}.
\]
The denominator cannot vanish by independence of the affine
functions. Define the ninth scale polynomial \(N(t)\) by the
second quintic above with this \(W\) instead of \(W_*\). At
clean 10, the \(B\) relation \(J_B(x)=\omega_{10}L_B(x)\)
eliminates the new head from its marker identity. It gives the
additional polynomial
\[
 T(t)\coloneqq
 \frac{(r-1)R L_B(x)F(tx)-J_B(x)[(r-x)R F(t)+(x-1)F(tr)]}{t}.
                                                                    \tag{4}
\]
No division by \(L_B(x),J_B(x),W,\omega_{10}\), or a value of
\(F\) occurs. Even when (4) becomes the zero polynomial it
remains a necessary condition.

Let \(H_2(x)\) now denote the *quotient* in polynomial division
of (3) by \(y^2(y-1)(y-r)(y-s)\), evaluated at \(y=x\).
The remainder is zero on every admissible \(P(r,s)=0\);
using the quotient also defines the elimination away from that
locus. After clearing denominators, every possible \(r\) vanishes
on the iterated resultant
\[
 \operatorname{Res}_s\!\left(P,\
    \operatorname{Res}_x\!\left(H_2,\
           \operatorname{Res}_t(N,T)\right)\right).                  \tag{5}
\]
One may use Sylvester determinants with padded upper degrees.
All denominators cleared above are nonzero at real candidates.

To show (5) is not the zero polynomial over \(\mathbb Q\), specialize
at \(r=6\) modulo 109. The two clock quadratics retain their full
degrees and split with simple roots. No denominator used in forming
(5) vanishes in these branches. The complete fibre is
\[
\begin{array}{c|c|c|c}
s&W&x&\operatorname{Res}_t(N,T)\\\hline
64&67&16,67&10,97\\
82&55&11,77&73,106 .
\end{array}
\]
The displayed resultant entries use the uncleared unit denominators;
clearing them rescales by units. All four pairs of \(t\)-polynomials
retain degree five. Since both outer polynomials have full degree
and the resultant tests every root in this fibre, (5) has nonzero
specialization. This is a characteristic-zero finiteness certificate,
not an inference that failure to find a tableau in a finite field
excludes real tableaux.

There are thus finitely many algebraic \(r\). For each such \(r\)
there are at most two \(s\), at most two \(x\) per \(s\), and at
most five nonzero \(t\) per \(r,s\) by the ninth-stage scale theorem.
The physical quadruple is \((t,tr,ts,tx)\). No root of the resultant
is asserted to give a tableau. The unrestricted real ERK12 bound
does not change.
