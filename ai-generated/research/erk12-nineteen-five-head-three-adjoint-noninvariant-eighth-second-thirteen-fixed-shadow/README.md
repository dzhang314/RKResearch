# A fixed late shadow cannot accompany the true second at 13 and third at 14

**Result.** Retain real strict width-nineteen ordinary rooted ERK12
with the protected solitary full-spread noninvariant flags
\[
 \begin{gathered}
 (f_5,f_6;r,q)=(5,7;5,3),\quad F_6=F_5+CF_5,\quad d\in U,\quad
 bA=bY,\quad (bA)_{18}\ne0,\\
 \dim L_4=4,\quad\dim L_5=5,\quad
 \dim E_8=17,\quad E_8\ne\mathcal H=K^\perp .
 \end{gathered}
\]
Suppose the other redundancy \(j=16\) or \(17\) follows the
fourth fixed failure, and the literal second, third and fourth
fixed failures are \(13,14,15\). Then the shadow clock at \(j\)
cannot be a fixed label, whether its original ordinary weight
is zero or nonzero. In particular this slice of the exact-square
case is gone by the
[nonfixed-shadow result](../erk12-nineteen-five-head-three-adjoint-noninvariant-eighth-nonfixed-shadow/README.md).
Both physical orders and all coincidence possibilities between
the admissible fixed shadow and earlier fixed failures are tested.
A nonfixed shadow and an earlier second failure remain separate;
no claim of full late or unrestricted width-nineteen exclusion
is made.

Use true rooted grade (size minus one), \(Y=I-C\),
\(h=2bYA-bY^2,\ g=hA,\ \eta=Y_{18}\ne0\), and the actual
normalized local redundancy \(r=r_j\in K\) at \(j\).
The fifth failure \(m\) is the other physical index in
\(\{16,17\}\). Use the true
[late timing](../erk12-nineteen-five-head-three-adjoint-noninvariant-eighth-late-head-timing/README.md)
and [distinct fifth clock](../erk12-nineteen-five-head-three-adjoint-noninvariant-eighth-fifth-clock-distinct/README.md),
so \(Y_j\ne0,Y_m\) and \(\widehat b_j\ne0\) for
\(\widehat b=b+h/\eta^2\). The genuine fixed-failure comparison
score \(b^*\) has nonzero entries at the four fixed recipients
and no reads at \(j,18\), with unit support only at literal 19.
Set \(U=Y_m>0\) and normalize \(Y'=Y/U,\ A'=A/U,\ \eta'=\eta/U\),
\(g'=g/U^3,\ s=(g-g_jr)/U^3\).
Use \(a=Y_j/U,\ w=Y_{15}/U,\ z=Y_{14}/U,\ y=Y_{13}/U\).
Thus \(1,w,z,y\) are distinct positive normalized fixed interior
labels. For the fixed-shadow premise, the original \(aU\) is
one of the five reflected fixed interior labels or 1 (reflected
origin), never 0 or \(U\). This allows \(a=w,z,y\).

## 1. Actual score and head equations on the strict comparison

As in the
[newest-head proof](../erk12-nineteen-five-head-three-adjoint-noninvariant-eighth-newest-unary/README.md#1-exact-row-restrictions-without-a-shorter-order-assertion),
remove \(j,18\) by \(\pi\) and fill their original reads with
the normalized earlier same-clock comparisons \(r\) and
\((h-h_jr)/h_{18}\) to form \(\iota\) onto \(\mathcal H\).
Then \(A_{\rm f}=\pi A'\iota\) is strict, the fill commutes with
the diagonal clock, and a retained-supported advancing row on
\(\mathcal H\) evaluates by its retained row advanced by \(A_{\rm f}\).
The true original \(s\) and the weighted score rows used below
have no entries on the omitted coordinates.
No transport of tree weights or assertion about the order of
\(A_{\rm f}\) is used.

The four true fixed detectors show nonzero \(s\)-reads at
\(m,15,14,13\), since each starts there and no later retained
nonzero \(s\)-read has its own clock. Use the transpose in
reverse order to put the retained donors at clocks \(1,w,z,y\).
Normalize a measured tap by donor \(s\) divided by recipient \(s\),
and divide score-to-head ratios by \(\mu=b_m^*/s_m\ne0\).
Write \(\rho=(1,R,Z,\rho_y)\) for the ratios at these four
original stages. The real \(R,Z\) are nonzero; none of their
signs are assumed. For a polynomial \(P\), an original
primitive equation on these normalized retained reads is
\[
                     N(\rho P)=\rho JP+L_P .
\]
Here \(J\) integrates from zero in the reflected variable.
Use
\[
 S=X(X-a),\quad Q=X(X-1),\quad B=X(X-1)(X-w),
 \quad F=X(X-1)(X-w)(X-z).
\]
Their original \(\Delta_P(b^*)=b^*P(Y')A'-b^*(JP)(Y')\)
rows have costs at most five: the original \(b\)-defects
with these degrees are paid, and \(b^*-b\in K\) is invariant
under marks with \(KA\subset L_5\). Thus their normalized
polynomial errors \(L_P\) on \(\mathcal H\) have degree at
most two. More specifically \(L_S\) is constant from the
genuine two \(\widehat b\) marks and \(S(a)=0\) killing the
advancing \(r\) correction. The cubic \(P=(X-a)Q\) has a
genuinely affine error, also by killing that \(r\) term
and leaving the true advance \(hA\) from \(b\).
Since \(B=P+(a-w)Q\), its leading degree-two coefficient
is \((a-w)\Lambda\), where \(\Lambda\) is the degree-two
coefficient of \(L_Q\).

For a given normalized polynomial \(P\) put
\[
 \operatorname{lin}(x;V,W_0)=\frac{V(w-x)+W_0(x-1)}{w-1},
 \qquad
 \operatorname{lead}(V,W_0,Z_1)=
 \frac{Z_1-\operatorname{lin}(z;V,W_0)}{(z-1)(z-w)}.
\]
Define \(\operatorname{quad}(x;V,W_0,Z_1)=
\operatorname{lin}(x;V,W_0)+(x-1)(x-w)
\operatorname{lead}(V,W_0,Z_1)\).
The \(B,F\) scores cancel the first two fixed donors (and
\(F\) cancels the third too), and strictness does not let a
candidate receive its own score. Thus the true errors are
\[
 \begin{split}
 L_S&=-JS(1),\\
 L_Q(x)&=\operatorname{lin}(x;-JQ(1),-R JQ(w))
                         +\Lambda(x-1)(x-w),\\
 L_B(x)&=\operatorname{quad}(x;-JB(1),-R JB(w),-Z JB(z)),\\
 L_F(x)&=\operatorname{quad}(x;-JF(1),-R JF(w),-Z JF(z)),\\
 \rho_y&=-L_F(y)/JF(y).
 \end{split}                                                 \tag{1}
\]
The last equality uses that the \(F\)-score is supported
through literal 13 and kills every later score, hence
has no advancing read at 13. The guard \(JF(y)\ne0\)
is checked on the entire fixed quadruple family below.
Off \(a=w\) the value of \(\Lambda\) is the actual leading
coefficient of \(L_B\) divided by \(a-w\);
at \(a=w\) the true \(L_B\) is affine and instead determines
\(Z=-\operatorname{lin}(z;-JB(1),-RJB(w))/JB(z)\).
Here \(JB(z)\ne0\) by an independently replayed fixed guard.

The true unmarked advance \(sA'\) on \(\mathcal H\) has polynomial
\(G(x)=(x-1)(\sigma+G_2(x-w))\). Its root at 1 follows
from strictness in the retained comparison and its next own
read gives
\[
 \sigma=\frac{-JS(1)+RJS(w)}{S(1)(w-1)}.
\]
Its leading term is \(G_2=\omega\Lambda\) where
\[
                  \omega=-\frac{a(2a-3)}{a-1}\quad(j=16),
 \qquad
                  \omega=-\frac{a^2}{(a-1)(2-3a)}\quad(j=17).
\]
Indeed compare the true quadratic head of \(sA'=g'A'-g'_jrA'\)
to that of the \(Q\)-defect of \(b^*\), which comes only from
\(-\widehat b_jQ(a)rA'\). Their normalized ratio is
\(g'_j\mu/(\widehat b_jQ(a))\). For \(j=16\) the
actual last read gives \(\eta'\mu=-2\), and the two
original \(\widehat b\) marks at \(j\) give
\(g'_j=\eta'\widehat b_j a^2(a-3/2)\).
For \(j=17\) one has \(g'_j=-\eta'\widehat b_j a^2/2\);
the genuine constant \(S\)-error is \(-a/(3\eta')\) before
dividing by \(\mu\), giving \(\eta'\mu=2a/(2-3a)\)
from its last marked auxiliary read. This earns \(3a\ne2\)
in the \(j=17\) order; nothing is divided by \(3a-2\)
in the \(j=16\) order. These are the same true calibrations
as in the
[seven-visible proof](../erk12-nineteen-five-head-three-adjoint-noninvariant-eighth-seven-complete/README.md#3-a-different-genuine-fifth-cost-advance-produces-a-second-gate);
they use only these original late entries, not any head counts.

Finally \((s(Y'-I))A'=\tau s(Y'-I)(Y'-wI)\) by the
[literal-prefix theorem](../erk12-nineteen-five-head-three-adjoint-noninvariant-eighth-literal-prefix/README.md).
The previous true third tap in this retained equation will
determine \(\tau\); it need not be invertible.

## 2. The exact two-variable polynomial system at 14 and 13

The following expressions are genuine receiver equations
with denominators only in the fixed clocks. They are affine
in the indicated two unknowns \(R,Z\) if \(a\ne w\), or
\(R,\Lambda\) if \(a=w\) and \(Z=Z(R)\) is filled by (1).
Put
\[
 \begin{aligned}
 U_3&=\{Z JQ(z)+L_Q(z)\}/Q(w),\\
 n_{31}&=\{Z JS(z)-JS(1)-S(w)U_3\}/S(1),\\
 L_3&=n_{31}-G(z),&
 R\tau&=(w-1)U_3/((z-1)(z-w)).
 \end{aligned}
\]
Indeed \(n_{32}=U_3/R\) from the \(Q\)-read at the third
and \(n_{31}\) then comes from \(S\). The unmarked head
equation at that row gives \(E_3=R L_3+U_3=0\).
Its genuine next marked head gives the displayed \(R\tau\).
At the second, the triangular score block \(B,Q,S\)
successively gives
\[
 \begin{aligned}
 H_3&=\{\rho_y JB(y)+L_B(y)\}/B(z),\\
 H_2&=\{\rho_y JQ(y)+L_Q(y)-Q(z)H_3\}/Q(w),\\
 n_{41}&=\{\rho_y JS(y)-JS(1)-S(w)H_2-S(z)H_3\}/S(1),\\
 L_4&=n_{41}-G(y),&
 V&=(w-1)H_2-(R\tau)(y-1)(y-w).
 \end{aligned}
\]
Here \(n_{43}=H_3/Z,\ n_{42}=H_2/R\) are only used in
deriving the necessary polynomial identities; the known actual
\(R,Z\ne0\) justify this. The two true head equations give
after clearing \(RZ\)
\[
                  E=RZ L_4+Z H_2+R H_3=0,\qquad
                  M=ZV+R(z-1)H_3=0.                         \tag{2}
\]
No apparent monotonicity or donor sign is assumed.
Every affine input to these identities is specified by (1)
and its actual receiver coefficients.

For \(a\ne w\), write \(E_3=\mathcal A(R) Z+\mathcal B(R)\)
with \(\deg\mathcal A\le1,\ \deg\mathcal B\le2\),
by the displayed affine forms. The padded resultant
\(\operatorname{Res}_{1,2}(\mathcal A,\mathcal B)\) is nonzero
by §3. Thus an actual solution has \(\mathcal A(R)\ne0\):
otherwise it would also kill \(\mathcal B\).
Set \(D_0=\mathcal A,\ N_0=-\mathcal B\).
For any affine \(f=f_0+f_1R+f_2 Z\) define the exact polynomial
\(f^*=(f_0+f_1R)D_0+f_2 N_0\).
Multiplying both equations (2) by \(D_0(R)^2\), the actual
remaining necessities are the two polynomial zeros
\[
 \begin{split}
 E^*&=R N_0 L_4^*+N_0 H_2^*+R D_0 H_3^* ,\\
 M^*&=N_0 V^*+R(z-1)D_0 H_3^* .
 \end{split}
\]
Their degree bounds are exactly \(5,4\) as upper bounds:
each lifted affine has degree at most two, \(N_0\) at most
two and \(D_0\) at most one. The padded \(5,4\) determinant
in §3 is nonzero, so these cannot have a common real root.

For the coincidence \(a=w\), put \(Z=Z(R)\) as before.
All displayed affine functions are now in \(R,\Lambda\).
Write \(E_3=\mathcal A(R)\Lambda+\mathcal B(R)\).
There is an **exact structural subtraction**, avoiding any
inference from a modular common factor. The \(\Lambda\)-coefficient
of \(H_3\) is zero because \(L_B\) is affine independent
of \(L_Q\); the one of \(H_2\) is \((y-1)(y-w)/Q(w)\).
The coefficient of \(V\) is zero, since \(R\tau\)'s coefficient
is \((w-1)/Q(w)\). Also \(S(w)=0\) gives zero coefficient
in \(n_{41}\), so \(L_4\)'s coefficient is
\(-\omega(y-1)(y-w)\). In \(E_3\), similarly \(S(w)=0\)
makes \(n_{31}\) independent of \(\Lambda\), and therefore
\[
  \mathcal A(R)=(z-1)(z-w)\{1/Q(w)-R\omega\}.
\]
It follows that the \(\Lambda\)-coefficient of \(E\) is
\(Z(R)(y-1)(y-w)\mathcal A(R)/((z-1)(z-w))\) and that
of \(M\) is zero. Subtract that multiple of the actual
equation \(E_3=0\) before any elimination. Writing
\(f^{(0)}=f(R,0)\), now require the exact polynomial zeros
\[
 \begin{split}
 E^{(0)}_{\rm red}={}&RZ L_4^{(0)}+Z H_2^{(0)}
       +R H_3^{(0)}
       -Z\frac{(y-1)(y-w)}{(z-1)(z-w)}\mathcal B,\\
 M^{(0)}_{\rm red}={}&Z V^{(0)}+R(z-1)H_3^{(0)} .
 \end{split}
\]
These degrees are at most \(3,2\), since \(Z(R)\) is
affine. This argument never divides by \(\mathcal A\),
so covers even its hypothetical vanishing. The padded
\(3,2\) determinant in §3 is nonzero, giving a contradiction
also on the coincident fixed fourth/shadow label.

## 3. Complete exact fixed-field receipts

[replay.py](replay.py) evaluates the affine coefficients in §2
at \((0,0),(1,0),(0,1)\) in their respective two indeterminates
using only the displayed affine formulae, and computes each
indicated **padded Sylvester determinant** itself.
The constant term of a degree-drop row is therefore not
silently turned into a lower-degree resultant.
The arithmetic includes every ordered distinct fixed quadruple
\((U,W,Z_0,Y_0)\) of the five roots of
\(D=132X^5-330X^4+300X^3-120X^2+20X-1\).
The shadow value before normalization is allowed to be any
fixed interior or 1 distinct from \(U\). There are 480
\(a\ne w\) and 120 coincident cases per physical order.
Every denominator listed in §§1--2 is checked nonzero
in the applicable branch (including \(JB(z), JF(y)\),
and \(3a-2\) when \(j=17\)).
Every determinant is nonzero individually, with products
as follows, in order first \(1,2\) on \(a\ne w\), then
\(5,4\) on \(a\ne w\), then \(3,2\) on \(a=w\):
\[
\begin{array}{c|c|rrr}
\text{prime}&j&&&\\\hline
1373&16&732&1137&404\\
1373&17&65&849&404\\
1489&16&1365&1009&1380\\
1489&17&47&381&1380
\end{array}
\]
If actual polynomials have a common finite root, the
appropriate padded Sylvester matrix is singular: the
column of successive powers of that root kills all the
shifted polynomial rows, and is nonzero. This implication
does not require their leaders to be nonzero or the real
root to be algebraic. Conversely we certify only that the
necessary original determinant is nonzero. In the splitting
field of \(D\), its leading coefficient 132 is a unit at a
place over either of the split primes, \(U\) is a unit, and
the five actual roots reduce to distinct fixed roots.
All tested fixed denominators are units there. Therefore
an original vanishing determinant would reduce to the
impossible zero at the corresponding tested quadruple/shadow
orientation. Neither \(R\), \(Z\), nor a real unknown leading
head coefficient has to be reduced at all.

This is an exact written result for the original fixed
shadow and literal second-at-13 slice, with a standalone
arithmetic replay, not a new native Lean theorem or
a general width-nineteen lower bound.
