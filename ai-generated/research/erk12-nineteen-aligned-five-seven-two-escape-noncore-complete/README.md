# A sixth-dirty interpolation obstruction completes the multiclock noncore two-escape chart

**Theorem.** Suppose a real strict nineteen-stage ordinary order-twelve
Runge--Kutta tableau has actual alignment \(bA=b(I-C)\), pure ranks
\((f_5,f_6)=(5,7)\), full spread \(F_6=F_5+CF_5\), and the late
fifth-adjoint two-escape flag \(\dim(W+WC)=7\) for
\(W=L_5=\operatorname{Ann}E_6\). Let \(h=2b(I-C)A-b(I-C)^2\) have
more than one active numerical clock, and put \(d=Ac-c^{\odot2}/2\).
Then \(d\) belongs to the maximal clock-invariant subspace \(U\)
of \(F_6\), so its nonzero entries have **at most three distinct
numerical clocks**. In particular the entire multiclock noncore
alternative is impossible.

This is an exact original-coordinate theorem with a compact
characteristic-zero arithmetic certificate, not a native Lean
certificate. The core alternative, single-clock \(h\), other
forward/backward ranks, and nonaligned cases are not excluded.
The unrestricted real ERK12 interval remains **19--20**.

Here is the key new observation: the true sixth dirty stage
must fit the degree-four marker correction of the five earlier
dirties. Its divided difference supplies a constraint independent
of the two earlier unrecovered dirty clocks. This can be checked
on the entire finite algebraic inlet, without parametrizing all
stage coefficients or reducing arbitrary real parameters
modulo a prime.

## 1. The sole remaining noncore chart

The [two-escape structure theorem](../erk12-nineteen-aligned-five-seven-two-escape-structure/README.md)
and [complete quadratic products theorem](../erk12-nineteen-aligned-five-seven-two-escape-quadratic-products-complete/README.md)
give \(Bd=h\odot d=0\). If \(d\notin U\), exactly six nonorigin
physical positions are dirty: all have different numerical clocks
and all are raw and quiet (\(b_i=h_i=0\)).
The [marker census](../erk12-nineteen-aligned-five-seven-two-escape-six-dirty-marker-census/README.md)
gives the original forward flags
\[
 F_3=dP_1(C),\quad F_4=dP_2(C),\quad
 F_5=dP_3(C)+\mathbb Rw,\quad F_6=dP_4(C)+wP_1(C)
\]
and the genuine terminal marker
\[
 F(c)-e_{19}=dR(c)+wQ(c),\qquad
 F(X)=X D_5(X),\quad
 D_5(X)=132X^5-330X^4+300X^3-120X^2+20X-1 ,
\]
with \(\deg R\le4,\ \deg Q\le1\). The
[shared finite inlet theorem](../erk12-nineteen-aligned-five-seven-two-escape-six-dirty-shared-finite-inlet/README.md)
excludes zero \(Q\) and a linear dirty fit; it further forces the
sole remaining sixth dirty to be **physical 10**, with the first
three distinct nonzero clean clocks at 5,7,9. The true nonconstant
\(Q\) has an interior fixed root \(\eta\in Z(D_5)\) occupied by two
late clean peers; none of those first three clean sites is the host.

Use the exact normalized first-eight/ninth coordinates, so
\(\tau=c_5\ne0\) is the physical scale. The first ten normalized
clocks have the form
\[
                 (0,t,u,1,1,r,r,s,s,x)
\]
with dirty positions \(2,3,4,6,8,10\). Thus \(t,u,1,r,s,x\)
are six distinct dirty clocks and all six have nonzero fitted
values. The \(t,u\) here are earlier normalized dirties, not the
scale \(\tau\). Use the genuine fitted quadratic and first-four
dirty hull
\[
\begin{gathered}
 D(X)=(4-2r)X^2-3X+r,\qquad H(X)=X(X-1)(X-r),\\
 H_4(X)=(X-1)(X-r)
       \big[X^2+(-\tfrac12-(r+1)k/r)X+k\big],\quad k=tu,\\
 M(X)=X^3(6X^2-15X+10),\qquad
 \rho=\frac{r}{2kr-4k+r},\qquad \kappa=-30\rho\frac{s-r}{r-1}.
\end{gathered}                                                     \tag{1}
\]
The normalization of \(d\) absorbs a fixed nonzero fitted scalar.
The actual guards include \(r\ne0,1,2,1/2\), \(s\ne0,1,r\),
\(\rho\ne0\), the nonzero six \(D\)-values, and in particular
\(D(s)D(x)\ne0\). The discriminant of \(D\) is
\(8(r-1)^2+1>0\). The true head \(\omega\) satisfies
\(\omega=M(c)\) on the first seven normalized sites and
\(\omega_8=M(s)+\kappa H_4(s)\).
These are the original inputs of the
[sixth-dirty-not-ninth proof](../erk12-nineteen-aligned-five-seven-two-escape-sixth-dirty-not-ninth/README.md).

## 2. Eliminate the earlier dirty product from the exact tenth read

Use the three genuine grade-five inputs \(z_i\), \(i=A,B,C\),
of the same ninth-stage theorem, zero through physical 8, with
scalar parts
\[
 P_A=HD,\quad P_B=H(X-\tfrac12)(X-s),\quad
 P_C=-M+\frac{30(s-r)}{r-1}H(X-\tfrac12).
\]
Write \(J_i=JP_i\), with \(Jp(X)=\int_0^X p(v)\,dv\), and use
the affine head multipliers \(L_i\) determined by
\[
 L_i(1)=J_i(1),\qquad L_i(r)=J_i(r)/M(r).
\]
Their original advances have actual profile
\(J_i(c)+dS_i(c)-\omega L_i(c)\), \(\deg S_i\le4\).
In particular the true affine evaluations at clean 9 give
\(J_i(s)=W L_i(s)\) for the actual \(W=\omega_9\).
The exact polynomial clock equation is
\[
 P_9=(6r^2-4r-4)s^2+(-18r^3+29r^2-14r+5)s
                         +18r^3-33r^2+15r=0 .                   \tag{2}
\]
Neither (1) nor (2) presumes any higher clean row is known.

Define \(U_i=(J_i+DS_i-M L_i)/H_4\); absorb the same uniform
fitted scalar into \(S_i\). The numerator vanishes at all four
earlier dirty clocks by their actual zero advances, so this is
an exact polynomial of degree at most two. At dirty 8,
\(U_i(s)=\kappa L_i(s)\). The latter dirty is distinct from the
four roots of \(H_4\). The earlier dirty product \(k\) disappears
from the normalized polynomial \(U_i^*=U_i/\rho\):
\[
 \rho H_4\equiv K_4\pmod D,\qquad K_4=H(X)(X-\tfrac12).
\]
This congruence is an exact polynomial identity checked in the
replay. The polynomial \(K_4\) is invertible modulo \(D\):
\(D(1),D(r)\ne0\) by actual dirty fits,
\(D(0)=r\ne0\), and \(D(1/2)=(r-1)/2\ne0\).
Consequently, with residues of degree below two,
\[
\begin{split}
 U_{i,0}^*&=\operatorname{rem}_{D}[K_4^{-1}(J_i-M L_i)],\\
 U_i^*&=U_{i,0}^*
       +\frac{-30(s-r)L_i(s)/(r-1)-U_{i,0}^*(s)}{D(s)}D .
\end{split}                                                       \tag{3}
\]
Both identities follow from the exact remainder and the paid
dirty-8 value, and uniquely determine \(U_i^*\).

At clean 9 the original three inputs have values
\[
 v_A=P_A(s)\ne0,\qquad v_B=0,\qquad v_C=P_C(s)+W.
\]
At dirty 10 they have just this one preceding donor, and hence for
\(\delta=\omega_{10}-M(x)\) the actual advances imply
\[
       \rho H_4(x) U_i^*(x)=\delta L_i(x)+A_{10,9}v_i
                                  \quad(i=A,B,C).                \tag{4}
\]
Here the notation for the single tap is in the same normalized
units. In particular no assumption on its nonzero value is
needed. Since \(\rho H_4(x)\ne0\), the determinant of the three
displayed columns is zero. It is divisible by \(X-s\) by (3);
the true \(x\ne s\) therefore satisfies the degree-at-most-two
polynomial equation
\[
 \begin{split}
 G_{10}(x)=0,\qquad
 G_{10}(X)={}&v_A
   \frac{U_B^*L_C-U_C^*L_B}{X-s}\\
 &+v_C\frac{U_A^*L_B-U_B^*L_A}{X-s}.
 \end{split}                                                       \tag{5}
\]
This is a necessary original-tableau equation, not an assertion
that one of these roots supplies a stage. Its degree-two leader
will be verified in every remaining characteristic-zero branch
by a good place, without a generic nonzero-leader assumption.

## 3. The six-dirty marker forces a second equation free of \(k\)

Put
\[
 G_\eta(X)=X\frac{D_5(X)-D_5(\eta)}{X-\eta},\qquad
 Q_\tau(X)=G_\eta(\tau)(\tau X-\eta).
\]
Since \(\omega_5=1\) and that clean site is not the host,
this is exactly the normalized original affine marker at the
physical scale, with \(G_\eta(\tau)\ne0\). At each dirty site the
true marker equation says
\[
        \frac{F(\tau X)-\omega Q_\tau(X)}{D(X)}
\]
is the evaluation of the *same* polynomial of degree at most
four, after absorbing the fixed fitted scalar into its
coefficients. This statement includes a dirty clock at the
marker root; no division by \(Q_\tau\) is performed.

Define \(N(X)=F(\tau X)-M(X)Q_\tau(X)\) and
\[
 H_6(X)=H_4(X)(X-s)(X-x),\qquad
 K_6(X)=K_4(X)(X-s)(X-x).
\]
The degree-five divided difference of that degree-four
interpolant at the six distinct dirty clocks is zero. Expressing
it as the Lagrange sum, and correcting the last two actual head
values, gives
\[
 0=\sum_{H_6(z)=0}\frac{N(z)}{D(z)H_6'(z)}
   -\frac{\kappa Q_\tau(s)}{D(s)(s-x)}
   -\frac{\delta Q_\tau(x)}{D(x)H_4(x)(x-s)} .                    \tag{6}
\]
All the denominators use only distinct actual dirty labels and
their nonzero fitted values. The first sum does not require
recovering \(t,u\). Indeed \(N/(D H_6)\) is a proper rational
function of degree at most \(-2\); \(D,H_6\) have distinct simple
roots and are coprime. Partial fractions, or the leading term
in Lagrange interpolation of \(N\), show that the sum of
its coefficients of \(1/(X-z)\) at all eight roots is zero.
At the two roots of \(D\) we have
\(H_6\equiv K_6/\rho\pmod D\), with \(K_6\) invertible since also
\(D(s)D(x)\ne0\). Thus, putting
\[
          Z(X)=\operatorname{rem}_{D}[N K_6^{-1}],
\]
the first sum in (6) is
\(-\rho [X]Z/(4-2r)\). This follows because for a quadratic
\(D=d_2(X-a)(X-b)\) the sum
\(Z(a)/D'(a)+Z(b)/D'(b)=[X]Z/d_2\).

Divide (6) by \(\rho\ne0\) and multiply by
\(L_B(x)D(x)(x-s)\). The \(B\)-component of (4) has \(v_B=0\),
so it replaces \(\delta L_B(x)\) by
\(\rho H_4(x) U_B^*(x)\) without dividing by \(L_B(x)\).
We obtain the necessary scale-free residual
\[
 \begin{split}
 0={}&-\frac{[X]Z}{4-2r}\,L_B(x)D(x)(x-s)\\
 &-\frac{30(s-r)}{r-1}\,
             \frac{Q_\tau(s)L_B(x)D(x)}{D(s)}
       -U_B^*(x)Q_\tau(x).                                      \tag{7}
 \end{split}
\]
Only \((r,s,\tau,\eta,x)\) remain. None of the earlier unknown
dirty product, normalized tap, or sixth head survives. Formula
(7) is valid even if an actual \(L_B(x)\) vanishes.

## 4. Complete characteristic-zero projection of the shared scale

The true first-three clean-marker equations are
\[
  G_\eta(r\tau)=M(r)G_\eta(\tau),\qquad
  G_\eta(s\tau)=W G_\eta(\tau).                                  \tag{8}
\]
Because \(G_\eta(0)=0\) and \(\tau\ne0\), divide each difference
by \(\tau\). To eliminate \(W\) use the original \(B\)-read
\(J_B(s)=W L_B(s)\), not division by \(L_B(s)\).
Direct integration gives
\[
\begin{split}
 120(6r^2-15r+10)L_B(s)&=L,
    &L&=r(6r^2-4rs-11r+5s+5),\\
 120(6r^2-15r+10)J_B(s)&=J,
    &J&=(6r^2-15r+10)s^3
       (6rs^2-15rs+10r-4s^3+9s^2-5s).
\end{split}
\]
Write \(G_\eta(X)=\sum_{j=1}^5 g_j(\eta)X^j\). The coefficients
\(g_j\) are exact integer polynomials in \(\eta\) given by
the difference quotient; they are generated in the replay.
The two scale polynomials in \(\tau\) are
\[
 N_1=\sum_{j=1}^5\frac{g_j(\eta)(r^j-M(r))}{r(r-1)}\tau^{j-1},
 \qquad
 N_2=\sum_{j=1}^5 g_j(\eta)(s^jL-J)\tau^{j-1}.
\]
The extra factor \(r(r-1)\ne0\) is removed exactly from the
first polynomial's coefficients. \(N_2=0\) is necessary even
when \(L=J=0\). The actual possible common finite root is
enough to force the Sylvester resultant zero at every
specialization, including leading-degree drops.

The exact rational polynomial \(\operatorname{Res}_\tau(N_1,N_2)\)
has multidegrees \((24,24,16)\) in \((r,s,\eta)\).
Reduce it modulo \(D_5(\eta)\) and divide the exact factors
\(s^4(s-1)^4(s-r)^4\), all actual nonzero. The resulting polynomial
has multidegrees \((20,12,4)\). Its resultant in \(s\) with (2)
has multidegrees \((72,0,8)\).
Again reduce modulo \(D_5(\eta)\); divide
\[
                 r^{12}(r-1)^4(2r-3)^4(6r-5)^4 .
\]
The resulting polynomial \(T(r,\eta)\) has multidegrees
\((48,0,4)\). The divisions are verified as exact by the replay,
and **both** potentially actual exceptional factors \(2r-3\)
and \(6r-5\) are retained as separate branches below.

The fixed polynomial factors as
\[
 D_5(\eta)=(2\eta-1)
        (66\eta^4-132\eta^3+84\eta^2-18\eta+1).
\]
For midpoint host, exact rational factorization of
\(T(r,1/2)\), up to a nonzero constant, is
\[
                     H_{40}(r)(9r^2-23r+15)^4 .
\]
For any of the four other host roots, the resultant of \(T\)
in \(\eta\) with that quartic is, up to a nonzero constant,
\[
                     H_{160}(r)(9r^2-23r+15)^{16}.
\]
The primitive integer coefficient arrays of \(H_{40},H_{160}\)
are generated exactly and pinned by their hashes in the replay.
Their irreducibility over the rationals is independently checked
by modular degree patterns: the factor degrees are
\[
\begin{array}{c|r|l}
H&\text{prime}&\text{degrees}\\\hline
40&13&1,1,2,3,33\\
40&19&2,9,9,10,10\\
40&37&15,25\\
160&19&4,16,24,116\\
160&29&4,4,6,10,34,38,64\\
160&37&4,4,8,24,44,76\\
160&41&2,2,4,6,8,28,28,40,42\\
160&47&2,4,4,20,20,20,34,56\\
160&73&18,30,50,62
\end{array}
\]
Each reduction has a unit leader and is squarefree; the
irreducibility of every modular factor is verified by exact
Frobenius/Rabin tests, and the factor products are checked.
The intersections of allowable subset sums are \(\{0,40\}\)
and \(\{0,160\}\), respectively. Gauss's lemma and degree
preservation therefore prove the claimed irreducibility over
the rationals. The other factor is strictly positive over
the reals (discriminant \(-11\)). This proves completeness of
the candidate \(r\) branches without any modular-to-real
inference from a sampled projection.

## 5. Rational exceptions

The two possible exceptional \(r\) values in the outer division
give exactly
\[
 (r,s,W)=
 (3/2,2,2),\
 (3/2,9/7,29889/16807),\
 (5/6,55/57,199120625/200564019).
\]
For \(5/6\) the other root \(s=0\) is forbidden. The displayed
clock polynomials and all three true affine evaluations
\(J_i(s)=W L_i(s)\) are checked over the rationals, also when
the \(B\)-evaluation itself is singular. At prime 113 the
fixed \(D_5\) splits into its five simple roots \(7,21,57,93,107\).
For each rational tuple and all five host reductions, the
two unscaled polynomials of (8) divided by \(\tau\) have gcd
one. The first has unit degree-four leader and all rational
clock/head denominators are units there. Consequently any
actual \(\tau\) would be integral under any extended place,
and would give a common root in the residue field extension.
This is impossible. These checks include a potential zero
reduction of an originally nonzero scale.

## 6. The two remaining number fields and the tenth-stage gate

The chosen places of the two irreducible \(r\)-fields are as
follows. All values displayed in this table are residue values;
each row represents an entire characteristic-zero factor,
not an arbitrary sampled candidate.
\[
\begin{array}{r|r|r|r|l|r|r|r|l}
 \deg H&p&r&\eta&\text{all }s&s&\tau&W& (x,\text{residual (7)})\\\hline
40&103&10&52&72,76&76&93&40&(6,100),(54,25)\\
160&109&105&39&18,24&18&86&46&(74,88),(102,54)
\end{array}
\]
The first three columns specify a simple root of a
degree-preserved reduction of \(H_{40}\) or \(H_{160}\).
Thus an embedding of any actual algebraic \(r\) attached to
that irreducible factor into the corresponding local field can
be chosen with the indicated residue, and its place extends to
every finite algebraic extension containing the other actual
coordinates. For the degree-40 case \(\eta=1/2\). In the
degree-160 case \(\eta\) is integral since the fixed host
quartic has unit leader; the reduction of \(T(r,\eta)\) has
gcd of degree one with that quartic, giving precisely the
host value 39. All coefficients of the exact reduced \(T\)
are integral at this place.

The certificate checks successively:
* Equation (2) retains degree two and both its simple roots
  are listed. Thus the actual \(s\) is integral and reduces
  to one of these, including under any extended place.
* At every listed \(s\), \(6r^2-15r+10\) and the actual
  \(B\)-evaluation denominator are units; the resulting
  \(W=J_B(s)/L_B(s)\) is integral. The first scale polynomial
  of (8) divided by \(\tau\) retains its full degree four.
  The gcd with the second scale polynomial has exactly the
  one listed surviving \((s,\tau)\) in each row, with no
  other residue root in an extension. In particular the
  original \(\tau\) is integral. None of the displayed
  residue scales or \(G_\eta(\tau)\) vanishes.
* At each surviving tuple, (3) is integral coefficientwise:
  the polynomial inversions modulo \(D\) are invertible
  at the reductions, all numeric and affine denominators
  are units, and the genuine calibrated \(s\)-read holds.
  Both \(X-s\) divisions in (5) are exact monic polynomial
  divisions. Equation (5) retains degree two. Thus *every*
  actual sixth dirty \(x\) is algebraic, integral at the
  extended place, and one of its two distinct residue
  roots listed above, regardless of any original earlier
  dirty product \(k\).
* Both \(x\) roots preserve all denominators of (7):
  \(x\ne s,1,r\) in the residue field, \(D(x)\) has a
  nonzero read, \(K_6\) is invertible modulo \(D\), and
  \(4-2r\ne0\). The replay evaluates all four residuals
  exactly as shown. Each is nonzero.

Therefore no actual \(x\) satisfies (5) and (7) in either
number-field branch. There is no unjustified integrality
assumption concerning the earlier dirty clocks, the original
\(\rho\), or any stage tap: these were removed by (3) and (7)
before choosing a place, and the only reduced variables have
successive monic-up-to-unit equations.

This eliminates the last quadratic shared marker. Together
with the preceding marker-zero and linear exclusions, it
eliminates the entire six-dirty noncore alternative. The
remaining multiclock true quadratic belongs to \(U\) and has
at most three active clocks by the original structure theorem.

The standalone exact replay takes under one second with
python-flint and SymPy. It regenerates the actual
characteristic-zero resultants and factorizations, verifies
their rational and modular factor products, certifies
irreducibility, and checks every exceptional and residue
gate. It does not numerically approximate an algebraic
root or an RK tableau.

    sha256sum -c SHA256SUMS
    set -o pipefail
    SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u replay.expected.txt -
