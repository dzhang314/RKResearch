# Sixty candidate clean quadruples and a vanishing commutator through the twelfth stage

Work in the real nineteen-stage explicit ERK12 three-layer,
late-surplus, nonneutral \((2,3)\) chart of the
[finite first-four theorem](../erk12-three-layer-finite-first-four-clean-clocks/README.md).
There are at most **60** possible ordered physical clean abscissae at
stages \(5,7,9,10\). At stages 11 and 12 the tableau must take the
**two different roots of one quadratic**, in either order; in
particular \(A_{12,11}=0\). Thus at most 120 ordered clean sextuples
remain, not 120 tableaux. The true affine marker is nonconstant and
has no common root with the fixed polynomial \(F\). The five dirty
blocks need not be singletons, and no assumption is made on \(c_3\)
or on the first corrected second-mark measurement.

The main reason for the twelfth-stage conclusion is not elimination.
The entire seventh-grade pure space can be measured on the first
eleven physical rows. A particular vector with zero polynomial
model is therefore zero **on the whole tableau**. It expresses the
integration-by-parts identity needed below. This proof uses the actual
late rank ten, not the smaller rank nine of the old protected chart.

## 1. Recover the actual first four clean clocks

Use normalized clean labels \(1,r,s,x\), physical scale \(t\), and
the three genuine grade-five inputs \(z_A,z_B,z_C\), their scalar
models \(P_i\), their primitives \(J_i\), and affine multipliers
\(L_i\) in the preceding theorem. The normalized weight-vector
representative is \(\omega\). On clean 9 let \(W=\omega_9\) and
write \(v_A=P_A(s)\ne0,\ v_B=0,\ v_C=P_C(s)+W\).

If \(L_B(s)=0\), then \(J_B(s)=0\). The gcd in \(r\) of the two
resultants of \(P(r,s)\) with \(J_B(s)/s^2,L_B(s)\), after taking
reduced numerators, is proportional to
\(r^2(r-1)(2r-3)(6r-5)(9r^2-23r+15)\). Here and below \(P\) is
the exact quadratic from the ninth-stage theorem. The final
quadratic is strictly positive on the reals. The two remaining
rational fibres will be checked without any singular division.

Otherwise put \(W=J_B(s)/L_B(s)\). Recompute the genuine
tenth-clean polynomial from the preceding theorem. After removing
\(y^2(y-1)(y-r)\), its numerator is a nonzero multiple of
\(s(s-1)(r-s)K(r,s,y)\) with \(K\) cubic in \(y\). The quotient
\(K_2\) of \(K\) by \(y-s\) vanishes at \(x\), because \(K(r,s,s)\)
is divisible by \(P(r,s)\). Thus \(K_2\) has degrees \((7,5,2)\).
The scalar \(B\)-input has zero value at 9, so \(J_B(y)=\omega L_B(y)\)
at both \(y=s,x\). With \(R=r^3(6r^2-15r+10)\), the actual marker
there gives
\[
 M(y,t)=
 \frac{(r-1)R L_B(y)F(ty)-J_B(y)[(r-y)R F(t)+(y-1)F(tr)]}
      {t\,y(y-1)(y-r)}=0.                                         \tag{1}
\]
The division is an exact polynomial division up to rational
scalars. The root operands \(s,x\) are nonzero and different
from \(1,r\) and one another. Use its primitive integer numerator,
with the two scaling polynomials given by its value at \(s\)
and the quotient of its difference of values at \(y,s\) by \(y-s\).
There is no division by the marker or by \(L_B(x)\).

Eliminate \(t\) between those two polynomials, then \(x\) with
\(K_2\), then \(s\) with \(P\). After removing nonzero factors of
\(r,r-1\), the second elimination has degrees \((165,115)\) in \(r,s\).
The final integer resultant has no admissible real irreducible factor
other than
\[
          2r-3,\quad 6r-5,\quad 3r^2-2r-2,\quad H_{12},\quad H_{228}.
\]
The replay computes the exact factorizations over the integers.
The last factor has the identical primitive coefficient hash
as the [older zero-third-clock projection](../erk12-nineteen-protected-two-five-three-layer-zero3-first5-regular-projection/README.md),
obtained here from the uniform three independent columns, without
transporting any original incoming row from a different tableau.
The degree-twelve and degree-228 factors occur to powers five and one
respectively. In particular \(H_{228}\) is irreducible over the
rationals. Exact real-root isolation gives **60 distinct real roots**.

### Check the exceptional fibres without dividing by a vanishing pivot

At every candidate \(r,s\), including \(L_B(s)=0\), recover \(W\)
using a nonzero member of \(L_A(s),L_B(s)\). Evaluate the full
tenth quadratic of the preceding theorem, not its singular
rational representation in \(K_2\). At each \(x\), check **two**
scale polynomials in addition to the ninth one. Use the un-divided
scale numerator in (1), apart from the harmless scale \(t\), for
\[
 (J,L)=(J_B,L_B),\qquad
       (J,L)=(v_AJ_C-v_CJ_A,\ v_AL_C-v_CL_A).                      \tag{2}
\]
Both follow by eliminating the same actual \(A_{10,9}\), even if
one becomes zero. Two rational invalid coordinates are removed
over the rationals, not merely modulo a prime: at \(r=5/6\) one
root of \(P\) is \(s=0\); at \(r=3/2,s=2\) the actual tenth
quadratic is \(-(x-1)(14x-27)/96\), and \(x=1\) is forbidden.

The exhaustive fibres used in the replay are listed below. A pair
is \(s:\{\text{all admissible }x\text{ residues}\}\). A starred
entry is the only case where the three scale polynomials have a
nonconstant gcd.
\[
\begin{array}{c|c|c|l}
\text{factor}&p&r\bmod p&s:\{x\}\\\hline
2r-3&109&56&2:\{72\},\quad48:\{7,39\}\\
6r-5&107&90&31:\{7,62\}\\
3r^2-2r-2&113&65&56:\{99,103\}\\
H_{12}&101&9&4:\{75,86\},\quad63:\{33,43\}\\
H_{228}&101&29&20:\{38,94\},\quad72:\{35^*,97\}.
\end{array}
\]
These are exact number-field obstructions. For each irreducible
factor, the specified simple root of its degree-preserved reduction
lifts to a place of \(\mathbb Q(r)\). Under any extension of the
place, an actual \(s\) is integral because its equation retains
its full leading degree in the residue field (one on the original
quadratic degree-drop fibre, two otherwise). Its roots are simple
and exhaustively listed. The actual tenth polynomial likewise has
a unit degree-two leader, and the ninth scale polynomial a unit
degree-five leader. Thus \(x,t\) are integral successively. A
common root must reduce to one of the listed gcd roots, also if
the original coefficients belong to a larger real field.

On the \(H_{228}\) branch all solutions at this place have
\[
              (r,s,x,t,W,\omega_{10})=(29,72,35,16,71,80)
                           \pmod{101}.                             \tag{3}
\]
There is at most **one** lift \((s,x,t)\) for a given algebraic
\(r\): the \(s\)- and \(x\)-polynomials have simple reduced roots,
and the two quintics using \(B\) alone have gcd of degree one
at the only surviving place. At least one of them therefore has
a simple root there. All algebraic solutions embed over the same
chosen \(101\)-adic embedding of \(\mathbb Q(r)\). Uniqueness of
the simple lifts proves the assertion, and also shows that any
solution belongs to \(\mathbb Q(r)\). No candidate is asserted
to satisfy the remaining order conditions.

## 2. Stage eleven must be a fifth nonzero clean clock

In normalized coordinates put
\(O(y)=(r-y)R F(t)+(y-1)F(tr)\) and \(Z(y)=(r-1)R F(ty)\).
On every nonterminal clean stage \(O(c)\omega=Z(c)\). In (3)
the affine \(O\) has a unit slope, its root is \(6\), and
\(Z(6)\ne0\bmod101\). Hence the original affine marker is
nonconstant and coprime to \(F\); in particular no nonterminal
clean stage can be at its pole.

On the ninth stage the values of the three inputs are
\(v=(v_A,0,v_C)\). On the tenth they are
\(v'=(P_A(x),P_B(x),P_C(x)+\omega_{10})\).
Since \(P_B(x)\ne0\) by (3), the two triples are independent.
With \(k=v\times v'\), form the *actual column*
\(u=\sum_i k_i z_i\); write
\(P_u=\sum k_iP_i,\ J_u=\sum k_iJ_i,\ L_u=\sum k_iL_i\).
It vanishes on the entire original first ten. Its clean value
is \(P_u+k_C\omega\), and its clean primitive is \(J_u-\omega L_u\).
On dirty stages the latter has the extra compensated term \(dS(c)\).
The eight independent earlier fourth-grade columns, together
with two of the three new columns, span the first ten coordinates.

If 11 has an old status and clock, equal head values yield identical
incoming rows: the grade-five columns just found span the first ten
and their primitives are determined by \(c,d,\omega\). A different
head requires \(O(c)=0\). Comparing the zero primitive of \(u\)
there to the old matching row would require \(L_u(c)=0\); the
dirty terms agree. But \(L_u(6)=15\bmod101\). This excludes all
old profiles, including an old dirty representative at the pole.
There is no unused dirty clock. Thus 11 is clean at a new clock \(y\).

The polynomial \(O J_u-Z L_u\) vanishes at \(0,1,r,s,x\). After
dividing their monic hull, its quotient is a quadratic, reducing to
\(83+84y+66y^2\bmod101\). Its roots there are \(68,96\), both simple.
The resultant of this reduced quadratic with the actual clean
input numerator \(O P_u+k_C Z\) is \(12\bmod101\). Thus the
original \(u_{11}\ne0\) at every solution. The grade-five columns
now span all of the first eleven coordinates.

## 3. The first eleven stages determine every seventh-grade pure

Let \(y=c_{11}\) and \(N(v)=\prod_{j\in\{0,1,r,s,x,y\}}(v-j)\).
The true grade-six column \(N(c)+dS(c)\) can be made zero on the
first eleven physical sites: it is already zero on each clean,
and a polynomial \(S\) of degree at most four restores the five
dirty values by interpolation at their distinct clocks, with
nonzero amplitudes. Its genuine grade-seven primitive discrepancy
\[
        (JN)(c)-A\big[N(c)+dS(c)\big]\quad\text{belongs to }F_7
\]
and has the same readings as \((JN)(c)\) there. On the five
nonzero clean rows, use the five actual pure columns obtained from
\(\omega,C\omega,C^2\omega,(JF)(tc)\) and this discrepancy.
The first four are pure by the [late rank ledger](../erk12-nineteen-aligned-five-seven-full-spread-late-surplus/README.md);
clock normalization replaces \((JF)(tv)\) by the nonzero scalar
multiple \(\int_0^v F(tz)\,dz\) in the replay. The five-by-five
determinants are \(55,81\bmod101\) at the two possible eleventh
residues, respectively. The quadratic has unit leader, so both
checks apply to the algebraic lifts. The five original dirty
indicators are zero at these cleans and independent on the
five dirties. This gives ten independent reads, equal to the
[entire actual rank of \(F_7\)](../erk12-nineteen-late-surplus-three-adjoint-forced-seventh/README.md).
In particular a seventh-grade pure vanishing through 11 is zero
everywhere. A member of \(F_7\) vanishing on those five clean
observers belongs to \(U\).

The grade-seven pure \(d\omega\) therefore belongs to \(U\).
On each of its dirty blocks \(d\) and \(d\omega\) are constant
and \(d\ne0\); hence all dirty peers on that block have the same
head. All nonterminal clean peers likewise have the same head
because their marker has no common root with \(F\).
The true pure commutator
\[
                 A(Cu)+A^2u-CAu=0                                  \tag{4}
\]
vanishes identically: its scalar model is zero by
\(J(XP_u)+J^2P_u=XJP_u\); strictness and \(u=0\) through 10
give zero through 11, so the preceding rank statement applies.

If 12 repeated a previously seen status and clock, its head would
now be identical even on a dirty pole. Its incoming row would
agree with the old one on the grade-five columns spanning all
eleven predecessor coordinates, which is impossible. Thus 12 is
a new nonzero clean clock \(z\ne y\). In (4) subtract \(yAu\)
from both sides. The inputs \((C-yI)u\) and \(Au\) vanish through
11, so strictness at stage 12 gives \((z-y)(Au)_{12}=0\).
Consequently \((Au)_{12}=0\), which forces \(z\) to be the other
root of the same quadratic in §2. As \(u_{11}\ne0\) and \(u=0\)
through 10, it also forces the original \(A_{12,11}=0\).
No later donor, unrestricted impossibility, or native Lean
formalization is assumed.
