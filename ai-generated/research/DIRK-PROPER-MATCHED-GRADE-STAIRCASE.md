# A grade staircase for proper matched DIRK cuts

**Result.** Work over a field with \(p!\ne0\). Consider anchored
one-site matches between forward and reflected word columns of
grades \(j,k\in\{4,5,6\}\), with \(p\ge j+k+4\), at zero
primitive diagonal and proper clock \(\mu\ne0,1\).
If such a forward column starts at \(r\) and the reflected one
ends there, then:

* no anchored nonzero-model reflected column of grade at most
  \(k\) can end strictly before \(r\);
* no anchored nonzero-model forward column of grade at most
  \(j\) can start strictly after \(r\).

Thus for distinct proper matched sites in increasing physical
order the forward grades strictly increase and the reflected
grades strictly decrease. There are at most two such sites.
This concerns actual supported columns, with no assertion that
a scalar contact can be realized by a tableau.

## Both finite pairing annihilators have dimension two

Use the [fixed-shift and generalized Jacobi lemmas](DIRK-MATCHED-FINITE-BANK.md). Let \(Q(x),H(y)\) be the matched
models and \(d=\deg Q\). The top paid shift gives at least four
occupied exponents in each model. The descendant space
\[
 {\mathcal V}_2(Q)=\operatorname{span}
          \{Q,xQ,JQ,x^2Q,J(xQ),J^2Q\}\subset x\mathcal P_{d+1}
\]
has dimension five or six: three second-shift models are
independent by primitive denominator interpolation and \(Q,xQ\)
have smaller distinct least degrees.

Pair against \(y\mathcal P_k\), of dimension \(k+1\).
The available opposite advances \((y-(1-\mu))H,JH\)
are independent and supported strictly before the forward
column, so the restricted moment rank is at most \(k-1\).
The ambient Gram kernel has dimension
\(\delta=\max(0,d+1-k)\).

* If \(\delta=0\), the rank is at least five.
* If \(\delta>0\) and the descendant dimension is six, the
  rank is at least \(6-\delta\).
* If \(\delta>0\) and the descendant dimension is five, it
  cannot contain the whole ambient kernel. That would include
  the top Jacobi mode \(xD_{d+1}\), where \(D_{d+1}\) is
  orthogonal for \(x(1-x)\,dx\); it is in the ambient kernel
  since \(k\le d\). The conditional Jacobi lemma would then
  contradict the proper clock. Thus the rank is at least
  \(5-(\delta-1)=6-\delta\).

Together the lower bound is \(5-\max(0,d-k)\), which is at least
\(k-1\) for \(d,k\le6\). Hence the rank is exactly \(k-1\)
whenever a match exists: the annihilator is precisely
\(\operatorname{span}\{(y-(1-\mu))H,JH\}\).
The mirrored annihilator against \(x\mathcal P_j\) is precisely
\(\operatorname{span}\{(x-\mu)Q,JQ\}\).

This also checks the small cases rather than assuming they exist.
When \((j,k)=(4,4),(4,5)\), or \((5,5)\), the lower bound is five
while the upper bound is at most four (since \(d\le j\le k<6\));
all three cases and their mirrors are impossible. In particular
\((4,4)\) is vacuous. The rank argument need not assert existence
of any of the remaining grade pairs. All denominators in the
Gram and Jacobi tests are paid by \(p!\), since the two-step and
one-step grades sum to \(j+k+3\le p-1\); in the coefficient
continuation \(d\le6\) gives \((d+5)!\ne0\).

## An actual support adds one incompatible test

If an anchored reflected column of grade at most \(k\) ends
strictly before \(r\) and has nonzero model \(P\), then its
own one-step clock and primitive advances are also supported
strictly before \(r\). Their three models \(P,yP,JP\) must belong
to the exact two-dimensional annihilator. If \(P\) is not a
monomial they are independent (compare the two least degrees
and then the coefficient ratios of \(yP,JP\)). If \(P\) is a
monomial their span consists of two consecutive monomial
directions; it cannot contain \(JH\), which has at least four
occupied exponents. Both alternatives contradict the annihilator.
The forward assertion is the mirror.

Now let \(r<r'\) be two distinct matched sites, of grades
\((j,k)\) and \((j',k')\). The later forward profile would be
prohibited by the earlier match if \(j'\le j\). The earlier
reflected profile would be prohibited by the later match if
\(k\le k'\). Hence \(j<j'\) and \(k>k'\). A length-three
staircase in these grades would have to be
\((4,6),(5,5),(6,4)\), which is impossible because its middle
match is impossible. This is an actual support constraint
even in grades admitting single-contact scalar witnesses.

## A terminal crop at a proper (5,6) contact

Use the two-sided actual support confinement just proved. Suppose a proper anchored \((5,6)\)
match at word order at least fifteen sits at physical index \(r\)
in a tableau of width \(s\), with the grade-six column reflected.
Assume a literal reflected origin: \(c_s=1,\ b_s\ne0,\ A e_s=0\).
Then
\[
                             s-r\ge 11 .
\]
The argument works over a characteristic-zero field or with the
paid factorial invertible.

The reflected contact model \(H\) has degree exactly six. If its
degree were at most five, the same budget-three scalar packet
would be the forbidden proper \((5,5)\) bank. Crop the reflected
orientation to the physical sites \(r+1{:}s\). This is a leading
block for its triangular primitive \(T\) and diagonal clock \(X\).
Every lost grade-six column was supported through \(r\); subtract
its corner value times a multiple of the matched \(N\) to obtain
a column ending strictly before \(r\). The latter is anchored
because of the literal origin and has zero model by confinement.
Thus the only lost scalar model line is the degree-six line
\(\mathbb F H\). In particular the first five positive
opposite clock powers are linearly independent modulo the cropped
\(F_6\). Indeed a relation gives a supported earlier \(E_6\) column
with model of degree at most five after subtracting a pure lift.

## The local five-input import

Here is the precise local formulation used in the rank step.
In a triangular prefix, suppose a genuine error flag \(G_i\)
satisfies \(TG_i,XG_i\subseteq G_{i+1}\) and the primitive
discrepancies
\[
                 T X^a v-X^{a+1}v/(a+1)\in G_{a+1}
\]
through \(a=5\). Suppose \(Xv,\ldots,X^5v\) are independent
modulo \(G_6\). Then \(\dim G_6\ge5\). No quadrature moment
functional on the cropped prefix is required.

Indeed a plateau \(G_i=G_{i+1}\) for \(2\le i\le5\) would be
invariant under both \(X,T\). Remove its earliest interpolation
rows, retaining a diagonal clock and triangular primitive in
the causal quotient. The first nonzero clock-marked entry still survives,
since it survives modulo \(G_6\). At its leading site the now
exact second and third primitive identities force the same
diagonal to be both half and one third of the nonzero clock.
Thus all these gains are strict. If the sixth rank were at most
four, the ranks \(G_2,\ldots,G_6\) would be \(0,1,2,3,4\).

Apply the published proof in DIRK-EARLY-GAINS.md, §§ **What a
single gain would imply**, **The errors remember the earlier
ranks**, and **When the errors are proportional**, with
\(h=m=5\). More explicitly, interpolate onto \(G_5\) on its
earliest independent rows with \(I\); subtract and restrict
by \(\pi\); reinsert zeros by \(E\). The compressed \(X'=\pi X E\)
is diagonal, \(B'=\pi T E\) triangular, and \(p_a=\pi X^a v\).
The five inputs are independent by hypothesis (they survive
modulo \(G_6\), hence modulo \(G_5\)); \(p_6\) is only the paid
clock/primitive output. The clock anchor
\(p_1\in\operatorname{im}X'+\pi G_6\) follows from
\(\pi X I v\in\pi G_6\). The two residuals share the single
line \(\pi G_6\), with common interpolation source through
input four and both source functionals killing \(G_4\)
because \(XG_4,TG_4\subset G_5\). Thus the proportionality
and three-column minor (3) in the published proof apply with
\(f_5-f_4=1,\ f_5-f_3=2\): the corresponding interpolant
functionals descend to \(G_5/G_3\). The subsequent
proportional-error contradiction uses these recurrences,
independence, and the initial clock anchor only. The global
scalar moments in the published proof are used to *earn*
input independence; they need not exist on this crop.
The localized test in DIRK14-TEN-CLOCK-BB.md §2 uses this
same extraction in its grade-three/four support argument.

Apply this to the actual restricted \(G_i=F_i^-|_{r+1{:}s}\).
Restriction to a leading block commutes with both advances.
Thus there are at least five pure directions and five independent
positive scalar directions in this crop. The literal origin
supplies one more independent constant direction (positive
powers and pures vanish there, but \(b_s\ne0\)). Its physical
length is therefore at least eleven.

If globally \(\dim F_6^-=5\), the restriction is injective on
pures. In that case \(N\) spans all of \(E_6^-\) supported through
\(r\), since any other column can be made earlier by subtracting
its multiple of \(N\), hence pure, and such a supported pure
is killed by the crop.
