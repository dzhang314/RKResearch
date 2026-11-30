# Two actual nine-old banks with both early restoration directions

This is a different old architecture for a real width-20 DIRK14
search: **nine old, eleven remaining late**, with only three old
copies and the third clean physical row chronologically last in
the old bank. It is not a complete tableau. Two algebraic real old
banks, their literal integrated evaluation copies, their true
rooted residuals through size eight, and their old-only necessary
Jacobi scale conditions are certified. No late scalar masses or
late marked actions are asserted.

## Why the ninth old clean row must actually move

Use physical clock \(c\) and \(J_c=\int_0^c\). An eight-old bank
with three literal copy rows integrating \(P_5\) and killing its
rank-three \(F_6\) has a nonzero relation between the six scalar
columns and the three nuisance directions. Its scalar polynomial
\(p\in P_5\) is nonzero because the nuisance directions are
independent, and \(p\) vanishes at the three copy clocks.
Applying the **actual copy rows** to that relation gives \(J_c p=0\)
at the same clocks. Thus \(J_c p\) is a nonzero multiple of \(B^2\),
where \(B\) is the cubic copy hull. In particular
\((B^2)'(c)\in F_6\) on the old eight.

If an appended dirty ninth preserves the actual \(F_6,F_7\) ranks,
projection onto the original eight is injective on each.
Requiring \((B^2)'(c)\in F_7\) on the nine then extends the
original \(F_6\) column relation, since the extension in \(F_7\)
is unique and \(F_6\subset F_7\). This kills the proposed
nine-column decoder. The changed chronology below escapes
the premise that all three copies already occur in the old eight.

## Two true dirty extensions, then the last clean row

Start with the literal six-stage Boole bank in **core.py**.
Its clocks are \(0,1/4,1/2,3/4,1,1\), using the second \(1\)
as a clean integrated copy. Its actual second scalar defect
is \(h=A c^2-c^3/3\). All six actual scalar and marked output
laws are checked directly over \(\mathbb Q\).

At the seventh row let the proposed clock be \(t\) and height
\(a\). Use the six independent old-six input columns
\(P_4+\langle h\rangle\). On them \((c-1)h\) is a known
polynomial \(-P\in P_4\), including both physical copies of \(1\).
The new self surplus is \(a(t-1)+P(t)\); the actual \(ch-h\)
read chooses the self tap, and the other six columns choose the
remaining earlier taps. The new live height differs from the
cubic interpolation through the first four dirty heights at \(t\).
Thus the scalar degree-five output and third marked output
calibrate uniquely in \(hP_3+\langle h^2\rangle\) on the five
dirty settings. The laws used through size seven are
\[
 A c^j=J_c c^j+h T_j+1_{j=5}e_T h^2,\qquad
 A(c^j h)=h R_j+1_{j=2}e_R h^2 ,
\]
for scalar indices \(0,\ldots,5\) and marked indices \(0,1,2\).
Here \(T_0=T_1=0,T_2=1\) and the polynomial degree limits
are \(j-2\) for \(T_j\) with \(j\ge2\) and \(j+1\) for \(R_j\).

For the eighth row at \((z,b)\), the two feature relations
on the old seven rows have marked polynomials \(Q_1=c-1\),
\(Q_2=c^2-1\). Their scalar polynomials \(P_1,P_2\) are
obtained by matching \(-hQ_i\) on the first five distinct
scalar clocks, then adding the unique multiple of their
degree-five hull giving the required value at \(t\).
Let \(k_i=P_i(z)+b Q_i(z)\), and \(L_i\) be the literal
target of \(A(P_i+hQ_i)\) from the above laws at \((z,b)\).
The only old-eight relation is proportional to
\(k_2(P_1+hQ_1)-k_1(P_2+hQ_2)\). The branches guard
\(k_1\ne0\), and the true causal equation is
\(k_1 L_2-k_2 L_1=0\). The square feature matrix
\(P_5+hP_1\) gives the eight physical taps. The remaining
third mark follows from this relation and the causal equation.

Keep the ninth row clean at \(r\). The feature matrix
\(P_5+hP_2\) is square with pivot
\(k_2P_1(r)-k_1P_2(r)\ne0\). Its actual row integrates \(P_5\)
and kills \(hP_2\). The first six coordinates of the feature
inverse are the old decoder \(D\). On all three true copies
\(0,1,r\), evaluation of \(D\) equals the physical coordinate
for every input and the actual row equals \(J_cD\), with no
top-coordinate defect.

## The two actual early restoration inputs

Write \(B=c(c-1)(c-r)\). Choose the directions
\[
                  q_0=(B^2)',\qquad q_1=(cB^2)' .
\]
Both vanish at the three true copies. Represent each \(q_j\)
by \(h S_j+e_j h^2\) on the first five dirty clocks, with
\(S_j\) cubic. Require \(q_j(z)=b S_j(z)+e_j b^2\).
These are the two quadratic-in-height equations in addition
to the actual causal eighth equation.

| Seventh clock \(t\) | Last clean \(r\) | Eighth clock bracket | Heights \(a,b\) (approximate) |
|---:|---:|---:|---:|
| \(-2\) | \(-6/5\) | \((.8082,.8083)\) | \(1.0482402231,\ .1520839419\) |
| \(-1\) | \(23/50\) | \((1.0672,1.0673)\) | \(.6117279335,\ .1099185801\) |

**replay.py** gives both literal irreducible quartics, each
with exactly one real root in the selected rational interval.
Eliminate the squared height between the restoration equations
and guard the remaining linear solve. Over the real quartic
field, the squarefree gcd in the seventh height is linear.
Recover both heights exactly. The replay then substitutes the
tuple into the **three original equations** in the exact field.
It never treats a multiple resultant root or small residual
as a solution.

On each branch all 81 scalar and marked identities and the
feature pivots are verified on the nine actual rows. The
replay constructs all 200 old rooted profiles through size
eight, verifying \(F_6=hP_2\) of rank three, \(F_7\) of rank
five, exact old decoding through size six, and three actual
scalar copies through size seven. It checks the literal
evaluation and integration maps row by row.

In a literal late fold
\((Av)_{\rm late}=EJ_cD v_{\rm old}+N(v_{\rm late}-EDv_{\rm old})\),
the early residuals through size seven are evaluations of
polynomials: the children through size six have exact
decoded values, so the actual late profile is scalar.
The polynomial span \(Z_7\) is
\[
  \{q\in P_6 : q(c_{\rm old})\in F_7\}
  =D(F_7)+\langle c^6-D(c^6)\rangle .
\]
For this identity, subtract the decoded scalar polynomial
from any old vector, leaving an element of \(F_6=\ker D\).
Also \(q-D(q)\) on the polynomial side is its leading
multiple of the literal size-seven bush residual, since
\(D\) reproduces \(P_5\). The space has dimension three,
and both \(q_0,q_1\) lie in it exactly. The shallow
size-eight residuals alone already span \(B P_4\) as
polynomials, checked directly. This rank-seven band is not
the previously excluded full \(B P_3\).

## Old-only Jacobi scales, not a late closure

Write \(X=1-c\) and scale the old physical clock
\(c=s c_{\rm base}\) and old matrix by the same \(s>0\).
Here \(B\) is in the reflected \(X\) coordinate and
\(J=\int_0^X\). Five independent late marks supported on
ten proper slots have a nonzero pairing \(p\in X P_5\)
with them against the raw scalar weights by \(6+5>10\).
For order fourteen the proper grade-eight marks annihilate
\(B P_4\) and their true transpose annihilates \(Z_7\).
The latter follows because the unary folded difference
is in \(B P_3\) (degree six and vanishing on the three
literal old copies). The true raw \(D_j\), \(j\le6\),
annihilate \(Z_7\) by the actual weighted primitive
comparison. Subtracting their scalar combination gives
\[
                \int B p P_4=0,\qquad
                \int (Jp) Z_7=0 .
\]
The scalar degree bounds are \(3+6+4=13\) and
\(7+6=13\); all old terms vanish under these polynomial
tests. After integration by parts the test polynomials
are \(V=(BP_4)'+Z_7\). Its derivative part has dimension
five. Intersection with \(Z_7\) is exactly the two paid
restoration directions: the primitive vanishes at the
copies, and its derivative does too. A degree-at-most-seven
primitive of this type belongs to \(B^2P_1\).
Thus \(\dim V=6\).

Since \(Jp\in X^2P_5\), a necessary compatibility is
membership in \(V\) of the monic degree-six Jacobi
polynomial \(J_6\) for weight \(X^2\) on \([0,1]\).
The six functionals testing \(X^2P_5\) have kernel exactly
\(\langle J_6\rangle\) on \(P_6\), so the rank on \(V\)
drops from six to five exactly with this membership.
For any normalized \(\zeta\in Z_7\) outside the two
restoration directions put
\(\lambda_1=J_c\zeta(1),\lambda_r=J_c\zeta(r)\).
The two primitive feet identify the quotient by
\((BP_4)'\): these are primitive values at the two
nonorigin physical old copy clocks, measured from the
physical zero clock. The exact scale equation is
\[
 \lambda_r\int_0^1 J_6(1-su)\,du
   -\lambda_1\int_0^r J_6(1-su)\,du=0 .
\]
It is a degree-at-most-six polynomial over the old
quartic field. **scale.py** checks its coefficients,
proves four exterior and six interior positive simple
root brackets, and guards \(s\ne1\), \(sr\ne1\).
The strict first primitive foot also gives
\(J_6\notin(BP_4)'\), so the ordinary pairing has exactly
the same one-dimensional kernel as all augmented tests.

For example, on ten distinct proper late clocks with hull
\(L_{10}\), set \(K_i=1/[B(X_i)L'_{10}(X_i)]\).
Independent late \(H P_3+\langle G\rangle\) with
\(H=KQ_1,\deg Q_1\le1,\ G=KQ_4,\deg Q_4\le4\), both
zero at the origin, already has full numerator space \(P_4\).
Once attached to a real signed scalar rule, its paired
scalar relation is precisely the old kernel paid by these
scales. This does **not** verify the higher transpose
outputs on the two complementary input modes or any
late scalar/chronological match.

Replay with Python, SymPy and python-flint:

~~~sh
PYTHONDONTWRITEBYTECODE=1 python replay.py | diff - replay.txt
PYTHONDONTWRITEBYTECODE=1 python scale.py | diff - scale.txt
sha256sum -c SHA256SUMS
~~~
