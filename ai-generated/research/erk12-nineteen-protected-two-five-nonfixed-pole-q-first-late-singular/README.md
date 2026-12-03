# Both q-first early singular fits fail before any later pole peer

**Result.** Retain a real strict nineteen-stage ordinary rooted
ERK12 tableau with original protected flags
\[
 bA=bY,\qquad(bA)_{18}\ne0,\qquad(f_5,f_6)=(5,7),\qquad
 F_6=F_5+CF_5,\qquad(\dim L_4,\dim L_5;r,q)=(4,5;2,5),
\]
and an occupied nonfixed active root of its original nonzero
affine marker \(Q\). Use the **q-first** inlet \(q7,u8\).
If the later peer of the pole is physical 11 or later,
both genuine fifth-power affine fits at the actual clean
9 and clean10 are nonsingular. This result never reads
the later peer's incoming row. It covers both neutral and
nonneutral original weights, does not assume all physical
scalar clocks distinct, and does not exclude the remaining
regular late placements.

The [q-first repeat theorem](../erk12-nineteen-protected-two-five-nonfixed-pole-q-first-third-repeat/README.md)
puts the pole at \(t=c_3\ne0\) and physical clean9
at the fourth dirty clock \(r=c_8/t\).
Use \(z=c_6/t=q/t,\ x=c_{10}/t\).
The visible clean 5 and 7 are at \(2,z\).
The four old nonzero scalar donor clocks \(1,2,z,r\)
are distinct; \(x\notin\{0,1,2,z,r\}\).
There is no nonterminal clean peer at the pole, and
the physical \(d\)-axis has individually zero tap
on the clean rows by \(Ad=v\).
Use true grade equal to rooted size minus one, and
write \(W\) for the original normalized \(w\) value.

Define the original normalized scalar polynomials
\[
 \begin{aligned}
 P&=3z^2-15z+20>0,\quad
   S_5(Y)=-(Y(z-2)^2+z^2-7z+12)/P,\quad
   D(Y)=S_5(Y)+(3+z+r)/5,\\
 K(Y)&=Y(Y-2)(Y-z),\quad E_r(Y)=(Y-1)K(Y),\quad
    E(Y)=(Y-r)E_r(Y),\\
 B_r&=JE_r,\quad B_1=J[YE_r],\quad
    B_*=B_1+(5S_5+3+z)B_r .
 \end{aligned}
\]
Here \(J\) is integration from zero. In particular \(D\)
has nonzero slope. The normalized growing clean equations
in the [old singular proof](../erk12-nineteen-protected-two-five-nonfixed-pole-q-first-eleventh-singular/README.md#2-the-actual-fourth-clean-row-and-the-advancing-pole)
are set up **before** its later pole comparison. They
give, with \(M_y=W_y-5B_r(y)\) and \(C_*,\tau\) as in
that proof,
\[
 \begin{gathered}
 D(y)W_y=-JE(y),\qquad D(y)M_y=-B_*(y)\quad (y=r,x),\\
 C_* M_r=K(r)^2/2,\qquad
 [C_*-(x-r)\tau]M_x=K(x)^2/2,\\
 V=r+r(r-1)(2z+1-3r-5C_*),\qquad
 \tau=V(r-2)(r-z)/M_r.                                      \tag{1}
 \end{gathered}
\]
These are actual fifth-power scalar, \(Aw\), and \(A(C^2v)\)
equalities. In particular the scalar \(E\)-read is zero at
physical 9 and 10: even the extra physical 9 donor to
10 is still on the old \(E\)-hull at \(r\), and the
physical \(d\)-tap separately vanishes. \(M_r\ne0\) by
\(C_*M_r=K(r)^2/2\). Physical10's \(r\)-tap is not
assumed zero. These formulas need no assumption about
the location of the pole after physical10.

At any of the three actual nonzero clean probes other
than 5, the original marker with root \(t\),
calibrated by \(W_p=-4/3\) at \(2t\), gives
\[
       yD_5(ty)+\tfrac32(y-1)W_y D_5(2t)=0,\qquad
       D_5(X)=132X^5-330X^4+300X^3-120X^2+20X-1 .
                                                                    \tag{2}
\]
The original \(p\)-read makes \(D_5(2t)\ne0\), since
\(p\) is off the pole and \(W_p\ne0\). The actual \(z\)
probe has \(W_z=-z^3P/12\).

## 1. The singularity at physical clean9 is impossible

If \(D(r)=0\), the first equation of (1) gives
\(JE(r)=0\). The exact real factorization in the
[signature calculation](../erk12-nineteen-protected-two-five-nonfixed-pole-q-first-eleventh-singular/README.md#1-the-exact-singular-clock-and-the-forward-primitive)
then forces \(z=3,r=4\). Its only uses are these two
original reads and the real nonzero distinct clocks.
Now \(D(x)=-(x-4)/2\ne0\).
Crucially, at the **singular** clean9 use (2) itself,
not division by \(D(r)\):
\[
 W_r=-\frac89\frac{D_5(4t)}{D_5(2t)},\qquad
  M_r=W_r-\frac{112}{3},\qquad C_*=\frac{32}{M_r},
 \quad V=-56-60C_*,\quad \tau=VC_*/16 .
\]
The actual \(z\) probe in (2) is the degree-five
\(T=2D_5(3t)-9D_5(2t)=0\).
Equation (1) at \(x\) now gives, after clearing its
nonzero \(x^2(x-2)(x-3)\),
\[
  [C_*-(x-4)\tau](4x-9)+3(x-2)(x-3)=0 .
\]
The independent marker at the same actual \(x\) is
\[
  4D_5(tx)+x(x-1)(x-4)(2x^2-8x+9)D_5(2t)=0 .
\]
The replay forms the original padded \((2,5)\)
resultant in \(x\), clearing only rational
denominators of \(D_5(2t)\) and \(M_r\) and
nonzero rational constants. The integer resultant
has degree 60 in \(t\), and its exact rational gcd
with \(T\) is 1. An actual finite \(x\) forces
the padded determinant to vanish even at a degree
drop. This proves the first claim for every
physical \(j\ge11\) without any pole-peer contrast.

## 2. The singularity at physical clean10 is impossible

If \(D(x)=0\), it is the unique affine root, and
\(D(r)\ne0\). The first line of (1) forces
\(B_*(x)=0\), and the exact identity
\(B_*(Y)=Y^2(Y-2)(Y-z)\mathcal Q(Y,z)/(12P)\)
gives \(\mathcal Q(x,z)=0\).
Let \(S_2(z,r)\) be the primitive degree-\((8,2)\)
piece of \(\operatorname{Res}_Y(\mathcal Q,\operatorname{num}D)\),
as in the
[regular projection packet](../erk12-nineteen-protected-two-five-nonfixed-pole-q-first-eleventh-latent-singular/README.md).
The replay takes the full primitive characteristic-zero
resultant, removing only a nonzero rational constant.
Thus \(S_2(z,r)=0\).

Use the two original \(z,r\) marker equations (2).
With \(D(r)\ne0\), their two primitive integer
polynomials in \(t\) are the same \(F_1,F_2\)
as in the
[degree-715 projection packet](../erk12-nineteen-protected-two-five-nonfixed-pole-q-first-eleventh-degree715/README.md#1-the-independent-marker-equations).
The actual canceled factors are \(2-z\) and
\(-r(r-2)/(40P)\), all nonzero. The corresponding
exact \(t\)-resultant is, up to a nonzero constant,
\((z-r)^5 M_{20}(z,r)\), hence \(M_{20}=0\).
This statement is only about the two original
early probes, so does not use the extra clean10
regularity assumed in that packet's full result.

The original characteristic-zero padded \(r\)-resultant
of \(S_2,M_{20}\) has degree 210 and exact factors
\[
 z^{15}(z-2)^{20}(z-3)^5(3z-5)^5
             (9z^2-46z+60)^5 G_{155}(z)
\]
up to nonzero constant. Literal nonzero guards
eliminate \(z=0,2\), and the quadratic has discriminant
\(-44\). At \(z=3\) the specialized polynomials have
exact common gcd proportional to \(r-4\), which
would make \(D(r)=0\). At \(z=5/3\) their exact
gcd is proportional to \(r\), which is forbidden.
These actual gcds after specialization cover any
degree drop of the small cases. Thus the original
\(z\) has \(G_{155}(z)=0\).

The actual \(W_x\) must be reconstructed from the
second line of (1), not from a division by \(D(x)\):
\[
 M_r=-B_*(r)/D(r),\qquad
 M_x=\frac{K(x)^2}{2[C_*-(x-r)\tau]},\qquad
 W_x=M_x+5B_r(x).
\]
Both denominators here are nonzero by (1) and
\(K(r),K(x)\ne0\). Then the independent actual
marker at \(x\) in (2) must also vanish.

Run `python -B replay.py` with SymPy and python-flint.
The exact characteristic-zero projection and all
small-factor gcds are computed before residue tests.
At 31, 37, and 41 the degree-155 leader is a unit
and the reductions squarefree. The SHA256 of the comma-joined
ascending signed coefficients of \(G_{155}\), with no newline, is
`04665eb6b9a294ae96afad056ee4cc2409489c5f6f38abf45a4617cf2051682e`.
For every irreducible
factor, use its finite field, not only rational points:

* \(S_2,M_{20}\) retain degrees 2 and 20, so the actual
  \(r\) is integral, and their degree-one gcd gives its
  unique residue.
* The actual \(x\) is the unique root of the original
  \(D(Y)\) with unit coefficient \(-(z-2)^2/P\).
  This reconstructs its integral value without
  reducing an uncontrolled free \(x\). All fixed
  clock guards and original denominators of
  \(M_r,C_*,\tau,M_x,W_x\) are tested units over
  the same place.
* The original two \(t\) quintics retain degree five
  with degree-one gcd. Hence the actual \(t\) is
  integral and its residue uniquely reconstructed.
  The independent third genuine marker has nonzero
  value in each of those fibres.

Integrality at each step uses the elementary
leading-unit valuation argument. The independent
finite tests at 31, 37, and 41 have factor degrees
\((2,4,5,6,66,72)\), \((2,8,21,42,82)\), and
\((1,2,2,2,3,3,8,12,14,108)\), respectively.
There is no need to reduce a later pole coefficient or an
uncontrolled clean amplitude. This closes \(D(x)=0\)
in the whole stated chronology.

Thus the surviving q-first placements at 12–15 require
\(D(r)D(x)\ne0\). This is an exact written and arithmetic
result, not a native Lean or unrestricted stage-bound claim.
