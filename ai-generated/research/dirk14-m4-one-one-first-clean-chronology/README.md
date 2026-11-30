# Original real DIRK14 M4 invisible one-one: all head representatives precede the first proper clean

**Result and scope.** Continue real ordinary order-14 width 19,
original full-\(E_{11}\) \(M_4\), invisible \((k,z)=(1,1)\).
Combining the
[original literal tail](../dirk14-m4-one-one-invisible-tail/README.md)
with the
[second-clean chronology](../dirk14-m4-one-one-invisible-late-head-exclusion/README.md),
there are nine literal head classes with distinct head clocks,
eight positive ordinary Lobatto clean classes, one mask class,
and a single physical duplicate. We now exclude every head
representative between the first and second proper forward
cleans. Thus all nine **first representatives** are before the
first proper forward clean. This is not a whole-cell no-go;
the case with all heads before the first clean still remains.
The actual stage-18 duplicate can still copy a head class.

The argument uses the real simple poles of a fixed positive-residue
rational function and two original order-14 adjoint pairings.
It does not use the finite positive-resonance arithmetic of the
Euler packet.

## 1. Two exact physical identities

Suppose a head representative is between the first proper
forward clean \(a\) and the second \(b_2\). Choose \(\xi\)
to be the latest such forward head. The
[zero-block and Euler-shadow proof](../dirk14-m4-one-one-euler-shadow/README.md)
gives an actual grade-six stage vector \(\Phi\) supported on this
selected head class and the cleans, with scalar model
\(F=x(x-a)Q\), \(\deg Q\le4\), \(F\ne0\). From the true
zero diagonal and commutator at that head it proves
\[
 U=JF=\alpha G+\lambda(x-\xi)U',\quad
   G=xD,\quad \alpha\lambda\ne0,\qquad
 A\Phi=\alpha e_s+\lambda(C-\xi)\Phi.
\]
The raw second advance, using \(K_A\Phi=0\), is
\[
 (1+\lambda)A[(C-\xi)\Phi]
      =\alpha(1-\xi)e_s+\lambda(C-\xi)^2\Phi .
\]
At the literal \(b_2\)-row the terminal coordinate is zero and
\((b_2-\xi)^2\Phi_{b_2}\ne0\), so \(\lambda\ne-1\).
This uses the actual signed-copy chronology: every repeated raw
head value through grade ten is class-constant, but the raw
stage-18 ordinary weight has not been dropped.

The same proof derives the genuine grade-nine contact by
applying \(K_A=CA-AC-A^2\) to \((C-\xi)\Phi\).
Its clean-only sample line is \(\chi(r-a)H_8(r)\),
\(\chi\ne0\) by the actual pivot square at \(b_2\).
Pairing against the true \(q,cq\in M_4=\operatorname{Ann}E_9\)
gives
\[
 (x-\xi)Q(x) B_2(x)\equiv L_7(x)\pmod{K_a(x)},\quad
 \deg B_2\le2,\quad K_a=\frac{D}{429(x-a)}.                           \tag{1}
\]
Here \(D=L'_7/56\), \(L_7\) is shifted Legendre, and \(K_a\)
is the monic hull of the five other proper clean knots.
These reads pay grade nine only, and no \(c^2q\) read is assumed.
All five actual denominators \(Q(r)\) and \(r-\xi\) are nonzero
by the already paid shadow ratios. The argument applies to
constant \(L\), affine inactive \(L\), and a true active pole,
including when that pole is the selected head.

## 2. A real-rooted quintic pencil with a small complementary factor

At \(0,a\), \(U=U'=0\) (both primitive and anchored input
vanish), so
\[
 U=x^2(x-a)^2 T,\qquad \deg T\le3 .
\]
At an actual root \(r\) of \(K_a\), \(G(r)=0\), and the Euler
equation with \(U'=r(r-a)Q\) gives
\[
                 (r-\xi)Q(r)=\frac{r(r-a)}{\lambda}T(r).
\]
The standard identity \(L_7=-x(1-x)D'-(1-2x)D\) yields
\(L_7(r)=-r(1-r)D'(r)\),
and \(D'(r)=429(r-a)K_a'(r)\).
Substitute in (1) and set \(B=-B_2/(429\lambda)\). Then
\[
 T(r)B(r)=(1-r)K'_a(r)\ne0
                \quad\text{at all five roots }r\text{ of }K_a.
\]
Since the product has degree at most five and the difference
vanishes at the five distinct roots, there is a real \(\omega\)
with the exact polynomial identity
\[
              T B=(1-x)K'_a+\omega K_a,\qquad \deg B\le2 .          \tag{2}
\]

List the five \(K_a\)-roots in numerical order
\(0<r_1<\cdots<r_5<1\). On the open interval between any two
consecutive such roots, the quotient of the right side of (2)
by \(K_a\) is
\[
         \omega-5+\sum_{i=1}^5\frac{1-r_i}{x-r_i}.
\]
Each \(1-r_i>0\). Thus the derivative is strictly negative
at every real point of the interval, and the two endpoint
limits are \(+\infty\) and \(-\infty\). Consequently there is
exactly one root in each of the four open gaps, and each
is simple both for the quotient and for the polynomial.
Because \(\deg T\le3\), at least one of these four simple roots,
say \(\sigma\), is a simple root of \(B\). In particular
\(\sigma\in(0,1)\) and \(B'(\sigma)\ne0\).

## 3. The paid Jacobi slope forces the excluded value on the original tableau

At each root \(r\) of \(K_a\), equation (2) and the Euler relation
give logarithmic derivative identities:
\[
 \frac{(TB)'(r)}{(TB)(r)}
     =\frac{K_a''(r)}{K_a'(r)}+\frac{\omega-1}{1-r},\qquad
 \frac{T'(r)}{T(r)}
     =\frac{1}{\lambda(r-\xi)}-\frac2r-\frac{2}{r-a}.
\]
These divide only by guarded values \(T(r)B(r)\ne0\),
\(r-\xi\ne0\), and the distinct fixed root differences.
The exact degree-six shifted Jacobi ODE is
\[
 x(1-x)D''+(2-4x)D'+54D=0.
\]
At \(r\), \(\frac{K_a''}{K_a'}=\frac{D''}{D'}-\frac{2}{r-a}\)
by its single omitted factor. Hence
\(\frac{K_a''}{K_a'}+\frac2r+\frac2{r-a}=\frac2{1-r}\).
Subtract the two log derivative equations to get
\[
             \frac{B'(r)}{B(r)}
                =\frac{\omega+1}{1-r}
                         -\frac{1}{\lambda(r-\xi)}.
\]
Clearing the denominators gives a polynomial of degree at most
three vanishing at five distinct real knots, so identically
\[
 \lambda(1-x)(x-\xi)B'(x)
  =\bigl(\lambda(\omega+1)(x-\xi)-(1-x)\bigr)B(x).                   \tag{3}
\]
At the simple interior root \(\sigma\) of \(B\), (3) forces
\(\sigma=\xi\). Differentiate (3) and evaluate at that root:
\[
                    \lambda(1-\xi)B'(\xi)=-(1-\xi)B'(\xi).
\]
All factors but \(1+\lambda\) are nonzero, so \(\lambda=-1\),
contrary to the original literal \(b_2\)-row. No remaining
late-head placement exists.

Thus the original raw rows 1–11 are the clean origin, the mask
and the nine head first representatives; rows 12–17 are the six
distinct proper clean representatives; 18 is the actual later
physical duplicate and 19 the literal terminal. This counts
distinct classes with actual chronology, not numerical order
of head clocks; head/clean numerical coincidences remain allowed.
The inference is scoped to the original invisible M4 one-one cell.

## Verification

~~~sh
python3 -B verify_inputs.py
python3 -B replay.py
lean -j1 FirstCleanChronology.lean
sha256sum -c SHA256SUMS
~~~

The fixed derivative and Legendre/Jacobi coefficients are checked
over the integers, and six disjoint proper-root brackets are
verified with fractions. The stock Lean module checks the Jacobi
coefficient calculation and the cleared slope algebra. The
continuity, strict monotonicity, finite real-root counting, and
the actual rooted elementary weight bindings are mathematical.
