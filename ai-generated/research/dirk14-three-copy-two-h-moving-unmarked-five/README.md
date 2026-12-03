# Moving five-row ingress with an unmarked independent higher action

This is a positive **local five-row reverse fixture** in the
restored degree-five three-copy geometry. Its first three
proper clocks are distinct. The quadratic defect \(G=D_2\)
is supported at the clock \(1\), and
\[
                 H=AG-G/2
\]
is supported on two distinct proper exterior clocks \(r,z\).
Unlike a fixture which introduces the fourth dual direction at
a return, here the fifth physical row is a new exterior with
\(G=H=0\) and \(U=A(YH)\ne0\). The common dilation parameter
\(r\) remains freely movable under explicit clock guards.
No pair return, complete scalar rule, forward restoration,
ordinary order, or upper bound is claimed.

In the [original width-twelve reverse rank theorem](../dirk14-three-copy-arbitrary-multiplicity-rank/README.md),
the targeted two-label \(H\) chart has
\(W_{11}=\mathbb RG\), \(W_{10}=\mathbb RG+\mathbb RH\) and
\(W_9=\mathbb RG+HP_1\) by padding and the true dimensions.
Here \(G\) has sole numerical support \(1\), \(H\) has two
nonzero numerical support **groups** disjoint from \(1\),
and \(W_9\) is clock invariant. The action on \(G\) is in
\(W_{10}\), and \(AH\in W_9\). Thus \(A(YH)\in W_9\)
would make \(W_9\) invariant under the actual action as well,
giving the forbidden rank stall on its forward annihilator.
The appropriate \(W_8\) is
\(\mathbb RG+HP_1+\mathbb R U\). We check these resulting
local physical prescriptions, not their global sufficiency.

## Construction and the true fifth contact

Write \(Jf(u)=\int_0^u f(Y)\,dY\). We use all five local
weights \(1\), so the raw reverse operator \(A\) is literally
the displayed construction of rows with no weight divisions.
The first two rows at \(0,1\) are the zero row and the
trapezoid \((1/2,1/2)\). For different proper \(r,z\) not
equal to \(1\):
- At \(r\), use the integrated cardinals on \(0,1,r\)
  through degree two. Its actual normalized \(H\) is
  \(h_r=r^3/[36(r-1)]\) and its cubic defect coefficient
  is \(\ell_3=3(r-1)(r-2)\).
- At \(z\), use the cardinal solve on \(0,1,r,z\) with
  scalar targets \(z,z^2/2,z^3/3,z^4/4+\ell_3 h_z\).
  The original \(AG=G/2+H\) comparison gives
\[
              h_z=\frac{z^3(2r-z)}{36(1-r)(r-2z)} .
\]
  Indeed, the cardinal at \(1\) has leading coefficient
  \(1/[(1-r)(1-z)]\), and its primitive at \(z\) is
  \(z^3(2r-z)/[12(1-r)(1-z)]\). The original pivot
  \(6-\ell_3/[(1-r)(1-z)]=3(r-2z)/(1-z)\) is
  nonzero when an actual live \(z\) of this type exists:
  at \(z=r/2\) its primitive is nonzero.
- At a fresh fifth clock \(v\) with \(G_v=H_v=0\),
  use the pure integrated cardinal row on \(0,1,r,z,v\)
  through degree four. Original \(AG=0\) requires the
  \(1\) tap to vanish, equivalently
\[
            C(v)=3v^2-5(r+z)v+10rz=0 .
\]
  Under \(C(v)=0\), the remaining physical \(r,z\) taps
  in this row are
\[
      -\frac{v^3(v-2z)}{12r(r-z)(r-v)},\qquad
       \frac{v^3(v-2r)}{12z(r-z)(z-v)} .
\]
  Hence the independent **actual \(AH=0\)** condition
  is the vanishing of
\[
 M(v)=r^2(r-2z)(z-v)(v-2z)+z^2(2r-z)(r-v)(v-2r).
\]
  Every divided difference is a genuinely distinct
  site difference or the live earlier \(AG\) pivot.
  The exact resultant of \(C,M\) in \(v\) is
\[
                4r^2z^2(r-z)^2(5r^2-14rz+5z^2)^2.
\]
  Because \(r,z\) are different nonzero clocks, the
  only possibility is \(5r^2-14rz+5z^2=0\). Conversely
  the discriminant of \(C\) is five times this factor,
  and \(M\bmod C\) is also a multiple of it. The double
  receiver \(v=5(r+z)/6\) therefore pays both true taps.

Set \(z=tr\), where either real root of \(5t^2-14t+5=0\)
is allowed. Isolating brackets are \((21/50,43/100)\)
and \((237/100,239/100)\). With \(v=5(1+t)r/6\), the
entire declared family requires
\[
       r\ne0,\qquad r\ne1,\qquad tr\ne1,\qquad
                          5(1+t)r/6\ne1 .
\]
The remaining clock differences are nonzero field constants
times \(r\). The factors \(2-t\), \(1-2t\), and
\(31t-20\) are nonzero at both quadratic embeddings.
In particular \(h_r,h_z\) are live; for example
\(r=3/2\) is admissible for both real embeddings.

## Actual higher action and scope

The replay constructs all five lower triangular rows and
measures
\[
     G=(0,1/6,0,0,0),\quad H=(0,0,h_r,h_z,0),\quad
     U_v=-\frac{r^5(31t-20)}{972(r-1)}\ne0 .
\]
At \(v\) the true \(AH\) taps from \(r,z\) cancel, but
their \(Y\)-pad in \(U\) does not. Consequently
\([G,H,YH,U]\) is independent on the four proper physical
positions; its minor is \((1/6)h_r h_z (z-r)U_v\).
The original \(D_0,\ldots,D_5\), \(AG=G/2+H\),
\(A(YG)=G/2+H\), \(AH=H m_0(Y)\), and \(A(YH)=U\)
uses are checked from the actual rows. Here \(m_0\) is
affine and the original fifth scalar defect is
\[
                 D_5=2G+H\ell_5(Y)+\eta U,\qquad
                 \eta=4r(r-1)(2t-1)\ne0.
\]
The polynomial \(\ell_5\) can be taken affine because
\(H\) has exactly two numerical supports. The coefficient
of \(U\) comes from the original pure-fifth residual
at \(v\), not from a later fit. All data and comparisons
hold for the full real parameter domain above.

## Exact replay

The symbolic replay is self-contained and uses exact
rational functions with \(t^2=14t/5-1\). Its written rank
context is public `5dceba63`.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
