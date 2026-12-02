# A truthful final row of a seven-stage order-six ERK must be at the unit clock

Over any ordered field, let a seven-stage strictly explicit
Runge–Kutta method have ordinary order at least six.
If its last row is a genuine order-five receiving row, then
its clock equals one. Here **true order-five receiving row**
means that for every original rooted tree of size at most
five, its incoming elementary integral is the exact
continuous one at that row's clock. Equivalently its stage
Butcher weight vector is nominal for every tree of size at
most six. Negative weights, repeated clocks and exterior
clocks are allowed. In particular there is no such final
receiving row at the half-step.

This is a shorter-bank obstruction relevant to a possible
19-stage extension of the
[real 20-stage construction](../erk12-f9-offmesh-interleaved-repeat-twelve).
It is not an unrestricted ERK12 stage obstruction.

## 1. Three actual reads on the first six stages

Denote the last clock by \(s\), its incoming row on the
first six by \(\alpha\), and the last output mass by \(b_7\).
The original first-six bank is called \(A_0\), with clocks
\(c\), diagonal \(C\), and output truncation \(b'\).
The established seven-stage lower bound for ordinary order six
gives \(b_7\ne0\): otherwise the strictly final stage
could be removed. If \(s=0\), the last truthful stage has
exactly the same actual rooted profiles through size six as
the original origin stage. Strictness permits its deletion
and moving \(b_7\) to that origin. This would again give a
six-stage ordinary-order-six tableau. Thus \(s\ne0\).
Assume \(s\ne1\) for the rest of the proof.

For a tree \(\theta\) let \(g_\theta(X)\) be its nominal
derivative monomial, of degree \(|\theta|-1\). Let \(F_j\)
denote the span, on the first six actual coordinates, of
\(\Phi_\theta(A_0)-g_\theta(c)\) for \(|\theta|\le j\).
The exact true receiving-row premise gives
\(\alpha\Phi_\theta(A_0)=I_s g_\theta\) for \(|\theta|\le5\),
where \(I_s p=\int_0^s p\) denotes rational polynomial
integration in the ordered field. Ordinary six and true
final profiles give
\(b'\Phi_\theta(A_0)=I_1g_\theta-b_7g_\theta(s)\)
through size six.

Use the actual seven-stage \(A,b\) and diagonal \(C_{\rm all}\).
The true row
\[
                         q=b^\mathsf T(1-C_{\rm all})
                                      -b^\mathsf T A
\]
annihilates every original \(\Phi_\theta(A)\) through size
five. In fact the first two reads and the unary-root read
have the usual factorial ratios \(1,n/(n+1),1/(n+1)\)
for \(n=|\theta|\). This uses genuine order-six conditions,
not an assumed simplifying-assumption identity on all
stage vectors. Strictness gives \(q_7=b_7(1-s)\ne0\).
Thus on the six original columns \(\eta=-q'/q_7\) is
an **actual evaluation of \(g_\theta(s)\)** through size five.
The row \(\beta=b'+b_7\eta\) is consequently actual
full-interval integration through size five.

The three covectors \(\alpha,\eta,\beta\) annihilate \(F_5\).
On the three genuine pure powers \(1,c,c^2\) their matrix
has determinant \(s^2(s-1)^2/6\), so they are independent.
It follows that \(\dim F_5\le3\).
If equality held, their common kernel would be exactly
\(F_5\). Select a nonzero polynomial
\(P\in(X-s)P_2\) with \(I_sP=I_1P=0\); such a polynomial
exists by dimension. Then \(P(c)\in F_5\). A clock mark
gives \(C P(c)\in F_6\), and the true \(b'\) read kills it.
Using its size-six pure moments and \(P(s)=0\) this means
\(I_1(XP)=0\). But on \((X-s)P_2\) the three functionals
\(I_s,I_1,I_1(X\cdot)\) have exact determinant
\[
       -s^2(s-1)^2(10s^2-10s+3)/1440\ne0.
\]
The quadratic is \(10(s-1/2)^2+1/2\).
This contradiction sharpens the **actual** rank to
\(\dim F_5\le2\).

The first six rows have at least five distinct numerical
clocks. Otherwise the nodal polynomial of their distinct
clocks has degree at most four; the actual \(\eta\)
evaluation forces it to vanish at \(s\), so \(s\) is among
their clocks. The original first stage has clock zero.
Multiply the nodal by a monic polynomial to degree four,
producing a nonzero \(Q\in X(X-s)P_2\) zero on all first-six
clocks and on \(s\). Genuine full-interval order six and
the actual receiving row give \(I_sQ=I_1Q=I_1(XQ)=0\).
The exact determinant on \(X(X-s)P_2\) is
\[
        -s^3(s-1)^2(5s^2-6s+2)/7200\ne0,
\]
since its quadratic is \(5(s-3/5)^2+1/5\). This is a
contradiction. No distinctness of the original \(s\)
and other stages was silently imposed.

## 2. The genuine dimension-two defect module

Put \(d=A_0c-c^2/2\). It is nonzero: at the first
nonzero clock \(\lambda\), all preceding clocks are
zero and its \(d\) is \(-\lambda^2/2\). Such a clock
exists by the true second moment of \(\alpha\).
Actual \(d,Cd,A_0d\) are defects through size four.
If \(\dim F_4\le1\) then \(Cd=\lambda d\), so \(d\)
is supported at clock \(\lambda\); and \(A_0d=0\),
because a strict matrix is nilpotent. Induct in
chronology before any first new nonzero clock. Every
earlier \(\lambda\)-row has \(d=-\lambda^2/2\):
\(A_0d=0\) forces the sum of its taps on earlier
\(\lambda\)-rows to be zero, whence its \(A_0c=0\).
A hypothetical first different nonzero row would
have the same zero \(A_0c\) but zero \(d\), impossible.
Thus all clocks would be \(0,\lambda\). This cannot
pay the true degree-four scalar polynomial
\(X^2(X-\lambda)^2\) against \(\alpha\); its integral is
\[
        s^3\left((\lambda-3s/4)^2/3+s^2/80\right)\ne0 .
\]
Thus \(F_4=F_5=H\) has dimension two.

Both \(A_0\) and \(C\) preserve \(H\). Unary and leaf-mark
extensions of any true through-four nominal-zero difference
stay genuine and nominal-zero through five. Also the actual
\(d\odot d\) lies in \(H\), by root products at size five.
The covector \(\alpha\) kills \(H\), and all profiles
through five equal their nominal scalar values modulo \(H\).

## 3. A true strict quotient on at most four coordinates

Because \(C\) is diagonal and \(H\) is invariant, polynomial
spectral projections decompose \(H\) by the actual clock groups.
There are at least five distinct clocks among the first six,
so at most one group is a repeated pair. If \(H\) is spanned
by coordinate axes, its two coordinates can be removed:
\(A_0 H\subset H\) makes their outgoing taps to every
retained coordinate zero, and \(\alpha H=0\) removes their
weights. This includes the case of a full-dimensional
defect plane supported on the repeated pair alone.

The only other shape is one singleton axis plus a line
\(\mathbb K(u_i,u_j)\) on the repeated pair \(i<j\), with
both entries nonzero. If \(u_i=u_j\), every actual
through-five profile is equal on the pair, since the only
pair defect is constant there. The two weights sum to zero,
and the sums of the two outgoing taps to all retained rows
are zero by \(A_0 H\subset H\). Removing the pair and the
singleton preserves original order five by the tree recursion.

If \(u_i\ne u_j\), the pair component of \(d\) must vanish:
otherwise \(d\odot d\in H\) would force
\((u_i^2,u_j^2)\) proportional to \((u_i,u_j)\), which is
impossible. Define the quotient projection \(\pi\) by
discarding the singleton, keeping every other singleton,
and keeping the single coordinate
\[
                   \frac{u_i x_j-u_j x_i}{u_i-u_j}
\]
at the later stage \(j\). It sends \(\mathbf1\) to
\(\mathbf1\) and has kernel \(H\). Use the section \(S\)
supported on the retained stages (deleted \(i\) and the
deleted singleton have zero values), with the retained
\(j\) scaled to make \(\pi S=1\). The new four-stage bank is
\(A_1=\pi A_0 S\), with \(\alpha_1=\alpha S\).
It is strictly chronological: a retained original row
only reads earlier stages; the new row at \(j\) is the
linear combination of original rows \(i,j\), both of which
read only stages before the retained \(j\).
Invariance gives \(A_1\pi=\pi A_0\) and
\(\alpha_1\pi=\alpha\).

It remains to preserve the genuine products, not just the
linear reads. On the pair, every incoming factor
\(A_0\Phi_\theta\) with child size at most two is equal at
\(i,j\): these are \(c\) and \(A_0c=c^2/2+d\), with
both \(d\) values zero. In a tree of size at most five
there is at most one child of size at least three, so every
but possibly one incoming factor is constant on the pair.
The normalized pair projection commutes with just these
pointwise products. It trivially commutes at each retained
singleton. Tree induction now gives
\(\Phi_\theta(A_1)=\pi\Phi_\theta(A_0)\) through size five,
so \(\alpha_1\) still pays all actual order-five integrals
at the nonzero \(s\). Scaling both \(A_1,\alpha_1\) by
\(1/s\) would give a strict method of ordinary order five
on four stages. The other quotient cases give at most
four in the same way. This contradicts the established
six-stage floor, finishing the proof.

## Application to the fixed 20-to-19 forward replacement

Suppose an eight-stage strict forward bank could replace
the present nine-stage bank while retaining the literal
forward evaluations and incoming decoder primitives at
\(0,\rho/2,\rho\), the genuine degree-four decoder through
size five, and **zero full primitive of every actual
size-six discrepancy**. The current reverse payments
annihilate \(K_\rho\langle1,(2X/\rho-1)^2\rangle\); every
element of this space has that zero full primitive.

The literal row at \(\rho\) would be ordinary order six
after scaling, because all prior sizes are decoded exactly
and the size-six discrepancies have zero full primitive.
It therefore needs at least seven earlier physical stages,
so its position would be 8. The actual midpoint row, which
is truthful through order five, needs at least six earlier
physical stages and thus would occupy position 7.
Normalize by \(\rho\): the first seven and the original
horizon row exactly form a seven-stage order-six tableau
whose last stage is a truthful order-five receiver at
\(1/2\), which the theorem excludes. This rules out the
stated unchanged-source replacement, not other eight-row
sources with a genuinely nonzero full primitive or
different physical fold architectures.

## Replay

Python 3 and SymPy. The exact arithmetic replay checks
all determinant identities and squares used in the proof,
and the original fixed nine-stage nominal decoder ranks.

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log
