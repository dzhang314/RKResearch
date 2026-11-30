# A second physical forward primitive excludes the five-live ERK12 cubic

**Result.** In strict real width nineteen and ordinary rooted
order twelve, \(f_5=5,f_6=6,\ r=3\), with at least seven
active \(\ell=bA-b(I-C)\) labels and
\(\dim(W+WC)=8\) for \(W=\operatorname{Ann}(E_6)\),
a cubic whole-head fit with five quiet living labels
is impossible. The zero-constant case was
[already excluded](../erk12-nineteen-minimal-sixth-two-escape-r3-cubic-zero/README.md);
this packet closes the nonzero-constant, living-origin
case. It handles both genuine grade-three entrances and
both true fifth-adjoint ranks. The cubic with four quiet
living labels, nonzero constant, and living origin is
separate. The real interval stays **19–21**.

## 1. True first and second forward reads, and the original upper law

Use grade equal to rooted size minus one.
The [two-escape structure](../erk12-nineteen-minimal-sixth-two-escape-structure/README.md)
gives genuine \(h,Ch\in F_4\), \(C^2h\in F_5\),
with fit \(G\in P_3\) on active \(\ell\) sites.
Every quiet living row has \(U,h\) silent and
\(G(c_i)\ne0\). There are five effective quiet
labels in \(r=3\), so with five living there
are no raw-only effective labels. Because
\(G(0)\ne0\) and \(h_1=0\), physical row one
is quiet effective. It is itself living:
a different living quiet peer would make
the literal \(e_1\) a member of the raw
coordinate plane \(U_0\), impossible for a
true pure. Thus the actual clocks of the five
quiet living rows are \(0,x,z,w,y\) in
**physical** order, individually distinct.

The
[actual quiet correction](../erk12-nineteen-minimal-sixth-two-escape-low-degree/README.md#1-the-genuine-quiet-correction-and-the-first-strict-primitive)
with \(M=1\) gives a column \(g_0\) whose
numerical support is exactly those living
quiet rows, and whose actual model is \(G\).
The correction lies in \(U\subset F_5\),
and its two actual clock marks stay in \(U\).
The scalar terms \(G,XG,X^2G\) have degrees
through five, and the head terms pay their
three separate grades \(4,4,5\).
Thus \(g_0,Cg_0,C^2g_0\) are genuinely
through grade five. Their advances are
exact at every quiet living row because
the whole true \(F_6\) is silent there.

At \(x\) the two positive marks have zero
strict predecessors (their only possible
donor is the original zero-clock site).
They give
\[
                       \int_0^x XG=\int_0^x X^2G=0 .
\]
At the **second** actual nonzero quiet
clock \(z\), the genuine input
\((C^2-xC)g_0\) has zero strict predecessors:
among its entire support only origin and
physical \(x\) precede \(z\), both killed
by the multiplier. Thus its true advance
gives the additional independent condition
\[
                         \int_0^z X(X-x)G(X)\,dX=0 .
\]
This uses the actual strict column; raw
peers between \(x\) and \(z\) carry no
numeric support after the exact \(U\)
correction. No label comparison is
identified with numerical clock order.

The [original grade-four upper primitive](../erk12-nineteen-minimal-sixth-two-escape-r3-quadratic/README.md#1-one-universally-paid-upper-primitive)
gives \(\int_y^1G=0\), with no
application beyond the true \(L_4=\ell P_3\).
The exact ordinary degree-eight \(G\) quadrature
gives \(G S_5/X\perp P_3\) for \(X\,dX\),
where \(S_5=X(X-x)(X-z)(X-w)(X-y)\)
is the actual living quiet hull.
Thus the degree-seven polynomial
\[
                   P=G S_5/X \ \in\
                       \langle J_4,J_5,J_6,J_7\rangle
\]
has \(x,z,w,y\) as omitted roots of \(G\).

## 2. Exact elimination of the second-forward scale

Normalize \(G\) monic and rescale \(X=xZ\),
legal since \(x\ne0\).
The first two equations force the normalized
cubic
\[
                    \widehat G(Z)= Z^3+aZ^2
                        -\frac{6a+6}{5}Z+\frac{3a+4}{10}.
\]
Taking \(s=z/x\), the newly paid second-forward
equation is, up to a nonzero orientation factor,
\[
          \int_0^s Z(Z-1)\widehat G(Z)\,dZ
           =\frac{s^2(s-1)^2}{60}
                          (10s^2+12sa+8s-9a-12)=0 .
\]
Here \(s\ne0,1\); \(s=3/4\) fails because the
remaining numerator \(12-10s^2-8s=3/8\ne0\).
Hence
\[
                         a=\frac{12-10s^2-8s}{12s-9}.
\]
The omitted-root assumptions \(G(x)G(z)\ne0\)
exclude two further factors, by the exact scaled
values
\[
 \widehat G(1)=-\frac{(s-1)(5s-3)}{15(4s-3)},\qquad
 \widehat G(s)=\frac{s(s-1)(10s^2-15s+6)}{15(4s-3)} .
\]

Use the coefficient vector in the basis
\(J_4(xZ),\ldots,J_7(xZ)\).
Five linear rows express evaluation at \(Z=1,s\)
and the \(Z^2,Z,1\) remainder coefficients
modulo monic \(\widehat G\).
The actual vector of \(P(xZ)\) is in their
nonzero kernel.
The replay computes the remainders by power
recurrence: for \(d\ge3\) the normalized
remainder of \(Z^d\) is multiplied by
\([10(12s-9)]^{d-2}\), and each remainder
row is then put over the common factor
\([10(12s-9)]^5\).
This is one nonzero row factor
independently of the coefficient basis.
The minors are computed over the integers,
without dividing by any unguarded polynomial.
After removing integer content and the
specified guarded factors, the degree ledger
in \((x,s)\) is:

| Rows | Removed powers of \(x,s,s-1,4s-3\) | Degrees |
|---|---:|---:|
| 0123 | \(6,0,1,5\) | \(16,15\) |
| 0124 | \(6,1,1,5\) | \(16,14\) |
| 0134 | \(6,1,1,5\) | \(16,14\) |
| 0234 | \(6,0,1,10\) | \(16,9\) |
| 1234 | \(6,1,1,10\) | \(16,14\) |

Each of these five equations is needed only as
a necessary lower condition.
Taking the exact resultant in \(x\) of the
first equation with the second and then with
the third gives degree 392 and 400 in \(s\).
Their common divisor, up to integer content, is
\[
 s^{32}(s-1)^{32}(4s-3)^{20}
       (5s-3)^{16}(10s^2-15s+6)^{16}F_{120}(s).
\]
Every removed factor was explicitly excluded by
the real physical clock/omission hypotheses.
Thus the original \(s\) is a root of primitive
degree-120 \(F_{120}\).

## 3. Degree-preserving finite fields and the last upper gate

At prime 17 the degree of \(F_{120}\) is preserved
and it has no roots \(0,1,3/4\).
The factorization consists of irreducibles
of degrees \(1,1,7,36,75\), verified by the replay.
The original \(s\) is integral over the
localized integers since \(F_{120}\)'s leading
coefficient is a unit. Choose a place over 17
in this algebraic field and extend it as needed.
Its reduction lies in a field of one of the
five displayed factors, not a chosen numerical
approximation to a real root. The denominator
\(12s-9\) at this place is a unit, so the genuine
\(a\) is also integral.

For each possible residue factor at least one
of the \(x\)-polynomials in the five equations
keeps degree 16. This gives a monic relation
locally for the **original \(x\)**, so it is
algebraic and integral and has a reduction
after extending the place. In every residue
field the five reduced \(x\)-polynomials have a
linear gcd, with its forced root nonzero.
The replay then evaluates the actual five-row
coefficient matrix at this residue.
Three independent rows, through a cofactor with
nonzero \(J_7\) coefficient, give the only possible
parent up to scale. Their same cofactor over
characteristic zero has degree seven as well,
and must be the actual parent up to nonzero scale.
No coefficient of \(P\) has been assumed
individually integral in advance.

Use that cofactor in the **physical** variable \(X\)
with basis \(J_4(X),\ldots,J_7(X)\).
The actual parent is divisible by
\(G(X)(X-x)(X-z)\).
The product is monic and preserves degree five;
the quotient is quadratic with its lead surviving
at the chosen place in all five cases.
The actual last quiet living label \(y\) is a root
of this quotient. It is also a root of the full
upper primitive \(\int_X^1 G\), of exact degree four
and leading coefficient \(-1/4\).
This unit lead ensures that the **original \(y\)**
is algebraic and locally integral too.
In all five finite fields the quadratic and the
whole upper quartic have gcd 1, so there is
no such residue root, even in an extension field.
The whole quartic is used, not the quotient by
\(X-1\). Thus \(y=1\) is included in the exact
test. This establishes the five-live exit without
an assumption of rationality or a preferred prime
above 17 for any actual real parameter.

Run \(\texttt{python3 replay.py}\) with SymPy and
python-flint installed for the exact polynomial
projections and all five finite-field gates.
[SecondQuietPrimitive.lean](SecondQuietPrimitive.lean)
checks the integer polynomial second-primitive factor,
singular parameter value, and true grade arithmetic
on stock Lean. The actual tableau proof and
field transfers are written.
