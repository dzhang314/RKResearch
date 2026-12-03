# A literal fourth pair return cannot reach its first pure receiver

Use the actual \(W_9=\langle e_z,V_p,V_r\rangle\)
eight-new reverse flag and individually live weights of the
[exceptional fourth gate](../dirk14-degree-seven-cauchy-exceptional-fourth-gate/README.md).
Both whole pair masses are nonzero, with arbitrary individual signs.
The first three distinct proper labels are \(z,p,r\) in
some order. Suppose the fourth proper row is the first
return of one of the two repeated labels. This chronology
is impossible, with no fixed Jacobi scalars and no \(W_8\)
or \(D_6\) hypothesis. All local comparisons below occur on
the original rows, not a compressed tableau.

## Fifth proper must be pure

Call the returned label \(a\) and the other two early
proper labels \(b,c\); these names do not initially enforce
any order among the earlier first appearances.
If the fifth proper row were the other return, take that
other label to be \(b\). All donors of both actual returned
pairs now lie at \(0,a,b,c\). Let \(P(Y)=Y(Y-a)(Y-b)(Y-c)\).
For each pair its two literal scalar rows, weighted by
their individual weights, are pure through degree four
when summed, because \(D_0,\ldots,D_4\) are in \(W_9\).
The nonzero whole masses and the zero donor inputs of \(P\)
force \(JP(a)=JP(b)=0\). Thus the quadratics
\[
 K_a=3a^2-5a(b+c)+10bc,\qquad
 K_b=3b^2-5b(a+c)+10ac
\]
both vanish. Their difference is
\((a-b)(3(a+b)-15c)\); since \(a\ne b\),
this gives \(b=5c-a\). At that value \(K_a=2(2a-5c)^2\),
which forces \(a=b\), a contradiction.
There is no third type of fifth proper row:
\(z,p,r\) have all appeared, so the fifth must be
the first pure receiver \(x\in\{s,o\}\).

## One original marked comparison localizes all of H

Use the actual normalized reverse matrix
\(A_r=\operatorname{diag}(w)^{-1}M\operatorname{diag}(w)\).
The two \(a\) rows' genuine normalized scalar actions,
multiplied by their individual weights and added,
equal the live whole \(a\) mass times the degree-four
cardinal primitive on \(0,a,b,c,x\) evaluated at \(a\).
To see this, insert a zero coefficient at the **later**
\(x\) donor. All five degree-four comparisons hold by
the raw \(W_9\) pool identity, so the five distinct
cardinal coefficients are unique. The physical row \(x\)
itself is pure through degree four and has exactly
those five distinct numerical donors, with two
available actual \(a\) copies. Its numerical scalar
coefficients therefore equal the same cardinal
primitive evaluated at \(x\). This conclusion says
nothing about equality of the two \(a\) taps or
their original heights.

Write \(L_b,L_c\) for the corresponding scalar
cardinal primitives at the \(b,c\) donors. There
is only one physical copy of each of these labels
available through the fifth proper row. The exact
determinant
\[
        L_b(a)L_c(x)-L_c(a)L_b(x)\ne0
\]
follows from the primitive determinants of
\(Y(Y-a)(Y-x)(Y-c)\) and \(Y(Y-a)(Y-x)(Y-b)\).
Their distinct cardinal denominators are nonzero;
the cleared determinant is
\(-a^3x^3(x-a)^3(b-c)/120\).

Set \(H=D_2\) and \(h=H/w\). The two actual
transfers \(MH\in W_{10}\), \(M(XH)\in W_9\)
give their zero raw \(a\) pools and their zero
raw \(x\) values. Subtract \(a\) times the \(H\)
mark from the \(XH\) mark at those actual comparisons.
This kills both genuine \(a\) donor copies individually,
because the input is \((X-a)h\), and the origin
and \(x\) have zero height. Therefore the two
scalar cardinal rows at \(a,x\) both read zero
on the same two donor values \((b-a)h_b,(c-a)h_c\).
The determinant forces both heights zero.
If either \(b\) or \(c\) has a still-later second
physical copy, its \(H\) component is also zero:
\(H\) is in \(W_9\), and that block is exactly
a raw two-copy opposite line. Thus \(H\) really
is supported solely on the entire numerical \(a\)
block. The actual first proper trapezoid has
height \(X^3/6\ne0\), so \(a\) was first and
both its \(H\) components form the nonzero
vertical direction.

## The next actual marked read gives the contradiction

Define \(G=MH\), \(g=G/w\). Let \(b\) now denote
the second actual proper label and \(c\) the third;
the above determinant is symmetric in the choice
of their naming up to sign. At the second actual
row the physical donors are only \(0,a,b\),
because the \(a\) return comes at row four.
Since \(h_b=0\), its actual first-three scalar
tests are pure. The literal \(a\) tap, by its
degree-two cardinal, is
\[
                (A_r)_{b,a}=b^3/[6a(b-a)]\ne0 .
\]
It follows \(g_b=(A_r)_{b,a}h_{a_1}\ne0\).
Thus \(G\) and \(H\) are independent in
\(W_{10}\) and \(W_{10}=\langle H,G\rangle\).
In particular the original next mark \(MG\)
belongs to \(W_9\), so it has zero pooled \(a\)
read and zero \(x\) read.

On **both** physical \(a\) positions the raw \(H,G\)
are vertical, each having its two raw coordinates
opposite. Since \(H_{a_1}\ne0\), there is a real
\(\lambda\) such that \(g-\lambda h\) vanishes at
both positions. The original marks \(MG-\lambda MH\)
therefore produce, at the raw \(a\) pool and
at the actual pure \(x\), the same cardinal
comparison with donor values \(g_b,g_c\).
The only other donors are the origin and \(x\),
both zero on \(g,h\) by \(W_9\). The determinant
again forces both donor values zero, contrary
to \(g_b\ne0\). No later clock or stage was
assumed equal to the pooled raw stage profile.

The three exact polynomial identities are checked
in the standalone replay. The forced earliest
chronology is public at `a3a886f8`.
This is only the fourth-return branch in the
specified \(W_9\) topology, not an unrestricted
width-\(20\) exclusion.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
