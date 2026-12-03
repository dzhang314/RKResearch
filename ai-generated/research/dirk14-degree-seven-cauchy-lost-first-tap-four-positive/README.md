# Both real missing-first-tap embeddings have a literal local four-row start

In the [exceptional fourth proper gate](../dirk14-degree-seven-cauchy-exceptional-fourth-gate/README.md),
the first pure reverse receiver may miss its literal first-proper tap.
Here are two exact local realizations of that pattern. These are
the actual normalized weighted-transpose rows through the fourth
proper receiver, not old or new whole weights or an ordinary tableau.
The remaining proper rows and a genuine global scalar attachment
are not constructed by this packet.

For each embedding of \(\sqrt6\) put
\[
 a=\frac1{12},\quad b=\frac13,\quad
 c=b\frac{7\pm2\sqrt6}{5},\quad x=b\frac{6\pm\sqrt6}{3}.
\]
Use literal reverse chronology \(0,a,b,c,x\). The strict rational
bounds \(2<\sqrt6<5/2\) show all proper clocks are distinct
and in \((0,1)\): \(c>a\), \(c\ne b\), \(x>b,c\).
In both embeddings
\[
       5c^2-14bc+5b^2=0,\qquad x=5(b+c)/6 .
\]
The quadratic missing-tap numerator
\(3x^2-5(b+c)x+10bc\) has its double zero there;
no numerical near-zero is used.

Construct the literal normalized reverse matrix \(A_r\)
as follows. The origin row is zero. Row \(a\) is
the trapezoid. Row \(b\) is the exact degree-two
cardinal primitive on its three actual donors.
Put
\[
 L=\frac{a(b-a)(b-2a)}2,\qquad
 g_c=\frac{c^3(2b-c)}{6a(a-b)(b-2c)} .
\]
Row \(c\) is the unique recording of the first four
scalar moments on \(0,a,b,c\), with cubic primitive
\(c^4/4+L g_c\) and the other three exact.
The replay directly checks that its literal tap at
\(a\) is \(g_c\). Row \(x\) is the unique exact
degree-four cardinal primitive on all five
physical donors. Its literal \(a\)-tap is zero, not
erased after construction; both \(b,c\) taps are live.

Write \(d_j=A_rX^j-X^{j+1}/(j+1)\) on these five rows,
\(h=d_2\), and \(g=A_r h/h_a\).
Then our exact \(h\) is supported only at \(a\)
with \(h_a=a^3/6\). The original \(g_b,g_c\)
are live, and \(g\) vanishes at \(0,x\).
The independently checked literal low and marked actions are
\[
 d_0=d_1=0,\quad d_3\in\langle h,g\rangle,\quad
 d_4\in\langle h,g,Xg\rangle,\quad
 A_r(Xh)=aA_rh,\quad A_rg\in\langle h,g,Xg\rangle .
\]
The three displayed directions have a live minor
on \(a,b,c\), and the actual fourth scalar and
both marked tests are pure on the original row.
For any individually live choice of weights on this
prefix its raw transpose operator is recovered by
conjugating these literal normalized rows by that
diagonal. No assertion about the needed physical
eight-new weights or eventual completion is made.

The arithmetic replay is self-contained over
\(\mathbb Q(\sqrt6)\); it checks both embeddings
without interval guesses.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
