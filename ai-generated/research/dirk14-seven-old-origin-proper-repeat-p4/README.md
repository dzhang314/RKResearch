# A seven-old degree-four bank with a genuinely dirty origin repeat

This is a second exact 7-old bank, not an order-fourteen
tableau. Replace one of the two proper repeats of the
[earlier moved bank](../dirk14-seven-old-two-proper-repeats-p4/README.md)
by a true **nonflat origin repeat**, and make the singleton
dirty. The seven literal clocks are
\[
             0,l,r,1/2,0,l,1,\quad l,r=(5\mp\sqrt{15})/10 .
\]
The two old active copies remain 0 and 1. The older zero
clock has height zero and the repeated one has height
\(1/12\); the two physical \(l\) heights are nonzero
and differ by a factor two.

Use the scalar Gauss-3 aggregate taps on \(l,1/2,r\)
in the last old row; its aggregate origin tap is zero.
For the *physical* old taps require their pooled products
with \(h\) on \(0,l,r,1/2\) to be a constant times the
inverse cardinal derivatives of these four sites. This
kills \(h,ch,c^2h\) while allowing a nonzero signed
split on the two zero-clock stages. It forces
\(h_{1/2}/h_r=-(5+\sqrt{15})/4\).
The true marked third proper equation has the selected
exact solution
\[
 h_r=\frac{-3\sqrt{2352\sqrt{15}+10369}
                    +157+68\sqrt{15}}{2160\sqrt{15}+8400}.
\]
No zero scalar mass is divided out here: the old-origin
split instead uses its nonzero physical height difference.

At the final low repeat, the two old repeated groups give
an invertible split for its true \(Ah,A(ch)\) values.
The latter is chosen so the terminal old copy kills the
actual \(A(ch)\) vector. The same exact scalar and marked
identities yield both integrated decoder rows. The replay
constructs the actual seven causal rows, checks all 85
old rooted profiles through seven, the degree-four
decoder through five, and actual pure residual ranks
**0, 3, 5** through sizes 5, 6, 7. No further late
stage or scalar rule for a full tableau is attached.

    python3 -B replay.py
    sha256sum -c SHA256SUMS
