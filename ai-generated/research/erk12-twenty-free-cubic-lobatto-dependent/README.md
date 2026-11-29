# Completion of the free cubic seven-Lobatto reverse-bank obstruction

The [independent-\(d,cd\) proof](../erk12-twenty-free-cubic-lobatto-kernel/README.md)
excludes the free six-row cubic reverse bank in the \(9+6+7-2=20\)
splice when its two basic quadratic defects are independent.
This packet excludes the complementary **dependent** kernel.
Together they exclude this entire *honest cubic* reverse-bank
chart, without restricting the reverse rows to any fixed RK4
seed and allowing repeated reverse clocks. It does not prove a
general 21-stage lower bound or exclude non-cubic reverse
decoders, changed folds, or changed forward geometry.

## The actual dependent kernel

Keep the original nine-row head, seven Lobatto nodes and both
endpoint folds of the other proof. Use any six strict reverse
rows \(R\) with clocks on that mesh, the same prescribed signed
copies, and an actual cubic decoder \(D_R\) exact on all words
through length three. Neither scalar endpoint transmits; the
midpoint may transmit arbitrarily. Write \(C\) for clock
multiplication, \(c=R\mathbf{1}\), and \(d=Rc-c^2/2\).
The first nonzero clock \(a\) has \(d=-a^2/2\) at that row.
If \(d,Cd\) are dependent, then \(Cd=a d\) and \(d\)
is supported only at clock \(a\).

Put \(f=Rd\). If \(f=0\), induction in the chronology shows
\(c\) never leaves \(0,a\) and \(d=-ac/2\): if that holds
on the preceding rows, \(Rc=-(2/a)Rd=0\) at the next one;
its \(d=-c^2/2\) is zero off \(a\) only if its clock is zero.
This would not decode four independent powers. Thus
\(d,f\) are independent, since \(f=0\) at the first
nonzero \(d\). They are true nominal-zero reads,
so they form the kernel of \(D_R\).
In particular the actual matrix of columns
\([\mathbf{1},c,c^2,c^3,d,f]\) is nonsingular.
The genuine length-three clock defect gives
\[
 Rc^2-c^3/3=(2a/3)d+\theta f
\tag{1}
\]
for one scalar \(\theta\), with the coefficient of \(d\)
fixed by the first nonzero \(a\)-row.

As in the independent-kernel proof, the actual length-four
excesses form a monic quartic \(N_4=Y^4-D_R(c^4)\)
together with the low cubic span
\[
 L=\langle D_R(Cf), D_R(Rf), D_R(Rc^3-c^4/4)\rangle.
\]
Indeed \(C d=a d\) and \(Rd=f\) are killed, and the
genuine nominal-zero \(Rd\) of length three gives both
\(D_R(Cf)\) and \(D_R(Rf)\).
For an arbitrary raw vector \(v=p(c)+\alpha d+\beta f\)
one has \(D_R(Cv)=Yp-p_3N_4+\beta D_R(Cf)\).
Thus the paid clock-prefixed excess space is again \(V+YV\)
for \(V=\langle N_4,L\rangle\). The head's four eligible
readouts require all first primitives on \(V\) to be exactly
supplied by at most the earlier midpoint observation.
The terminal interpolation and two-mode Jacobi gate of the
independent-kernel proof apply verbatim to these spaces,
giving \(\dim L\le1\).

The case \(L=0\) is also impossible here. In this case
\(Cf,Rf\) lie in \(\langle d,f\rangle\).
Their \(d\)-coefficients are zero by the first nonzero
\(d\); the \(f\)-coefficient of \(Rf\) is zero by the
first nonzero \(f\). Hence \(Rf=0\), and \(f\)
is supported at a single clock \(b_*\).
Let \(u=-2/a\).
If \(b_*\ne0,a\), take \(v=b_*/(b_*^2/(2u))\).
Then the relation \(c=u d+v f\) propagates from the
origin by induction: it gives \(Rc=uf\), hence
\(d=-a^2/2\) at clock \(a\), \(f=b_*^2/(2u)\) at
clock \(b_*\), and no other nonzero clock.
If \(b_*=0\), take \(v=0\); the same induction forces
\(f=0\) at zero, a contradiction.
If \(b_*=a\), take \(v=-u^2\) and use
\(d=uf-a^2/2\) at clock \(a\);
again no other nonzero clock can first appear.
In every case the cubic decoder is impossible.
Thus \(\dim L=1\).

## Three first-clock patterns and their exact linear systems

Use zero-based old indices, and label the six clock rows
\(0,a,b,c,q,r\), so \(c\) and \(q\) are the fourth and
fifth actual rows.
The first nonorigin row must have \(a\ne0\):
otherwise it duplicates the origin in the decoder basis.
The next clock \(b=0\) is also impossible. Since \(d\)
vanishes off \(a\), that row's \(Rc=0\) kills its sole
tap into \(a\); it then has \(f=0\) and repeats the origin.

We give the remaining exact formulas below. In each
case the three low mode vectors are represented by
\((C-\zeta)f, Rf, Rc^3-c^4/4-(a^2/2)d-\eta f\),
after subtracting their actual kernel parts on the first two
nonorigin rows.
They vanish on those two rows and the origin.
Their span has rank one, and the first indicated row at \(c\)
anchors both ratios \(k,s\) of the last two vectors to
\((C-\zeta)f\).
Consequently the candidate row at \(q\) has to satisfy
all four actual equations
\[
\begin{split}
 Rc&=q^2/2+d_q,\\
 Rc^2&=q^3/3+(2a/3)d_q+\theta f_q,\\
 Rf&=k(q-\zeta)f_q,\\
 Rc^3&=q^4/4+(a^2/2)d_q+(\eta+s(q-\zeta))f_q ,
 \qquad f_q=(Rd)_q .
\end{split}
\tag{2}
\]
Here \(d_q=0\) for \(q\ne a\); only for \(q=a\)
is it a new unknown.
These are actual chronological linear equations in the
incoming taps, not observations on projected nominal vectors.

When \(q\ne a\) there are three nonorigin tap variables
after the origin coefficient is fixed by its row sum.
The augmented four-by-four determinant must be zero.
At a repeated clock one instead subtracts its earlier
same-clock row, giving a homogeneous system. A repeat with
\(d_q=0\) requires a change in \(f_q\), hence a
nonzero homogeneous solution and vanishing three-minors.
For \(q=a\) the homogeneous system has a fourth defect
variable. If two prior \(a\)-rows already exist and the
matrix has rank three, the known earlier row difference
spans its kernel: a third row cannot be independent
in the \((d,f)\)-plane at that clock.
The exact matrices and indicated minors are in
[check.py](check.py).

### Distinct \(a,b\), then a new nonzero \(c\)

The initial \(b\)-row is clean for \(d\) and has
\(R_{21}=b^2/(2a)\), \(f_b=-ab^2/4\ne0\).
Thus
\(\theta=-2+4b/(3a)\), \(\zeta=b\), and
\(\eta=(b^2-2a^2)/a\).
The next clock cannot be \(c=0\) or \(b\):
the two lower equations for its two nonorigin taps
have determinant \(ab^2/3\ne0\), and at those clocks
they give the earlier same profile.
For \(c\ne0,a,b\), its actual taps into \(a,b\) are
\(c^2(3b-2c)/(2ab)\) and \(c^2(c-b)/b^2\)
by (1) and its clean clock moment.
In particular \(f_c\ne0\) because the Lobatto list has
no ratio \(3/2\).
Then \(k=b/(3b-2c)\),
\(s=-b(b-c)/[a(3b-2c)]\).

The augmented determinant in (2) is a nonzero factor
times \(q^2(q-b)(q-c)^2\) if \(q\ne a\).
The homogeneous repeat tests exclude \(q=0,b\);
the homogeneous determinant at \(q=a\) itself is
nonzero. For \(q=c\) its repeat minor forces \(c=2b\).
The only doubled Lobatto pair is \(b=1/2,c=1\).
Thus the only candidate in this branch is
\((0,a,1/2,1,1,r)\).

### Distinct \(a,b\), then \(c=a\) repeats

Keep the same \(\theta,\zeta,\eta\) as above.
If the \(c\)-row's tap into the first \(a\)-row is
\(u\), its tap into \(b\) is
\(-2a(b-a)u/[b(3b-2a)]\), and its changes relative
to the first \(a\)-row in \(d,f\) are
\((ab/(3b-2a))u, (-a^2/2)u\).
These follow by subtracting the two lower equations.
The no-ratio-\(3/2\) guard applies and \(u\ne0\),
or the row would duplicate the first.
The new ratios are
\(k=b/(3b-2a)\) and \(s=b(a-b)/[a(3b-2a)]\).

For (2), use the sum of the taps into the two \(a\)
rows, the tap into \(b\), and the latter \(a\)-row
tap times \(u\) as variables.
The augmented determinant requires
\(q^2(q-a)^2(q-b)=0\).
The repeats \(q=0,b\) have nonzero homogeneous
three-minors. For \(q=a\), a third independent
decoder row requires rank at most two, but the
three-minor vanishes only if \(a=2b\).
Thus \(a=1,b=1/2\), giving the only candidate
\((0,1,1/2,1,1,r)\).

### First two nonzero clocks coincide

If \(b=a\), let \(\tau=R_{21}\ne0\) to avoid the
first duplicate. Then \(d_2=a\tau-a^2/2\),
\(f_2=(-a^2/2)\tau\), and (1) gives \(\theta=-2/3\).
Also \(\zeta=a, \eta=-a\).
The next clock \(c=0\) would have \(Rc=Rc^2=0\),
so (1) gives \(f=0\) and a duplicate origin.
If \(c=a\) again, all three \(a\)-rows lie on the
same affine line \(f=-a^3/4-a d/2\) by (1)
and \(Rc^2=a Rc\) on that prefix, so are not independent.
Thus \(c\ne0,a\), and is clean for \(d\).
Its actual \(f_c=c^2(2c-3a)/4\ne0\) by (1).
The ratios are \(k=a/(3a-2c)\), \(s=(c-a)/(3a-2c)\):
the leading \(Rf\) read at \(c\) is
\(-ac^2(c-a)/4\) by its induced tap on the second \(a\).

For (2), use the sum of the \(a\)-taps,
the second \(a\)-tap times \(\tau\), and the \(c\)-tap.
The augmented determinant requires
\(q^2(q-a)(q-c)^2=0\).
The repeat \(q=0\) has a nonzero homogeneous
three-minor. The three-minor at \(q=a\) has rank
at least three, ruling out a third independent \(a\).
At \(q=c\), the repeat minor forces \(c=2a\).
Hence \(a=1/2,c=1\), giving the only candidate
\((0,1/2,1/2,1,1,r)\).

## Exact common pilot obstruction

In each of these three precursor patterns the genuine
pure-clock fourth excess is
\[
 N_4(Y)=Y(Y-1/2)(Y-1)(Y-w)
\]
for some eligible nonmidpoint Lobatto clock \(w\).
To justify this, write the old pure fourth-power vector as
\(p(c)+u d+v f\), with \(\deg p\le3\).
At two repeated clean clock-one rows the \(f\)-entries
differ while \(d=0\), so \(v=0\).
In the first pattern \((0,a,1/2,1,1,r)\) there must
therefore be either a fourth distinct clean clock \(r\),
or a second \(a\)-row with a different \(d\) (then \(u=0\)
and the fourth pure clock is \(a\)).
Without either, a nonzero cubic vanishing at the three
clean labels, with its value at the single \(a\) cancelled
by a multiple of \(d\), contradicts decoder independence.
In the second pattern the three independent rows at
clock one force \(u=v=0\) directly.
In the third pattern \(v=0\) by the clean repeat at one
and then \(u=0\) by the differing \(d\)'s at the
two half-clock rows. In these last two patterns the
fourth distinct clock must be the last.
In all cases \(N_4=Y^4-p(Y)\) has the four stated
roots and is monic.

Its midpoint observation is zero. The first eligible
scalar clock would therefore have to pay a zero primitive
of this quartic. [pilot.py](pilot.py) checks all 16 of
those exact integrals in the real Lobatto radical field;
every one is nonzero.

Run `python3 -B check.py` with SymPy for the exact
chronological minors, and `python3 -B pilot.py` alongside
the published 22-stage Lobatto packet (optionally supplying
its path as the first argument). No numerical root or fit
is claimed.
