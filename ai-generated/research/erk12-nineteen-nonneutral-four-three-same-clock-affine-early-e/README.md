# A same-clock affine read prevents an early fixed failure

**Result.** Retain the original real strict width-nineteen ordinary
rooted ERK12 protected escaping nonneutral \((r,q)=(4,3)\) flags of
the [first-six theorem](../erk12-nineteen-nonneutral-four-three-first-six/README.md).
At a nonzero nonterminal clock with at most one nondirty \(U\)-line,
there is an exact affine restriction stated below which prevents
a local constant failure while all older corrected discrepancies are
zero and all older driving discrepancies are on that same clock.
It holds with either binary or nonbinary actual amplitudes.
In the nonbinary \(p=c_4=c_5=a\) first-five later-failure chart,
the earlier fixed failure \(e\) therefore has \(i_e\ge9\),
and \(i_e\ge10\) when \(c_6\ne c_7\), even with the spare
nondirty accessory at \(e\).
In particular with distinct 6/7 the first possible later
failure \(i_a=11\) forces actual \(i_e=10\).

## 1. The exact affine condition from a genuine grade-six input

Use true grades and \(x=c/t,\ A_0=A/t,\ V=w/w_3,\)
\(W=A_0((x-1)V)\) as usual.
Use \(\mathfrak D,W_0,W_1,H\) of the
[actual pure-six path theorem](../erk12-nineteen-nonneutral-four-three-pure-six-zero-path/README.md).
On a nondirty physical donor \(j\) set
\[
             D_j=\frac54(x_j-2)(V_j-H(x_j)).
\]
The other donors do not enter that sum.
The genuine identity is \(\mathfrak D_i=\sum_{j<i,d_j=0}(A_0)_{ij}D_j\)
on every original physical receiver, including dirty ones.
On a dirty coordinate the actual \(\mathfrak D=W\);
this is why it is the corrected input rather than a claim
about all later dirty \(W\)-reads.

Use the actual pure \(W=u+V L(x)\) in \(F_5\), with \(u\in U\)
and \(\deg L\le2\). Set \(U(z,v)=W_0(z)+(W_1(z)-L(z))v\)
for this scalar function. On nondirty receivers
\(\mathfrak D_i=u_i-U(x_i,V_i)\).
The true \(A_0W\) is pure \(F_6\), so write
\(A_0W=V h(x)+U'\) with \(\deg h\le3,\ U'\in U\).

At a nondirty receiver \(i\), use the actual normalized moments
\(M_j(i)=\sum_{r:d_r=0}(A_0)_{ir}x_r^j\) from the path theorem.
For a nondirty donor \(j\) the pointwise identity is
\[
 W_j+V_j/3=x_j^4-\tfrac{11}3x_j^3+3x_j^2+
                           \mathfrak D_j-\frac{x_j+3}{5}D_j .
\]
Indeed \(W_h=W_0+W_1 H\),
\(W_h+H/3=X^4-11X^3/3+3X^2\), and
\(W_1+1/3=-(X+3)(X-2)/4\).
At a dirty donor \(W_j+V_j/3=\mathfrak D_j\).
Applying \(A_0\) and the true \(A_0V=(1-x)V\) proves exactly
\[
 (A_0 W)_i=M_4-\tfrac{11}3 M_3+3M_2-\tfrac13(1-x_i)V_i
      +(A_0\mathfrak D)_i
      -\sum_{\substack{j<i\\d_j=0}} (A_0)_{ij}
                                     \frac{x_j+3}{5}D_j .       \tag{1}
\]
There is no grading promotion of a localized row in this identity.

Fix a nonzero normalized clock \(z\). Suppose a nondirty row \(i\)
at that clock has all its physical predecessors
\(\mathfrak D_j=0\), and each nondirty predecessor with \(D_j\ne0\)
has clock \(x_j=z\). Then the last term of (1) is exactly
\(- (z+3)\mathfrak D_i/5\).
Let \(J_W(z,v)\) denote the first four terms in (1)
with the usual compensated moment formulas
\[
 M_2=(z^3-v)/3,\quad M_3=(z^4+(z-2)v)/4,\quad
 M_4=(z^5+(z^2+z-3-L(z))v)/5
\]
set at \(W=vL(z)\).
The true \(M_4\) differs here by \(-u_i/5\).
The actual \(A_0W\) identity therefore says
\[
 \Theta_z(v_i):=
 J_W(z,v_i)-h(z)v_i+(z+3)U(z,v_i)/5
              = U'_i+(z+4)u_i/5.                             \tag{2}
\]
The left is affine in \(v_i\), with the explicit constant
\[
                     \Theta_z(0)=-z^4\big((z-3)^2+1\big)/20
                                    \ne0.                     \tag{3}
\]
This follows from
\(J_W(z,0)=z^5/5-11z^4/12+z^3\) and \(U(z,0)=W_0(z)\).
Its nonvanishing is over the reals, independent of score signs.

For a whole local nondirty prefix on the same clock satisfying
the two predecessor hypotheses at each of its rows, assume
one nondirty \(U\)-direction at most and the original local
square \(V(V-\pi)\in U\) on that fibre for \(\pi\ne0\).
The true \(u=W-VL\) spans that direction whenever present:
its \(u_*\)-coefficient is nonzero by the physical 4/5 read of \(W,V\)
and \(U=\langle d,u_*,Cu_*\rangle\), and \(Cu_*\) is a scalar
multiple of \(u_*\) on this clock. Thus the right of (2) equals
one fixed scalar \(\chi u_i\) across the nondirty cohort,
also if it vanishes identically.
If the square correction is nonzero, \(u\) is proportional
to \(v(v-\pi)\). By (2)–(3) there can be at most two
distinct amplitudes, neither zero: the quadratic
equation has nonzero constant. The genuine pure
\(\langle V,V^2\rangle\) then matches the constant on every row.
If the square correction is zero, each \(v\) is \(0\) or \(\pi\).
With none zero, \(V\) matches the constant. If a zero is present,
(3) forces \(\chi\ne0\) and \(u\) nonzero there, and (2) makes
\(u\) constant within both amplitude cohorts.
Use \(u\) on the zero cohort and \(V\) to correct the other,
giving an exact constant match.
Any dirty peers at this same clock match separately by their
actual \(d\)-indicator, since the \(du_*\) projection separates
that block. Thus no local first failure has occurred in this prefix.

## 2. The original earlier-failure timing when p is a

Now assume the nonbinary \(p=c_4=c_5=a\) chart.
As in the
[first-five nonbinary timing](../erk12-nineteen-nonneutral-four-three-nonbinary-first-five-a-timing/README.md),
\(t=a/2\ne e\) by the fixed half-clock receipt.
The only possible nondirty \(e\)-peers through 7 are 6,7,
and a first one there has nonzero harmonic amplitude.
The actual nondirty \(U\)-rank at \(e\) is at most one; the
square model \(\pi=P_{\rm act}(e)/w_3\ne0\) is known.
Recall a failure on the first nondirty \(e\)-peer is pure-six zero,
and so is one on the second if the first has nonzero \(w\):
that two-peer argument was shown directly for both square types
in the cited timing proof, keeping the separate dirty block.

By the path theorem all actual \(\mathfrak D\)-reads through 7
are zero, and all nondirty \(D\)-terms through 6 are zero.
If \(c_6=c_7=e\), the only possible nonzero earlier \(D\)-term
through 7 is itself at \(e\).
Thus every \(e\)-row through 8 satisfies the two predecessor
conditions of (2), so cannot fail then.
If \(c_6=c_7\ne e\), any \(e\)-row at 8 would be its first
nondirty peer, where a failure must be pure-six zero.
The path theorem excludes that before 9.
Hence in the repeated case \(i_e\ge9\).

If \(c_6\ne c_7\), all original \(\mathfrak D\)-reads
through 8 and nondirty \(D\)-terms through 7 vanish.
Thus (2) forbids an \(e\)-failure through 8.
At ninth, if physical 8 is at \(e\) (dirty or nondirty),
the only possible nonzero prior \(D_8\) is at \(e\);
all the \(e\)-rows through ninth still meet the conditions,
so no failure occurs. If physical 8 is elsewhere,
there is at most one previous nondirty \(e\)-peer,
necessarily a nonzero harmonic 6 or 7.
A failure at 9 would then be first or second after a
nonzero first, hence pure-six zero. Distinct 6/7 forbid
that before 10 by the path theorem.
This proves \(i_e\ge10\) in the distinct case with any
allowed spare accessory.

Since the later failure follows \(e\), if \(i_a=11\)
and old 6,7 are distinct, then \(i_e=10\) in the actual
original tableau. If its \(e\)-read is pure-six zero,
the previous literal nonzero path \(8\to9\to10\)
and exact positive product apply; a nonpure failure
there is not silently promoted.
This is a written exact chronology restriction, not native Lean
or a new unrestricted stage bound.
