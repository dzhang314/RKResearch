# Real original DIRK14 high-head escape: the zero-mass local classes cannot enter the first three weighted reverse knots

**Scope.** Assume the remaining simultaneous high-head geometry
of the real original width-19, ordinary order-14, full-\(E_{11}\)
\(M_5\) gain, \((k,z)=(2,2)\), \(f_5=4\), nonzero numerical
\(q\)-pools, \(\gamma\ne0\), and escaping \(f_4=2\).
Use the
[true local escape](../dirk14-m5-nonzero-pool-high-head-local-escape/README.md)
and [literal suffix](../dirk14-m5-nonzero-pool-high-head-literal-suffix/README.md).
Assume at least one of the four actual \(H\)-zero local
classes at the simultaneous clock \(\tau\) has **zero pooled
ordinary weight**. In this case there are exactly two
ordinary-zero off-target classes and two literal target
classes, as in §3 of the suffix proof.

After the chronological reflected quotient below, before the
first off-target class at least **four distinct nonzero numerical
clocks with a nonzero ordinary class weight** have already
appeared. Clocks are counted by debut, not sorted by value;
ordinary weights are signed. The other zero-mass placements,
the all-four-ordinary-live local fork, and the unrestricted
width-19 question are not excluded.

## 1. Genuine reflected quotient with its single local correction

Use forward physical \(i<j=18\) for the unique repeated class,
\(s=19\) for the literal terminal, and \(r=17\) for the
literal singleton \(b\odot v\)-live class in the suffix.
In reflected chronology let \(Y=1-C\), with reversed transpose
\(N\), using the same physical indices for clarity.
Put \(u=Y_j\), \(y_1=Y_r\), \(m=b\odot v\).
Then \(u,y_1\) are distinct and nonzero.
The actual \(d=D_3\) has only \(d_i=-d_j\ne0\), and
\(N d=\rho m+\sigma d\). Put \(K=\rho/d_j\ne0\).

Subtract the genuine rank-one map \(x\mapsto K m x_j\)
from \(N\), obtaining \(N_0\).
This is causal because \(j\) is the second raw reflected
row and \(m_s=0\) at the only earlier row.
The true \(N_0d=\sigma d\) makes \(\mathbb R d\) invariant.
The sum map \(\Pi\) from raw signed covectors to their
literal \(E_{10}\)-class sums has kernel exactly
\(\mathbb R d\), so \(N_0\) induces \(N'\) on the
18 classes. Choose the earliest **forward** physical
representative in each class, hence its latest reflected
representative. The induced map is causal: insertion at
those representatives followed by raw \(N_0\) and class
sums cannot sample a class whose representative is later
than the receiver's latest reflected row. Changing insertion
by a multiple of \(d\) makes no difference.
The class sum and insertion commute with their respective
clock diagonals; no commutation of the causal matrix is assumed.

Write \(\beta=\Pi b,\ M=\Pi m=\beta\odot V\), where \(V\)
is the genuine class value of \(v\). The literal reverse
origin \(s\) is the first retained row, with \(\beta_s\ne0\)
and \(M_s=0\); \(r=17\) is the second retained row and
first nonzero weighted clock, with \(\beta_r V_r\ne0\).
The erased row \(18\) is not a new retained stage at the
origin or any other clock.

Let \(\ell\in U_r\) be the local detector of \(Zv\) at
\(\tau\), independent of \(d\), and \(L=\Pi\ell\ne0\).
It is supported at \(\theta=1-\tau\), killing the
\(H\)-class there and annihilating the local trace of
\(1,v,Z\).
In the \(\kappa\ne0\) local geometry \(1,v,Z\) is
\(1,v,v^2\) on four distinct values. Any three retained
samples form an invertible Vandermonde matrix, so *all
four* entries of its nonzero annihilator \(L\) are nonzero.
In the \(\kappa=0\) geometry, \(L\) has zero sum on each
of the two different \(v\)-sides by the \(1,v\) tests.
If an entry vanished, its side would be zero; the zero
\(Z\)-read on the other side's two distinct \(Z\) samples
would kill it too, impossible. Thus also here \(L\) is
nonzero at each of the four positions, even a class
of zero \(\beta\).

The true \(\Pi q\) is a constant combination of \(M,L\),
since \(m\equiv\gamma q\pmod{U_r}\), \(\gamma\ne0\).
The actual \(M_4=\mathbb R d+\mathbb R m\) and the true
\(M_5,M_6\) head bounds give, for \(Jp(y)=\int_0^y p\),
\[
  N'(\beta p)=\beta Jp-K b_j p(u) M
       +\begin{cases}
          0 &\deg p\le2,\\
          \text{constant}\cdot M &\deg p\le3,\\
          M T(Y)+\lambda L &\deg p\le4,\ \deg T\le1 .
        \end{cases}
\tag{1}
\]
Here the last two lines are bounds on the original genuine
reverse scalar error, not assumptions on lower powers.
For degree two the remaining original error is proportional
to \(d\), discarded by \(\Pi\); degrees zero and one are exact.
For degree four, \(M_5=U_r+q\mathcal P_1\), and a polynomial
factor on the local \(L\) line is just a scalar.
The paid headed advances are \(N'M\in M\mathcal P_1+\mathbb R L\)
and \(N'(YM)\in M\mathcal P_2+\mathbb R L\):
\(m\in M_4\), and the true advances have grades five and six.
The subtracted correction adds just a constant \(M\) in each.

Repair \(N'\) by adding the causal map
\[
 x\longmapsto K b_j M\left[
   (1-u/y_1)x_s/\beta_s+(u/y_1)x_r/\beta_r\right].
\tag{2}
\]
Both sources are genuinely retained; the only output
before \(r\) is \(s\), where \(M_s=0\), so this is lower
triangular. All denominators are nonzero.
Call the resulting linear bank \(\widehat N\).
The bracket on scalar inputs is the linear interpolant of
\(p\) at \(u\) through \(0,y_1\).
Thus
\[
 \widehat N(\beta)=\beta Y,\quad
 \widehat N(\beta Y)=\beta Y^2/2,\quad
 \widehat N(\beta Y^2)=\beta Y^3/3+gM,\quad
                g=K b_j u(y_1-u)\ne0 .
\tag{3}
\]
The remaining cubic scalar error stays constant times
\(M\), the quartic error stays \(M\mathcal P_1+\mathbb R L\),
and the two headed advances retain the same paid caps.
This is a causal test bank, not a new ordinary RK
tableau or an asserted grade-nine numerical equality.

## 2. Elementary prefix rules from the exact lower scalar reads

On any reflected prefix with just one distinct nonzero
ordinary-live clock \(z\), the input \(\beta p\) with
\(p=y(y-z)\) vanishes, and the exact error is \(gM\).
It follows that \(V\) is single-valued on each ordinary
weighted numerical clock in that prefix, including 0
where the first value is zero.

For a prefix with two distinct such clocks \(z,t\), use
the cubic \(p=y(y-z)(y-t)\). Its error is a constant times
\(M\). The constant cannot vanish: otherwise \(Jp\)
would vanish at both \(z,t\), requiring \(2t=z\) and
\(2z=t\) by the two actual primitives
\(Jp(z)=z^3(2t-z)/12,\ Jp(t)=t^3(2z-t)/12\).
Thus \(V\) is again single-valued at each weighted
clock, also \(V=0\) at clock zero.
This is an entire prefix test, regardless of earlier
zero ordinary entries or same-clock signed repetitions.

## 3. The first off-target receiver needs at least four nonzero weighted clocks

The two off-target classes have zero \(\beta\) and nonzero
\(Z\); both literal targets have nonzero \(\beta\), and
\(V=0,P_\tau\), respectively.
By the simultaneous-entrance argument of the suffix proof,
the two off-target classes are first chronologically in
the \(H\)-zero numerical block in **forward** order.
The mixed plane carrier is precisely the second such class:
the first has nonzero \(Z\)-read, while their two-dimensional
span after the second first meets the plane spanned by
\(t_C,t_H\) in a line. The \(H\)-class, if present, is
independent and does not change this. Both off-target
classes therefore precede the forward proper clean \(a\),
by the [earlier mixed timing restriction](../dirk14-m5-nonzero-pool-high-head-distinct-entry-exclusion/README.md).
These arguments use the earliest physical class
representatives, preserved in the reflected quotient.
Consequently before the first retained off-target in
reflected order, **both** target classes of clock
\(\theta=1-\tau\), and the proper clean \(A=1-a\), have
already occurred. The latter is ordinary-live with
\(V=0\); \(\theta,A\) are distinct, nonzero fixed clocks.

There cannot be just two nonzero ordinary-live clocks
before this off-target row: the rule of §2 would give
a single \(V\) at the two \(\theta\)-targets.
It remains to test exactly three, necessarily
\(\theta,A,z\) with \(z\) distinct and nonzero.
Set \(p=y(y-\theta)(y-A)(y-z)\).
Its actual scalar input is zero through the off-target
receiver, including at zero-weight rows.
At that receiver \(\beta=M=0\) and \(L\ne0\).
Thus the true quartic scalar read of (1) and (2) kills
its \(L\)-coefficient on this input. Its residual is
therefore \(MT(Y)\), \(\deg T\le1\).
The two \(V\)-values at \(\theta\) force
\(T(\theta)=0\) and \(Jp(\theta)=0\).
Also \(T\) cannot be identically zero: otherwise
\(Jp\) would vanish at all three distinct proper labels
and at zero. All four would be double roots, as
\((Jp)'=p\), impossible in degree five.
Thus \(\theta\) is the only possible clock in this
prefix with more than one ordinary-weighted \(V\)-value.
In particular the clock \(A\) cannot be represented
by an earlier ordinary-live head with \(V\ne0\).
Outside \(\theta\) the only weighted nonzero-\(y\)
clean available before \(A\) could have come from
forward origin clock 0, but its clean representative
is literally the last reflected row, and the \(H\)
class has zero ordinary mass. This also handles the
possibility that the other live clock \(z\) equals
1 in reflected numerical value: only its head class,
not the literal-origin clean, could occur before \(A\).

The debut at \(A\) cannot be first, because the literal
first nonzero weighted row \(r\) has \(V_r\ne0\).
Nor can it be second. At such a clean row
\(M=L=0\), and the true \(\widehat N M\) read is
zero. Before it the only proper clock has one
\(V\ne0\) by (3) and §2; the weighted \(V\) at
zero is zero. Its summed ordinary tap therefore
vanishes. The exact linear and quadratic scalar
reads at the clean now demand its diagonal both
\(A/2\) and \(A/3\), impossible.
Thus \(A\) is third.

On the entire prefix strictly before \(A\) there
are just the two proper clocks \(z,\theta\), with one
\(V\)-value at each by §2. If both values were
nonzero, the two true \(\widehat N M,\widehat N(YM)\)
reads at the clean \(A\) would force both earlier
summed ordinary taps to vanish by their two-by-two
Vandermonde. This gives the same diagonal conflict.
The scalar \(z\) is an ordinary-live head before
\(A\), so its \(V\ne0\) by the preceding class
description. Hence the first \(\theta\)-target is
the clean \(V=0\). The first retained proper row
is live in \(M\), so the order of proper debuts
must be \(z,\theta,A\).

At the second proper \(\theta\)-clean, now apply the
genuine cubic \(p_3=y(y-z)(y-\theta)\), zero on its
prefix. The residual is a constant times \(M\), zero
on that clean. Hence \(Jp_3(\theta)=0\), forcing
\(\theta=2z\).
But on the earlier quartic
\[
  Jp(\theta)=\frac{\theta^3}{60}
           \big[-3\theta^2+5\theta(A+z)-10Az\big]
            =-\theta^5/120\ne0 ,
\]
contradicting its already earned zero.
All the comparisons were genuine rooted reverse grades,
with no assumed affine advance on the original local
axis \(\ell\). This finishes the early placement only.

## Replay

```sh
bash replay.sh
lean -j1 M5HighHeadDegenerateEarly.lean
sha256sum -c SHA256SUMS
```

Use colon-separated RK_M5_INPUT_ROOTS for direct input
manifests. The standalone rational replay checks the
actual reflected scalar corrections and the competing
cubic/quartic primitive equations without a census.
The module checks the causal repair scalar algebra,
two-tap elimination and closed primitive contradiction.
The full rooted grade and physical prefix binding is the
mathematical proof above.
