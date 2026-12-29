# Exact worst-case individual width through four vertices

Over every field of characteristic zero (in particular over the reals
and rationals), every prescription of elementary weights through order
four is realizable by a five-stage explicit Runge–Kutta tableau.
Some prescriptions need five stages. This is an individual realization
theorem, not a new lower bound on ordinary order-four methods. For
comparison, the [universal fixed-matrix width](../rk-tree-stump-prefix-rank-compression/README.md)
is eight: a single matrix that realizes every prescription by varying
only the output weights requires eight stages.

## A necessary identity for four stages

Write the eight elementary weights in order

\[
(T,M,B,L,D,E,F,G)=
(\mathbf b^{\mathsf T}\mathbf1,
 \mathbf b^{\mathsf T}\mathbf c,
 \mathbf b^{\mathsf T}C\mathbf c,
 \mathbf b^{\mathsf T}A\mathbf c,
 \mathbf b^{\mathsf T}C^2\mathbf c,
 \mathbf b^{\mathsf T}CA\mathbf c,
 \mathbf b^{\mathsf T}AC\mathbf c,
 \mathbf b^{\mathsf T}A^2\mathbf c),
\]

where \(\mathbf c=A\mathbf1\), \(C=\operatorname{diag}(\mathbf c)\).
For a four-stage explicit tableau let its abscissae be \(0,x,y,z\).
Direct evaluation gives the division-free identity
\[
(E-zL)(F-xL)=G\{D-(x+z)B+xzM\}.
\tag{1}
\]
Indeed, the factors on either side have the common structure
\[
\begin{aligned}
E-zL&=b_3(y-z)a_{32}x,\\
F-xL&=b_4a_{43}y(y-x),\\
G&=b_4a_{43}a_{32}x,\\
D-(x+z)B+xzM&=b_3y(y-x)(y-z).
\end{aligned}
\]
Conceptually, this is the determinant of the pairing of the rows
\(\mathbf b^{\mathsf T}A\), \(\mathbf b^{\mathsf T}(C-zI)\)
with columns \(A\mathbf c\), \((C-xI)\mathbf c\).
The columns vanish on stages one and two, and the rows vanish on
stage four. Thus the entire pairing factors through stage three,
so it has rank at most one. This [window-pairing mechanism](../erk-constant-five-window/README.md)
also yields the order-p obstruction with a fixed five-coordinate window.

No distinctness, nonzero-weight assumption, or field division is
needed. In particular the prescription with \(E=F=1\) and all other
weights zero has no four-stage explicit realization. Padding with zero
rows and zero output weights rules out all shorter tableaux.

The identity illustrates how triangularity constrains a *single*
target in a way not captured by the universal space of weights.
As a classical specialization, substituting the order-four conditions
into (1) gives \(x(z-1)=0\) after clearing the unit denominators.
The tall-tree condition makes \(x\) a unit, so \(z=1\), recovering
the existing [terminal-clock theorem](../../lean/RKCert/ReviewedNative/ERK4TerminalClock.lean)
over any commutative ring admitting an order-four tableau.

## Five stages suffice

Choose abscissae \(0,x,y,z,w\), with \(x\ne0\), and set
\[
A=\begin{pmatrix}
0&0&0&0&0\\
x&0&0&0&0\\
y-k/x&k/x&0&0&0\\
z-m/x&m/x&0&0&0\\
w-(n-ye-zf)/x-e-f&(n-ye-zf)/x&e&f&0
\end{pmatrix}.
\tag{2}
\]
Then \(A\mathbf c=(0,0,k,m,n)^{\mathsf T}\). Write the output
weights as \((T-a-b-c-d,a,b,c,d)\). The first objective is to
satisfy the three nonconstant bush moments:
\[
ax^j+by^j+cz^j+dw^j=(M,B,D)_j,\qquad j=1,2,3.
\tag{3}
\]
The remaining four equations become
\[
\begin{aligned}
bk+cm+dn&=L,\\
byk+czm+dwn&=E,\\
d\{y(y-x)e+z(z-x)f\}&=F-xL,\\
d(ke+mf)&=G.
\end{aligned}
\tag{4}
\]
Thus after (3), it is enough to find \(k,m,n\) for the first two
equations of (4) making the final two equations nonsingular.

Suppose first that not all of \(M,B,D,L,E\) vanish. Pick distinct
\(x,w\in\{1,2,3\}\) such that either \(E-wL\ne0\) or
\(H\ne0\), where
\[
H\coloneqq D-(x+w)B+xwM.
\tag{5}
\]
Such a pair exists: if both quantities vanished for \((x,w)=(1,2),
(1,3),(2,3)\), subtracting the equations successively gives
\(M=B=D=L=E=0\). Use \(y=4,z=5\).
The three-by-three Vandermonde system (3) determines \(a,b,c\)
given \(d\). We may choose \(d\in\{1,2\}\) so that \(c\ne0\):
the numerator of
\[
c=\frac{D-(x+y)B+xyM-dw(w-x)(w-y)}
        {z(z-x)(z-y)}
\tag{6}
\]
has nonzero slope in \(d\). In particular both \(c,d\) are nonzero.

Set \(k=0\) if \(E-wL\ne0\), and \(k=1\) otherwise. Define
\[
m\coloneqq\frac{E-wL-b(y-w)k}{c(z-w)},\qquad
n\coloneqq\frac{L-bk-cm}{d}.
\tag{7}
\]
These solve the first two equations of (4). The determinant of the
last two, after removing the factor \(d^2\), is
\[
\Delta\coloneqq y(y-x)m-z(z-x)k.
\tag{8}
\]
If \(k=0\), then \(m\ne0\), so \(\Delta\ne0\). Otherwise (3)
gives \(H=by(y-x)(y-w)+cz(z-x)(z-w)\), and (7) gives
\(c(z-w)\Delta=-H\ne0\). Solve the remaining two-by-two system
for \(e,f\). This establishes realization in the nondegenerate
case.

If \(M=B=D=L=E=0\), use instead
\[
(x,y,z,w)=(1,2,2,2),\qquad
(a,b,c,d)=(0,1,1,-2),\qquad
(k,m,n)=(0,2,1).
\]
Equations (3) and the first two of (4) hold. The last two reduce to
\(-4(e+f)=F\), \(-4f=G\), solved by
\(e=(G-F)/4\), \(f=-G/4\). The repeated abscissae here are useful:
they allow cancellation of all bush moments without zeroing the
output weights of the active stages.

All choices and divisions are confined to the coefficient field.
There are no polynomial root solves. The lower identity is valid over
commutative rings, though the construction here requires a field of
characteristic zero.

## Scope

The proof establishes that the worst individual prefix width through
order four is five, whereas the universal width is eight. Ordinary
order-four methods still need and admit four stages. Simultaneous
diagonal translation transfers the five-stage upper bound to any
prescribed common diagonal. No sharp worst-case claim for the
implicit classes is made.


## Verification

[Lean source](../../lean/RKCert/ReviewedNative/OrderFourIndividualWidth.lean)
and [audit](../../lean/AuditOrderFourIndividualWidth.lean):
12 theorem entry points passed on Lean 4.34.1, 4.36.0 and 4.37.1 with
only the usual foundational axioms. The theorem compares all syntactic
tree representatives, not merely an assumed independent list.

Replay with `python3 -B replay.py | diff -u replay.expected.txt -`.
It reconstructs the eight actual rooted-tree outputs for all
6,561 targets in $\{-1,0,1\}^8$ and 1,000 additional rational targets,
and independently checks (1) on 1,000 rational tableaux.
