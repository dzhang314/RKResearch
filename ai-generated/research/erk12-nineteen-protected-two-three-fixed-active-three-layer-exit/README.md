# The three-layer core cannot survive a shared fixed active pole

**Result.** In the exact protected real strict width-nineteen
ordinary ERK12 \((r,q)=(2,3)\) shared fixed active pole scope of
the [signed Radau reduction](../erk12-nineteen-protected-two-three-fixed-active-signed-radau/README.md),
the three-layer core \(U=dP_4(C)\) is impossible. The disjoint
two-layer cubic core \(U=\mathbb R d+vP_3(C)\), \(v=Ad\), is not
excluded by this proof. No unrestricted width bound is claimed.

## 1. Three genuine original scalar conditions on the dirty quadratic

Write \(d=Ac-c^2/2\). The original
[two-head lower-core theorem](../erk12-nineteen-full-spread-r2-lower-core/README.md#3-the-three-layer-dirty-head-k3)
gives \(d_i=D(c_i)\) on its five nonzero dirty indicator blocks,
for some \(D\in\mathbb R[X]_{\le2}\), and \(d=0\) at every
clean original stage. In this case \(F_4=dP_2(C)\) and
\(P_0=F_5\cap U=dP_3(C)\).
Write \(I\) for forward primitive from zero and \(J\) for
primitive from zero in \(r=(1-X)/(1-\xi)\).
The original \(F_5=P_0+\mathbb R w\) uses the genuine head \(w\).
On an early nonpole, nonterminal clean site the marker gives
\(w=G_5(c)\) with \(G_5=F/Q\), a degree-five polynomial.
Its values at the first two distinct nonzero clean clocks
\(a,b\), in physical order, are nonzero by the signed Radau
replay. The letter \(b\) in the local polynomial formulas
denotes that scalar clock, not the tableau output row.

The actual \(A(Cd)\in F_4\) vanishes at both clean receivers,
while \(A(CD(c))\) there equals \(I(XD)(c)\), since the
scalar primitive's pure defect of grade at most four lies
in \(F_4\). The difference of the two inputs is zero on dirty
donors and at the origin, so at the first receiver it has
zero advance. This forces
\[
                              I(XD)(a)=0.                    \tag{1}
\]
Consider the analogous grade-five deviation
\[
        A(C^2D(c))-I(X^2D)(c)-A(C^2d)\in F_5.
\]
Its only possibly nonzero read on a clean stage is one
common multiple of \(G_5(c)\), because \(P_0\) vanishes
there. At \(a\) the difference of the advanced inputs
contributes zero by causal firstness; at \(b\) only the donor
\(a\) can contribute (there is no repeated early clean
read, by the signed Radau chronology). Its contribution
is \(a\,I(XD)(b)\), by the already paid grade-four read
of \(A(CD(c)-Cd)\) at \(b\). No division by \(D(a)\)
was used. Eliminating the common \(w\)-coefficient gives
\[
 G_5(a)\bigl[I(X^2D)(b)-a I(XD)(b)\bigr]
                  -G_5(b)I(X^2D)(a)=0.                     \tag{2}
\]
The numerical order of the real clocks \(a,b\) is immaterial.

For the third equation use the original genuine row
\(\nu N^2\) from the signed Radau construction, where
\(N=A/(1-\xi)\). The original \(\nu N\) is supported through
physical 9, so this further advance is supported through 8.
It is genuine weighted order six (tests through grade five)
with density
\[
 J\sigma(r)=r^3(r-1)^3/6.
\]
Moreover, \(\nu N^2\) kills \(P_0\), since
\(AP_0\subset F_6\) and \(\nu N\) is genuine weighted
order seven. These are actual operator and model pairings
even in the numerical quiet-isolation coordinates; its
support before the isolated row leaves the original early
rows unchanged.

Put \(H=X(X-a)(X-b)\).
At every supported row of \(\nu N^2\) the exact numerical
identity \(D(c)H(c)=dH(c)\) holds: on dirty rows it uses
the original quadratic fit; the only clean possibilities
through 8 are the literal origin, \(a\), and \(b\),
where \(H=0\). The right side is in the true \(P_0\)
and the left is a genuine scalar model of degree at most
five. Thus the signed weighted moment gives, after the
nonzero common rescaling \(6(1-\xi)^6\),
\[
 \int_0^1 (1-X)^3(\xi-X)^3D(X)X(X-a)(X-b)\,dX=0.            \tag{3}
\]
This uses neither an assumed fourth clean clock nor positivity
of any original score.

## 2. Exact determinant at every ordered algebraic pair

The coefficient matrix of (1)–(3) on \(1,X,X^2\) is tested
with \(G_5\) replaced by the nonzero constant multiple
\(G=F/(X-\xi)\). To cover every algebraic orientation,
work first over rationals localized at a split prime
with the monic quintic \(D_5(\xi)/132\).
The preceding signed Radau determinant makes the monic
\(H_3\) well-defined there. Then impose the two monic
relations
\[
 H_3(a)=0,\qquad
 b^2+(c_2+a)b+(c_1+c_2a+a^2)=0.
\]
The second relation is the exact remaining quotient of
\(H_3(X)\) after removing the root \(a\).
Every original ordered pair \((a,b)\) with \(b\ne a\)
therefore specializes this finite free algebra.
After reducing the determinant to \(U_1(a)+V_1(a)b\),
its norm is
\[
 U_1(a)^2-(c_2+a)U_1(a)V_1(a)
                +(c_1+c_2a+a^2)V_1(a)^2 .
\]
For all five split residues at each of 479 and 1373 this
norm is coprime to \(H_3(a)\).
The verification uses the monic free basis (three powers
of \(a\), two powers of \(b\)); denominators of the
integrals, 132 and the actual Hankel pivot are units.
Thus the multiplication determinant of the original
three-by-three determinant is nonzero in characteristic
zero. This proves nonvanishing at every actual
\((\xi,a,b)\), not only absence of solutions over a finite
field. Equations (1)–(3) force \(D=0\), contradicted by
the genuine \(d_2=-c_2^2/2\ne0\) (here \(c_2\) is the
original stage-two clock).

Run §2's exact check with `python -B replay.py` (SymPy).
The original-grade and chronology transfers are written,
not native Lean.
