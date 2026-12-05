# A first exterior row after three cubic ghosts requires a singular third-ghost Radau pair

**Necessary conditions (real, scoped).** In the [remaining tight nonterminal singleton-quadratic chart](../dirk14-width-twenty-tight-one-clock-moving-cubic-singleton/README.md) of the original real width-20 order-fourteen ordinary DIRK tableau, the first three cubic ghosts are physical rows 2, 3 and 4. Normalize their clocks by the first cubic clock: write \(1,r,c\) for them, and \(q\) for the normalized first quadratic ghost clock.

1. The third cubic clock \(c\) is nonzero. In the nonsingular third-row case,
   \[
        c=-\frac{2r(1+r)}{r^2-6r+1},\qquad
                         5r^2-22r+5\ne0 .
   \]
   This case cannot have its first exterior row immediately after these three cubic ghosts (the fourth cubic ghost still later).
2. In the singular third-row case,
   \[
           5r^2-22r+5=0,\qquad c=\tfrac54(1+r).
   \]
   If its first exterior occurs before the fourth cubic ghost, its clock equals \(c\) and its actual diagonal is zero.

The case with all four cubic ghosts before the first exterior, and the displayed singular first-exterior residual, are not asserted impossible here.

## 1. Exact local scalar and marked identities

Divide the clocks and taps in this local calculation by the nonzero clock of the first cubic ghost. All the scalar primitive and pure-band identities below are homogeneous in the original clocks and taps (a grade-\(m\) pure weight is homogeneous of degree \(m\)); this is an algebraic normalization of local equations, not a change of the original tableau's order conditions.

Let original stages 1 and 2 have these normalized clocks \(q,1\), and stage 3 clock \(r\). The cited prior result gives \(q\ne0,1\), \(r\ne0,1,3,1/3\), and one actual quadratic defect supported on stage 1 with value \(q^2/2\) in the local normalization. The genuine Grade-three head is supported on the other four ghosts, each nonzero, and is a nonzero fixed multiple of their first-column taps. Normalize it for the local equations to equal that first column on the four cubic ghosts (zero on stage 1 and on the exterior). All original marks of this head remain genuine.

The first two cubic ghost rows and the scalar cubic error coefficient are
\[
\begin{aligned}
   t&=a_{21}=1/[2(1-q)],& a_{22}&=1-t,\\
   u&=a_{31}=-r^2(3-r)/[2(1-q)(1-3r)],&
   v&=a_{32}=-r^2(1+r-4q)/[2(1-q)(1-3r)],\
   a_{33}&=r-u-v,&
   k&=(1-q)(1-3q)/3 .
\end{aligned}
\]
Here the pure scalar identity on every cubic ghost is \(A\mathbf c^{\odot2}-\mathbf c^{\odot3}/3=k\mathbf h\) in the first-column normalization. The true \(F_4=\mathbb R\mathbf g+\mathbf h\mathcal P_1(C)\) implies
\[
                A\mathbf h=\mathbf h L(\mathbf c),\qquad
       (A\mathbf c^{\odot3}-\mathbf c^{\odot4}/4)_i=h_i U(c_i)
\]
on every cubic ghost, for affine polynomials \(L,U\). Their interpolation at the first two cubic ghosts uses exactly
\[
\begin{array}{ll}
L(1)=1-t,&L(r)=r-u-v+vt/u,\\
U(1)=\bigl(tq^3+1-t-1/4\bigr)/t,&
U(r)=\bigl(uq^3+v+(r-u-v)r^3-r^4/4\bigr)/u .
\end{array}
\]
All of these divisions are nonzero by the actual guards and heads.

## 2. The genuine third cubic ghost

Its clock \(c\ne1,r\) is not yet assumed nonzero. Let its actual three prior normalized taps be \(x,y,z\), with \(x\ne0\) by the true head support. Its diagonal is \(c-x-y-z\). The scalar quadratic, cubic and quartic defects at this row give the linear system
\[
\begin{pmatrix}
q-c&1-c&r-c\\
q^2-c^2-k&1-c^2&r^2-c^2\\
q^3-c^3-U(c)&1-c^3&r^3-c^3
\end{pmatrix}
\begin{pmatrix}x\\y\\z\end{pmatrix}
=\begin{pmatrix}-c^2/2\\-2c^3/3\\-3c^4/4\end{pmatrix}.
\]
The true marked extension \(A\mathbf h\) gives the additional equality
\[
                    ty+uz+(c-x-y-z-L(c))x=0.                 \tag{1}
\]

Define
\[
D_0=r(1+r)+c(3r^2-14r+3).
\]
The exact determinant of the scalar system is
\[
           -\frac{(r-c)(c-1)(q-1)(r-1)D_0}{6(r-3)}.
\]
Its three-column replacement determinants are used in the replay. In particular the first and third are
\[
\begin{aligned}
N_1&=c^2(r-c)(c-1)(r-1)
                      \bigl(c^2-2(1+r)c+6r\bigr)/12,\\
N_3&=-\frac{c^2(r-c)(c-1)^2(q-1)
                            \bigl((r-3)c-3r+5\bigr)}{12(r-3)} .
\end{aligned}
\]

If \(c=0\), the scalar right-hand side is zero; having \(x\ne0\) therefore requires a zero determinant, so \(r=-1\). In that case \(u=-t\), \(v=q/[2(1-q)]\), \(L(0)=q/[2(q-1)]\). The first two scalar equations determine \(y-z=-qx\) and the diagonal \(4x(q-1)/3\). Substituting these into (1) gives \(4x^2(q-1)/3=0\), impossible. Thus \(c\ne0\).

### Nonsingular third row

For \(D_0\ne0\), solve the scalar system by Cramer's rule and substitute into (1). The exact residual factors as
\[
 -\frac{3c^2(r-c)(c-1)\bigl(c(r^2-6r+1)+2r(1+r)\bigr)^2}
             {4(q-1)(3r-1)D_0^2}.
\]
The guarded nonzero factors imply
\[
                      c=-2r(1+r)/(r^2-6r+1).
\]
The denominator cannot vanish since with \(r^2-6r+1=0\) the numerator \(2r(1+r)\ne0\). Also \(r+1\ne0\) since \(c\ne0\). Substitution into \(D_0\) gives
\[
D_0=-r(1+r)(5r^2-22r+5)/(r^2-6r+1),
\]
so \(5r^2-22r+5\ne0\). The normalized quadratic interpolant of the three actual head ratios \(h_i/h_2\) is next needed. The first two ratios are \(1,u/t\); the third is \(x/t\) from the above scalar system. Substitution gives
\[
 H(X)=\frac{4r^2+4r^3+(-8r+16r^2-8r^3)X+(1-r-r^2+r^3)X^2}
                  {(1-3r)(r^2-6r+1)} .                      \tag{2}
\]
The replay checks all three actual evaluations directly.

### Singular third row

If \(D_0=0\), consistency requires \(N_1=N_3=0\). With \(c\ne0,1,r\) this gives
\[
       c^2-2(1+r)c+6r=0,\qquad (3-r)c=5-3r .
\]
Substitute the second into the first, obtaining \(5r^2-22r+5=0\), and \(c=5(1+r)/4\). Still no inversion of \(D_0\) is used. Solve just the first two scalar equations for \(y,z\) in terms of \(x\); their determinant is \((1-c)(r-c)(r-1)\ne0\). Reduce (1) by the genuine scalar relation \(5r^2-22r+5=0\). Its quadratic coefficients in \(x\) become
\[
          A=(q-1)(5r-7)/45,\quad
          B=5(r+1)/18,\quad C=5(7r-5)/[72(q-1)] .
\]
Here \(A\ne0\) (the candidate \(r=7/5\) is not a root), and the exact discriminant vanishes modulo \(5r^2-22r+5\). Thus this true residual has just the double root
\[
                 x=-5(3r-5)/[16(q-1)],\qquad x/t=5(3r-5)/8 .
\]
The normalized quadratic interpolant of the same three actual head ratios in this singular case is
\[
                 H(X)=\bigl((15r-57)X^2+(90-30r)X+15r-25\bigr)/8. \tag{3}
\]
All interpolations and specializations are checked in the exact replay.

## 3. The first exterior after exactly three cubic ghosts

Suppose the first actual exterior row comes before the fourth cubic ghost. Its clock \(T\) is nonzero by the earlier singleton reduction. Its physical prefix consists of the first quadratic ghost and exactly the three cubic ghosts, and the actual tap to the first quadratic ghost is zero. On the three preceding cubic ghosts the cleared head values are the common nonzero factor \(h_2\) times \(H(1),H(r),H(c)\), given by (2) or (3).

The genuine \(A\mathbf h\) and \(A(C\mathbf h)\) vanish at this exterior row. Thus the ghost contributions of scalar polynomials \(H\) and \(XH\) vanish; their actual scalar primitive errors are also zero there by their degree at most three. With its diagonal \(d\), we get
\[
                           d H(T)=JH(T),\qquad
                           d T H(T)=J(XH)(T),
\]
where \(J P(T)=\int_0^T P(x)\,dx\). The scalar polynomial \(V(X)=(X-1)(X-r)(X-c)\) is zero at all preceding cubic ghost inputs, so its true scalar primitive gives \(d V(T)=JV(T)\). Hence the following polynomial equations hold without dividing by \(H(T)\), \(V(T)\), or assuming distinctness of \(T\) from any earlier clock:
\[
                  T JH(T)-J(XH)(T)=0,\qquad
                  JV(T)H(T)-V(T)JH(T)=0.                   \tag{4}
\]

In the **nonsingular** case substitute (2) and its true formula for \(c\). After removing nonzero denominators and the common factor \(T^2\), the resultant in \(T\) of these two exact polynomials, with the primitive numerator normalizations specified by the replay, is
\[
 576r^6(r-3)^2(r-1)^4(r+1)^2(3r-1)^2(5r^2-22r+5)^2 .
\]
Every factor is nonzero from the earlier actual guards (including the nonsingular third-row guard). Thus (4) has no common real or algebraic value of \(T\), excluding this entire exactly-three-prior chart in the nonsingular branch.

In the **singular** case let \(P_5=5r^2-22r+5=0\). Reduce the first expression of (4), divided by \(T^2\), using (3). It equals
\[
 \frac{(5r-19)T^2+(60-20r)T+30r-50}{32}
                =\frac{5r-19}{32}(T-c)^2\pmod {P_5}.
\]
Its coefficient \(5r-19\ne0\), and \(T\ne0\), so \(T=c\). The same true interpolation gives \(JH(c)=0\) modulo \(P_5\), while \(H(c)=5(3r-5)/8\ne0\). Thus the actual diagonal \(d=0\). Since \(r\) satisfies \(5r^2-22r+5=0\) and \(c=5(1+r)/4\), the two preceding clock ratios are precisely the Radau interior pair for the interval from zero to this clock (their sum is \(4c/5\) and product \(c^2/10\)). This description is not a claim of feasibility, nor does it assume an actual quadrature with any sign prior to the scalar equations.

## Replay and scope

The exact symbolic replay checks these determinant, Cramer, perfect-square, interpolation and resultant identities in two modes (native determinant/resultant versus explicit determinant and Sylvester determinant, with independent linear elimination). Its guarded substitutions and singular polynomial reductions are part of the written proof. No global stage improvement or Lean-native theorem is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
