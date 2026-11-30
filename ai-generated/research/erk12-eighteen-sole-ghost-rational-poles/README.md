# Base-square rational poles in the last sole-ghost ERK12 equality chart

**Result.** Work in the real sole-ghost width-eighteen ERK12 chart
\(g=2,d=d_2e_2,f_6=7,f_4=4,f_3=2\). Assume \(N\ge11\) effective
living head labels, and let \(v=Ae_2=wR(c)\) be its actual cubic
ghost column, rescaled to make \(R=X-\rho\) if affine.
The [column-square exit](../erk12-eighteen-sole-ghost-column-square/README.md)
gives \(v^2=wS_4(c)\), \(\deg S_4\le4\), on the living part.
If \(R\) is affine and does **not** divide \(S_4\) twice, the only
remaining possibility in this packet is
\[
 \quad S_4=R P,\quad \deg P=3,\quad P(\rho)\ne0,\quad
 \rho\text{ not effective},\quad
 N=12\text{ singletons},\quad 5\text{ distinct living dormant rows}.
\]
The five dormant rows include the two literal endpoints. The
constant-\(R\) and the affine \(R^2\mid S_4\) branches are not
implied by this result. It makes no claim about wider ghost
supports or the unrestricted stage lower bound.

Use the genuine flags and local rank of the preceding packets.
In particular \(F_5=\mathbb R e_2+wP_3\), \(F_6\) is that space
plus \(CwP_3\) and one unspecified extra direction, and the
genuine \(F_6\) is **not assumed terminal-zero**. The literal
endpoint axes are grade six and both living. A living dormant
row is one with \(w=0\). It may share an actual clock with
another physical row unless excluded in the argument.

## 1. The two valid primitive operations and exact residues

The genuinely paid head numerators \(P_1,P_2,P_3\), for
\(bw,bw^2,bRw^3\) on the \(N\)-head hull \(H\), have degree
caps \(N-11,N-9,N-6\), with \(P_1\ne0\), as shown in the
column-square packet. They are the actual local pools divided
by the corresponding \(1/H'\). The two exact polynomial
identities
\[
               R^2P_2=S_4P_1,\qquad R P_3=S_4P_2
\]
follow from \(wR^2=S_4\) at the living heads and the degree
bounds, without division at a possible effective \(\rho\).

For use below, if a head fit is \(w=P/Q\) away from any
listed actual exceptional fibre, the ordinary head pool on
such regular labels is \(QP_1/(PH')\). When the head hull is
disjoint from roots of \(P\), the formal rule with this
formula everywhere is exactly the residue rule supported at
the roots of \(P\) through degree \(N+\deg P-2-\deg(QP_1)\).
Compare the \(1/X\) coefficient in the partial fraction
expansion of \(QP_1 f/(PH)\). A repeated pole of \(P\) may
have derivative evaluations, and a nonreal pole is allowed
at this step. A test polynomial divisible by \(P\) makes
all those residues zero. In particular all later positive
tests divisible by \(P^2\) are valid without assuming these
virtual roots simple or real.

In a branch where \(v=wR=P(c)\) at every living head, any
mask \(C^j(P(c)-v)\) with scalar degree at most five and
head degree at most three is a genuine input after clearing
its true ghost coordinate by \(e_2\). On dormants it reads
\(c^jP(c)\). For \(j=1,\deg P\le3\) its grade is at most four,
so its advance is physically exact at every dormant since
\(F_5\) vanishes there. A first nonzero such row therefore
gives \(J[XP](u)=0\). Reverse, use the actual living weighted
reverse \(B_L^{-1}A_{LL}^{\mathsf T}B_L\). The scalar input
\((1-X)P(c)\) of degree at most four advances exactly at
dormants by the paid scalar rows through \(L_5\), and
\(Y wR(c)\) gives zero pure error at dormants because
\(h Y R(c) A\in L_5\). Thus at the first nonzero reversed
dormant read of the contrast, at original clock \(z\), the
exact scalar right primitive gives \(J_R[(1-X)P](z)=0\).
This is again a numerical backward test, not a full reverse
order theorem. Choosing unmarked \(P-v\) is likewise valid
on either side if its relevant physical endpoint value is zero.

## 2. A double pole cannot occur

Suppose \(P=S_4\) and \(P(\rho)\ne0\). There is no head at
\(\rho\) by \(wR^2=P(c)\), and \(w=P/R^2\) at all heads.
The exact identities give \(P_3=P^2P_1/R^3\), so
\(R^3\mid P_1\) and \(N\ge14\). Thus there is at most one
living nonendpoint dormant row. The residue rule on \(Z(P)\),
with \(Q=R^2\), is exact through at least \(m+7\), \(m=\deg P\).
For \(m\le3\), the positive test
\[
 X(1-X)P(X)^2\prod_{\xi\ {\rm distinct\ interior\ dormant}}(X-\xi)^2
\]
has degree at most \(2m+4\le m+7\), vanishes on all formal
residues and actual dormant reads, and has positive ordinary
integral. This is impossible. The same contradiction applies
at \(m=4\) if there is no actual interior dormant. Thus
\(m=4,N=14\) with exactly one such dormant \(u\), and the
residue rule is exact through degree eleven. Now
\(X(1-X)P(X)(X-u)\) vanishes on the combined scalar rule;
testing through degree four forces \(P(X)(X-u)\propto D(X)\)
by the \(\,X(1-X)\,\) Jacobi orthogonality.
Thus \(P\) is a quartic divisor of \(D\), and \(u\) is
an omitted fixed interior root.

No terminal-zero premise is needed for the final primitive.
Both
\[
           X(P(c)-wR(c)^2),\qquad
           (1-X)(P(c)-wR(c)^2)
\]
are genuine grade-five inputs after subtracting the ghost
coordinate using \(e_2\), since \(wP_3\subset F_5\).
They vanish on all living head rows. Pair either with any
real \(z\in F_6\); both actual products cost eleven,
so have zero output. The second input, together with
\(z_1=0\), isolates \(b_u(1-u)P(u)z_u=0\), hence \(z_u=0\).
The first then gives \(b_{18}P(1)z_{18}=0\).
Thus all grade-six pures vanish at those two actual rows.
The first strictly nonzero read of the left input pays
\(J[XP](u)\) (or 1 if there were no such earlier read),
nonzero by the fixed omitted-quartic gate. This closes
the double pole.

## 3. A simple pole is not effective

Suppose \(S_4=R P\), \(P(\rho)\ne0\), \(\deg P=m\le3\).
The exact polynomial identities give
\(R P_2=P P_1,\ P_3=P P_2=P^2P_1/R\).
In particular \(R\mid P_1\), hence \(N\ge12\).
If \(\rho\) were effective, the actual \(R\)-marked cube
pool would give \(P_3(\rho)=0\), so \(R^2\mid P_1\) and
\(P_1(\rho)=P_2(\rho)=0\). Then \(N\ge13\).

If its nonzero heads are uniform there, its ordinary pool
is zero and it takes at least two actual living head slots.
There can be at most one living nonendpoint dormant.
If its head is nonuniform, zero first and square pools
need at least three actual living head slots, hence no
living nonendpoint dormant. Indeed the local \(E_6\) bank
has rank at most three (constant, head, extra direction),
so at most three living rows at that clock, and two
different nonzero amplitudes with both moments zero would
each have zero pooled weight, forcing a singleton zero.
The ordinary pool of the triple may be retained at \(\rho\).

Use the residue rule with \(Q=R\): the formal value at
\(\rho\) is zero (since \(P(\rho)\ne0\)), and it is the
actual ordinary pool elsewhere on head. This rule on \(Z(P)\)
is exact through at least \(m+8\). In the uniform case there
is at most one extra nonendpoint dormant label after the
zero ordinary pool; in the nonuniform case the sole extra
possible label is \(\rho\). The same positive square test
\(X(1-X)P^2\) times at most one further squared factor has
degree at most \(2m+4\le m+8\). It vanishes on all residues
and actual scored nodes, contradiction. Therefore \(\rho\)
is not effective.

In the noneffective-\(\rho\) branch \(v=P(c)\) on all head
and the residue rule is exact through degree \(m+8\).
A constant \(P\) is immediately excluded by the nonzero
first anchored primitive. With \(M\) distinct dormant labels
including the two endpoints, the positive square test
forces \(m+2M>10\), or it has paid degree at most \(m+8\).
For \(m=1,2\) this forces \(M\ge5\).
For \(m=3\) it forces \(M\ge4\); if \(M=4\) the six-piece
hull factors give
\(P(X)\prod_{\xi\ {\rm nonendpoint\ dormant}}(X-\xi)\propto D(X)\)
by degree-eleven ordinary orthogonality after the two
endpoint factors. Then \(P\mid D\) and the first forward
primitive contradicts the fixed omitted-root gate.
Thus \(M=5\) in all remaining cases; together with \(N\ge12\)
and seventeen living rows this gives precisely \(N=12\)
singleton head rows and five distinct dormant singletons.
Moreover \(P_1\propto R\).

## 4. A linear fitted column cannot remain

For \(m=1\) ordinary residue exactness through degree nine
makes the scalar support hull inside the endpoint factors
\[
                 P(X)\prod_{j=1}^3 (X-u_j)\ \propto\
        E_4(X)=42X^4-84X^3+56X^2-14X+1 .
\]
It follows by testing the degree-six vanishing hull
through degree three: \(E_4\) is the unique corresponding
weight-\(X(1-X)\) orthogonal polynomial up to scale.
Its roots are simple and interior by the usual orthogonality
sign argument, so the nonendpoint dormants do not coincide
with the fitted root. If the first forward and first reverse
dormant clocks in the original coordinates are \(u,z\),
and \(P\) is proportional to \(X-a\), the genuine low
primitives of §1 give \(a=2u/3\) and \(1-a=2(1-z)/3\),
respectively. Thus \(u-z=1/2\). No two roots of \(E_4\)
differ by \(1/2\), by the fixed mod-11 degree-four
Bézout check for \(E_4(X)\) and \(16E_4(X-1/2)\).
This closes the linear fit.

## 5. A quadratic fitted column cannot remain

For \(m=2\), residue exactness is through degree ten.
Here \(P\) is squarefree and its roots are disjoint from
all five dormant labels. Otherwise a positive degree-ten
test would vanish on the entire combined scalar rule:
if \(P\) has a double root use only its square at that
root (enough also for its possible first derivative
residue); if a simple root coincides with a dormant,
do not repeat its squared factor, or use the existing
endpoint factor for a simple root at 0 or 1. In all cases
the test is \(X(1-X)\) times real polynomial squares,
and the repeated-root case can have only a real double
root since \(P\) is quadratic. Thus the first forward
and reverse nonendpoint dormant clocks \(u,z\) are
distinct, nonzero, not 1, and not roots of \(P\).

The degree-seven scalar hull vanishes on the formal
quadrature and hence its interior factor
\(P(X)\prod_{j=1}^3(X-u_j)\) is proportional to
\(D+\tau E_4\) for some scalar \(\tau\).
This follows by testing the hull through degree three,
and the two-dimensional space of degree-at-most-five
polynomials orthogonal to \(P_3\) with density \(X(1-X)\)
is spanned by \(D,E_4\). Its degree is five, so the
coefficient of \(D\) is nonzero. At the root \(u\),
\(E_4(u)\ne0\) because \(D,E_4\) are coprime by fixed
mod-13 degree-preserving Bézout. The first forward
primitive normalizes the fitted quadratic to
\[
                      P=X^2-aX+\frac23 au-\frac12u^2.
\]
Form the genuine scalar polynomial
\[
 Q(X;u)=\frac{D(X)E_4(u)-D(u)E_4(X)}{X-u}.
\]
It is quartic and divisible by \(P\), and the second
omitted node \(z\) is a root of the quotient \(W=Q/P\).
Write \(A(u,a),B(u,a)\) for the constant and linear
coefficients of the remainder of \(Q\) modulo \(P\),
cleared of rational denominators and divided by their
integer contents. They must both vanish.
The other exact primitive at original clock \(z\) is
\[
  0=\frac{J_R[(1-X)P](z)}{(1-z)^2}
    =\frac{(1-z)^2}{4}+\frac{(a-2)(1-z)}3
       +\frac12\left(1-a+\frac23au-\frac12u^2\right).
\]
Let \(G(u,a)\) be the resultant in \(X\) of this last
quadratic (primitive integer coefficients) and the
polynomial quotient of \(Q\) by \(P\) (similarly primitive).
It is a further necessary zero since \(z\ne1\) and
\(P(z)\ne0\). Lower-degree fiber quotients do not evade
the receipt: a common finite root makes the defining
specialized Sylvester determinant zero.

The companion exact replay obtains
\[
  {\rm Res}_a(A,B)=-3993\,E_4(u)^3 h_{24}(u),\qquad
  \deg {\rm Res}_a(A,G)=56.
\]
The primitive degree-56 second polynomial and \(h_{24}\)
are coprime: modulo 19 both degrees are preserved, with
leading residues \(-5,4\) respectively, and the supplied
exact Berezout identity gives 1. Thus \(E_4(u)\ne0\)
would force two coprime polynomials to vanish at \(u\),
which is impossible. This closes the quadratic fit.
The exact resultant construction is replayed in Python
SymPy; the stock Lean module checks the finite Bézout
and leading-coefficient statements for the replay residues.
