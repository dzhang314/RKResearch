# Guarded rational hull for the moving all-proper regular mask

**Scope and result.** Use exactly the original moving all-proper
regular chart and two genuine primitives of the
[finite projection theorem](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-moving-all-proper-finite-mask-projection/README.md).
The scalar hull of those masks can be written with variables
\(a,\ S=t+u,\ B=tu\), eliminating the moving parameter and the
quartic coefficients without a determinant in the original tableau.
We get at most 333 possible first clocks \(a\), hence at most
333 possible \(\lambda\) values. These are necessary upper bounds,
not a list or an exclusion; a root of the hull need not lift
to a real original tableau. The moving weighted-origin allocation
is not covered.

## 1. Symmetric kernel and exact mask-coefficient inversion

Let \(L_7\), \(H\), \(W_\lambda=H-\lambda L_7\) have the
parent's normalization. Since \(W_\lambda(a)=0\) and \(H,L_7\)
are coprime, the proper moving guards are
\(a\ne0,\ L_7(a)\ne0,\ H(a)\ne0\), and
\(\lambda=H(a)/L_7(a)\). Introduce
\[
  K_a(X)=\frac{H(X)L_7(a)-H(a)L_7(X)}{X-a}
         =\sum_{i=0}^6 k_i(a)X^i .
\]
This is polynomial by the alternating numerator.
It has degree at most six in \(X\), and by symmetry
at most six in \(a\). Its leading coefficient
\(k_6=-[X^7]L_7\,H(a)\) is nonzero under the moving guards.

Write \(D=X^2-SX+B\). On real data the two later clocks are
distinct proper roots of \(D\), different from \(a\), exactly
when \(B\ne0,\ S^2-4B>0,\ D(a)\ne0\). Over the complex field
used below, replace the strict inequality by \(S^2-4B\ne0\).
The nominal condition is \(K_a=D P\) for the padded quartic
\(P(X)=\sum_{i=0}^4 p_i X^i\). Then the parent's \(G\) is
\(XP/L_7(a)\). So the two mask integrals are exactly
\[
     \sum_{i=0}^4\frac{a^i p_i}{i+2}
       =\sum_{i=0}^4\frac{a^i p_i}{i+3}=0 ,
\tag{1}
\]
after division by the nonzero \(a^2,a^3\), respectively.

The top three factor coefficients give
\[
  p_4=k_6,\qquad p_3=k_5+S k_6,\qquad
  p_2=P_2-Bk_6,\qquad P_2=k_4+S k_5+S^2k_6 .
\]
In (1) the matrix on \((p_0,ap_1)\) has rows
\((1/2,1/3)\), \((1/3,1/4)\) and determinant \(1/72\).
Writing \(M_j=\sum_{i=2}^4 a^i p_i/(i+j)\), the exact inverse
is \(p_0=-18M_2+24M_3\), \(ap_1=24M_2-36M_3\).
Equivalently,
\[
 \begin{aligned}
 p_1&=\alpha p_2+\beta p_3+\gamma k_6,\qquad
         (\alpha,\beta,\gamma)=(-6a/5,-6a^2/5,-8a^3/7),\\
 p_0&=\alpha_0 p_2+\beta_0 p_3+\gamma_0 k_6,\qquad
         (\alpha_0,\beta_0,\gamma_0)=(3a^2/10,2a^3/5,3a^4/7).
 \end{aligned}
\]
The remaining four factor coefficients, with (1) already paid, are
\[
  k_3=p_1-S p_2+B p_3,\quad
  k_2=p_0-S p_1+B p_2,\quad
  k_1=-S p_0+B p_1,\quad k_0=B p_0 .
\tag{2}
\]
These equations and the guards are an exact scalar hull: conversely
factor \(D\) into its two roots and multiply \(K_a=D P\)
by \(X-a\) to recover the nominal three roots and both integrals.
Here scalar integrals at complex endpoints are simply polynomial
primitive evaluations. This converse does not produce tableau data.

## 2. Split the actual linear leader, not its residue

The first equation in (2) is
\[
 B L=N,\qquad
 L=k_5+(2S-\alpha)k_6,\qquad
 N=k_3-(\alpha-S)P_2-\beta p_3-\gamma k_6 .
\]
The ordinary branch is \(L\ne0\), with \(B=N/L\).
For \(L=0\), \(S=(\alpha k_6-k_5)/(2k_6)\), and \(N=0\)
is equivalent under \(k_6\ne0\) to the univariate equation
\[
 \begin{split}
 E(a)={}&8k_6^2(k_3-\gamma k_6)
           -4k_6^2\beta(k_5+\alpha k_6)\\
        &-(k_5+\alpha k_6)(4k_6 k_4+\alpha^2k_6^2-k_5^2)=0 .
 \end{split}
\tag{3}
\]
Indeed on that line \(p_3=(k_5+\alpha k_6)/2\) and
\(P_2=(4k_6 k_4+\alpha^2k_6^2-k_5^2)/(4k_6)\).
Each term of (3) has degree at most 21 in \(a\).

For nonidentity evaluate at \(a=0\), which is only a test
of the polynomial, not an allowed clock. Here
\(K_0=(-H-14L_7)/X\), and the ordinary shifted Legendre
coefficients give
\[
 (k_6,k_5,k_4,k_3)(0)=(-48048,\ 164736,\ -221760,\ 147840).
\]
Thus \(k_5/k_6=-24/7,\ k_4/k_6=60/13,\ k_3/k_6=-40/13\),
\(S=12/7\) on this test line, and \(\alpha=\beta=\gamma=0\).
The normalized unreduced residual is
\[
       N/k_6=-40/13+(12/7)(60/13)-(12/7)^3
             =-904/4459\ne0 .
\]
Hence \(E(0)=8k_6(0)^2 N(0,12/7)\ne0\).
At a genuine exceptional \(a\), \(S\) is fixed and the
\(k_2\) equation of (2) has coefficient \(-k_6\ne0\)
on \(B^2\), because \(Bp_2\) contributes \(-B^2 k_6\)
and the other terms are linear in \(B\). Therefore
this branch has at most 21 clock values and at most two
\(B\) values for each of them.

## 3. The ordinary branch has three small cleared equations

Let \(U_i=p_i|_{B=0}\) for \(i=0,1\).
For \(j=2,1,0\), write the right side of its equation in
(2) minus \(k_j\) as \(E_{j0}+B E_{j1}+B^2 E_{j2}\).
The explicit coefficients are
\[
\begin{array}{c|ccc}
 j & E_{j0}& E_{j1}& E_{j2}\\ \hline
 2 & U_0-SU_1-k_2 & P_2+S\alpha k_6-\alpha_0k_6 &-k_6\\
 1 & -SU_0-k_1 & U_1+S\alpha_0 k_6 &-\alpha k_6\\
 0 & -k_0 & U_0 &-\alpha_0 k_6
\end{array}
\]
Hence form
\(F_j=L^2 E_{j0}+L N E_{j1}+N^2 E_{j2}\).
For the separate \((a,S)\) degrees, \(P_2,p_3\) have
bounds \((6,2),(6,1)\), \(U_0,U_1\) bounds \((10,2),(9,2)\),
and \(L,N\) bounds \((7,1),(9,3)\).
In the three columns of the table the respective bounds are
\[
\begin{array}{c|ccc}
2&(10,3)&(8,2)&(6,0)\\
1&(10,3)&(9,2)&(7,0)\\
0&(6,0)&(10,2)&(8,0).
\end{array}
\]
This gives \((24,6),(25,6),(26,6)\) for \(F_2,F_1,F_0\).
Also \(F_0(0,S)=448 L(0,S)^2\), since \(k_0(0)=-448\)
from \(K_0\) above and all \(p_0\) terms at \(a=0\) vanish.
In particular at least this polynomial is not identically zero.

The exact complex guard for this cleared system is nonvanishing
of
\[
    \Gamma=a H(a)L_7(a)\,L\,N\,
            (S^2L-4N)\bigl((a^2-aS)L+N\bigr).
\]
It is not the zero polynomial: as polynomials in \(S\),
the indicated nonconstant factors \(L,N,S^2L-4N\) and
\((a^2-aS)L+N\) have leaders \(2k_6,k_6,-2k_6,k_6\),
respectively. The real strict discriminant guard can be
retained after recovering candidates. No zero of \(\Gamma\)
is considered an ordinary solution, but the distinct \(L=0\)
branch has been handled in §2, not discarded.

## 4. Common-curve removal and the degree cap

The transcendence argument of the finite projection theorem
works over **complex** scalars in this hull: for a
transcendental \(a\), \(\lambda=H(a)/L_7(a)\) is transcendental,
since otherwise \(a\) would solve a nonzero algebraic-coefficient
polynomial \(H(X)-\lambda L_7(X)\). The generic 3-transitive
root action and exact cubic primitive in its proof apply to
polynomial primitive evaluations at complex \(a\) unchanged.
Thus there is no admissible complex point with transcendental
\(a\). At any fixed \(a\) with the guards, \(S\) ranges over
only finitely many sums of pairs of roots of the fixed nonzero
\(W_\lambda\).

It follows that any irreducible common curve factor of the
three \(F_j\) over \(\mathbb C\) divides \(\Gamma\).
Indeed a vertical component \(a=a_*\) outside the guard
would give infinitely many \(S\) at that clock. For a
nonvertical common factor not dividing \(\Gamma\), take
its resultant in \(S\) with \(\Gamma\) and its leading
coefficient in \(S\). They are nonzero, because the factor
and \(\Gamma\) have no common nonvertical factor. For
\(a\) outside a finite exceptional set the factor has at
least one \(S\) root and none of its roots is excluded by
\(\Gamma\). Taking transcendental \(a\) is impossible by
the preceding paragraph. This argument is over complex
curves and does not try to infer the guard from real
semialgebraic finiteness.

Divide out the common polynomial gcd over \(\mathbb Q\)
to obtain \(\widehat F_j\); no admissible point is lost
because its removed factors vanish only in the guard locus.
There are no further common factors over \(\mathbb C\):
for factors of positive \(S\) degree, Gauss's lemma gives
coprimality in \(\mathbb Q(a)[S]\), preserved by extending
its Bézout identity to \(\mathbb C(a)[S]\); for vertical factors use
the univariate gcd of all coefficient contents in
\(\mathbb Q[a]\). Division does not increase either
separate degree.

If \(\widehat F_0\) is a nonzero constant there is no
ordinary solution. Otherwise choose
\(\widehat F_1+j\widehat F_2\) with integer \(j\) so that it
shares no factor with \(\widehat F_0\) over \(\mathbb C\).
There is at most one bad \(j\) per irreducible factor of
\(\widehat F_0\), and at most 32 such factors by total degree.
Thus a choice exists among \(0,\ldots,32\); none is computed
here. The resultant in \(S\) of these two polynomials is
nonzero and has \(a\) degree at most
\(26\cdot6+26\cdot6=312\). If both are independent of \(S\),
their coprimality rules out a common \(a\) directly.
Otherwise specialization at an admissible common finite
\(S\) root forces the padded resultant to vanish, even if
some leading degrees drop. This bounds the number of
distinct ordinary \(a\) values by 312. Adding the
exceptional bound of 21 gives the asserted \(333\);
\(\lambda=H(a)/L_7(a)\) cannot increase this number.

## Verification and possible next exact check

Only the pinned moving finite-projection theorem and
written polynomial manipulations are used. No gcd,
elimination scan, or resultant was executed.
If a held exact computation is wanted next, the
exceptional branch is smaller: factor the explicit
nonzero degree-at-most-21 \(E(a)\) over \(\mathbb Q\),
discard only exact \(a H(a)L_7(a)=0\) factors, and test the
three degree-at-most-two \(B\) equations with \(S\) already
fixed in each factor field, with exact quotient and
Bézout checks. This would adjudicate that branch only;
a survivor still needs the real and remaining scalar guards.
Constructing a full ordinary candidate list from the
degree-312 ceiling is a separate, larger operation and
would not by itself exclude those candidates.
