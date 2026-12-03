# Distinct norm factors at the fourth diffuse double pole

Keep the real restored three-copy rank-four fold, normalized
distinct initial labels \(0,1,r,u,v\), actual third and fourth
leading pivots \(a_2,a_4\ne0\), and literal double pole
\(J_0(v)=S_0(v)=0\) of the
[projective discriminant proof](../dirk14-three-copy-diffuse-projective-double-pole-cap/README.md).
The first four physical weights are live; the fifth at \(v\)
need not be. Keep the original separations and lifted height
guards, put \(t=G_r/w_r,\ k=G_u/w_u\), and assume
\[
           V_7 (r-6t)(r^2-6t)(r^3-6t)\ne0 .
\]
No reciprocal of the actual fifth weight or of the conjugate
third height is used.

Use the actual comparison functions and projective discriminant
\[
                 J=J_0(v)/v^3,\qquad S=kS_0(v)/v,\qquad D=k\delta/v .
\]
In the [common pole factor proof](../dirk14-three-copy-diffuse-common-pole-factor-cap/README.md),
\(C_7\) is the common degree-seven factor of the two norm
numerators. Away from \(C_7=0\) their remaining unguarded factors
are \(J_7\) in the first and \(R_9\) in the second, exactly the
normalized degree-seven and degree-nine factors fixed by the
executable. This leaf treats \(J_7=R_9=0\). It proves that any
actual simultaneous zero is a forbidden collision or has
\(\delta=0\). The projective theorem therefore excludes a next
reverse row. This does not treat \(V_7=0\), the matched heights,
or a different old bank.

## Actual orientation before projecting

Take a common rational denominator separately for each reduced
coefficient pair \(J=(J_0^*,J_1^*)\), \(S=(S_0^*,S_1^*)\) in
\(1,k\). The coefficient and norm denominators in the replay
divide products of the original guarded polynomials and \(V_7\).
In particular \(S\) includes the actual live \(k\); it has no
conjugate-height denominator. Both actual comparisons zero
implies the **same** orientation:
\[
                J_0^*S_1^*-J_1^*S_0^*=0 .
\]
This condition remains valid if either or both coefficient pairs
are zero; it does not divide by either pair.

Take the gcd of the three pairwise \(u\)-resultants of
\(J_7,R_9\) and the cross on the left. Ignoring the guarded
\(r^3-6t\), every root of the resulting necessary factor is on
one of
\[
\begin{split}
 A&=r^3-18r^2t+72rt-60t,\\
 B&=r^3-\tfrac65 r^2+\tfrac3{10}r-\tfrac35 t,\\
 C&=r^4+30r^3t-72r^2t+30rt+36t^2 .
\end{split}
\]
The proof below checks the original expressions, not the converse
of a resultant condition.

## The two linear-height relations

From \(A=0\) or \(B=0\) respectively,
\[
    t=\frac{r^3}{6(3r^2-12r+10)}
       \quad\text{or}\quad
    t=\frac{r(10r^2-12r+3)}6 .
\]
In the first case \(r\ne0\) proves the denominator nonzero in
the original equality. Substitute in \(J_7,R_9\). Their common
factors, apart from \(r=0,1\), are a single linear constraint in
\(u\) in each chart. Those give, respectively,
\[
        u=\frac{r(3r-5)}{5(r-2)}
            \quad\text{or}\quad u=\frac{5r-3}{5(2r-1)}.
\]
In both cases the actual linear equation has coprime constant and
linear coefficients in \(r\), so its zero leading coefficient is
not a possible original root.

On either of these two parameter curves, the monic third equation
has two explicit rational roots, obtained by exact factorization.
All rational denominators of the roots divide powers of the
earlier geometric guards, \(D_{10},V_7\), and the earned
substitution denominators. For each curve one root forces a
clock collision identically. For the other root, the gcd of
the two actual comparison numerators is computed in
\(\mathbb Q[r]\). Each factor divides an already guarded
factor, a literal clock difference, or the numerator of the
finite original \(D\). This is an exact simultaneous test in
one variable; neither conjugate-root orientation is discarded.

One must also account for roots **off** those two main parameter
curves. Divide both \(J_7,R_9\) by their polynomial gcd and
take the \(u\)-resultant of the two quotients. For each curve
this leaves four irreducible factors apart from \(r=0,1\).
The first quotient forces an additional linear equation in
\(u\), whose leading coefficient is coprime with the entire
quotient resultant. Substitute its unique \(u\). In each
of the four exact univariate quotients the executable checks
the original guards or the actual \(J,S,\delta,v\) data:
two factors have an original geometric/height guard zero,
one requires a different third root for \(J\) and \(S\),
and one with both tests zero has a literal collision.
The noncollision cubic factors are not excluded by a
numerical or nonreal filter; their failure is the actual
other-root test.

## The quadratic-height relation, including the double third root

The \(t\)-resultant of \(J_7,C\) forces
\(r(u-2)=3u^2/5-u\) apart from \(r=0,1\). The original
equation excludes \(u=2\), giving the guarded formula for \(r\).
Substitute it in \(J_7,R_9,C\). The common \(t\)-factor of \(C\)
with each necessary equation is
\[
                      t(u-2)^3+u^4/50-u^3/30 .
\]
The gcd of the two residual \(t\)-resultants only allows
\(u=0,2,5/3\) or a root of \(3u^2-10u+10\).
The first two are already excluded, \(u=5/3\) implies \(r=0\),
and the quadratic has negative discriminant. Thus the linear
\(t\) factor is paid. The monic original third equation really
has a **double** root on this curve. Its forced height and the
original coefficient expression for \(v\) give \(v=u\)
identically. This is again a collision of numerical labels,
not a deleted or relabeled physical row.

## Exact replay

The executable pins `b6ff1791` and recomputes the original
coefficient functions. The complementary common factor is
public at `5f1cddaa`; the projective endpoint is
`c1a49f5b`. All polynomial divisions, resultants,
and finite quotient comparisons are exact.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python -B replay.py | diff -u expected.txt -
