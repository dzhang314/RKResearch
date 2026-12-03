# One shared high scalar moment fails on the fixed F13 two-Jacobi head

This closes a specific **fixed-forward, six-distinct-live
offsite raw attachment chart** for order twelve. It assumes
the actual non-pure terminal-one second-deviation law of
the [exact 19/10 control](../erk12-f13-true-jacobi-delayed-ten),
and its scalar rule through degree eleven with the same
twelfth moment offset \(\xi=\int_0^1 X(1-X)J_5^2\).
The other five raw clocks and all chronological transport
taps may vary. It does not exclude zero/repeated/raw-contact
stages, a different second deviation, a changed forward
head, or the nineteen-stage stage-count problem.

## 1. Necessity on original trees

Use the actual four primitive modes \(q_\alpha\), old
coefficient responses \(\mu_s^\alpha\), and final old
decoder \(D\) from the exact anchor. Write \(\ell_s\) for
the old evaluation cardinals, \(K\) for their degree-seven
nodal polynomial, and \(N_5\) for the nodal polynomial of
the five nonterminal raw nodes. The old and raw clocks
are all distinct, all raw output masses \(\lambda_i\)
are nonzero, and the strict raw terminal has clock \(1\).
The assumed covectors are \(\lambda B=\lambda(1-C)\)
and \(\lambda(1-C)B=\lambda(1-C)^2/2+d\),
where
\[
 d_i=\frac{\tau}{K(c_i)N_5'(c_i)}\qquad(c_i\ne1),
 \qquad d_{\rm term}=0,\qquad \tau\ne0 .
\]
All clocks here are physical. The displayed expression
is precisely \(p=X-1\) cancellation on the nonterminal
clocks of the degree-six raw nodal polynomial; nothing
is divided by \(p(1)\).

In this chart assume the six pure and four paired low
moments of the original lower two modes as in the
anchor. They are automatic for its raw actuator formula.
The two delayed pure moment identities through mark four
are necessary for order twelve: take a safe size-seven
linear combination as child, and mark its parent with
\(0,\ldots,4\) leaves. The safe size-seven decoder
discrepancy and raw discrepancy vanish identically.
The two actual late contrast columns have full independent
rank there, so subtraction of the paid lower ones
separates each delayed mode. In notation
\(L_\alpha=\sum_s\mu_s^\alpha\ell_s\), the pure identities
are
\[
 \sum_i\lambda_i c_i^m U_i^\alpha
   =\sum_s b_s s^m\mu_s^\alpha,\qquad 0\le m\le4.
\]

The *paired* equations at marks zero and one are also
necessary. For either mark, take the same parent with
the safe size-seven child and then two unary parents
(total size ten or eleven). The first reflected read
is canonical. Moving the next canonical primitive by
Fubini leaves \(d\) acting on the actual marked parent
source; all canonical brackets are paid by the pure
and scalar identities. Since the safe child has zero
decoded and raw discrepancy, the marked parent
source is
\[
 C^m U^\alpha+\sum_s s^m\mu_s^\alpha E\ell_s
\]
modulo the safe nodal terms \(E(K\mathcal P_m)\) and
the paid lower pair. The nodal terms are killed by the
displayed \(d\)-law, and actual safe size-seven late
read rank two separates \(\alpha=3,4\).
The marks zero and one follow individually from
literal original trees, not from a nominal span.

## 2. The common scalar moment

Let \(W_\alpha\) be the polynomial of degree at most
four interpolating \((U_i^\alpha+L_\alpha(c_i))/K(c_i)\)
on the five nonterminal raw clocks. The mark-zero
paired equation removes its degree-four coefficient
by the barycentric identity. For mark one,
\[
 C U^\alpha+\sum_s s\mu_s^\alpha E\ell_s
 = C(U^\alpha+EL_\alpha)
       -EK\sum_s\mu_s^\alpha/K'(s),
\]
so the degree-three coefficient vanishes as well.
Thus \(W_\alpha\in\mathcal P_2\) exactly. No sign of
the physical masses or position inside \([0,1]\) is
used in this step.

Let \(\widehat I\) be the combined literal scalar
quadrature and \(I=\int_0^1\). Test the pure equations
with \((1-X)X^i\), \(0\le i\le3\). The terminal drops
out, the old sites have \(K=0\), and
\((1-X)X^iL_\alpha\) has degree at most ten.
Consequently the genuine necessary equations are
\[
 \widehat I((1-X)K X^i W_\alpha)
                      =I((1-X)X^iL_\alpha).
\]
Define \(t_j=\widehat I((1-X)KX^j)\).
The values \(t_0,\ldots,t_3\) are actual continuous
moments; \(t_4=I((1-X)KX^4)-\xi\) since \(K\) is
monic and the degree-twelve coefficient is \(-1\).
The only later scalar in these equations is \(t_5\).
The same three-by-three Hankel system determines the
coefficients of \(W_\alpha\) using \(i=0,1,2\);
its determinant and both highest coefficients stay
nonzero on the exact root enclosure. Thus the last
row determines \(t_5\) separately from each delayed
mode. The outward enclosures of the two targets are
disjoint, separated by more than \(2.81\cdot10^{-9}\).
This rules out a full order-twelve attachment in the
specified chart independently of the raw mesh.

The two targets were obtained from actual old coefficient
profiles and arbitrary scalar moments \(t_5\), not from
assuming any privileged value for the unfixed moment.
Neither can be used as an exclusion when the forward
fixture moves. At order eleven the fifth pure moment of
a delayed mode is not itself forced, so this argument
does not rule out all order-eleven attachments.

## Replay

Python 3, python-flint, and the hash-checked exact anchor.
Set RK_RESEARCH_DIR for an out-of-tree replay.

    set -o pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log
