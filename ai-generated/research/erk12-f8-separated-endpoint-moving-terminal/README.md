# Three genuine moving F8 terminal contacts, each barred at the next physical column

This gives three **exact real** regular solutions of the moving
[final scalar contact equations](../erk12-f8-separated-endpoint-active-terminal).
Two have strictly interior forward contacts and primal last
clock, and the third has signed/exterior clocks. Each can be
attached to an actual real strict dense-five F8 with the specified
source amplitudes. They are genuine terminal-contact solutions,
**not** ordinary order-twelve tableaux.

A separate necessary physical penultimate-column condition excludes
all three exact fibres, for arbitrary remaining distinct scalar
labels and signed masses. This is not a complete census of the
moving terminal equations. Other isolated/degenerate contacts,
rank loss of the actual fifth space, and other 20-stage
architectures are not excluded.

## Exact moving terminal roots

Write \(x,y,1\) for the three clean forward abscissae and \(r\)
for the primal clock of the last active scalar. The unscaled
clean horizon and the old repeat are \(\theta=1/x,\ y_F=y/x\).
The actual amplitudes from the separated forward geometry are
\[
 \omega=\frac{y^3(10x^2-15xy+6y^2)}{x^5},\qquad
 \nu=\frac{30x^2y-20x^2-60xy+45x+30y-24}{x^5}.
\]
These are the exact true \(J\)-ratios, including the modified
eighth row. Define \(M_3(X)= (X-x)(X-y)(X-1)\) and put
\(m=(1,\omega,\nu)\) on \(x_\ell=(x,y,1)\).
A basis of the genuine \(H_6\) is
\[
 h_0=XM_3,\qquad h_1=X^2M_3,\qquad h_2=Xp_2,
\]
where \(p_2\) is the degree-two interpolant of
\(p_2(x_\ell)=m_\ell/x_\ell\).
Use \(J_5(1-X)=-J_5(X)\) and put
\[
 B_*=\sum_\ell \frac{x_\ell J_5(x_\ell)}{m_\ell M_3'(x_\ell)} .
\]
The original undivided terminal equations on this basis are
\[
     B_* I_r h_j-rJ_5(r)\Lambda(h_j)=0,\qquad j=0,1,2 ,
\]
where
\(\Lambda(h)=\sum_\ell I_{x_\ell}h/[m_\ell M_3'(x_\ell)]\).
The three rational centers in `verify.py` have approximate
coordinates
\[
 \begin{split}
 &(0.5346460,\ 0.1179681,\ 0.3047972),\\
 &(0.3269222,\ 0.0652340,\ 0.1987107),\\
 &(-0.4302675,\ -0.0611509,\ -0.2843969).
 \end{split}
\]
Independent contraction on each disjoint \(10^{-103}\) box
uses the exact rational inverse of its midpoint Jacobian,
correction less than \(10^{-126}\), and derivative norm less
than \(10^{-88}\). All of \(B_*,J_5(r),x,y,r\) and amplitudes
are guarded; the contacts and the four clocks \(x,y,1,r\)
are distinct in these boxes. The executable root audit
constructs the true strict forward rows using the regular
four-dirty seed with \(a_F=1/4\) and the actual solved \(b_F\).
It checks every rank and collision guard of that construction,
the real eighth-row \(R_\theta=\mu J_\theta\), all 17 genuine
low derivatives and all 20 actual size-six clean-contact
identities. The forward existence uses the original algebraic
formulas; these enclosures are a separate audit. No physical
reverse solver was assumed to follow from existence of a
terminal root.

## Separate original penultimate-column veto

Assume the same full actual fifth cofactor and pure-old
correction as in the terminal theorem. Write \(q\) for the
true penultimate active scalar clock in reverse conventions,
\(u=1-q\) for its primal clock, and \(k=1-r\) for the last
active scalar. In the actual high adjoint, the penultimate
column can only be read from the last active scalar:
any silent endpoint beyond it has zero forward \(X\)-factor.
Thus its coefficient on every \(h\) must be the last scalar's
weight times its literal last-to-penultimate tap times
\(h(r)/r\), up to the fixed scalar normalization. By the actual
terminal construction this same observable is a nonzero
scalar multiple of \(B_h(q)\). The scalar factors used to
compare covectors are necessarily live by the distinct
genuine scalar weights and nodes. **The actual last tap
need not be nonzero**: if zero, \(B_h(q)=0\) for all \(h\),
which implies the same conditions below.

At all three regular roots the true terminal identity gives
\[
       (q-k)B_h(q)=\frac{I_u h}{u}
                   -\frac{I_r h}{r}\frac{J_5(u)}{J_5(r)} .
\]
Use the two actual combinations
\(G_j=h_jh_0(r)-h_0h_j(r)\) for \(j=1,2\). They have zero
last read \(G_j(r)=0\), and are a basis of that kernel
because \(h_0(r)\ne0\) throughout the certified boxes.
The original penultimate conditions therefore require
\[
        rJ_5(r) I_uG_j-uJ_5(u)I_rG_j=0 \quad(j=1,2).
\]
These are separate physical conditions beyond the terminal
rank. Both polynomials have the structural factors \(u\)
and \(u-r\): the primitive vanishes at zero and the two
terms coincide at \(r\). Neither is a candidate because
it is the discarded scalar endpoint or a repeat of the
true last scalar. No other factor is removed. At each
exact isolated terminal root, the two original quotients
have degree four and an outward-separated exact Sylvester
determinant, with respective values approximately
\[
        -7.86557324659268\cdot10^{-33},\quad
         1.54099345018100\cdot10^{-34},\quad
        -2.19190256067570\cdot10^{-12}.
\]
Each nonzero resultant forbids a common finite root over
the entire real line, not only on a chosen interior mesh.
The quotient construction and all determinant divisions are
checked in the rational isolating boxes. No donor-rank
failure or near-zero projected residual is used as a veto.

## Replay

`python3 -B verify.py --root | cmp - roots.log`

`python3 -B verify.py --penultimate | cmp - penultimate.log`

`sha256sum -c MANIFEST.sha256`

Requires Python 3 and python-flint. If copied, set
`RK_RESEARCH_DIR` to the canonical research directory
for the pinned exact forward builder. The penultimate
replay independently reconstructs all three root
enclosures before using any determinant.
