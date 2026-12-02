# Exact rational 20-stage ERK of order eleven with an off-mesh forward contact

This is a strict **20-stage, exact ordinary-order-11** rational
tableau. It does not improve the real stage bound for order
11 or 12. Unlike the previous
[two-on-mesh-contact splice](../erk12-f9-one-old-contact-twins-eleven),
the literal full forward horizon is **not** a scalar label.
The only nonorigin forward fold now uses the literal forward
midpoint. The regular scalar defect space has true quartic
rank three, and the stationary fourth-row tap at this rank
drop is rational. Both independent exact rooted recursions
pass all 3,047 conditions through 11 and identify 2,880
nonzero size-12 discrepancies. The first is the chain, with
exact defect \(1412790781673/509105279434752000>0\).

## Physical chronology and quadrature

Use the actual rational nine-stage forward bank with its
degree-four row decoder \(D_F\). Scale its clocks by
\(\rho=4/3\). Its
[exact source](../erk12-twenty-f9-r4-radau-eleven/profiles.py)
is pinned in the builder. The three true forward evaluations
at \(X=0,\rho/2,\rho\) are literal stage evaluation on
the actual rows, and \(I_XD_F\) is their literal incoming
row. The independent forward replay checks every size-at-most-five
decoder identity, both true size-six basis profiles, and
the combined eligible size-seven rank. Specifically,
\[
\begin{split}
 K_\rho(X)&=X(X-\rho)(2X-\rho),\\
 H_6&=K_\rho\langle 1,(2X/\rho-1)^2\rangle,\qquad
 H_6+H_{7,\mathrm{eligible}}=K_\rho P_3 .
\end{split}
\]
Here an eligible size-seven tree has no child of size six.

Use eleven distinct reflected scalar labels, in reverse
chronology
\[
 T=(1/8,\,2/5,\,2/3,\,0,\,1/2,\,1/4,\,3/4,\,7/8,\,3/5,\,1/3,\,1).
\]
The label set is invariant under \(T\mapsto1-T\). The
monic eleven-site nodal polynomial is odd about \(1/2\),
so its integral on \([0,1]\) is zero. Take actual cardinal
weights \(\lambda_i=g_i/\prod_{j\ne i}(T_i-T_j)\), where
\(g_i=\int_0^1\prod_{j\ne i}(T-T_j)\,dT\). Cardinal
division therefore gives exactness through degree 11.
All numerators are nonzero and \(|\lambda_i|>1/200\).
The terminal labels \(k=1-\rho/2=1/3\) and \(1\) are
not regular. The horizon \(a=1-\rho=-1/3\) is absent.

The signed old block has two actual positive rows, origin
and Euler at \(b=1/4\), and their two identical negative
partners. These are **old reverse** rows, not extra forward
evaluations. The scalar labels 0 and \(b\) are their physical
mates. The normalized transpose uses additive equal-clock
gauges to make the old negative columns exactly match the
normalized scalar ones, with opposite changes on their
equal-profile old positive partners. These gauges preserve
every actual reverse word by induction: equal old histories
have equal values, and the two tap changes are opposite.

At the primal forward attachment let \(E\) evaluate \(D_F\)
on the reflected suffix clocks \(X=1-T\), including the old
rows, and use the incoming forward part
\((I-SE)D_F\), where \(S\) is the signed reverse transpose.
Here \(I\) denotes pointwise integration from 0 to the
suffix clock, rather than an identity matrix. The two
normalized column equalities give true same-row folds of the
old negative rows into their scalar mates. The last two
scalar incoming rows are literal primal forward origin and
midpoint: the last scalar is earlier than every suffix
row in primal chronology, and its original reverse row
has no tap at the penultimate. The replay remaps **every**
outgoing coefficient through the four row equalities and
adds their output weights. The realized count is
\(9+4+11-4=20\) distinct strict rows, with 13 nonzero
physical output weights. In particular, the old scalar
origin and \(b\) mates are not dormant receivers.

## Actual lower words and two size-six source payments

Use normalized \(Y=T/b\) and causal primitive \(L\) with
physical primitive \(bL\). With \(s,t,r\) the initial
three \(Y\) values and \(\eta=4s/3-2\), put
\[
 d=LY-Y^2/2,\quad e=LY^2-Y^3/3,\quad f=Ld,\qquad
 \gamma_i=\frac{g_i(T_i-a)}{g_0(T_0-a)} .
\]
All first nine regular \(d_i\) are zero, while old Euler
has \(d=-1/2\). The actual old tap at each regular is
therefore \(-2f_i\). Choose
\(f_s=-s^2/4,\ f_t=-t^2(3s-2t)/(4s),\ f_r=1\).
These give the actual \(Y,Y^2\) reads on the first two
rows; on the third the two actual new taps pay both
reads. Set \(F\in P_2\) by interpolation of \(\gamma f\)
at those three labels. On regular rows the original
\(e=\eta f\), and on old rows \(e=(2/3)d\).
At the actual fourth regular, \(Y=0\), set its tap
from the third regular to the exact value
\[
                       z=2661593175/19957345954.
\]
The actual two earlier nonzero taps then pay \(Y,Y^2\).
This is a receiving scalar origin, not an assumed
sterile zero. Let \(G,H\in P_3\) interpolate
\(\gamma(LY^3-Y^4/4),\gamma Lf\) on the first four
regulars. All subsequent regulars can solve these
four actual reads on the earlier
\((Y,Y^2,Y^3,f)\) frame: the first three nonzero
labels give the pure Vandermonde, and \(f\) is nonzero
at the actual fourth zero.

The true scalar quartic polynomial span is
\(\langle F,YF,G,H\rangle\). Its affine determinant
in \(z\) vanishes at the stated exact value, with a
nonzero rank-three minor. Indeed the \(z\) variations
of \(G,H\) are proportional to the same fourth
cardinal polynomial, so the determinant is affine.
For the remaining true length-five tests use earlier
donor inputs \((Y^4,Yf,G/\gamma,H/\gamma)\); the last
three have zero old values, by subtracting a multiple
of the actual \(d\) where necessary. All other
primitives through length five already follow from
these and the preserved lower reads, and genuine clock
prefixes need no new solves. The replay also checks
every original word without relying on this reduction.

At each of the final two regulars use actual null
directions of the four-column frame, with one on each
extra earlier regular and compensation on the first four.
Compensate row sum at the original origin. On both final
receivers there are three independent directions on the
chosen three new reads. The fourth original read is
dependent, and its right-hand side compatibility is
checked explicitly, rather than divided by a singular
determinant. If \(D_0,D_1\) are the two actual fifth
debts against \(K_\rho\) and \(K_\rho(2X/\rho-1)^2\), and
\(c_8=(2(1-T_8)/\rho-1)^2\), first kill \(D_1-c_8D_0\)
using the genuine penultimate actions, then \(D_0\)
using the last. The source ratio difference is
\(3201/6400\); both first source coefficients are
nonzero; both rank-three solves use the same live
action minor up to scaling. Every equality is over
the rationals. The exact replay checks all 63 actual
words through length five.

## Why the off-mesh count preserves the genuine rooted calculation

A true rooted profile with all children of size at most
five has the forward discrepancy
\(h_\tau=g_\tau-D_F\Phi_{\tau,F}\), where \(g_\tau\)
is its nominal monomial. The attachment gives the
actual incoming suffix error
\((SE-I)h_\tau+Se_\tau\), where \(e_\tau\) is its
actual suffix derivative error. Through ordinary eleven
there is at most one child of size six or more. Along
its unique large path, expand this one-error recursion
and transpose against the actual reverse row. Nominal
terms cancel by continuous Fubini and degree-11
quadrature. At each internal junction the paired source
is \(h_{\rm parent}-P I h_{\rm child}\), with \(P\)
the genuine nominal sibling product of degree \(m\).
It vanishes at all three literal forward contacts,
including the off-mesh one, by the actual stage
evaluation and incoming identities. Highest nominal
terms cancel, so its quotient by \(K_\rho\) has degree
at most \(2+m\).

For the nine regular sites with nodal \(E_9\) there is
the exact weight identity
\[
   \lambda_i K_\rho(1-T_i)
         =-\,2g_i(T_i-a)/E_9'(T_i).
\]
The unused actual scalar labels \(k,1\) are killed
by \(K_\rho\), even though the other zero \(a\) is off
mesh. The two equal old signed copies cancel for all
actual words. All original lower regular defects
multiplied by \(\gamma_i\) are in \(P_{\ell-1}\) for
length \(2\le\ell\le4\). At an internal junction
\(m+\ell\le4\), so the leading degree is at most
\(2+m+\ell-1\le5\). At the bottom, its true size \(n\)
allows quotient degree \(n-4\); if \(\ell\le4\), the
total is at most \(n+\ell-5\le6\). Both are less than
the leading degree 8 at nine sites, and hence vanish.
The sole remaining budget is size six against length
five, exactly the two genuine payments above. This
agrees with the independent **exact rational** rooted
census on the constructed literal arrays.

## Cold replay

Only Python 3 standard-library rational arithmetic is
used. When outside the repository, set RK_RESEARCH_DIR
to canonical ai-generated/research.

    sha256sum -c MANIFEST.sha256
    python3 -B fixture.py | cmp - fixture.log
    python3 -B front_check.py | cmp - front.log
    python3 -B physical.py | cmp - physical.log
    python3 -B physical.py --emit | cmp - tableau.json
    python3 -B trees.py | cmp - trees.log
