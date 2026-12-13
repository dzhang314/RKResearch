# The two-clean live-pool triple cannot have its weighted pole before the second clean

**Theorem.** Let an original real ordinary lower triangular
twenty-stage Runge–Kutta tableau have order fourteen and
\[
(e_6,\ldots,e_{12})=(12,14,15,16,18,19,20),\qquad \dim U=0,\quad f_5=3 .
\]
Take strict cyclic support \(R=\operatorname{supp}\xi\), hidden
cubic \(g|_R=0\), and a true \(M_2\) generator \(\xi m(C)\)
whose affine coefficient vanishes at an actual \(R\) clock
\(\rho\). Assume its three actual pole raws have a nonzero
signed \(\xi\)-pool, and there are exactly two ordinarily
weighted exterior cleans \(a,t\), in physical order.
Write \(\omega\) for the one ordinarily weighted pole raw.
Then physical \(\omega<t\) is impossible. In particular the
already restricted two-clean allocation must have both
unweighted pole peers before \(a\) and \(a<t<\omega\).
No placement of other rows is imposed, nor is \(t\)
assumed the last physical stage.

## 1. Actual Gauss profile and reverse moment budgets

Use the [active-pole census, §§1–4](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-active-pole-census/README.md)
and the [common hidden-cubic ingress, §1](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-reduction/README.md#1-common-hidden-cubic-and-raw-versus-pool-bounds).
Here grade is rooted size minus one and \(M_j=\operatorname{Ann}E_{13-j}\).
There are thirteen distinct singleton off-pole \(R\) clocks.
There are also four actual exterior raws: the literal first
unweighted ghost, the one nonfirst unweighted exterior
axis, and \(a,t\). The genuine \(v\in F_4\) has scalar profile
\(P\in\mathcal P_4\) on the off-pole \(R\) raws.
There is a single ordinarily weighted pole \(\omega\) with
nonzero contrast coefficient \(b_\omega P(\rho)\).
The three labels \(a,t,\rho\) are distinct and proper;
the others at the pole have zero ordinary weights.
The census's exact contrast moment (4) has support at
precisely these three available numerical labels and test
degree at most nine. Multiplication by their cubic hull
gives orthogonality to \(\mathcal P_6\), so
\[
                 (X-a)(X-t)(X-\rho)P(X)\ \propto\ L_7(X)
\tag{1}
\]
for the shifted Legendre polynomial on \([0,1]\). Its seven
roots are all simple in \((0,1)\) by positive-weight
orthogonality; in particular \(P\) is a quartic with
\(P(t)\ne0\). Rescale \(P,v\) together to make \(P\) monic,
the complementary quartic to \(a,t,\rho\).

The genuine ordinary \(b\odot v=\xi T_3(C)\in M_4\) is
paid within grade thirteen, with \(\deg T_3\le3\). Since
the unweighted pole raws have nonzero individual \(\xi\),
\(T_3(\rho)=0\), independently of the live signed pool.
The original covector
\[
                         h=b\odot P(c)-\xi T_3(C)
\]
has reverse grade four, model \(P\), and actual support only
at \(a,t,\omega\). Off-pole \(R\) entries cancel, both
unweighted exterior rows have \(b=\xi=0\), and the
unweighted pole entries vanish by the zero signed mark.
In particular the literal unweighted ghost contributes no
transpose term. If \(\omega<t\), \(h\) is zero at all
physical rows strictly after \(t\), even if a same-clock
unweighted pole raw is there.

Let \(B=A^\mathsf{T}\), \(D=I-C\), and
\(\mathcal J f(x)=\int_x^1 f\). On a reverse grade-\(j\)
covector, \(B\) advances the scalar model by \(\mathcal J\)
and advances \(M_j\) into \(M_{j+1}\). Indeed test on
\(E_{12-j}\); the transpose read \(b^\mathsf{T}p(C)A\phi\)
and scalar comparison \(b^\mathsf{T}\mathcal Jp(C)\phi\)
have budgets \(j+(13-j)=13\) and
\((j+1)+(12-j)=13\), and their exact scalar pairings agree
by Fubini. The mark advances by \(AE_{12-j}\subset E_{13-j}\).
Clock multiplier \(D\) similarly advances grade and acts
by \(1-x\) on the reverse scalar model. Thus
\[
                       (DB-BD-B^2)h\in M_6
\]
by \((1-x)\mathcal Jp-\mathcal J[(1-X)p]=\mathcal J^2p\).
The same reverse rule is used in the
[original reverse mask, §1](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-three-clean-first-proper-reverse-after-both-mask-design/README.md#1-actual-reversed-commutator-and-the-two-masks),
but no double-pole support assumptions are used here.

At the last actual possible support \(t\) the commutator is
\(-A_{tt}^2h_t\) by upper triangularity of \(B\);
\(h_t=b_tP(t)\ne0\). Its \(M_6=\xi\mathcal P_5(C)\)
entry is zero at the true exterior row \(t\).
Hence \(A_{tt}=0\), and the \(B\) reads of both \(h,Dh\)
are zero there. Their reverse errors are in \(M_5,M_6\),
also zero at \(t\). Dividing by its nonzero ordinary
\(b_t\) gives both exact scalar conditions
\[
                     \mathcal JP(t)=0,\qquad
                     \mathcal J[(1-X)P](t)=0 .
\tag{2}
\]
The grade budgets do not presume the weighted pole axis
belongs to \(E_7\), nor do they pair two grade-seven vectors.

## 2. The six noncentral Gauss receivers

With centered coordinate \(Y=2X-1\), the noncentral
roots of \(L_7\) are the six roots of
\[
              G(Y)=429Y^6-693Y^4+315Y^2-35.
\tag{3}
\]
The primitive polynomial (3) is Eisenstein at \(7\):
every nonleading coefficient is divisible by \(7\),
the constant is not divisible by \(49\), and
\(429\equiv2\bmod7\). Thus its roots are conjugate
over \(\mathbb Q\). If \(t\ne1/2\), transitivity
of the Galois group of its splitting field gives an
automorphism taking \(t\) to the largest of the seven
shifted Gauss roots. The other nominal labels remain
distinct, and the conjugated monic \(P\) remains
their complementary quartic. The integral in the
first equation of (2) is a rational polynomial in
the endpoints and coefficients, so that identity
would hold after the automorphism. But the
conjugated quartic is strictly positive above that
largest root up to \(1\), contradiction. Only the
algebraic scalar identity is conjugated.

## 3. The center receiver

Take \(t=1/2\). The other two nominal roots, the numerical
clean \(a\) and pole \(\rho\), are distinct from the center,
so their centered values \(u=2a-1,\ v=2\rho-1\) are distinct
nonzero roots of \(G\). Define the centered monic quartic
\(p(Y)=2^4P((Y+1)/2)\), precisely the complement of
\(\{u,v\}\) among the six roots of \(G\).
The two integrals of (2) become
\(2^{-5}\int_0^1 p(y)\,dy\) and
\(2^{-6}\int_0^1(1-y)p(y)\,dy\), respectively. Thus
\[
                      \int_0^1 p(y)\,dy=0,\qquad
                      \int_0^1 y\,p(y)\,dy=0 .
\tag{4}
\]

There is an automorphism of the rational splitting field
of \(G\) sending all six roots to their negatives at once.
To construct it, embed this field into
\(\overline{\mathbb Q}_7\) and choose any root \(\alpha\).
The Eisenstein field \(\mathbb Q_7(\alpha)\) has degree
six, \(v_7(\alpha)=1/6\), and residue field \(\mathbb F_7\).
The scaled polynomial
\[
                G(\alpha Y)/(429\alpha^6)
\]
has integral coefficients. Its \(Y^4,Y^2\) coefficients
have positive valuations \(1-2/6,\ 1-4/6\), respectively,
and its constant reduces to \(-1\) because \(G(\alpha)=0\).
Its reduction \(Y^6-1\) has exactly six simple roots
in \(\mathbb F_7\). By Hensel all scaled roots lift inside
\(\mathbb Q_7(\alpha)\) with distinct residues. The
automorphism of this field sending \(\alpha\) to \(-\alpha\)
exists because \(G\) is even and irreducible over \(\mathbb Q_7\);
it fixes the residue field. For a root \(\beta\), the
reduction of the ratio of its image to \(\alpha\) is the
negative of the reduction of \(\beta/\alpha\).
The unique root with that ratio residue is \(-\beta\).
Thus restriction gives the required automorphism on the
embedded rational splitting field. No local or global
extension of the unknown tableau coefficients is used.

Conjugating (4) by this simultaneous sign change gives
both integrals zero for \(p(-y)\) (the quartic is monic
and even in degree). Hence the same two integrals vanish
for its even part \(y^4+c_2 y^2+c_0\). The equations are
\(1/5+c_2/3+c_0=0\) and \(1/6+c_2/4+c_0/2=0\);
they give \(c_2=-4/5,\ c_0=1/15\).

Write the three squared roots of \(G\) as \(\tau_i\).
Their monic cubic has sum \(21/13\) and product
\(35/429\), from (3). Each \(\tau_i\) has degree three
over \(\mathbb Q\): its square root has degree six
and is quadratic at most over \(\mathbb Q(\tau_i)\),
and the displayed squared-root cubic has degree three.
If the omitted pair is \(u,-u\), then
\(c_2=u^2-21/13\), which would make \(u^2=53/65\)
rational. If the two omitted squares are distinct,
the remaining quartic is
\((Y^2-\tau_k)(Y+u)(Y+v)\) for the third squared root
\(\tau_k\). Its constant is \(-\tau_k u v\); squaring
gives \(c_0^2=\tau_k^2 u^2 v^2=(35/429)\tau_k\).
Thus \(c_0=1/15\) would make \(\tau_k=143/2625\)
rational. Both contradict the exact squared-root degree.
This closes \(t=1/2\) and with §2 the full physical
\(\omega<t\) orientation.

**Scope check.** The active-pole census already requires
both unweighted pole peers before \(a<\omega\) in the
two-clean allocation. Since \(a<t\), the only now
unexcluded orientation is \(a<t<\omega\) with those
two earlier peers. In this orientation the ordinary
entry \(h_\omega=b_\omega P(\rho)\ne0\) prevents the
last-support computation at \(t\); it is not erased
by a signed cancellation. No weighted-origin, other
rank tuple, or unrestricted DIRK14 conclusion is made.
The proof is analytic and uses no new selector or replay.
