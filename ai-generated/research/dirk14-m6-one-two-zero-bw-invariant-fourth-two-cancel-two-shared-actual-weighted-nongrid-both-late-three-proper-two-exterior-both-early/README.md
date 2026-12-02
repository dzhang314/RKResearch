# Real DIRK14 M6 (1,2): both exterior heads cannot precede the fourth distinct weighted debut

**Scope.** The original real width-19 order-14 ordinary
DIRK of the [three-proper/two-exterior ingress](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-three-proper-two-exterior-ingress/README.md):
full \(E_{11}\), original M6 \((1,2)\), nonzero numerical
\(q\)-pools, nonlocal genuine \(d\), zero numerical \(bw\)
pools, \(F_4=U_f\), and \(h=e=2\) with two genuinely
mismatched proper shared heads. The two opposite ordinary
nonzero copies of the truly nongrid core clock are both
forward later than \(i_3\). In reverse, three fixed proper
weighted raws precede the second copy \(p\), and the tail
has exactly two separate ordinary-zero \(d\)-live exteriors
(\(\eta=2\)). We exclude both exterior raws occurring
strictly before the fourth distinct nonzero weighted debut.
This is separate from the no-exterior-before-\(p\) cases.
It does not exclude every interposed geometry.

Use the actual reflected \(y=1-c_{\rm forward}\) and
\(N=A^{\mathsf T}\), without scaling the nongrid
\(\zeta=1-\theta\). Let the first three proper
weighted clocks in physical reverse order be \(a,b,c\).
The third may or may not be the fourth distinct weighted
debut, depending on whether the first signed copy \(j\)
has occurred. The fourth distinct debut always precedes
the repeat \(p\). By the ingress, neither exterior can
precede the third distinct weighted debut; for the present
claim they are both strictly between the third and fourth.
Let their two distinct clocks be \(x_1,x_2\). Their raw
weights are zero, their \(d\)'s are nonzero, and their
clocks are distinct from every proper and from \(\zeta\),
even if one is at the reflected zero endpoint. The
terminal has \(y=d=0\).

## 1. If the fourth weighted debut is a proper

Then the first three distinct weighted nodes are
\(\{\zeta,a,b\}\), with the first copy \(j\) in any of
three positions. The fourth distinct debut is the actual
proper \(c\). Define
\[
 q_4(y)=y(y-\zeta)(y-a)(y-b),\qquad q_5(y)=(y-c)q_4(y).
\]
Use \(Ip(y)=\int_0^y p(t)\,dt\).
The ordinary degree-four true error \(N(vq_4)-vIq_4=dJ_2\)
is in \(M_5=dP_2\), without any \(\ell\) term. Before
\(c\), its true input advance vanishes on the chronological
prefix since every earlier weighted node is a root. So
\(J_2(x_1)=J_2(x_2)=0\) by the literal exterior \(d\)'s.
It cannot be identically zero: otherwise \(Iq_4\) vanishes
at the actual first three ordinary-live nonzero nodes and
also zero. Each is a root of \(q_4\), hence a double
root of its degree-five primitive, impossible. This
argument works even if the raw signed \(d_j\) at \(\zeta\)
is zero; its ordinary weight is nonzero.

By the paid ingress, \(N(vq_5)-vIq_5=dJ_3+\lambda\ell\)
has \(J_3\ne0\) and its precisely three roots are
\(\zeta,x_1,x_2\). As these are distinct, necessarily
\(J_3=\gamma(y-\zeta)J_2\) for a nonzero real constant
\(\gamma\). At the two actual earlier proper raws
\(a,b\), both signed ratios are nonzero and \(\ell=0\).
Use \(D_tJ_2(t)=-Iq_4(t)\) and
\(D_tJ_3(t)=-Iq_5(t)\) there. They imply
\[
 Iq_5(t)=\gamma(t-\zeta)Iq_4(t),\qquad t=a,b .
\]
There is no division by a signed ratio at the repeated
clock or by a possible zero projected primitive. Eliminating
\(\gamma\) yields an explicit fixed cubic in \(\zeta\):
\[
 B_{a,b,c}(Z)=(b-Z) Iq_{4,Z}(b) Iq_{5,Z}(a)
                   -(a-Z) Iq_{4,Z}(a) Iq_{5,Z}(b)=0 .
\]
The degrees are at most three in \(Z\) since each primitive
is affine in \(Z\). The arithmetic replay shows the
ingress cubic \(C_{a,b,c}\) and this new \(B_{a,b,c}\)
have unit leading coefficients and nonzero resultant
at both complete primes on **all 120** ordered proper
triples. Their characteristic-zero resultant is therefore
nonzero at any actual proper triple. This excludes the
present case without reducing an unknown tableau coefficient.

## 2. If the fourth weighted debut is the first copy

Then \(j\) follows all three true proper predecessors
\(a,b,c\) and both exteriors. Use the actual result
\(N\ell\in M_7^0=dP_4+\mathbb R\ell\) of the
[base geometry](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-proper-one-fit/README.md).
Write \(N\ell=dR_4+\alpha\ell\).
Because \(\ell\) is the nonzero difference supported on
the actual two copies, \(N\ell=0\) before the first
one \(j\) by triangularity. The five early actual
\(d\)-live distinct values \(a,b,c,x_1,x_2\) thus give
five roots of \(R_4\), so \(R_4=0\).
But \(N\ell=\alpha\ell\) would leave the equality
hyperplane \(\ker\ell^{\mathsf T}\) invariant under
\(A\). That hyperplane is a coordinatewise algebra
containing the unit. It would therefore contain
every rooted elementary-stage vector, contrary to
full \(E_{11}\). This argument does not require any
extra ordinary support or coordinate deletion.

## Replay and remaining cases

The standard arithmetic uses FLINT and expanded primitive
coefficients. Direct uses only the Python standard library,
four degree-proved clock probes of the literal integrals,
and padded determinants over complete prime fields.
Both replays independently recover the two fixed cubics
and certify their common-root exclusion. The fixed
degree-six proper hull has distinct roots and splits fully
at both primes. Every denominator is a rational unit;
there is no reduction of the free original roots
\(\zeta,x_1,x_2\). The replay additionally checks the
guards \(Iq_{4,Z}(a),Iq_{4,Z}(b)\ne0\) at all cubic
roots, while those guards in the proof already follow
from the literal equations. No compiler or numerical
fit is used.

A first exterior between third and fourth but the other
later, or an exterior between fourth and \(p\), is outside
this particular result. No claim is made on \(\eta=0,1\)
or a wider stage bound.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~

