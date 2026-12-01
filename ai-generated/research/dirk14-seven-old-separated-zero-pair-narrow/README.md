# Narrow physical final clocks fixed by the true double-h relation

This is a new exact **scalar ingress**, not a completed
DIRK. Instead of moving earlier radii near the excluded
wide pair, enforce the actual regular relation of the
[double-h proof](../dirk14-seven-old-separated-zero-pair-asymmetric-double-h/README.md):
\[
           v=\frac{2yz(y+z)}{6yz-y^2-z^2}
\]
at the third-last ordinary reverse clock. The choices
\(y=1/3,z=2/3\) give \(v=4/7\) and
\(6yz-y^2-z^2=7/9>0\).
Their centered \(U\)-coordinates, from third-last
to last, are \(+1/7,+1/3,-1/3\). The three are
distinct proper clocks, not another gauge of the
wide-tail geometry.

## Exact new free scalar parameters

Let \(T(U)\) be the monic cubic with those three
committed \(U\) roots (or their continuously varying
values from any admissible \(y,z\)). Let \(P(U)\)
be the monic hull of the other six ordinary proper
labels. The original eleven visible scalar sites
are the roots of \(B(U)T(U)P(U)\),
\(B(U)=U^2-1\). Their true degree-thirteen scalar rule
is secured by the three exact moment equations
\[
                 \int U^k B T P\,d\mu=0,\quad 0\le k\le2
\]
with normalized uniform measure. For fixed
\((y,z)\) and freely chosen coefficients of
\(U^3,U^4,U^5\) in \(P\), solve these equations
for its three lowest coefficients. Their
exact coefficient determinant at the fixture is
\(290816/289460658375\ne0\). Thus there are five
local scalar shape controls including \(y,z\),
and every one of them keeps the causal \(v\) formula
and the original scalar moments. Distinct simple
proper sites and all strict scalar guards persist in
a neighborhood by the simple-root property.

An explicit exact allowed initial scalar rule has
the first ordinary radii \(5/9\), a center, and
the remaining reflected radii
\(\sqrt{80635/107913},1/7,1/3\).
Its literal ordinary order is
\[
  +5/9,\ -5/9,\ 0,\ +\sqrt{80635/107913},\
  -\sqrt{80635/107913},\ -1/7,\ +1/7,\ +1/3,\ -1/3.
\]
The separate proper co-site \(U_*\) is found from the
true six-tail affine moment as in the earlier proof.
The replay checks all visible cardinal weights live,
old/helper separation, the original three-restore
evaluation pivot, and a nonzero quadratic-kernel
minor and actual co-site cofactor. There are no
moving ordinary node collisions.

## The remaining four scalar equations

The last three actual \(h/w\) values are determined
by the local \(D_0,d,D_2,D_3\) contacts. For the
third-last one, use the un-divided cubic contact
\(C(v) H_v+I_v=0\) with live \(C(v)\) at this
fixture. The new \(Q\) is live; on the fixed tail
relation it is the exact \(yz(4v-5(y+z))\) in
normalized units. The quadratic \(R_h\) is now
obtained by literal interpolation from these
three actual values times \((U-U_*)\kappa(U)\),
rather than by selecting an unearned quadratic
kernel. Its support and nonzero cofactor guards
pass at the seed. The four remaining scalar
necessary conditions are the actual two
\(\mathcal F(R_h)\) and two \(\mathcal F(U R_h)\)
moments. The executable reports them separately;
it does not claim them paid at this scalar seed.

If those four conditions were satisfied with the
true rank and guards, the earlier polynomial
double-h factor and the chosen \(v\) would pay the
third-last double-h contact as well. Additional
raw and original rooted conditions would still
need proof. No order or stage bound is inferred.

## Replay

Executable predecessor: asymmetric ingress (patch
SHA-256 aa2dcb8af537a5439e97ac2770f3c574765d658529d3cc51ad5f903511e6ea6c).
The double-h packet is the mathematical predecessor
for the required tail relation. Python 3 and
python-flint are required.

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -
