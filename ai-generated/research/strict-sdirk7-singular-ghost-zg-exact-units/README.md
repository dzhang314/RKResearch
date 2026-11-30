# Strict SDIRK7: exact singular front, rear-Z/G units

These direct characteristic-zero identities replace the small modular
resultants in the rear Z and rear terminal-ghost G parts of the published
[singular ghost proof](../strict-sdirk7-eight-real-singular-ghosts/README.md#2-rear-z-rear-ghost-and-the-actual-quartic-fibers).
They require the true front quadratic \(\kappa(u)=1+2u-u^2=0\), either
actual front phase, and the true \(Q=P=0\) grade-six crossing contacts.
For rear Z they use the fixed profile \(1-2Y+Y^2/2\). For rear G they
use \((Y-1)(Y-1-v)\) and \(j(v)=v^3-4v^2-v+2=0\), justified by the
literal third-from-last zero weight in the published geometry. These
identities say nothing about a candidate whose rear bank is A.

The four exact polynomial pairs in \(z\) have degrees 6 and 14 over
\(\mathbb Z[u]/(u^2-2u-1)\), with the additional monic \(j(v)=0\) in G.
Double both bank polynomials, use \(6(J-I)\) and multiply each beta
contraction by 5040. The stored integer cofactors satisfy the whole
coefficient identity \(\widetilde Q C+\widetilde P D=N\ne0\), with no
fibre specialization. Their lengths are 14 and 6 respectively. The
nonzero integers have 19, 43, 45 and 117 decimal digits for ZZ, ZG, AZ,
and AG. A putative characteristic-zero point evaluates the identity in
its own field, so there is no good-reduction or leading-degree premise
on the tableau. The original unconditional native ZZ result can be
used instead of the first receipt.

With Python 3 and SymPy, run from this directory:

```sh
sha256sum -c manifest.sha256
python3 -B ghost-simple-units.py .. ghost-simple-units.json --verify
```

The independent verifier re-evaluates the original factorial-moment
polynomials and all supplied exact cofactor products; it does not
regenerate cofactors by extended gcd. The local `RationalBasis`
arithmetic is reused from the adjacent exact visible-ghost packet.
The typed physical `HasOrder` wrapper requires a separate native
proof of the G clock read and full phase dispatch. This is only the
exact finite arithmetic for the stated subcases.
