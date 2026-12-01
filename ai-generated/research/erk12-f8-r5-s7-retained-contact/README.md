# Truthful two-horizon F8/R5/S7 with a retained forward contact

Keep the same original dense-five \(F_8\), actual \(H,B_6^d,B_7^d\),
old four-row \(R_4\) and the genuine fifth horizon \(m=3r/2\),
seven distinct live scalar rows and five prescribed negative
folds of the [all-off-mesh veto](../erk12-f8-r5-s7-all-offmesh).
Here consider scalar contact with primal zero or the actual
forward endpoint \(d\). Such a row is retained as a distinct
physical scalar stage, not assumed silent or folded.
Weights and real clocks are not sign- or interval-constrained.
The combined scoped allocation is excluded, not general
20-stage explicit methods or another \(R_5\) bank.

## Primal zero is already incompatible with the old horizon clocks

If primal \(x=0\) is a scalar row, both reverse \(0,1\) are
scalar labels. Seven-site exactness eleven makes the nonzero
factor \(Q_*=(Y-1)G_5\), where \(G_5\) is monic orthogonal
for \(Y(1-Y)\). Indeed dividing by \(Y(Y-1)\) in the true
quadrature tests leaves exactly the degree-five orthogonal
factor. The necessary exact \(\gcd(Q_*(Y),Q_*(3Y/2))=1\)
forbids \(r,m\) both being nonzero scalar nodes.
Thus this eliminates primal zero irrespective of
whether the other contact \(x=d\) is present.

## Actual retained d contact and first two live quartic rows

Now primal zero is absent, and suppose scalar \(x=d\)
has reverse label \(p\). The true seven-node source
tests \(B_7^d\) give \(\delta(B)\) supported on \(p\):
on the six \(K=X(X-d)\)-live nodes, polynomials
\(P_5\) and the original nonzero weights span all six
covectors. The first nonzero scalar has cubic primitive
defect \(-I_\ell B\ne0\) by the true quadratic discriminant
in the source packet. It must be \(p\).
Thus if the retained contact is actual origin \(p=0\)
(\(d=1\)), the branch is impossible. Otherwise \(p\)
is the first nonzero scalar; origin can be before or
after it, but is not a nonzero input on the true cubic.

The same actual old zero-cubic next word \(LW\) as in
the source proof pays the \(r\)-cardinal, and the
true quartic observations are still \(f+\delta(v)\)
with \(f\in P^0_4\) and \(v=B f(m)/I_mB\).
These statements are original old identities, independent
of scalar \(K\)-zeros. The genuine repair
\(\widetilde\delta_f=\Gamma(f+\delta(v))-If\)
annihilates \(B_6^d\) by the true unary parent cancellation,
so on the six K-live sites it is a single fixed
punctured barycentric vector \(R^{\rm live}\) times
one coefficient of \(f\), and the contact coordinate is
free. All six \(R^{\rm live}\) are nonzero by distinct
live nodes and weights. This uses no nonresonance
or division by a \(K\)-zero. On a live row the original
observation is exactly \(f(y_i)\) since its cubic
defect is zero, including \(f(0)=0\) at the actual origin.
On \(p\) the original observation is
\[
              O_p(f)=f(p)-\frac{I_pB}{I_mB}f(m).
\]
This uses its true first cubic and allows genuine
repaired reception or transmission at the contact.

Let \(\ell,t\) be the first and second nonzero K-live
receivers in actual chronology; they exist because
only one of the seven sites is marked. Whatever the
physical location of origin, its quartic observation
is zero. At \(\ell\), before any other nonzero live
donor, the punctured repair coefficient is
\((\gamma O_p(f)-I_\ell f)/R^{\rm live}_\ell\).
At \(t\) only \(p,\ell\) can add independent actual
observations. Consequently,
\[
 I_t-(R^{\rm live}_t/R^{\rm live}_\ell) I_\ell
                           \ \in\ \langle O_p,e_\ell\rangle .
\]
If \(p=m\), the actual \(O_p=0\), and the two original
tests \(Y(Y-\ell),Y^2(Y-\ell)\) contradict this by
their nonzero integral determinant
\(\ell^3 t^2(t-\ell)^2/24\), up to ordering.
This is a zero observation on the indicated data,
not an assertion of zero weight or a physical fold.

For \(p\ne m\), the necessary determinant of
\(O_p,e_\ell,I_\ell,I_t\) on the four genuine quartics
\(Y,\ldots,Y^4\) is zero. All three labels
\(p,\ell,t\) are distinct nonzero scalar roots, with
\(\ell=m\) or \(t=m\) permitted. The determinant only
depends on those scalar clocks and \(r,m\), not the
forward horizon or unreduced actual taps.

## One good finite place proves characteristic-zero impossibility

The actual chord \({\cal D}_{3/2}(r)\) from the source
proof is irreducible over the rationals of degree ten.
Both true old horizons are nonzero and determine
\(Q_*=J_6-[J_6(r)/J_5(r)]J_5\).
The explicit rational prime \(P=100019\) has the
simple chord root \(r_0=64871\) in the residue field,
with \(m_0=47297\) and \(J_5(r_0)\ne0\).
The exact normalized chord is monic and all rational
denominators are prime-units here. This gives one
good place of the **entire** field \(\mathbb Q[r]\):
the simple root lifts in \(\mathbb Q_P\), and every
actual real \(r\) root generates an isomorphic copy
of the same field by irreducibility. No claim that
all other finite places are good is needed.

For any actual solution, the nonzero scalar labels
are algebraic over this field, since they are
roots of the monic \(Q_*\). Its coefficients are
integral at the chosen place, and its six roots
reduce to six distinct nonzero scalar residues: the
exact modular factor has six listed simple roots
and no others. In particular clock distinctions
and \(p\ne m\) survive under any place extension;
this also follows from its verified nonzero
discriminant there. The integral \(I_mB\) is a
unit at that place. Thus every actual determinant
polynomial relation would reduce without losing
a denominator or two-clock guard. This does not
require algebraicity of any physical tap or of \(d\);
only the original scalar determinant relation is
being reduced.

There are \(5\cdot5\cdot4=100\) ordered distinct
residue triples \((p,\ell,t)\) with \(p\ne m\).
All 100 true quartic determinants are computed
nonzero, independently by an integer Leibniz
calculation and the finite-field matrix determinant.
Therefore none can vanish in characteristic zero.
This closes the retained forward endpoint, completing
the stated truthful two-horizon \(F_8/R_5/S_7\)
allocation together with the all-off-mesh result.

## Replay

~~~sh
set -o pipefail
PYTHONDONTWRITEBYTECODE=1 python3 contact.py | cmp - contact.log
sha256sum -c MANIFEST.sha256
~~~

SymPy and python-flint. The fixed place and all four
coefficient rows are independently regenerated from
the original weight-\(Y\) orthogonal polynomials.
