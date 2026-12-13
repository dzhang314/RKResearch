# The fixed Gauss residue exclusion reaches all 24 noncentral nonopposite roles

**Exact scope.** In the original real ordinary width-twenty DIRK14
two-clean regular Gauss tie of the
[fixed residue exclusion](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-gauss-p643-quartic-residue-cut/README.md),
let \((a_0,t_0)\) be the ordered two clean roots of shifted \(L_7\),
with \(a_0\) the physical first clean. No actual tableau exists
with both clean clocks noncentral and \(a_0+t_0\ne1\).
These are 24 of the 42 ordered algebraic roles.
The three six-role classes with the first clean central, the
second clean central, or the noncentral clean clocks opposite
are not tested by this transfer. This is not an exclusion of
the whole chart or any unrestricted stage-bound change.

## 1. Squared clocks: the exact local transposition

Use centered roots \(Y=2X-1\) of the shifted Legendre polynomial.
Besides \(Y=0\), they are \(\pm\sqrt{B_i}\) for \(i=1,2,3\),
where
\[
          C(Z)=429Z^3-693Z^2+315Z-35
\]
has the distinct nonzero roots \(B_i\). Let \(K\) be the
splitting field of \(C\) and
\(L=K(\sqrt{B_1},\sqrt{B_2},\sqrt{B_3})\), the splitting field
of the seven actual shifted roots. Both \(C(Z)\) and \(C(Y^2)\)
are Eisenstein at 7: the leader 429 is a unit, all lower
coefficients are multiples of 7, and the constant has exactly
one factor of 7. In particular the cubic is irreducible.

Fix an embedding of \(K\) into an algebraic closure of
\(\mathbb Q_5\) and keep \(v_5(5)=1\). Reduction of the cubic is
\(Z^2(4Z+2)\), with the unique nonzero residue \(2\) simple,
so exactly one root is a unit and it belongs to \(\mathbb Q_5\)
by Hensel lifting. All roots are integral since the leader
is a unit. For either other root with \(t=v_5(B)>0\), the
cubic term has valuation \(3t>2t\), and the linear term
has valuation \(1+t>1\); the quadratic term and the constant
therefore must tie at the minimum. Thus \(2t=1\).
After removing the \(\mathbb Q_5\)-root, the remaining quadratic
is irreducible locally because neither of its roots can have
valuation \(1/2\) in \(\mathbb Q_5\). Its splitting field is
quadratic, and has ramification index exactly two, because
it contains an element of valuation \(1/2\) and the
ramification index divides its degree. This is exactly the
completion of the embedded global splitting field \(K\):
the local splitting field contains all its generators, and
the completion contains the roots and \(\mathbb Q_5\).
Therefore the local involution restricts to a global
transposition on the two nonunit roots. Since
\(\operatorname{Gal}(K/\mathbb Q)\) is a transitive subgroup
of \(S_3\) with a transposition, it is \(S_3\).

## 2. Distinct squared clocks allow independent choices of the two signs

At the fixed completion of \(K\), normalize its value group
to \(\mathbb Z\), so the two small \(B\)'s have valuation
one and the unit \(B\) has valuation zero. A square must
have even valuation. By the \(S_3\) action, every \(B_i\)
can be sent to a small \(B\), and every product \(B_iB_j\)
for \(i\ne j\) can be sent to the product of a small \(B\)
and the unit \(B\). Thus none of \(B_i,B_iB_j\) is a square
in \(K\). For any fixed \(i\ne j\) it follows that
\(K(\sqrt{B_i},\sqrt{B_j})/K\) is biquadratic: if
\(B_j\) became a square in \(K(\sqrt{B_i})\), squaring
\(x+y\sqrt{B_i}\) would force \(xy=0\), giving a square
\(B_j\) or \(B_iB_j\) in \(K\).
Hence its two signs can be chosen independently, and the
two-sign automorphism extends to \(L\), a splitting field
over \(K\). We do not need a claim about the sign pattern
on all three pairs simultaneously.

Every permutation of the three \(B\)'s lifts to \(L\)
because \(L/\mathbb Q\) is a splitting field. Afterwards
use the independent sign choices on the two distinct
squared coordinates just proved. Hence all ordered
nonzero nonopposite centered-root pairs lie in one orbit.
There are \(6\cdot 4=24\) such ordered pairs, because
the second choice excludes the first root, its negative,
and the center. Each of the following is separately
one orbit of size six: center first, center second,
and a pair of opposite nonzero roots, by the transitivity
on the six nonzero roots from irreducibility of \(C(Y^2)\).
The four types cannot mix, since vanishing of either
centered coordinate and vanishing of their sum are
rational relations preserved by automorphisms.

## 3. Pull back a split place, not a real tableau

Fix a place of \(L\) over 643. The pinned exact specialization
of shifted \(L_7\) has all seven simple ground-field roots
\(69,101,265,322,379,543,575\) after reduction; therefore
the seven actual algebraic roots have distinct reductions.
The center \(1/2\) reduces to 322. The pair \((69,101)\)
is distinct, neither is 322, and their sum \(170\) is
not 1 modulo 643. Thus the unique actual ordered pair
reducing to \((69,101)\) at the fixed place belongs to
the noncentral nonopposite orbit. Conversely, if two
actual roots had complementary reductions, then one
would equal the exact opposite of the other, since
\(1-a_0\) is also a root and has that same reduction;
the same injectivity detects the actual center.

For a fixed actual ordered pair in this orbit, choose
\(\sigma\in\operatorname{Gal}(L/\mathbb Q)\) carrying it
to the pair just identified. Pull back the fixed place
via \(v'(x)=v(\sigma x)\) on \(L\). Its rational residues
are unchanged and the actual ordered clean clocks now
reduce to \((69,101)\). Extend this place to the field
generated by \(L\) and the **original** real tableau and
its finite collection of scalar witnesses. This extension
exists even if some real coefficients are transcendental:
take a transcendence basis, extend \(v'\) by the ordinary
Gauss valuation assigning value zero to those variables
(the initial polynomial products multiply over the residue
field), then extend across the remaining finite algebraic
extension. No automorphism is applied to the real tableau
or to its physical row ordering. All of its original
polynomial identities and nonzero denominators hold at
an extension of this pulled-back place, so the fixed
\((69,101)\) exclusion is applicable and gives the
contradiction.

The two center orientations and the opposite case are
distinct outstanding orbits. For illustration, the simple
split permits respectively the fixed residue representatives
\((322,69)\), \((69,322)\), \((69,575)\). Here \(69+575=1\)
modulo 643. None is tested in this packet.

## Verification

The fixed exclusion, its observed quartic check, and the
literal simple split from the original fixed-role receipt
are pinned. The orbit and place transfer are written field
arguments. No arithmetic role, new prime, or extra selector
has been run.
