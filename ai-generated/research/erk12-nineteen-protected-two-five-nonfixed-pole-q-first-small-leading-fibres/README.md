# The two small q-first leading-fibre components are impossible

**Result.** In the original real strict width-nineteen ordinary
rooted ERK12 protected two/five q-first nonfixed active
pole, retain the regular late chart (later peer 12–15).
The degree-two and degree-25 factors of the
[direct projection](../erk12-nineteen-protected-two-five-nonfixed-pole-q-first-direct-projection/README.md)
are impossible. Equivalently the first stage-scale
quintic does not truly drop at \(11z^2-50z+40=0\),
and the original second marker does not truly drop in
\(r\) by losing its leading coefficient. Both original
neutral and nonneutral cases are covered, with no sign
hypotheses on the tableau. No later pole or grade-seven
read is needed in this packet.

Use \(F_1(z,t),F_2(z,r,t),R_3(z,r,t)\) of the
[regular clock ingress](../erk12-nineteen-protected-two-five-nonfixed-pole-q-first-regular-finite/README.md).
They are the paid integer early marker and clean10
polynomials satisfying \(F_1=F_2=R_3=0\).
Use the actual padded early projection
\(U=\operatorname{Res}_r(F_2,R_3)\).
As polynomials in \(r\) the generic degrees of
\(F_2,R_3\) are 5 and 18. Define
\(L(z,t)=[r^5]F_2\), exactly a nonzero constant
multiple of the direct \(U_\ell\).
No step below assumes that a vanishing padded
resultant entails an actual common finite \(r\)
through a loss of both leaders.

## 1. The actual quartic scale branch

If \(Q_2(z)=11z^2-50z+40=0\), then the
known symbolic \(t^5\) coefficient in \(F_1\)
vanishes identically at this particular algebraic
\(z\); the replay checks exact divisibility by \(Q_2\).
Thus the actual scale polynomial is the original
\(F_1\) with the top term removed.
The two split places 17 and 41 both preserve
the degree-two \(Q_2\) and cover its two distinct
roots. At 17 these roots are \(6,14\); at 41 they
are \(22,31\). At each specified root the truncated
\(F_1\) has degree 4 in \(t\); consequently the
actual \(t\) is integral at every such extension
place, not reduced as a free coordinate.

At each fixed residue \(z\), regard \(F_2,R_3\)
as two polynomials in \(r\) over the polynomial
ring in \(t\). Their full degrees 5 and 18 are
preserved **as polynomials with \(t\) unevaluated**.
Therefore the original padded \(r\)-resultant
\(U\) reduces to the resultant calculated there.
In every one of the four embeddings the actually
truncated scale polynomial and that exact reduction
of \(U\) have constant gcd in \(t\).
This contradicts \(F_1=U=0\) for the integral
actual \(t\) and proves the degree-two exclusion.
No degree assumption at a subsequent numerical
\(t\) or actual \(r\) enters this argument.

## 2. The original \(r\)-leading failure

If \(L(z,t)=0\) at the original data, the actual
\(z\) satisfies the exact original projection
\[
                   G_{25}(z)=\operatorname{prim}
                              \operatorname{Res}_t(F_1,L)=0 .
\]
The replay checks that this primitive polynomial
has degree 25 and is the same factor as in the
direct projection. In particular this necessity
holds with no premise on the degree of
\(F_1\) in a specialized fibre.

Use the places 31 and 37. Their reductions
preserve degree 25 and are squarefree, with
factor degrees \(2,3,4,16\) and \(1,1,1,22\),
respectively. At each irreducible factor:
the actual \(z\) is integral by the unit leading
coefficient; \(F_1\) has unit degree-five leader,
so the actual \(t\) is integral; the common gcd
of \(F_1,L\) has degree one, giving its residue.
Now regard the original \(F_2\) at such a root
of \(L\) as the **quartic** obtained by omitting
its vanishing \(r^5\) term. This polynomial
has unit degree-four leader in every tested
factor, so any actual \(r\) is integral.
It has constant gcd with the reduction of
the original \(R_3\), which is allowed to drop
degree (it has degree 16 there).
This contradicts the actual two original
\(r\)-equations. The proof therefore excludes
the actual leading failure itself without
treating the padded resultant as a finite-r
existence theorem.

By the exact direct projection, \(G_{25}\) is
coprime to the projection of the main \(U_m\)
piece and to all possible small original \(z\)
factors. In that dispatch any \(G_{25}\)-root
must indeed have \(L=0\), so the whole degree-25
component is excluded. The remaining factors
have degrees 133,155,599; no claim about them
or any other width-nineteen scope is made here.

Run `python -B replay.py` with SymPy/python-flint
and the regular finite sibling. It reproduces
the exact symbolic leading-drop identities and
all complete residue-place gcds. There is no
native Lean or new unrestricted bound.
