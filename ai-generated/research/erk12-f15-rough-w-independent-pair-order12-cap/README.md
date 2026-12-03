# The original safe size-nine bush caps the independent-pair rough-\(w\) family

This is an exact **scoped order-twelve obstruction**,
not a lower bound for arbitrary nineteen-stage ERK methods.
It applies to the regular rough-\(w\), four-cardinal family
of the [literal contact](../erk12-f15-rough-w-first-old-contact-eh)
and the [separate off-old topology](../erk12-f15-rough-w-four-cardinal-order11-gate).
It does not assume \(H_*\) or the original \(d_3\)
comparisons have been paid. The obstruction is in a
different, genuine safe size-nine input.

## Hypotheses

There are the original degree-five \(D_{11}\), five old
evaluation sites with monic factors \(K_5\), four newer
old sites \(h,e,z,w\), and the old degree-eight decoder \(D\)
formed by adjoining their literal coordinate cardinals.
It evaluates as the old unit rows on the nine distinct old
sites; write \(K_9\) for their monic nodal polynomial. The
raw rows are \((a,b,w,1)\) in that physical order, with
four distinct raw clocks, and their actuators use the true
four degree-three cardinals. The actual scalar rule is
exact through degree eleven. The old \(w\) may be rough.
Either no early raw site is old, or \(a=u\) may be a kept
old contact; no merging of the two rows at \(w\) is used.
The proof is independent of signs or interiorness.

The original two low contrasts kill true inputs through
size five, and the four high contrasts kill true inputs
through size six. The physical decoders and old primitive
identities give the nominal stage profiles on actual
inputs through six and on all eligible safe profiles.
The true size-six inputs span both actual low contrasts;
that span contains a direction with nonzero degree-eight
primitive coefficient.
The two safe size-seven inputs span the actual high
evaluation of \(K_5\mathcal P_1\).
No rank about a nominal model is substituted for these
two actual source assumptions.

The original \(d_1=\lambda TN_{\rm raw}-\lambda T^2/2\)
is supported just at \(w\), with nonzero coefficient
\(-\lambda_w(1-w)^2/2\). Here \(T=1-X\).
The earlier pair of
\(d_2=\lambda T^2N_{\rm raw}-\lambda T^3/3\) is \(\rho\)
and the two actual raw feeds into \(w\) are \(\nu\).
Assume \(\rho,\nu\) independent and
\(Q=\rho_aK_9(a)+\rho_bK_9(b)\ne0\).
These guard the genuine rough, two-independent-read
geometry, not a general condition on every 19-stage ERK.

## Actual rooted consequences

Let \(p_t=D\Phi_{t,\mathrm{old}}\) and
\(f_t=\Phi_{t,\mathrm{raw}}-\operatorname{ev}_{\mathrm{raw}}p_t\).
For a polynomial \(L\) of actual old primitive
discrepancies, the original actuators satisfy
\(\lambda T^j V=I(T^jL)\) for \(j\le2\), by the four
literal cardinals; the integral and true scalar rule
agree in these degrees. As in the marked-root
comparison for the order-eleven reduction, apply the
order conditions to the actual unary parent with
\(j\) leaf marks and to \(t\) with \(j+1\) leaf marks.
The continuous primitives cancel by
\(I(T^j I_Xp)=I(T^{j+1}p)/(j+1)\).
For \(j=1,2\) the remaining polynomials have degree at
most eleven, since \(\deg p_t\le8\). Thus order twelve
would imply
\[
 f_t(w)=0\quad (|t|\le10),\qquad
 \rho f_t^{a,b}=0\quad (|t|\le9).
\]
The second uses the already quiet \(w\) and zero
terminal \(d_2\) coefficient. These tests involve the
actual original rooted words, not raw stage order.

For every actual input \(t\) the original \(w\)
profile discrepancy on its unary parent is
\[
                         V_w(q_t)+\nu f_t^{a,b}.
\]
This follows by subtracting the two actual \(w\)
incoming rows and uses \(\operatorname{ev}_wD\)
equal to the old unit row. It does not require the
old \(w\) to be a truthful primitive.

For all true size-six inputs \(f_t=0\), hence the
unary equality forces \(V_w\) to kill the actual low
source. On the safe size-seven inputs \(f_t=0\) and
their true span forces \(V_w\) on the high \(r_0,r_1\)
directions to vanish, where \(r_i=K_5X^i\).
The true size-eight bush has nominal polynomial \(X^7\);
its actual high source modulo \(r_0,r_1\) has unit \(r_2\)
coefficient because \(D_{11}\) has degree five and
\(K_5\) is monic. Its true unary at size nine forces
the next \(V_w(r_2)\) to vanish.

Finally take the *safe size-nine bush*, with eight
actual leaf children. Its profiles at the old and raw
evaluations are exactly \(X^8\) by the row sums.
The old decoder therefore gives \(p_t=X^8\) and
\(f_t=0\); the true high source modulo \(r_0,r_1,r_2\)
has unit \(r_3\) coefficient. Its true unary at
size ten forces \(V_w(r_3)=0\). Thus order twelve
forces the entire actual high \(V_w\) to vanish.

Now take a real size-six child whose low primitive
combination has nonzero degree-eight coefficient
\(\ell_8\). Its original unmarked parent has earlier
raw pair \(v\), the two actual lower \(V\)-values.
The preceding \(V_w\) conclusion and the next true
unary comparison give \(\nu v=0\), and the
original \(d_2\) test gives \(\rho v=0\).
Independence gives \(v=0\).
But the same size-six child with one extra root leaf
has earlier pair \(Xv-\ell_8K_9|_{\{a,b\}}\):
the second term is the actual degree-nine
interpolation remainder. Its genuine \(d_2\) test
would force \(\ell_8Q=0\), a contradiction.
This argument does not divide by \(K_9(a)\); the
literal retained-contact branch is included.

The separate original arithmetic replay starts from the
guarded real contact where \(E_2,H_1\) are paid and
independently checks the full four-column true safe
source minor. At that point the literal bush-nine unary
at \(w\) has the nonzero higher \(V_w\) amplitude.
The true size-twelve \(T\)-marked parent comparison
with its \(T^2/2\) root marks reads that nonzero
gap. Both original recursions check the actual
elementary-weight comparison. The general proof above,
rather than this fixed witness alone, gives the scoped cap.

## Replay

Python 3 and python-flint. Set RK_RESEARCH_DIR to
the canonical ai-generated/research containing the
pinned contact packet for out-of-tree replay.

    set -o pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B actual.py | cmp - actual.log
