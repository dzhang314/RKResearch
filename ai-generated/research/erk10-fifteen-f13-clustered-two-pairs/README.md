# Two active opposed pairs on the clustered six-site \(\mathbb F_{13}\) mesh

This independent continuation of the
[six-site contact packet](../erk10-fifteen-f13-clustered-six-high/README.md)
keeps all its hypotheses: ten high rows, six nonzero distinct
high clocks with live physical scores, and exactly one first
reverse endpoint \(y=0\). It treats **exactly two** supported
grade-two labels \(a,b\), each with exactly two copies. The
only remaining repeats are either two dormant pairs or one
dormant triple. These possibilities are impossible by the
short local equations, before any forward cubic test.
As before, this is a specific residue obstruction, not a
new absolute bound over \(\mathbb F_{13}\) or \(\mathbb Z_{13}\).

Write \(\mathbf{w}\) for scores and
\(\mathbf{u}=K(Y\mathbf{w})-Y^2\mathbf{w}/2\).
The initial endpoint row has every true defect zero, so
the five remaining clock pools and five positive grade-four
tests make all \(D_4\) deviations aggregate-exact.
The paid rank cap and plateau proof give
\[
 D_3=\langle\mathbf{u},Y\mathbf{u}\rangle,\qquad
 \dim D_4=3.
\]
The independent contrasts in \(D_3\) are separately supported
at \(a,b\). At each active pair a pure deviation is necessarily
proportional to its nonzero opposed grade-two contrast.

As in the preceding packet define \(q=u/w\) and \(L=w^{-1}Kw\)
by diagonal conjugation. Let
\(\tilde{\mathbf{G}}=KY^2\mathbf{w}-Y^3\mathbf{w}/3\)
and \(\tilde{\mathbf{H}}=K\mathbf{u}\), each in \(D_3\).
The two grade-four operations not already paid by a clock mark
of \(D_3\) are
\(\tilde{\mathbf{J}}=KY^3\mathbf{w}-Y^4\mathbf{w}/4\)
and \(\tilde{\mathbf{N}}=KY\mathbf{u}\). Indeed unary
transport of \(D_3\) uses \(K\mathbf{u}\) and \(KY\mathbf{u}\);
the remaining word contributions are these primitive errors.
Subtracting their active pair modes leaves both
\(\tilde{\mathbf{J}},\tilde{\mathbf{N}}\) in the same
one-dimensional new dormant quotient.

## First three ordinary rows

The first nonendpoint \(a\) forces \(q_a=-a^2/2\).
A repeat before finding another label would have that same
ratio since \(K\mathbf{u}=0\) there, contradicting the
nonzero pooled mass of an active pair. A dormant label
before any other active row would force the tap onto \(a\)
to vanish by \(L\mathbf{q}=0\), contrary to its required
nominal \(y^2/2\). Thus the second nonendpoint is the first
\(b\), with ratio \(q_b\ne0\).

At the first \(a,b\) we obtain the ratios
\(G,H,J,N\) of the four vectors above to \(u\);
these ratios hold on **both** copies of each active pair.
In particular \(H(a)=N(a)=0\), and \(N(b)=a H(b)\).
Now another \(a\) before any third label would have both its
\(L\mathbf{q}\) and \(LY\mathbf{q}\) reads zero, forcing
both active taps zero and the same \(q_a\). For a repeat of \(b\)
those two reads force zero tap onto the earlier \(b\). With
the sole \(a\) donor, the fixed \(H(b)\) equation then
uniquely gives the original \(q_b\) (its coefficient is
nonzero since the inhomogeneous \(ab^2/4\) is nonzero).
Neither repeat is possible.

Thus the third nonendpoint is a first dormant label \(c\).
It cannot be a singleton: at an inactive singleton both
grade-four deviations are zero, which would force the
\(a,b\) taps zero again. Its first two nonconstant nominal
reads pay \(c^2/2,c^3/3\) and uniquely determine the \(a,b\)
taps \(d_a,d_b\). Both must be nonzero since
\(d_a q_a+d_b q_b=0\). The latter equality now determines
\[
   q_b=-d_a q_a/d_b,\qquad
   r_c=d_a a q_a+d_b b q_b\ne0.
\]
Here \(r_c\) is the normalized value of the new pure
\(KY\mathbf{u}\) after subtraction of its old active
contrasts. Use this new vector as \(\mathbf{r}\) in
weighted form and \(r\) for its score-divided coordinates.
The nonzero \(r_c\) determines the ratio \(\sigma\) of the
new \(J\) mode to it from the actual \(y^3\)-read at \(c\).
This does not assume any later dormant label or stage is
distinct from \(c\), or that its new contrast is nonzero.

## Finite literal continuation

At any later row the exact inputs are
\(1,y,y^2,y^3,q,yq\) and the responses are
\[
 (y,\ y^2/2+q,\ y^3/3+G(y)q,\ y^4/4+J(y)q+\sigma r,\
                      H(y)q,\ N(y)q+r).
\]
Representatives \(G,H,J,N\) are needed only at \(a,b\),
since everywhere else \(q=0\); \(r\) vanishes on both
active pairs and at each inactive singleton by construction.
At each new row either \(q\) or \(r\), but not both, may be
unknown. Exact row reduction against all old input columns
retains all possibilities. Complete live score splits
must have the stated pooled mass and both pooled
defects zero; the script checks the smaller prefixes without
requiring any unobserved later stage. For the optional
grade-five contact, the two potentially new reads are
\(LY^4\mathbf{1}-Y^5\mathbf{1}/5\) and \(L\mathbf{r}\)
using the normalized \(\mathbf{r}\). The other
one from \(LY^2\mathbf{q}\) is already pure since
\(Y^2\mathbf{q}=(a+b)Y\mathbf{q}-ab\mathbf{q}\).
Here no full candidate gets as far as terminal order tests.

* For four ordinary pairs, the 42 initial ordered triples
  (84 including the designation of the lone ordinary singleton)
  admit no fifth physical row.
* For the dormant triple, there are 42 initial triples,
  42 through five physical rows, and none through six.
  Both repeat placements and all admissible ratios at the
  triple, including zeros, are tested.

Run the exact script with the preceding packet's finite profile
API. This is a mathematical short-word reduction and finite
arithmetic replay, not a native Lean HasOrder endpoint.

    python3 -B two-active13.py ../erk10-fifteen-f13-clustered-six-high
    sha256sum -c sources.sha256
