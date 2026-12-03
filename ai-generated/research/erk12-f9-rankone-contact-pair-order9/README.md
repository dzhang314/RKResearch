# An earlier on-contact actuator really pays the zero-mean sixth source

This is a **strict real nineteen-stage explicit tableau of
exactly order nine**. It has one true old sixth-source
direction whose primitive is zero at all three contacts.
Despite that zero mean, a genuinely active earlier raw
copy at a retained contact makes its entire ordinary
primitive exact on all ten raw receiving rows. This is
an exact nonvacuity control for that particular high
source mechanism, not a new stage bound. The separate
[order-twelve lower-word obstruction](../erk12-f9-rankone-contact-pair-terminal-veto)
still applies to this two-contact-copy chronology.

## Exact linked input and literal stages

Use the larger real branch of the
[rank-one sextic F9 head](../erk12-f9-three-contact-rank-one-means)
and its original degree-four decoder \(D\).
The three old contacts are \(0,\sigma,1\).
Take seven noncontact raw clocks
\(1/12,1/6,1/4,5/12,1/2,2/3,5/6\).
For \(K=X(X-1)(X-\sigma)\) and their monic nodal
polynomial \(N_7\), set the eighth clock to
\[
                       \frac{\int_0^1 X K N_7}
                            {\int_0^1 K N_7}.
\]
Its exact value lies in \((.9453,.9454)\).
The original scalar cardinal weights on these eight
sites and the three old contacts integrate through
degree eleven by leading division. All of these
raw singleton masses are live; neither interior
clock ordering nor a positive-mass assumption
is used in the higher obstruction.

In physical primal order put a raw copy at
\(\sigma\) before the first off-contact stage,
then the eight singleton rows, then a second raw
copy at \(\sigma\). The two added output weights
are \(+1/13,-1/13\). Choose \(\chi_0,\chi_f,\ell_6\)
from the original size-six equations of the linked
source proof, with \(\chi_0\) through-five null and
\(\chi_f\) through-four null. Denote the true
zero-mean size-six source by \(h_0=(K^2)'\).
Its aligned read satisfies
\(\ell_6(h_0)\in(-.021,-.020)\) in this real embedding.

Give \(a\) the entry \(-1/\ell_6(h_0)\) in both
contact copies and zero elsewhere. The strict
old incoming attachment is
\[
                        (I-BE)D+a\chi_f-(Ba)\chi_0 .
\]
Thus the actual shifted sixth source is
\((E-a\ell_6)h\). For \(h_0\) its value at the
first raw contact is **one**, so a later receiving
row can read it before any off-contact source is
available. The builder imposes the true literal
rowwise equations
\[
                B(E-a\ell_6)h_0=EJh_0
\]
on all ten raw rows. The first is zero as required,
and the first actual noncontact receiver has a
nonzero \(Ba\) in \((.01482,.01484)\).
These statements use the actual source in the
original old sextic field. In particular they
are not the false assertion that the unshifted
\(B E h_0\) is truthful at that receiving row.

## Exact weighted solve and ordinary order

Use \(T=1-X\) and also denote the diagonal of its
raw values by \(T\). Write \(\lambda\) for the
actual scalar weights, \(L\) for the last physical
row of \(B\), \(t=1-\sigma\), and \(w\) for the last
ordinary weight. Set the desired \(W_0=\lambda B\)
to \(\lambda T\) on the eight singletons and to
zero at the two contact copies. This is consistent
with the literal last zero column. Choose \(L\)
with zero entries on both contact copies and
proportional on singletons to \(1/(K(x_i)N_8'(x_i))\),
where \(N_8\) is their actual nodal polynomial.
Choose its nonzero multiplier by
\(wL_{\mathrm{penult}}=(W_0)_{\mathrm{penult}}\).
Thus \(L\) annihilates \(E(K P_6)\) and \(a\).

Set \(W_1=\lambda T B\) to the true \(\int T^2 f/2\)
on \(E(K P_3)\), with \(W_1 a=0\), paying its last
two actual boundary columns by their only available
receivers. The original strict causal linear system
then consists of the rowwise \(h_0\) conditions and
the fixed \(W_0,W_1\) columns, plus the remaining
actual high \(h_1\) and \(a\) tests. It has 30
equations and rank 27 on the 36 unfilled entries;
the builder substitutes every original equality.
Here \(h_1\) is the true independent nonzero-mean
old size-six source.

For clarity, the true length-two second primitive
is \(W_0B=W_1-wtL\), so its continuous moment
on \(K P_3\) is also \(\int T^2 f/2\).
At length three the four original receiver rows
reduce to \(\lambda T^2B,\ W_1B,\ \lambda T^2B-wt^2L\),
and \(W_1B-wt LB\). The two \(h\) targets are
\(\int T^3 h/3\) for the first and third and
\(\int T^3 h/6\) for the second and fourth. All
four kill \(a\) as verified. For \(h_0\), the
exact rowwise shifted read proves these equations
because \(Jh_0=K^2\), already paid by the specified
shorter reads. The other \(h_1\) equations were
imposed by the literal solve. All marked orders
with an innermost clock mark reduce to a
shorter word against the corresponding marked
polynomial, and the signed pair pays every pure
clock word on \(a\).

The unaugmented order-nine proof is the ordinary
one-large-child expansion with these exact
covectors: the actual first, second, and third
word budgets pay the contact-zero brackets and
the safe bottom spaces. The only length-three
bottom of size six uses the two actual \(H_6\)
directions above. Through size nine, any added
fifth correction must be on one large-child path;
there cannot be two size-five children.
Each such addition enters at size six and is
then multiplied by a word of length at most three.
The next old correction is \(Ba\) entering at
size seven, with at most two further operations.
Every such term is killed by the actual \(a\)-word
payments. Thus the linked tableau has the same
fully paid ordinary order through nine. Its strictness
and all nineteen distinct incoming rows are checked.

## Literal independent checks and separation

Two independent recursions verify all \(486\)
original rooted conditions through size nine.
They agree on \(494\) failures among the
\(719\) size-ten trees. The first failed
elementary weight minus target lies in
\((.0000051586,.0000051588)\) in the exact real
sextic field. Erasing the two placed corrections
changes \(260\) actual size-ten weights, and
changes none through size nine; the first change
is in \((-.0000007803,-.0000007801)\).
The outward signs are derived from exact
rational bisection in the pinned sextic bracket,
not from floating-point values.

Use Python 3, SymPy and python-flint. The sextic
head and the complete generated literal coefficient
stream are separately content-pinned. Set
RK_RESEARCH_DIR for an out-of-tree replay.

    sha256sum -c MANIFEST.sha256
    python3 -B model.py | cmp - model.log
    python3 -B trees.py | cmp - trees.log

The stream is deterministically regenerated by
the model code; its digest is in literal.sha256.
This is an exact real control construction, not
a Lean certificate or an order-twelve endpoint.
