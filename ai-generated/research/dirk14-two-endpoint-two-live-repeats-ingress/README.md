# Exact third distinct proper ingress with two live repeats, and its next obstruction

A guarded real scalar rule and **literal 12-row early prefix** pay
the first three distinct proper placements in the two-live-repeat
version of the two-late-endpoint fold. This is a positive early
checkpoint, not a complete order-thirteen tableau. On this exact
scalar point the unflat mate cannot appear early, and none of the
four remaining labels can be the first new distinct fourth.
Other scalar rules or a genuinely nonterminal endpoint remain open.

## True retained scalar gates

Use the same seven-old degree-four decoder, two first zero-mass
raw zero helpers and exact three restores. The intended complete
chronology has nine live proper physical rows at seven distinct
labels (two repeated pairs of live pooled mass), then two live
new endpoints \(X=1,0\), where \(X=1-c,\ U=2X-1,\ B=U^2-1\).
At ordinary order thirteen with the retained \(D_6\perp Z_7\),
the actual \(D_0,\ldots,D_6\) moment groups on \(Z_7\)
and source budgets are as in the
[two-repeat ghost-grid proof](../dirk14-two-endpoint-two-repeats-ghost-gate/README.md):
the true \(X=1\) output on \(Z_7\) is zero and at least
one proper pair is flat, in the sense of equal actual \(Nq\)
outputs on those inputs. The reasoning that yields these two facts
does not depend on a zero pool. At order fourteen every retained
moment is automatic.

If both first distinct labels were inaccessible as weighted
outputs on inputs vanishing there (both singleton or flat), use
\(q=B(U)(U-b_0)(U-c_0)P_2\), helpers zero.
The five remaining proper labels plus endpoint \(-1\) form a
degree-six support annihilator. Its required \(I(P_6 Jq)\),
\(I=\frac12\int_{-1}^1,\ Jq(U)=\frac12\int_U^1q\),
reduces by scalar exactness to the two terms
at \(b_0,c_0\). The two independent samples
\(Jq(b_0),Jq(c_0)\) are obtained from intervals cut by those
two labels and \(+1\); their base factor has constant
sign on each interval, so already a linear multiplier
cannot have both integrals zero. Their two coefficients
are live, contradiction. Thus the one permitted unflat
repeat must have its first copy among the first two
distinct labels. Call this repeated label \(b\);
the other two of the first three distinct labels are \(c,d\).

On \(q_j=U^j Q,\ j=0,1,\ Q=B(U)(U-b)(U-c)(U-d)\),
the first three proper outputs vanish by chronology, and
a later distinct-copy receiver at \(c\) or \(d\) is
zero by flatness. Only a later mate at \(b\) can still
contribute from those labels. Write \(R\) for the monic
hull of the four remaining proper labels.
The degree-six surviving support hull is therefore
\[
                         P_6=(U+1)(U-b)R.
\]
The true moments give \(I(P_6 Jq_j)=0,\ j=0,1\).
This permits an actual late \(b\)-output; it is not obtained
by treating the unflat pair as a duplicate stage.

## Common real scalar root and literal first three rows

Set \(\Omega=Q R\). For degree-13 scalar precision, the
five exact orthogonalities \(I(U^j\Omega)=0\), \(0\le j\le4\),
are necessary and sufficient by division by the degree-nine
hull. The first four solve for the nonmonic quartic coefficients
of \(R\), with live pivot. The three moving \(b,c,d\) solve
the remaining scalar equation and the two true above contacts.
The source certifies a common zero in a radius \(10^{-42}\)
rational box around
\[
       (0.1487242345,\;-0.2447120913,\;0.7249164222).
\]
A fixed invertible rational preconditioner satisfies center
displacement less than half the radius and full correction
derivative norm less than \(1/4\).
Four distinct rational sign-change isolators then give the
proper \(R\) roots near
\[
          -0.87704624,\quad -0.60903190,\quad
           0.49130758,\quad  0.90121605 .
\]
Every separation (including old/helper guards) is \(>1/25\),
and the actual scalar cardinal weights have absolute value
\(>1/100\). Split the scalar weight at \(b\) and at one
filler proper label into two equal live shares, and split
each endpoint weight between old and new. These splits
preserve exact scalar precision; they do not construct
the rest of the physical rows.

To make the ingress literal, use the actual chronological
proper prefix \(b_-,c,d\).
With both helper entries zero, discard the first-three
restore coordinates to write the four-dimensional
\(W=B(U)(U-b)P_3\subset Z_7\).
Row \(b_-\) has zero \(W\) action by causality; take \(c\)'s
\(W\) output zero as a construction choice. The needed
weighted \(d\) output is exactly
\[
                             I(P_6 Jq)/P_6(d).
\]
It vanishes on joint evaluation kernel \(q(c)=q(d)=0\)
by the two exact gates above. Thus it is a linear
combination of those two **already available** proper
evaluations in row \(d\). The other seven moments can now
be represented algebraically by the seven supports
\(\{d,b,\text{four fillers},-1\}\), whose moment matrix is
Vandermonde. This last representation is not yet a
causal solve beyond the three displayed rows.
The actual \(b_-,c,d\) rows are completed in their first
three physical columns by the three unique primitive
restores. The replay builds all twelve original rows
(old seven, two helpers, these three) and checks their
row sums and all 85 true pure proper profiles through size
seven. The gate identities hold mathematically at the
contracted real point; the intervals independently audit
the literal rows and their \(W\) evaluations.

## Same-point next genuine support test

If the later \(b\) mate occurs before the fourth distinct
proper appearance, it is also zero on \(q_0\), because
up to that point it sees only labels \(b,c,d\). The
actual receiver hull then divides
\(P_5^{b}=(U+1)R\). Its necessary \(I(P_5^{b}Jq_0)=0\)
is false, strictly greater than \(3/10^4\) in the
entire certified box.

Otherwise let \(t\) be the next distinct proper label,
one of the four filler roots of \(R\). The original input
\(q_t=(U-t)Q\in Z_7\) has all early proper evaluations zero.
The flat repeat, even if one of those early labels, adds
no output there. Its weighted outputs are on at most the
five labels with hull \(P_5=P_6/(U-t)\) (including the later
\(b\) if reachable). Thus a true additional moment is
\(I(P_5 Jq_t)=0\); the earlier two gates already give
\(I(UP_5 Jq_t)=t I(P_5 Jq_t)\), so testing the first
is essential. Outward replay at all four roots shows
absolute values \(>10^{-6}\), signs \(+,-,+,-\)
in increasing filler order. This rules out extending
the **exact fixed** point for any fourth label or
early mate placement under these hypotheses, not all
three-equation real roots or altered chronology.

## Replay

Python 3, SymPy and python-flint. The executable predecessor is
the literal repeat-ten old reader
(patch c589977c25cd18e3a9c1853f9593b04d4e8218894995958b7271338dd30fe227)
and its P4 old bank. Exact rational root data, physical rows,
and strict high support checks are in the frozen sources;
the numerical proposal code is not needed.

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -
