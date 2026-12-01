# Four independent off pairs in the double-active local-D2 fold

Keep the same fixed regular eight-old/twelve-live-late
double-active [fold assumptions](../dirk14-eight-old-two-active-copies-distinct-cap/README.md),
including original \(D_0=D_1=0\) and true \(D_2\) supported and
nonzero on the two shared axes. This excludes exactly four
independent off-label double groups, and also the immediate
five-group independent case. Groups have two physical rows
with distinct actual \(s=S/w\) heights. It is not a theorem
for arbitrary width-20 tableaux or equal/zero vertical
components.

## Why this restores the two-mark local frame

There are only six distinct off groups with four pairs.
The true \(S\perp BP_6\) moments force its pooled projection
zero by the distinct Vandermonde rank. The origin is
unique: if independently doubled its first physical
height is zero and so would be the second. There are
therefore four proper paired labels and one proper normal
single label off the two shared axes.
The pure vertical components of \(S\) are nonzero at all
four labels. Its physical \(P_2\) clock pads plus the two
actual overlap axes fill \(W_8\), by the true old primitive
rank cap. So the original low spaces are
\[
  W_8=\langle e_a,e_b,SP_2\rangle,\quad
  W_9=\langle e_a,e_b,SP_1\rangle,\quad
  W_{10}=\langle e_a,e_b,S\rangle .
\]
For example the \(W_9\) containment follows by multiplying
an \(SP_2\) term by \(X\) and comparing with \(SP_2\)
on **four** distinct nonzero vertical supports:
the difference polynomial has degree at most three.
The \(W_{10}\) comparison is the next analogous step.
Thus the same affine overlap taps, six actual off scalar
actions and both true marks of the distinct proof hold.
The earlier proofs of their local scalar/marked contact
identities do not use positivity of stage weights.
Unlike the originally distinct construction the normal
has \(s=0\).

## The first return is the separated polar fourth

Before the first independent return, an origin followed
by five distinct proper rows is impossible by the
[local monomial/transfer exclusion](../dirk14-eight-old-double-active-two-repeat-late-origin-cap/README.md),
which does not need pooled \(S\ne0\).
The first repeat cannot return with at most two
distinct proper previous labels, by the same signed
endpoint-square contradiction as in the
[one-repeat ledger](../dirk14-eight-old-two-active-copies-lobatto-repeat-seven/README.md).
If it returns with three distinct proper labels,
the previous scalar contact gives the Lobatto pair at
the other two labels, strictly between origin and its
own repeated nonzero label. A second independent return
at a different label before the next distinct row
would require both of these labels to contain one another
strictly between themselves and zero, impossible. Thus
in that chronology the immediate next distinct row is
rejected by the actual fourth-return calculation in
the one-repeat ledger. No further return can evade it.

It follows that the first return comes after four
distinct proper labels. The
[local actual fifth-placement polar argument](../dirk14-eight-old-two-active-copies-polar-repeat-eight/README.md)
only needs \(k,k_*\ne0\), already proved locally before
any independent return by the monomial/transfer leaf.
It proves that the repeat must be at the fourth proper
label and that its fourth row was genuinely polar.
Since the first three proper heights were live and
the fourth repeats independently, all four preceding
proper labels are paired. The only other distinct
proper label still to come is the normal single.

## Neither a second return nor a normal can follow

Normalize the first repeat's label to \(1\). In the
earned polar geometry \(p=F(1)=R(1)\ne0\), use
\(H=t(1-5t+5t^2)\), \(k=35/12\),
\(C=(JH+HF)/k\), \(C_*=(t-1)C\), \(C_3=C/t\).
If another pair returns before the sole normal, its
two rows at a proper label \(r\ne1\) use only the
existing distinct off labels in \(C_*\).
The actual \(P_5\) scalar test on \(C_*\) at these
two unequal-height rows forces \(J C_*(r)=0\).
Since \(C_*(r)=0\), that is a double root of the
primitive. But exact integration gives
\[
 JC_*=\frac{t^2(t-1)^2}{210}
       \{35t^2+(72p-44)t+12-36p\}.
\]
The remaining quadratic has discriminant
\(16[324(p-1/8)^2+175/16]>0\),
so has no double root outside the original \(0,1\).
Thus another proper return cannot come first.

If the normal comes first, after only the original
polar return, its actual height is zero.
The same physical mark difference as for the
[extended polar equation](../dirk14-eight-old-two-active-copies-one-repeat-high-cap/README.md)
cancels the two first copies at \(1\).
With \(H_*=H-kC/p\) and \(E_*=JH_*\), the
required value is
\[
 (v-1)(E_*(v)-H_*(v)JC_*(v)/C_*(v))-J E_*(v)
 =\frac{(v-1)\,25v^4(v-1)^2(7v^2-7v+2)}
        {30v\,35C_3(v)} .
\]
All possible zeros except the last quadratic are
collisions. This quadratic is
\(7(v-1/2)^2+1/4>0\) on the real line.
The actual second mark cannot agree.
Thus the four-independent-pair architecture cannot
continue after its first return.

Five separate independent off pairs would use all ten
off slots and therefore include the origin. The grouped
\(BP_6\) tests force pooled \(S=0\) there too, excluding
unequal origin heights immediately.

## Replay

Run python3 -B replay.py with SymPy, compare the output
with expected.txt and verify SHA256SUMS.
