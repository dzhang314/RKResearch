# Real DIRK14 width nineteen: the non-full staircase has at most fifteen quadratic labels

**Result.** In the original real ordinary width-19 lower triangular
order-14 non-full \(E_{11}\) staircase, \(r_d\ge16\) is impossible,
where \(r_d\) counts distinct numerical clocks with any actual
nonzero entry of \(d=D_2\). Combined with the
[independent lower support reduction](../dirk14-width-nineteen-nonfull-low-quadratic-support/README.md),
the genuine remaining counts are **13, 14, 15**. None is claimed
to exist; no unrestricted bound changes.

Use the
[nonterminal hidden-cubic ingress](../dirk14-width-nineteen-nonfull-hidden-cubic/README.md)
and its dependencies at the original tableau: \(C(2),\ c_s\ne1\),
\(D_1=0\), \(E_{12}\) full, \(F_6,F_7\) ranks five and six,
\(F_7=F_6+CF_6\), neither invariant, and
\[
 M_j=\operatorname{Ann}E_{13-j}=dP_{j-2}(1-c)\quad(2\le j\le6),
 \quad dP_5(1-c)\subset M_7,\quad \dim M_7=7 .
\]
The latter inclusion has codimension one, not equality.
The true cubic is nonzero and \(b,d\)-silent. Thus its
literal nonzero coordinate ideal
\[
 K=\{u:u_1=0,\ b\odot u=d\odot u=0\}
\]
lies in \(F_6\). Let \(U\) be the largest \(C\)-invariant
subspace of \(F_6\), \(z=\dim U\), and \(r=5-z\).
The true outgoing Hermite bound gives \(z\le3\).
Its single-exit pure strip has
\(F_6=U+wP_{r-1}(c)\), \(F_7=U+wP_r(c)\), with both
sums direct and the next head power also independent
by noninvariance of \(F_7\). All descriptions below use
its genuine original \(A\), not an averaged tableau.

## 1. Fourth-grade visibility needs three clean labels

For \(f\in F_4\), \(df=dP(c)\), \(bf=dL(c)\) with
\(\deg P\le4,\deg L\le2\), from the true \(d\) pairing
with \(F_4 E_7\subset E_{11}\) and ordinary \(4+9=13\).
The actual contrast \(bP(c)-dL(c)\) is supported only
on \(b\)-live, \(d\)-clean physical rows. If those rows
had at most two distinct labels, use their monic hull
\(S\) of degree at most two. The actual identity
\(b(SP)(c)=d(SL)(c)\) then holds everywhere.
Test against \((SP)(c)\): the ordinary square integral
is paid at degree at most twelve; the \(d\) term is zero
at degree at most ten. Positivity implies \(P=0\).
Thus \(df=bf=0\) pointwise, and \(F_4\subset K\)
because every pure has true first value zero.

If \(r_d\ge16\), at least sixteen physical \(d\)-active
rows and at least one true coordinate ghost leave at most
two clean \(b\)-live rows. Hence the preceding argument
forces \(F_4\subset K\). Since \(f_4\ge2\), there are
at least two actual ghost axes: \(2\le\dim K\le z\le3\).
Now \(r_d\le17\), the total physical \(d\)-active row
count is at most 17, and at most one physical clean
\(b\)-live row remains. In particular each \(d\)-active
label is a singleton except for at most one double.
No zero-pool assumption is made about any label.

## 2. Rank-three core: true fifth-debut masks

Suppose \(z=3\), so \(F_6=U+wP_1,\ F_7=U+wP_2\).
By \(C^2F_4\subset F_6\), \(F_4\subset U\):
the possible escaping \(C^2w\) is independent of \(F_6\);
any nonzero affine multiplier either leaks at that read
or already leaks under \(CF_4\subset F_6\).
If \(f_4=3\) then \(F_4=U\) is invariant, forcing
\(f_5\ge5\) by the two-detector outgoing bound, against
strict growth to \(f_6=5\). So \(f_4=2\).
Also \(F_5\subset U+w\) by \(CF_5\subset F_6\).

If \(f_5=3\), \(F_4\) is not invariant by the same
outgoing bound. Then \(\dim K=3\), since \(\dim K=2\)
would give \(F_4=K\). Thus \(U=K=F_5\) consists of
three literal coordinate ghost axes
(\(F_5=F_4+CF_4\)). The actual two-debut contradiction
only uses that literal grade-five shape:
for the first two proper outside-mask clocks \(a,t\),
place \(p=x(x-a)(x-t)T,\ \deg T\le1\), on the actual
mask axes and zero outside. It agrees with \(p(c)\)
through the second debut. So its two tap outputs are
\((Jp(a),Jp(t))\), by the genuine grade-five pure
discrepancy vanishing there. They have rank two by
the three double roots at \(0,a,t\) of a degree-\(\le5\)
primitive in the joint kernel. Yet \(AF_4\subset F_5\)
makes those taps kill \(F_4\), giving rank at most one
on \(U/F_4\). Contradiction. This is the same exact
causal two-debut argument as in the low-support proof,
and does not require its pooled conditions.

Hence \(f_5=4,\ F_5=U+w\). In particular all members
of \(U\) are actual grade five. In every invariant
core under consideration \(bU=0\) pointwise: localize
a member at one numerical clock. Its genuine
\(b u\in M_6=dP_4\) is local, so its multiplier vanishes
at all other \(d\)-labels, and is zero. Also \(d^Tu=0\)
and \(d^T u^{\odot2}=0\), by the true grade five and ten.
Subtract all actual ghost coordinates from a localized
\(u\); the remainder is supported where \(b=0,d\ne0\)
with zero true first coordinate. A singleton cannot
contribute. At the possible double, the elementary
two-amplitude identities force its two nonzero values
equal and its two \(d\) entries opposite. Thus any
additional axis of \(U\) beyond \(K\) is the literal
single-clock indicator of this pair. Its product with
the true \(w\in F_5\) is grade ten, killed by \(d\),
so \(w\) is constant on that pair.
Subtract that constant axis (if present), and the
original ghost values, to make \(w=0\) on all masks.
The
[refunded fifth-debut proof](../../lower-bounds/proof-dependencies/dirk_grade_five_single_head_refunded_fifth_debut_through_seven_20261123.md)
then excludes this true single head with actual
grade-five mask indicators and its exact \(F_6,F_7\)
linear/quadratic strips. Outside masks there must be
at least seven nonzero weighted sites by B(14)
(test \(x\) times the square of a six-site hull if not);
all mask weights are individually zero.

## 3. Rank-two core: one free seventh-grade read gives an affine denominator

Suppose \(z=2\), then \(U=K=F_4\) since \(f_4\ge2\),
and this invariant fourth grade forces \(f_5=4\).
The pure strip \(F_6=U+wP_2\), \(F_7=U+wP_3\)
and \(CF_5\subset F_6\) give the actual
\(F_5=U+wP_1\). Subtract the coordinate ghost
values of \(w\), so \(w\) is zero there and at the
true forward origin.

Both \(dw\) and \(d(Cw)\) lie in \(M_7\):
\(w,Cw\) are genuinely grade five, so multiplication
by \(E_6\) is through grade eleven, killed by \(d\).
Modulo the true codimension-one \(dP_5\) these two
vectors are dependent. Thus some nonzero affine
polynomial \(B\) and \(P\in P_5\) satisfy
\[
                    d B(c) w=dP(c).
\]
This only divides by genuine nonzero \(d_i\) in reads
on its support, never by an arbitrary affine factor.
Similarly \(bw=dR(c)\), \(\deg R\le4\), and
\(b C^2w=d\widetilde R(c)\), \(\deg\widetilde R\le4\),
since both \(w,C^2w\in F_6\). Comparing
\(x^2 R-\widetilde R\) of degree at most six on
\(r_d\ge16\) distinct labels gives \(\deg R\le2\).

Use the monic mask \(S\) of the at most one clean
\(b\)-live clock already proved; \(S=1\) if none.
On \(d\)-active rows \(B(c)w=P(c)\); on any
\(d\)-clean, \(b\)-live row \(S(c)=0\). Therefore
the exact pointwise equality
\[
                         b(SP)(c)=d(SBR)(c)
\]
holds on all physical rows. Test by \((SP)(c)\):
the true ordinary square integral has degree at most
twelve and the true \(d\) signed moments of
\(S^2B R P\), degree at most ten, vanish. Hence
\(P=0\) and \(B(c)w=0\) at every \(d\)-active row.
At clean \(b\)-live rows \(w=0\) from \(bw=dR\);
at other \(d\)-clean rows it is zero by the cleaned
ghost coordinates and the true origin. Consequently
\(w\) is supported at at most one numerical clock,
the possible root of the nonzero affine \(B\).
This contradicts the already actual independent
powers in \(wP_2\). This argument pays the entire
one-dimensional grade-seven leakage without
assuming \(M_7=dP_5\) or selecting a root of \(B\).

These two actual rank cases exclude every \(r_d\ge16\).
Together with the exact low-support packet, the
remaining non-full \(E_{11}\) counts are precisely the
candidate counts \(r_d\in\{13,14,15\}\).

## Exact replay and Lean boundary

~~~sh
python3 -B verify_inputs.py --repo /path/to/RKResearch
python3 -B replay.py
lean -j1 HighQuadraticCap.lean
sha256sum -c SHA256SUMS
~~~

The exact replay enumerates the physical support and
polynomial-degree budgets and checks the two-amplitude
eliminant; stock Lean checks the same integer windows
and abstract ring identity. The genuine real stage
flag, signed filtration, quadrature and chronology
arguments are mathematical, not a whole-tableau
native theorem.
