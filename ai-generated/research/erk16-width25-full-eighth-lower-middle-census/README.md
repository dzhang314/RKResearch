# Width-25 full eighth pure rank with lower seventh rank: original paid census

Consider an original strict explicit width-25 tableau of ordinary
order sixteen over a field \(K\) where \(16!\ne0\). Grades are
rooted size minus one. Let \(f_j=\dim F_j\) and assume \(f_8=10\)
and \(f_7\le8\). The latter leaves \(f_7=7\) or \(8\).
Write \(o,t\) for the original first and last coordinates,
\(c=A\mathbf1,\ C=\operatorname{diag}(c),\ y=1-c\),
\(N=A^T,\ d=2N(yb)-y^2b\), and \(S=\{y_i:d_i\ne0\}\).
The **\(f_8=9\)** backward-slack chart is not treated here.
This is a written structural refinement and partial exclusion,
not a general width-25 result.

## 1. The original band, with its complete higher cutoff

The earlier [maximal-middle band ingress](../erk16-width25-maximal-middle-band-ingress/README.md)
is unchanged through exact reverse ranks \(0,\ldots,6\) except
that now \(\dim E_7=f_7+8\). Its crop uses the existing
width-25 lower bound only at width 24; thus \(b_t\ne0\).
The exact midpoint gives \(\dim E_8=19\). The original reverse
capacity then gives zero first reflected seed, \(c_t=1\),
\(d_t=0\), the full true monomial flag \(L_6=E_8^\perp\)
of rank six, all lower \(L_n\) of exact rank \(n\), and
terminal-zero \(L_n\) in the original coordinates. It also
gives \(e_t\in E_8,\ e_t\notin E_7\).
The all-paid one-site proof applies since the rank-two and
rank-three reverse clock escapes are still forced, and
\(2\le |S|\le5\) is excluded by the same clock-invariant
completed-hull gains against one-step ranks. If \(|S|=6\),
outgoing Hermite at \(L_6\) would cost \(\dim L_7\ge10\).
But \(L_7\subseteq E_7^\perp\) is terminal-zero, hence has
dimension at most \(25-(f_7+8)-1=16-f_7\le9\).
Consequently \(|S|\ge7\) and
\[
                             E_8^\perp=d\,K[X]_{\le5}(y).
\]
If \(|S|=7\), the completed invariant band of rank seven
lies in \(L_7\); it need not equal \(L_7\) here.
Its outgoing gain into \(L_8\) still costs at least
\(7+4=11\). The appropriate \(E_6^\perp\) terminal-zero
bound is \(25-(f_6+7)-1=17-f_6\), so \(f_6\le6\).
Paid fifth rank and strict pure growth give \(f_6=6,f_5=5\).

A useful exact higher-grade consequence does not use \(f_7\).
For \(8\le j\le13\),
\[
 E_j^\perp=d\,K[X]_{\le13-j}(y),\qquad
                  E_{j+1}=E_j+C E_j .
\]
Indeed each weighted seed polynomial of degree at most
\(13-j\) annihilates \(E_j\) at the original cost
\(j+(13-j)+3=16\). If the full band formula holds at \(j\),
it is not invariant under the adjoint clock action:
the top polynomial times \(1-y\) has one higher degree,
separated on the at least seven seed labels. Therefore
\(E_j+C E_j\subseteq E_{j+1}\) increases the numerical
rank by at least one, while the still-paid sub-band has
one lower dimension in the annihilator. This proves
both equalities by induction (for \(j=13\), the next
annihilator is zero). In particular \(\dim E_9=20\)
and \(E_{14}\) is the whole physical space. No pure
advance is inferred solely from these numerical
equalities.

## 2. The blind support debit through grade nine

Let \(m\) be the number of actual seed rows. When
\(|S|\ge8\), the paid signed seed pool argument gives
\(m\ge15\), and \(m\ge16\) if \(|S|\le14\).
When \(|S|=7\), each pool is zero and \(m\ge14\).
Let \(G=\{i\notin\{o,t\}:d_i=0,\ y_ib_i=0\}\), and
let \(\mathcal H\) be its original carrier with terminal
compensation to zero \(b\)-mass. Then \(h=\dim\mathcal H=|G|\).
It is clock-invariant. It belongs to \(F_8\): each column
belongs first to \(E_8\) by support and the full band;
its actual model of degree at most eight has origin
zero and eight zero ordinary probes through powers
zero to seven. The \(X\)-weighted Cauchy test kills
that anchored model at maximum size \(8+7+1=16\).

The degree-at-most-eight evaluated polynomial space
has dimension nine by the actual midpoint rank formula.
Its intersection with \(F_9\) has dimension at most one.
In fact a polynomial \(P\) in that intersection is anchored
at zero by the genuine pure origin, and the size-sixteen
budget at pure grade nine gives \(\int_0^1 X^kP(X)\,dX=0\)
for \(0\le k\le6\). On \(P/X\) (degree at most seven) the
seven independent \(X\)-weighted tests leave at most
one dimension. Independence follows by restricting to
degrees at most six and the paid Cauchy Gram; no
separation at grade nine or positivity is assumed.
Both \(F_9\) and the degree-eight polynomial space lie
in \(E_9\), so \(f_9+9-1\le20\) and \(f_9\le12\).
The paid outgoing Hermite gain from the invariant
carrier \(\mathcal H\subseteq F_8\) now gives
\(h+4\le f_9\), hence \(h\le8\). The required failed
nonzero forward clock blocks are supplied by at least
six distinct nonzero forward seed clocks; their carrier
values are all zero.

Also, at *every* physical live zero-seed coordinate,
\(F_7\) vanishes by pairing with its genuine coordinate
axis in \(E_8\) at size sixteen. Since an invariant
\(F_7\) would charge four and violate \(f_8=10\),
its actual \(F_7+CF_7\) has dimension at least \(f_7+1\);
both parts vanish on those coordinates. Thus the
restriction of \(F_8\) to those live sites has rank at
most \(9-f_7\), not necessarily zero. The physical
repeat debit for live zero-seed **nonunit** clocks is
also at most \(9-f_7\): the entire zero-seed coordinate
subspace has image of dimension at most \(10-f_7\)
in \(E_8/E_7\), since it is killed by \(dy^6\), a nonzero
functional on that quotient. Each within-clock physical
difference vanishes on \(E_7\) (its \(F_7\) component is
zero at those sites) and on \(e_t\), and these differences
are independent before the quotient. The nonzero class
of \(e_t\) saves one of the \(10-f_7\) available ranks.

## 3. Any actual single fifth-to-sixth advance

Suppose in addition \(f_6=f_5+1\). Paid outgoing
Hermite forbids invariant \(F_5\), hence
\(F_6=F_5+CF_5\). For the actual degree-five/four
fifth fits \((Q,P)\), let \(\mathcal Q\) be the first
polynomial space of rank \(r\). These fits are earned
also with exactly seven seed labels: the comparison of
the two \(yb,y^2b\) fits uses degree at most six. Their
common kernel is \(F_5\cap\mathcal H\).

If \(r>0\), the actual restriction of \(F_6\) to the
seed is the evaluation of \(\mathcal Q+X\mathcal Q\);
polynomials through degree six are separated on the
at least seven seed labels. Its rank is \(r+1\): the
largest degree gives a new direction and the actual
step is only one. The added restriction kernel has
not grown, since zero seed and zero live off-seed pure
values again characterize \(F_6\cap\mathcal H\).
Thus \(F_5\cap\mathcal H\) is stable under \(C\); its
outgoing charge three shows \(f_5-r+3\le f_6\), so \(r\ge2\).
The same literal polynomial-head argument as in the
[seven-seed packet](../erk16-width25-maximal-middle-seven-seed/README.md)
gives \(\mathcal Q=Q_\ast K[X]_{\le r-1}\).
The actual \(XQ_\ast\) and, if \(r\ge3\), \(X^2Q_\ast\)
fits make the partners literally \(XP_\ast,X^2P_\ast\)
by interpolation of degree at most six on the seed;
in rank three this would give the impossible paid
cubic degree-three/two packet. Hence \(r=2\) and an
actual nonzero pair \(Q_\ast,P_\ast\) has degrees at
most four and three. Some degree saturates, since
otherwise the cubic exit applies. Its genuine contrast
has at least four numeric labels; four is ruled out by
the [all-paid weak-four gate](../erk16-paid-weak-four-quartic-second-stop/README.md),
using the actual grade-eight full cover, two direct
unmasked reads, and the latest-different masked read.
Thus \(v\ge5\) distinct labels and \(m+h+v+1\le25\).

If \(f_7=7\), then \(f_5=5,f_6=6\) and also the
sixth-to-seventh step is a single clock advance (the
invariant \(F_6\) would cost three). If \(r=0\),
the two actual advances keep \(F_7\) inside the invariant
carrier. But then all grade-at-most-seven primitive
defects and \(AF_6\) lie in \(\mathcal H\).
The paid incoming gain with \(F_6\) of rank six
requires \(h\ge6+3=9\), contrary to the earned \(h\le8\).
Therefore \(r=2\) and \(h\ge3\).

If \(f_7=8,f_6=6\), \(f_5=5\) and the same argument gives
\(r=0\) or \(2\); in the former case \(F_6\subseteq\mathcal H\).
Incoming grade five gives \(h\ge8\), so \(h=8\),
and \(F_7\not\subseteq\mathcal H\) by the grade-six debit
just proved. If \(f_7=8,f_6=7,f_5=6\), both steps are
single clock advances. A zero fit would keep \(F_7\)
inside \(\mathcal H\) and the incoming grade-six debit
is again impossible. Hence \(r=2\) and \(h\ge4\).
The exactly-seven seed case was already ruled out
at \(f_6=7\) in §1, so \(m\ge15\). Since \(v\ge5\),
the actual count forces \(m=15,h=4,v=5\) on exactly
five physical distinct contrast rows. The seed labels
are exactly fifteen (the smaller case gives \(m\ge16\)).
This is an earned chart, not its exclusion. If
\(f_7=8,f_6=7,f_5=5\), the fifth step is double and
this section does not control the fit rank.

## 4. A five-physical-contrast exit when the blind carrier has rank three

Still in the single fifth-to-sixth case, suppose
\(f_5=5,\ r=2,\ h=3\), and use the same \(Q_\ast,P_\ast\)
as in §3. The actual \(F_4\) pairs refund one degree
under the next actual clock mark. On seven or more
labels this comparison is always of degree less than
the label count. Repeating it through \(F_4\) (not a
direct degree-seven comparison) gives the true
\(F_3\) degree-three/two bound, so \(F_3\subseteq\mathcal H\).
If \(f_4=3\), then \(f_3=2\), and its noninvariance
by paid outgoing gain gives \(F_4=F_3+CF_3=\mathcal H\).
That invariant target contradicts the paid incoming
gain at the single three-to-four increment. Hence
\(f_4=4\). Its fits are on the line of the very same
\((Q_\ast,P_\ast)\), because the other basis pair is
\((XQ_\ast,XP_\ast)\), at least one degree of the
first pair is saturated, and the degree limits in
\(F_4\) are four and three. Thus the full carrier
\(\mathcal H\) is in \(F_4\), and an actual \(F_4\)
column realizes exactly this contrast with no
independent choice of support.

The resulting compensated mask is genuinely grade four.
Its first, and first different, forward ports are paid
through multipliers of degree two by the original
\(F_7\) visibility. If the original origin were not a
contrast, the factor \(X\) in the forward fit and the
same cubic stopped argument as §3 of the
[fourth-grade mask proof](../erk16-paid-reflected-rank-two-fourth-mask/README.md)
give a contradiction, even allowing repeated physical
clocks (the true first-clock mask kills all repeats
ahead of the first distinct read). Hence the origin
is in contrast. If there are **exactly five physical
contrast rows**, they are distinct because \(v\ge5\).
The original four subsequent chronological marks
and the grade-four mask earn precisely the outer and
two inner tests in that referenced proof. Its all-paid
weak-five exclusions therefore transfer unchanged.
No claim here eliminates five numerical labels with
an additional physical repeat, or six/seven labels.

In particular at \(f_7=7\), \(|S|\) between 8 and 14
would force \(m\ge16\), and \(h\ge3,v\ge5\) then force
\(m=16,h=3\) and exactly five physical contrast rows.
This is impossible. The same exact five-row exclusion
works for a positive rank-two \(f_5=5,f_6=6,f_7=8\)
when its count forces \(m=16,h=3\). Other lower-middle
cases remain separate.
