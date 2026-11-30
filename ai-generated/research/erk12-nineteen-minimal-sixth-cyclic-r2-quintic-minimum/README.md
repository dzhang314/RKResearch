# A minimum fourth adjoint cannot sustain the cyclic quintic ERK12 head

**Result.** At strict real width nineteen and ordinary rooted
order twelve, assume \(f_5=5,f_6=6\), full nonaligned cyclic
\(W=L_5=\operatorname{Ann}(E_6)=\ell P_5\) with
\(\ell=bA-b(I-C)\ne0\), forward head length \(r=2\), and
the exact quintic head fit left by the
[two-head analysis](../erk12-nineteen-minimal-sixth-cyclic-r2-fit/README.md).
Then \(L_4=\ell P_3\) is impossible. Since true marks
give \(\ell P_3\subset L_4\subset\ell P_4\), the sole
remaining full-cyclic branch has quintic \(r=2\) and
\(L_4=\ell P_4\). Other noncyclic and pure ranks are
not addressed. The real interval stays **19–21**.

Use grade equal to rooted size minus one, and set \(Y=I-C\).
Use \(\ell P_j\) with either \(C\) or \(Y\) as clock, which
defines the same space. The two-head analysis establishes
\(L_2=\ell P_1,L_3=\ell P_2\), and fourteen distinct
\(\ell\)-active physical stages. The final **six actual
original stages** are all \(\ell\)-active with distinct
clocks. We do not identify their numerical order with
physical order and do not assume their individual
\(b\)-weights are nonzero, except the literal terminal
\(b_{19}\ne0\) by the real width-eighteen exclusion.
In particular the terminal reflected clock
\(t=1-c_{19}\ne0\), since \(\ell_{19}=-b_{19}t\)
is active there.

## 1. Two exact reverse pivots paid at grades two and three

Write \(N\) for the strict transpose in reversed original
physical order, and \(v=b^{\mathsf T}\) with that same order.
Reflected clock values are \(y\). The true first three
backward rooms give actual identities, including on raw
positions,
\[
 \begin{split}
 Nv&=v y+\ell,\\
 N(v y)&=v y^2/2+\ell R_1(y),\qquad
 N(v y^2)=v y^3/3+\ell R_2(y),\\
 N\ell&=\ell D_1(y),\qquad N(\ell y)=\ell D_2(y)
 \end{split}
\]
with \(\deg R_j,\deg D_j\le j\).
Both \(D_j\) have full degree \(j\). This is precisely
the \(k=1,2\) part of the
[nonzero reverse pivot](../erk12-nineteen-six-pure-cyclic-tail/README.md#2-six-distinct-active-tail-clocks-are-impossible-including-raw-rows),
which for those two values uses only the first three
actual distinct active rows and these displayed identities.
For completeness: if \(D_1\) loses degree, strictness
gives \(D_1=0\), and the first-to-second reverse tap
is zero. Then on the first two rows \(\ell=-vy\)
and \(R_1=y/2\). The last equality is global by
degree one, so \(N G=yG/2\) for \(G=\ell+vy\).
If \(G\) is nonzero its first nonzero read must
have \(y=0\). The polynomial
\(D_2+R_2-y^2/3\) then vanishes at that read and
at the first two distinct nonzero reflected clocks,
by applying \(N\) to \(yG\) on those three prefix
cuts. It is identically zero, and \(N(yG)=y^2G/3\)
forces \(yG=0\) by strictness. The same conclusion
holds for \(G=0\). In either case the ordinary
moment \(\ell y\mathbf1+bY^2\mathbf1=1/3\)
contradicts this.

If \(D_2\) loses degree, then \(N(\ell(y-t))=0\)
by its first two distinct actual roots and degree
at most one. The second-to-third reverse tap is
zero, so only the first reverse row can be a donor
on the first three. On these rows put \(a_i=v_i/\ell_i\)
and \(a_1=-1/t\). Their actual \(Nv,N(vy)\)
identities give
\[
 a_i y_i=Z_0(y_i),\qquad a_i y_i^2/2=Z_1(y_i),
 \quad Z_0=a_1D_1-1,\quad Z_1=-D_1-R_1,
\]
where both \(Z_j\) are affine. The three distinct
clocks imply \(2Z_1=yZ_0\), hence \(Z_0\) is the
constant \(-1\) by the first read. Therefore
\(\ell=-vy\) on those first three.
Comparing \(N(\ell y)=-N(vy^2)\) on that same
prefix gives \(D_2+R_2-y^2/3=0\) by degree two.
The preceding strict \(yG\) contradiction applies
again. This proves both pivots without division
by a zero weight.

## 2. A five-position suffix with the full word budget four

Choose the last seven \(\ell\)-active original stages
in **primal** physical order. Their reflected clocks
are \(y_0,\ldots,y_6\), with \(y_6=t\). The possible
gap between the first and second of these seven does
not affect what follows: the final six selections
are precisely the physical suffix of length six.
Let \(Q(X)=\prod_{i=0}^6(X-y_i)\) and let \(v_0\)
be the actual column supported on those seven
coordinates, with entries \(1/(\ell_i Q'(y_i))\)
where \(\ell_i\) denotes the original row entry at
the associated representative. Define
\[
 v_j=\left(\prod_{i<j}(Y-y_i I)\right)v_0,\qquad 0\le j\le6.
\]
The exact barycentric mark \(\ell p(Y)v_0=[X^6]p\)
for every \(\deg p\le6\) is just leading-coefficient
interpolation on seven distinct labels. Thus
\(v_0\in E_6\) by the genuine annihilator
\(W=\ell P_5\), and \((Y-y_j I)v_j=v_{j+1}\).
For \(j\ge2\), \(v_j\) is supported on the
literal last \(7-j\) physical positions.

Assume \(L_4=\ell P_3\). For \(j=2,3,4,5\),
\[
                              A v_j=\kappa_j v_{j+1}.        \tag{1}
\]
Indeed strictness leaves the last \(6-j\) positions.
For every \(0\le m\le4-j\) the true row
\((\ell Y^m)A\) belongs to \(L_{m+2}=\ell P_{m+1}\).
Its degree after multiplying the \(j\) Newton
factors is at most five, so it kills \(v_0\).
The \(5-j\) independent marks constrain the actual
suffix of \(Av_j\) to exactly the line \(v_{j+1}\).
For \(j=5\) this just means the one possible
terminal position. Evaluating \(\ell A v_5\)
and \(\ell Y A v_4\) gives \(\kappa_5,\kappa_4\)
as the leading coefficients of \(D_1,D_2\)
by the degree-six barycentric mark. They are nonzero.

Here is the full effective cost payment used next.
For every word of the form \(A^kY^a A^i\) with
\(d=k+a+i>0\), the genuine one-slot adjoint difference
\[
 bA^kY^aA^i-\frac{(k+a)!}{k!}\,bA^d\ \in L_d
\]
has zero continuous scalar functional. This follows
by \(k\) upper primitives from \(b\), then multiplication
by \(Y^a\), then \(i\) upper primitives, or directly
by the [paid word identity](../clock-localized-tail/PENULTIMATE-PAID-TAP.md#the-paid-word-equations).
All words needed here have \(d\le4\), so their
actual residuals lie in \(\ell P_{d-1}\). They
therefore vanish on \(v_j\) whenever
\(d+j-1\le5\). This pays **all** those words
through \(d=6-j\) for \(j=2,3,4,5\).
The same reasoning, or expansion into the paid
words, pays the specific tested commutator
words below. We are not treating \(v_j\) as
a lower forward grade, nor treating the
ordinary order as thirteen.

Strictness and (1) now force \(\kappa_3,\kappa_2\)
nonzero. In order, use \(bA^2Y v_3=3bA^3v_3\)
and \(bA^3Y v_2=4bA^4v_2\).
If the tested \(\kappa_j\) were zero, its own
positive \(A\)-powers would vanish, but the
strict clock shift \((Y-y_j)v_j=v_{j+1}\)
would leave the nonzero remaining product of
\(\kappa\)'s into \(b v_6=b_{19}/\ell_{19}=-1/t\).
These are actual physical paths.

## 3. The four-cost terminal tap is forced to vanish one position early

Take \(z_i=A^i v_2\), \(0\le i\le4\), and
\(\mu_i=bz_i\); \(\mu_4\ne0\). The \(z_i\)
are a chronological basis on the actual
five-position suffix. Write \(q=\mu_3/\mu_4\),
\(r_2=q^2-\mu_2/\mu_4\) and choose \(r_3\)
so that \(u=z_1-qz_2+r_2z_3+r_3z_4\)
is killed by \(b\). By construction
\(bAu=bA^2u=0\) as well. These three
tests have this precise kernel line on the
last four positions, by their triangular
top coefficients \(\mu_4\).

For \(D=AY-YA-A^2\), the paid words through
four make \(bD v_2,bADv_2,bA^2Dv_2=0\).
Thus \(Dv_2=(y_2-y_3)u\), using its first
subdiagonal coefficient in this actual basis.
This scalar is nonzero by the physical
distinctness. The further paid pure tests
\(bY Dv_2,bAYDv_2,bY^2Dv_2\) are zero
by the same four-cost ledger. In \(bY u\),
all terms except \(r_3bYz_4=r_3t\mu_4\)
sum to \(bAu=0\), so \(r_3=0\).
In \(bAYu\) the first two terms cancel by
\(2(\mu_3-q\mu_4)=0\); the only remaining
term is \(r_2 y_5\mu_4\).
If \(r_2\ne0\), this would give \(y_5=0\).
But in \(bY^2u\) the same two paid terms
cancel, leaving \(r_2 bY^2z_3\).
Since \(z_3\) is supported on just the last
two physical rows and \(y_5=0\), one has
\(bY^2z_3=t\,bYz_3=t\mu_4\ne0\).
This contradiction proves \(r_2=0\), i.e.
\(\mu_3^2=\mu_2\mu_4\).

Finally \((Y-y_2)v_2=v_3=A v_2/\kappa_2\),
so its two exact word reads give
\[
 (4-\kappa_2^{-1})\mu_4=y_2\mu_3,\qquad
 (3-\kappa_2^{-1})\mu_3=y_2\mu_2 .
\]
Multiply the first by \(\mu_3\) and the
second by \(\mu_4\), subtract, and use the
geometric identity. It gives \(\mu_3\mu_4=0\),
so \(\mu_3=0\) and then \(\mu_2=0\).
Consequently both \(b v_5\) and \(b v_4\)
vanish, by the already nonzero top chain
factors. On the last two and three actual
clocks these are the first and second leading
divided differences of the ratios \(b_i/\ell_i\).
Thus all three ratios agree, equal to \(-1/t\)
by the literal terminal.

On those first three actual reverse rows,
\(N\ell=-tNv\) and \(N(\ell y)=-tN(vy)\),
since their strict predecessors also have the
same ratio. The affine and quadratic identities
therefore give \(D_1=y-t\) and
\(D_2+tR_1=y^2/2\) globally. In particular
\[
                         N[y(\ell+t v)]=y^2(\ell+t v)/2.
\]
Strictness now forces \(y(\ell+t v)=0\):
this input itself vanishes on every \(y=0\)
row, and its earliest nonzero entry elsewhere
would require a strictly earlier nonzero entry.
This contradicts its true sum \(t/2\), since
\(\ell Y\mathbf1=0\) and \(bY\mathbf1=1/2\).
It is essential to use the marked identity
with all three ratios, not just the unmarked
one (which could allow nonzero unit inputs).

[MinimumQuinticBudget.lean](MinimumQuinticBudget.lean)
checks the exact word and physical suffix
budgets on stock Lean. The graded and algebraic
argument is written, not a full native theorem.
