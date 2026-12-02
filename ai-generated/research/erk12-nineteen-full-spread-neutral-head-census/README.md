# Exact effective head count in the neutral protected full spread

**Result.** For a real strict width-nineteen ordinary rooted
order-twelve ERK tableau with the actual flags
\[
 bA=bY,\quad (bA)_{18}\ne0,\quad (f_5,f_6)=(5,7),\quad
 F_6=F_5+CF_5,\quad (\dim L_4,\dim L_5)=(4,5),
\]
suppose \(BF_6\subset K\), where \(B=\operatorname{diag}(b)\)
and \(K\) is the maximal clock-invariant subspace of
\(W=\operatorname{Ann}(E_6)\). Let \(U\) be the maximal
clock-invariant subspace of \(F_6\). With the actual head
lengths \(r=\dim(F_6/U),\,q=\dim(W/K)\), there are **exactly
\(r+q\)** effective numerical forward head labels. The pooled
signed dual-forward product is nonzero at every one, with
the explicit rational form below. The census counts local
rooted feature ranks, not distinct physical stages, and
does not change the tableau. No additional signs, distinctness
of original clocks, or weights at the physical origin are
required.

Use true grade equal to rooted size minus one,
\(c=A\mathbf1,\ C=\operatorname{diag}(c),\,Y=I-C,\)
and \(P_j=\mathbb R[X]_{\le j}\). Use the actual
[terminal and forward ledger](../erk12-nineteen-aligned-five-seven-terminal-alias-ranks/README.md#3-full-sixth-spread-with-genuine-fourth-rank-four)
and
[adjoint head ledger](../erk-midpoint-adjoint-no-first-saturation/README.md#3-exact-original-fourth-grade-head-only-at-its-stated-rank).
In particular \(E_6=P_6(c)+F_6\),
\[
 \begin{split}
 F_6&=U+wP_{r-1}(C),\qquad \dim U=7-r,\\
 W&=L_5=K+sP_{q-1}(C),\qquad \dim K=5-q,\\
 F(c)&=e_{19}+U_0+wQ(c),\qquad U_0\in U,\ Q\in P_{r-1},\\
 F&=XD,\qquad D=132X^5-330X^4+300X^3-120X^2+20X-1 .
 \end{split}                                                     \tag{1}
\]
The literal stage 19 is at clock 1 with weight \(1/42\),
and \(e_{19}\in E_6\). All objects here are on the original
nineteen physical coordinates. For example the neutral premise
\(BF_6\subset K\) is automatic whenever \(r\ge q+2\):
the true \(BF_5\subset W\) and full spread give
\(BF_6\subset W+WC=K+sP_q\).
Its maximal invariant subspace is \(K\), so \(BU\subset K\).
If \(Bw\) had a nonzero quotient multiplier of degree
at most \(q\), its first overflow to degree \(q+1\)
would use at most \(q+1\le r-1\) further true \(B\)-images
of clock marks of \(w\). This is impossible on the at least
\(q+2\) effective dual labels of \(s\) modulo \(K\).

## 1. Work on original clock fibres, including any raw origin

For an occupied numerical clock \(a\), let \(x^a\) denote
the actual projection of a vector \(x\) onto the whole
\(a\)-fibre, extended by zero elsewhere. Both invariant
cores are stable under these projections, since the
projectors are interpolation polynomials in \(C\) on the
finite set of distinct numerical clocks. This does not
merge any coordinates or assume a nonzero weight at any
locally measured peer.

The localized \(B\)-image of every \(F_6\) vector lies
in \(K\), so its constant pairing is zero. Applying
this to (1) gives
\[
             F(a)\sum_{c_i=a}b_i=b_{19}\mathbf1_{a=1}.
\]
It follows from the attached
[exact fixed cardinal rule](../erk12-nineteen-aligned-five-seven-variable-cubic-fit/README.md#3-original-honest-scalar-axes-and-the-three-linear-residuals)
and the true scalar moments that the ordinary pools are
precisely the positive fixed Lobatto weights on
\(\mathcal N=\{0,1\}\cup\Xi\), \(\Xi=Z(D)\subset(0,1)\),
and zero outside. In particular all seven fixed labels
are actually occupied, whatever the signs on their
individual peers.

The projection of genuine \(E_6\) to the actual
\(a\)-fibre has feature space
\(\langle\mathbf1^a,U^a,w^a\rangle\); the marks are
scalars on that fibre. Its local annihilator is exactly
the set of actual \(W\)-rows supported on \(a\).
The direct sum of these local annihilators is \(K\):
each is already invariant under the clock, and an
invariant row space decomposes into them by the
same spectral projections. Hence the sum of all
**local** \(E_6\) feature ranks is \(19-\dim K\),
not generally \(\dim E_6\).

At a fixed label \(a\in\mathcal N\), its nonzero
ordinary pool and the zero pure pools imply that
\(\mathbf1^a\) is independent of \(\langle U^a,w^a\rangle\).
At an outside label \(F(a)\ne0\), and there is no
terminal coordinate on that fibre; the actual marker (1)
puts \(\mathbf1^a\) in \(\langle U^a,w^a\rangle\).
Thus the exact local rank is
\[
       \dim U^a+\mathbf1_{\,w^a\notin U^a}
                     +\mathbf1_{a\in\mathcal N}.
\]
If \(\mathcal B=\{a:w^a\notin U^a\}\), summing gives
\(14+q=19-\dim K=(7-r)+|\mathcal B|+7\).
Consequently \(N=|\mathcal B|=r+q\).

## 2. Nonzero signed reads and the proper Cauchy identity

Let \(t_a=s\,w^a\). If \(t_a=0\), the column \(w^a\)
annihilates the whole \(W\): it annihilates \(K\) by
invariance and \(w\in F_6\), and its \(sP_{q-1}\) reads
are its scalar multiples of \(t_a\). Therefore
\(w^a\in E_6\). Its true model \(P\) through grade six
satisfies \(P(0)=0\) because \(w\) is pure and hence the
actual origin read of \(w^a\) is zero. This is valid even
if the original physical origin is raw or shares a clock
with a later active peer. Its pooled ordinary read is
zero since \(B w^a\in K\); hence \(bC^j w^a=0\) for
\(0\le j\le5\). These are genuine order costs \(6+j\le11\).
Writing \(P=XP_0\) gives
\(\int_0^1 X P_0(X)^2\,dX=0\), so \(P=0\).
Thus \(w^a\) is a genuine \(F_6\) pure; its one-clock
support then puts it in \(U^a\) by maximal invariance.
Conversely \(s\) annihilates all \(U^a\). We have proved
\(t_a\ne0\) exactly at the effective labels.

Write \(B_N(X)=\prod_{a\in\mathcal B}(X-a)\), and put
\[
 \mathcal M(X)=\sum_a\frac{t_a}{X-a},\qquad
 \Sigma(X)=\sum_a\frac{s\mathbf1^a}{X-a}.
\]
The \(sP_{q-1}\) rows against \(wP_{r-1}\) give the
moments of \(t\) through \(N-2\). The exact \(N\)-site
Cauchy numerator is therefore a nonzero constant:
\[
               \mathcal M=\frac{\nu}{B_N},\qquad \nu\ne0 .
\]
Localizing the marker and using
\(s\,U_0^a=0,\ s e_{19}=0\) gives equality of the
residues of \(F\Sigma\) and \(Q\mathcal M\) at every
actual label. Their difference has no remaining
polynomial part: \(\Sigma\) has moments through
\(q+5\) by \(sP_{q-1}\) against \(P_6(c)\), and
\(\deg Q\le r-1\). Both sides decay as \(O(X^{-q-1})\).
Thus the original pooled Cauchy reads satisfy
\[
                      \Sigma=\frac{\nu Q}{F B_N}.                \tag{2}
\]
In particular an effective label in \(Z(F)\) forces
\(Q(a)=0\), as seen from the nonzero simple pole of
\(\mathcal M\) and the regularity of \(F\Sigma\) there.
No claim about the individual signed reads is made when
a fibre has multiple physical peers.

## 3. Solitary five-head consequence

At \(r=5,q=3\) the neutral premise is automatic.
In the [original solitary first-five inlet](../erk12-nineteen-aligned-five-seven-five-head-solitary-repeat/README.md),
\(d\in U\) gives \(U=\mathbb Rd+\mathbb Ru\) with
\(u\) at \(p=c_4=c_5=2c_3\ne0\), and in its
\(w_2=u_2=0\) gauge the actual \(d\)-support is
disjoint from \(u,w\). The independent \((v,m)\)
reads at stages 4 and 5, for \(v=Ad,\ m=A(Cv)\),
give independent local \((u,w)\) reads there.
Therefore \(p\) is an effective label. There is no
ineffective active \(w\)-label elsewhere: a localized
\(w^a\in U^a\) off \(p\) could only be a multiple of
\(d\) on the \(d\)-clock, and its read is disjoint from
\(d\). Thus there are exactly eight actual head-active
labels, seven off \(p\).

Write \(v=a_0u+wR(c)\), \(v^2=a_1u+wS(c)\) with
\(0\ne R\in P_1,\ S\in P_4\); the square is genuinely
in \(F_6\) and its \(d\) coefficient is zero at physical 2.
At each of the seven original off-\(p\) active labels,
the same actual nonzero \(w\) read gives \(F=wQ\) and
\(S=wR^2\), even at a root of \(R\). It is neither a
\(d\)-support coordinate nor the literal terminal.
Consequently
\[
           FR^2-QS = \frac{B_8}{X-p}\,L,\qquad L\in P_1 .
\]
If \(p\in Z(F)\), equation (2) forces \(Q(p)=0\) and
hence \(L(p)=0\), not necessarily \(L=0\).
A nonterminal numerical unit peer is not a root of \(F\);
it is retained. In particular a putative exclusion using
eight distinct off-\(p\) active labels would have a vacuous
premise in this chart.

The proof is written exact rank and moment algebra,
with only the stated prior fixed cardinal rule and
terminal data. It is not a new native theorem, an
exclusion of the saturated solitary chart, or a
change to the unrestricted real **19–21** interval.
