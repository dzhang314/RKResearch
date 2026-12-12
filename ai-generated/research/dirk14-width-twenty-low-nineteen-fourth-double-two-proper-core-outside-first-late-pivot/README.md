# The actual late hidden pivot after a proper outside-first witness

**Necessary conditions, exact chart.** Use the real width-twenty
order-fourteen tuple \((12,14,15,16,18,19,20)\) for \(e_6,\ldots,e_{12}\)
and the two-proper-clock invariant-third setup of the [outside-first
result](../dirk14-width-twenty-low-nineteen-fourth-double-two-proper-core-first-outside/README.md):
\(c_s\ne1\), rank-three reverse invariant core \(U\subset M_4\), genuine
\(q=D_2\) supported on the two distinct proper reflected clocks
\(\alpha,\beta\), and \(K=M_3\) their two clock-local lines. In this packet
assume the actual extra \(U/K\) pivot \(j\) is strictly after the first
retained proper witness \(a\). Write \(p\) for its clock, and \(s_*\) for
the other core clock (\(\{p,s_*\}=\{\alpha,\beta\}\)). Write \(b\) for the
second full proper retained witness. As below, ordering against \(a\) or \(b\) means ordering against the corresponding physical witness, not ordering the numerical clocks. The genuine order gives \(a\) outside the two cores and \(j<b\).

The explicit extra diagonal requires no weighted reflected zero through
\(j\). The final cubic read imposes the separately stronger hypothesis of no
such zero through \(b\). A reflected clock-zero row is untouched by either
quotient, because both removed spaces are supported on the two proper core
clocks. Its scalar entry and physical position are therefore the same in the
original, \(K\)-quotient, and full-quotient chronologies. An interposed
original weighted zero is not ruled out.

## 1. The actual first proper outside row pays both local ratios

Write \(q=q_p+q_{s_*}\) by clock localization, and use \(N,Y,v\) in original
reflected chronology. The true \(Nq\in K\), with \(D_1=0,D_2=q,D_3\in K\).
Let \(\pi_K,E_K,Q_K=I-E_K\pi_K\) be the causal intermediate \(K\)-quotient,
as in the [buried-weight theorem,
§4](../dirk14-width-twenty-low-nineteen-fourth-double-rank-three-buried-weight/README.md#4-separate-refinement-when-the-actual-third-space-is-invariant).
In the full \(U\)-quotient every retained scalar entry strictly before \(a\)
is zero: no proper entry has debuted, and the outside-first theorem rules
out the first weighted reflected zero in that prefix. Hence the original
\(v\) agrees there with its omitted \(U\)-part. Its further \(U/K\)
component is a multiple of a vector that starts at \(j>a\), so before \(a\)
only the \(K\)-part remains. This is the restriction of \(Q_Kv=\lambda_p
q_p+\lambda_{s_*}q_{s_*}\). The two original nonzero weighted proper labels
before \(a\) pay both nonzero coefficients and put both chronological \(K\)
pivots before \(a\). The coefficient on the literal terminal fibre
\(\alpha\) is \(2/\alpha^2\) by the literal \(D_2\) read.

The \(a\)-row is outside both cores. Let \(S_p,S_{s_*}\) be its actual
aggregate raw weighted taps from their respective clocks into that row. The
only preceding weighted proper clocks there are the two cores, and there is
no preceding weighted origin by the two-proper-clock sink in the
outside-first proof. The \(D_1,D_2,D_3\) equations at this raw row are exact
scalar primitives. Eliminate its diagonal from those three equations. With
\(v_a\ne0\), the two results are
\[
 \frac{S_p}{v_a}
    =\frac{a^2(3s_*-a)}
        {6(p-s_*)(p-a)},\qquad
 \frac{S_{s_*}}{v_a}
    =\frac{a^2(a-3p)}
        {6(p-s_*)(s_*-a)} .
\tag{1}
\]
For example subtraction of \(a\) times the first primitive from the second
gives \((p-a)S_p+(s_*-a)S_{s_*}=-a^2v_a/2\); subtraction of \(a^2\) times
that first primitive from the third gives the corresponding square
difference with right-hand side \(-2a^3v_a/3\). These solve to (1).

The additional actual read \((Nq)_a=0\) since \(Nq\in K\) is
\[
              S_p/\lambda_p+S_{s_*}/\lambda_{s_*}=0.
\tag{2}
\]
Neither tap sum can vanish (then both would, contrary to the first
difference). Hence \(a\ne3p,3s_*\) and
\[
 \frac{\lambda_p}{\lambda_{s_*}}
      =\frac{(a-3s_*)(s_*-a)}
             {(a-3p)(p-a)} .
\tag{3}
\]
In particular \(H_a=S_p/\lambda_p\ne0\) for \(H=\pi_K Nq_p\); at \(a\) no
intermediate projection changes that coordinate.

## 2. Through the actual extra row: nonzero literal diagonal

Now assume there is no weighted zero through the actual \(j\). The
intermediate quotient has no proper scalar inputs before \(a\) and only
proper label \(a\) strictly before \(j\). At \(j\) its true \(p\)-clock
scalar entry \(y=(\pi_K v)_j\) is nonzero by the buried-weight theorem. The
actual intermediate operator is \(N_K=\pi_K N E_K\). Its diagonal at any
retained row equals that row's original diagonal: any projection correction
uses earlier deleted-pivot rows, which cannot read its own later coordinate.
Write this literal diagonal at \(j\) as \(\Delta_j\).

For \(\deg P\le2\), the original primitive discrepancy lies in \(M_{\deg
P+1}\subseteq M_3=K\), and the actual omission is the advance of
\(Q_K(vP)=\lambda_p P(p)q_p+\lambda_{s_*} P(s_*)q_{s_*}\). Since
\(N(q_p+q_{s_*})\in K\), its two projected advances are \(H\) and \(-H\).
Hence, for the actual intermediate scalar base \(v^K=\pi_K v\),
\[
     N_K(v^K P)-v^K JP=-H\,c(P),\qquad
      c(P)=\lambda_p P(p)-\lambda_{s_*}P(s_*) .
\tag{4}
\]
The inputs of \(P=(x-a)(x-p)\) vanish through \(j\), so at that row
\[
 \frac{H_j}{y}
    =-\frac{p^2(3a-p)}
              {6\lambda_{s_*}(s_*-a)(s_*-p)}.
\tag{5}
\]
Here \(JP(p)=p^2(3a-p)/6\); the denominator is paid by the distinct labels
and nonzero core ratio. For \(P=x-a\) the strict input history is zero, so
the same actual row gives
\[
 \Delta_j=\frac{p(p-2a)}{2(p-a)}
    -\frac{H_j}{y}
       \left(\lambda_p-
                    \lambda_{s_*}\frac{s_*-a}{p-a}\right)
       =\frac{p(a-p)}{a-3p}.
\tag{6}
\]
The last equality substitutes (3) and (5) and expands \((p-2a)(a-3p)-p(3a-p)
=-2(a-p)^2\). In particular \(\Delta_j\ne0\); no sign assertion is implied.

The quadratic band also pays the genuine tap from the preceding proper label
\(a\). In (4) with \(P=x-p\) its own \(j\) input is zero. If \(S_{a,j}\) is
the actual original weighted tap sum from prior \(a\)-rows into \(j\), this
intermediate read has exactly the same tap sum: all \(a\) weights are
outside \(K\), and the earlier deleted \(p\)-pivot row lies before \(a\), so
it has zero output on an input supported only at \(a\). Equations (4)–(5)
then give
\[
       \frac{S_{a,j}}y
           =-\frac{p^2(p-3s_*)}{6(a-p)(a-s_*)}.
\tag{7}
\]
Thus outside the core ratio \(p=3s_*\) this actual tap sum is nonzero. We
have not asserted that \(\Delta_j\) or any tap is positive.

## 3. A paired cubic read at the next proper witness

Suppose, separately, that no weighted zero intervenes through \(b\). In the
\(K\)-quotient the only proper scalar labels through that row are \(a,p,b\):
the additional \(U/K\) line is local at \(p\), and no other full-quotient
proper witness has appeared. For a cubic \(P\), the true original primitive
discrepancy projects to \([x^3]P\,M\), where \(M=\pi_K D_4\). The omission
is still the same exact functional \(c(P)\). Thus the genuine cubic-input
law is
\[
 N_K(v^K P)-v^K JP
                  =[x^3]P\,M-Hc(P).
\tag{8}
\]
No higher scalar cap or equality of \(M_4\) with \(U\) is used.

Take \(B=(x-a)(x-p)(x-s_*)\). It has \(c(B)=0\), so at \(a\) its zero input
gives \(M_a=-v_a JB(a)\). The actual \(\pi_K M_4\) is the sum of the one
local \(p\)-line and the \(H\)-line: \(H\in\pi_K M_4\) and \(H_a\ne0\).
Consequently away from \(p\), \(M=\kappa H\) with the exact \(\kappa=-v_a
JB(a)/H_a\). At \(b\ne p\), \(H_b\ne0\), since the further projection of
\(H\) by the local \(p\)-line is a nonzero constant multiple of the full
moving head and both witnesses have paid nonzero head.

On the actual \(T_b=(x-a)(x-p)(x-b)\) input the entire prefix through \(b\)
is zero. Equation (8) therefore gives the closed necessary row constraint
\[
       J T_b(b)
       +\frac{H_b}{v_b^K}
         \Big(\kappa+\lambda_{s_*} T_b(s_*)\Big)=0 .
\tag{9}
\]
Here \(v_b^K\ne0\) at the actual full weighted witness; passing from the
\(K\)-quotient to the full quotient changes only entries at \(p\), and \(b\ne
p\). This read uses the true \(D_4\) residual and its ambient rank-two band
after the \(K\)-projection; it does not fit an independent discrepancy
coefficient at \(b\). No conclusion on an interposed zero after \(j\) is
deduced from (9).

Equations (1)–(9) are necessary restrictions, not an exclusion of the
outside-first chart. The early \(j<a\) special core-ratio case, later
weighted zero placements and the unrestricted stage interval remain
distinct. This source-only proof adds no arithmetic or Lean run.
