# The stage-fourteen singleton extra has one possible late tail resonance

Consider the original strict explicit width-25 ordinary order-sixteen
chart with pure ranks \((f_5,f_6,f_7,f_8)=(5,6,8,10)\), actual
zero fifth fit, and fifteen reflected seed labels on fifteen
singleton physical seed rows. Work over a field with \(16!\ne0\).
Assume the unique extra nonseed/nonblind/nonterminal row \(e\)
is **stage 14** and all eight blind rows are physically earlier.
This earlier-blind premise is earned for a nonorigin extra by the
[nonzero primitive gate](../erk16-width25-zero-fifth-fifteen-nonorigin-extra-lower/README.md)
in the stated good characteristics, including characteristic zero
and \(103\).

Write \(\xi=y_e\) and \(a_i=y_{14+i}\) for the ten actual
later singleton seeds at stages 15–24. Then \(a_1=\xi\)
and \(a_4=0\); in particular the first later seed shares
the extra clock, and physical stage 18 shares the terminal's
reflected numerical clock. The ultra-late moment configuration
is made precise below. This is a necessary resonance, **not**
an exclusion of it.

## 1. Actual suffix vectors and available probe lengths

For \(1\le k\le10\) let \(T_k(Z)=\prod_{i=k}^{10}(Z-a_i)\).
Write \(g_k\) for the actual suffix vector with
\(d_{14+i}(g_k)_{14+i}=1/T_k'(a_i)\) for \(i\ge k\)
and zero on all other sites, including the terminal.
Put \(G_{k,n}=b^{\mathsf T}A^n g_k\).
The [full graded bands](../erk16-width25-full-eighth-lower-middle-census/README.md)
give \(g_k\in E_{4+k}\) for \(k\ge4\), and
\(g_1,g_2,g_3\in E_8\). The actual shift is
\(Yg_k=a_k g_k+g_{k+1}\), where \(Y=\operatorname{diag}(y)\).
The balances of later seed sites versus signed probes give
the following actual seed spans for the unary advances:
\[
 \begin{array}{c|c}
     \text{vector}&\text{seed span of its unary advance}\\ \hline
     g_1&g_2,g_3,g_4,g_5\\
     g_2&g_3,g_4,g_5\\
     g_3&g_4,g_5\\
     g_k,\ k\ge4&g_{k+1}.
 \end{array}
\]
The last entry is used only before the last seed, and all
advances may also have a terminal term.
Write \(Ag_3=p g_4+q g_5+\eta e_t\) and
\(Ag_4=\kappa_4 g_5+\eta' e_t\).

By the same
[actual mixed reverse laws](../erk16-width25-zero-fifth-fifteen-extra-stage15-shared-next/README.md),
the sequences \(D_n=G_{3,n},F_n=G_{4,n},J_n=G_{5,n}\) satisfy
\[
 \begin{split}
 D_{n+1}&=p F_n+q J_n,&
 (n+1)D_{n+1}&=a_3 D_n+F_n,\\
 F_{n+1}&=\kappa_4 J_n,&
 (n+1)F_{n+1}&=a_4 F_n+J_n
                                  \qquad (1\le n\le6).
 \end{split}                                                  \tag{1}
\]
Indeed both \(g_3,g_4\) kill \(L_n\) for \(n\le6\), so
they pair to zero with the actual
\(Y N^n b-(n+1)N^{n+1}b\) discrepancy.
The first kind of equation also gives
\(G_{2,n+1}\in\operatorname{span}(D_n,F_n,J_n)\)
as a fixed linear combination, and
\[
 \begin{split}
 (n+1)G_{2,n+1}&=a_2G_{2,n}+D_n &&(1\le n\le6),\\
 G_{6,n}&=(n+1)J_{n+1}-a_5 J_n &&(1\le n\le5),\\
 G_{7,n}&=(n+1)G_{6,n+1}-a_6G_{6,n} &&(1\le n\le4).
 \end{split}                                                  \tag{2}
\]
These length limits use \(g_2\in E_8,\ g_5\in E_9,\
g_6\in E_{10}\), respectively.

## 2. Refine the true zero ranges

The published stage-15 analysis of (1) applies here with
\(a_3,a_4\) in place of its two successive labels.
Three useful refinements use only equations already paid
through \(n=6\).

* When \(a_3=0,\ a_4\ne0,\ \kappa_4\ne0\), it already yields
  \(F_1,\ldots,F_4=0\). If \(F_5\ne0\), then
  \(\kappa_4^{-1}=5\) and \(J_4=5F_5\).
  At \(n=4\), (1) yields \(D_5=0=qJ_4\), so \(q=0\).
  Then \(n=5,6\), where \(F_5,F_6\ne0\), would give both
  \(p=1/6\) and \(p=1/7\). Thus \(F_5=0\) as well.
* When \(a_4=0,\ \kappa_4\ne0\), let \(l\), if any,
  be the sole index in \(2,\ldots,7\) where \(F_l\ne0\);
  the prior analysis excludes \(l=3,4,5\).
  For \(l=2\), its \(n=3\) equation gives
  \(0=a_3D_3=a_3pF_2\), so \(p=0\) and \(D_3=0\).
* For \(a_4=0,\ l=6\), the prior zero ranges give
  \(F_2,\ldots,F_5=0\), \(J_1,\ldots,J_4=0\),
  and \(D_3,\ldots,D_5=0\). Necessarily
  \(\kappa_4^{-1}=6\), \(J_5=6F_6\ne0\).
  The \(n=5\) equation gives \(D_6=0=qJ_5\), so \(q=0\).
  The \(n=6\) equation gives \(7pF_6=F_6\), so \(p=1/7\).
  The \(n=2\) equation now gives \(0=a_3 D_2=a_3 F_1/7\);
  \(a_3\ne0\) because \(a_4=0\) and the seed labels are distinct.
  Hence \(F_1=D_2=0\), then \(D_1=0\).
  By (2), \(G_{2,2},\ldots,G_{2,5}=0\); its \(n=1\)
  case also gives \(G_{2,1}=0\), since \(a_2\ne0\).
  Thus in this resonance
  \[
                         G_{2,1},\ldots,G_{2,5}=0,\qquad
                         G_{3,1},\ldots,G_{3,6}=0.           \tag{3}
  \]

For clarity, the useful common-zero pairs of time indices are
listed below; each pair uses (2) and the prior case analysis.
The first column of pairs is for \(G_{2,n},G_{3,n},G_{4,n},G_{5,n}\);
the second is for \(G_{3,n},G_{4,n},G_{5,n},G_{6,n}\).
The dash means this proof has no such pair in \(1,\ldots,4\).
\[
 \begin{array}{l|c|c}
  \text{true tail regime}&G_2\text{ through }G_5&
                                  G_3\text{ through }G_6\\ \hline
  \kappa_4=0 &4,5&3,4\\
  \kappa_4\ne0,\ a_3a_4\ne0&3,4&2,3\\
  \kappa_4\ne0,\ a_3=0,\ a_4\ne0&3,4&2,3\\
  \kappa_4\ne0,\ a_4=0,\ l=2&4,5&3,4\\
  \kappa_4\ne0,\ a_4=0,\ l=7\text{ or none}&3,4&3,4\\
  \kappa_4\ne0,\ a_4=0,\ l=6&3,4&-
 \end{array}
\]
For the two late-zero regimes in the first pair column,
initial propagation gives \(G_{2,4}=0\), and the \(n=3\)
reverse identity gives \(G_{2,3}=0\) since \(a_2\ne0\).
The same first pair in the \(l=6\) case also follows from (3).

## 3. Apply the two mixed words to the actual extra-axis numerators

Put \(v_m=A^m e_e\) for the extra axis and
\(B_m=b^{\mathsf T}v_m=b_e\xi^m/m!\) through \(m=7\).
The original full grades and strict chronology give
\(d_{14+i}(v_m)_{14+i}=P_m(a_i)/T_m'(a_i)\) on \(i\ge m\),
with \(\deg P_m\le4\) and a possibly separate terminal
component. Indeed the suffix through \(m\le6\) has
\(11-m\) seeds and \(6-m\) signed moment restrictions.
None of these profiles is zero, since a terminal-only
vector would give \(B_{m+1}=0\).
The actual mixed words give
\[
             (N^m Y N^n b)_e=(n+1)B_{m+n+1}
                     \quad(n\ge1,\ m+n+1\le7);
\]
this is the
[paid extra-axis word](../erk16-width25-zero-fifth-fifteen-extra-stage15-shared-next/README.md)
since its genuine residual lies in \(L_{n+m}\) and
\(d_e=0\).

First, a quartic \(P_1\) cannot drop to lower \(P_2\).
The \(g_5\) coefficient of \(v_1\) would be nonzero, and
only its advance can contribute a \(g_6\) term; hence
a drop forces \(\kappa_5=0\).
Then \(v_2\) has seed span \(g_2,\ldots,g_5\), and successive
advances shorten the span until \(v_5\) is in the \(g_5\)
line and \(v_6\) is terminal-only. This would give
\(v_7=0\), contrary to the paid \(B_7\ne0\).

Canceling the first suffix factor therefore gives
\[
        (Y-a_1)v_1=\rho v_2+\sum_{k=2}^5\beta_k g_k
                                           +\text{terminal}.
\]
For \(1\le n\le5\), applying the true word to this relation
gives
\[
        \sum_{k=2}^5\beta_kG_{k,n}
                 =\bigl(n+1-\rho-a_1(n+2)/\xi\bigr)B_{n+2}.
\]
The first common-zero column of the table forces the
affine coefficient to vanish at two different integers.
It would be nonconstant if \(a_1\ne\xi\).
Thus \(a_1=y_{15}=\xi\) on the first true later singleton.

Next, if a quartic \(P_2\) dropped to lower \(P_3\), it
would force \(\kappa_6=0\) by the unique \(g_6\)-to-\(g_7\)
contribution. This time canceling the first factor writes
\((Y-a_2)v_2\) in the seed span \(g_3,\ldots,g_7\) without
needing \(v_3\). But \(\kappa_6=0\) implies
\(G_{6,n}=0\) for \(n\ge2\), and then (2) gives
\(G_{7,n}=0\) for \(2\le n\le4\).
In every regime \(G_3,G_4,G_5\) have simultaneous
zeros at two indices in \(2,3,4\), by the zero ranges
above (also in the \(l=6\) resonance).
The \(m=2\) paid word would then make
\(n+1-a_2(n+3)/\xi\) vanish at both times, forcing
\(a_2=\xi\), contradiction to the distinct singleton
labels \(a_1,a_2\). Thus this degree drop cannot occur.

Consequently the actual \(m=2\) comparison has
\[
        (Y-a_2)v_2=\rho' v_3+\sum_{k=3}^6\beta'_k g_k
                                         +\text{terminal}.
\]
Its true word for \(1\le n\le4\) has the affine multiplier
\(n+1-\rho'-a_2(n+3)/\xi\). As \(a_2\ne\xi\), it cannot
vanish at both indices in any nonempty second column pair
of the table. Thus every regime in that column except
the last is impossible. The last regime is precisely
\(a_4=0,\ \kappa_4^{-1}=6,\ F_6\ne0\), with (3)
and \(Ag_3=(1/7)g_4+\eta e_t\) as proved above.
The late resonance remains a separate case; it is not
excluded by these rank and mixed-word comparisons alone.
