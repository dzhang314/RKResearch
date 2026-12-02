# Real DIRK14 width 19, M₅: the surviving zero-forward-core residual has two physical duplicate axes

Use the real terminal-one C(2) width-19 full-E₁₁ M₅ chart, with reverse-core dimension \(k=2\) and forward-core dimension \(z=0\). The [clean-class gate](../dirk14-m5-clean-class-zero-forward-core/README.md) forces a genuinely nonzero degree-nine residual on exactly nine distinct head labels; zero \(q\) pools were [already excluded](../dirk14-m5-reverse-core-zero-pools/README.md). This packet describes the literal signed duplicate geometry in this case. It does not exclude a duplicate with nonzero later weight.

Write \(h=w H_f(c)\), \(h^2=w P_4(c)\), with \(H_f\) nonzero of degree at most one, \(P_4\) of degree at most four. The actual terminal identity and its nonzero residual are
\[
 e_s=G(c)+wS(c),\qquad
 H_f^2G+SP_4=\gamma H_*,\quad \gamma\ne0,
\]
where \(G=xD\), \(\deg S\le5\), and \(H_*\) is the monic **squarefree** hull of the nine supported forward-head labels. The genuine reverse marker \(d\) is in \(U_r\), without asserting that it is zero at all \(b\)-active rows. The full numerical trace \(B_\infty=\operatorname{Ann}U_r\) has dimension 17 and local generators \(1,w\).

## 1. Literal class structure, including affine head poles

An active forward pole is a head clock \(\rho\) with \(H_f(\rho)=0\). At such a clock \(P_4(\rho)=0\) by the actual square on a nonzero head entry. If \(G(\rho)=0\) then also \(S(\rho)=0\) by the terminal identity on that head row; this would make both terms on the left of the residual divisible by \((x-\rho)^2\), contradicting the squarefree head hull. Thus any active pole is off the roots of \(G\), satisfies \(S(\rho)\ne0\), and has a single nonzero amplitude \(-G(\rho)/S(\rho)\) on its actual head rows. This includes a possible head row at numerical 1 separate from the literal terminal, where \(w=0\). At all non-pole head clocks \(w=P_4/H_f^2\) is already a single nonzero amplitude. If \(P_4\) and \(G\) shared a root, the residual identity would place it in \(H_*\); there cannot be a head there with \(H_f\ne0\), nor an active pole there by the just-proved guard. Hence \(P_4\) and \(G\) are coprime.

The local \(1,w\) trace now has dimension exactly the number of actual clean/head classes on its clock, since there are at most two classes, with one nonzero head amplitude and the zero clean value. Clock invariance allows each trace to be isolated. All clean clocks are in the fixed eight-label Lobatto grid, and \(\dim B_\infty=17\) minus the nine distinct head classes thus forces all eight clean classes. Clock 1 has only the actual terminal in its clean class by the terminal identity. In total \(B_\infty\) is precisely the space of vectors constant on each of these seventeen physical classes. \(U_r\) is the direct sum of the within-class zero-sum rows and accounts for exactly two excess physical copies. This includes a possible three-member class (two independent axes) rather than assuming two disjoint pairs.

## 2. True signed masses and exact q on every clean G-class

The actual root pair puts \(b\odot h\in M_3\subset U_r\), while \(b\odot w\in M_6=U_r\oplus q\mathcal P_2\). Since \(b\odot h=H_f(c)(b\odot w)\), its head part is zero: \(H_f\) times the degree-two multiplier vanishes at at least five raw \(q\)-labels. Thus \(b\odot w\in U_r\). As \(w\) is a single common nonzero value on each head class, every such class has **zero pooled ordinary mass**. The ordinary clean pools are consequently just the standard positive eight Lobatto weights. This proves nothing about the signs or vanishing of individual weights of a duplicate.

The pooled \(qw\) covector kills scalar degrees through seven by \(q\mathcal P_3\) annihilating the genuine \(F_6=w\mathcal P_4\). It cannot be identically zero: at a head clock off the roots of \(G\), \(q\) then has pooled mass zero (there the entire ordinary \(q\)-pool is the single head pool, including a possible clock 1 with its separate \(q_s=0\) terminal). This would restrict the nonzero pooled \(q\) to at most seven numerical labels, whereas the moment budget through degree nine requires at least eleven. Therefore at every head label
\[
       (qw)_{\rm pool}(\xi)=\eta/H_*'(\xi),\qquad \eta\ne0 .
\]

Let \(\mathcal Q(z)=\sum_{\lambda}q_{\rm pool}(\lambda)/(z-\lambda)\) over the numeric pooled clocks. Its possible poles belong to the unions of the \(H_*,G\) roots. Multiplying by \(H_*G\) gives a polynomial of degree at most five, since the scalar \(q\) moments through nine put the Laurent expansion at infinity in order at least \(z^{-11}\). At a head clock not on \(G\), its value is \(\eta G/w=-\eta S\), by the nonzero head amplitude and true terminal identity. At a shared \(H_*,G\) root both sides are zero, since the rational function has only simple pooled poles and the true nonzero head there requires \(S=0\). The nine actual head labels thus give the exact identity
\[
      \mathcal Q(z)=\frac{-\eta S(z)}{H_*(z)G(z)}
          =\frac{\eta H_f(z)^2}{P_4(z)H_*(z)}
            -\frac{\eta\gamma}{P_4(z)G(z)}.
\]
At a shared numeric head/clean root, the first term has exactly the physical head-class sum as its simple residue. At a clean \(G\)-root without head it is regular. In both cases
\[
                  q_{\rm clean}(r)= -\eta\gamma/[P_4(r)G'(r)]\ne0 .
\]
Thus all seven clean \(G\)-classes are actually pooled reverse-live; this is a signed statement about \(q\), distinct from the ordinary positivity of their \(b\) pools.

## 3. Which precisely stated chronological cases still require work

The first true reverse weighted nonzero clock must meet the duplicate support of \(d\). Indeed on its earlier actual reverse rows \(v y=v y^2=0\). The true second reflected scalar mate forces its diagonal \(y/2\); the actual reflected cubic value is then \(v_i y_i^3/6\ne0\). This does not turn \(d\) into an ordinary weight.

If \(M_4=U_r\), then the actual \(E_9\) is the literal class space \(B_\infty\). The [two-paid-read chronological fold](../dirk14-m4-chronological-class-fold-two-paid-reads/README.md) would preserve order through 13 on width 17 if **all** later physical copies had \(b=0\); the established real DIRK13 floor 18 excludes this. So a genuine signed active duplicate must occur. If instead \(M_4\ne U_r\), the true reflected cubic is clock-local. When that \(d\) is proportional to a single physical pair difference, the actual \(E_{10}=\operatorname{Ann}d\) equates this pair; its later copy must carry a nonzero weight or the same two-paid-read fold of this pair would give order 14 on width 18, below the established floor 19. No analogous claim is made for an arbitrary linear combination of duplicate axes.

The residual genuinely requires the remaining chronological signed-weight argument. It is not a fully excluded zero-forward-core M₅ chart.
