# Physical seed counts for the genuinely nonuniform sixth extra

In the [normalized one-extra branch](../erk16-width26-f8-ten-zero-first-rank-six-high-offseed-seventeen-one-extra/README.md), use actual \((C-\eta I)\mathbf v=\gamma\mathbf w+\mathbf k\) with \(\mathbf k\) seed-zero, a genuine fifth base \(\mathbf w\) of monic quintic seed trace \(J\), and \(\mathbf v\in F_6\) with a genuinely nonuniform seed trace. There are \(m=17\) physical nonzero quadratic-seed sites on \(n\in\{15,16,17\}\) numerical labels. The actual row \(\mathbf d\odot\mathbf v\) lies in \(T_7\) and has zero sum. The true signed \(\mathbf d\) moments vanish through degree thirteen. These facts give a disjoint local/divided separation:

* If \(\gamma=0\) or \(J(\eta)=0\), the departure from a uniform seed polynomial is supported only at \(\eta\). That single clock must contain at least two physical seed sites. Thus the localized alternative is impossible at \(n=17\).
* If \(\gamma J(\eta)\ne0\), then \(\eta\) is not a seed clock and is a zero of the signed quadratic Cauchy transform \(\sum_i d_i/(z-c_i)\). There must be at least sixteen nonzero numerical signed quadratic pools, so this divided alternative is impossible at \(n=15\), and also when \(n=16\) and its repeated pool cancels. For \(n=16,17\), respectively, there are at most one or two possible finite \(\eta\) per original quadratic signed support.

For the first claim, define the polynomial \(Q=0\) if \(\gamma=0\), and \(Q=\gamma J/(X-\eta)\) otherwise. On every physical seed site outside \(\eta\), the normalized relation gives \(v_i=Q(c_i)\). Thus \(\mathbf d\odot(\mathbf v-Q(\mathbf c))\) is supported on the seed sites at \(\eta\), and is nonzero by genuine nonuniformity, since \(\deg Q\le4\). Its total sum is zero because \(\mathbf d\odot\mathbf v\) kills the constant and the signed \(Q\) moment is paid. A nonzero zero-sum row cannot occupy a single physical coordinate.

For the divided claim, a seed at \(\eta\) would give \(0=\gamma J(\eta)\) from the actual relation, impossible. On seed, divide
\[
       v_i=\gamma\frac{J(c_i)}{c_i-\eta}
          =\gamma Q(c_i)+\frac{\gamma J(\eta)}{c_i-\eta},
                       \qquad \deg Q=4 .
\]
The genuine zero-sum condition and paid signed degree-four moment give \(\sum_i d_i/(c_i-\eta)=0\). Put \(g_i=d_i/(c_i-\eta)\) on seed and zero offseed. Then \((C-\eta I)\mathbf g=\mathbf d\). Its zero sum and the signed moments of \(\mathbf d\) inductively give zero moments of \(\mathbf g\) through degree fourteen. If at most fifteen distinct numerical signed pools of \(\mathbf d\) were nonzero, interpolation on those labels would make every corresponding pool of \(\mathbf g\) zero. Thus every signed pool of \(\mathbf d\) would be zero. This is impossible: a label with nonzero physical \(\mathbf d\) and total zero needs at least two physical seed sites, whereas \(17<2n\).

For the precise candidate count, let \(x_1,\ldots,x_r\) be the actual nonzero signed pool clocks, with masses \(D_i\). The rational function \(\sum_i D_i/(z-x_i)\) has denominator \(\prod_i(z-x_i)\) and nonzero numerator (a nonzero residue at each distinct pole). The signed scalar moments through thirteen imply decay \(O(z^{-15})\) at infinity, so the numerator has degree at most \(r-15\). As \(r\le n\le17\), there are the stated at-most-one or at-most-two roots. There is no polynomial identity of the whole tableau assumed, and no new stage-count bound.
