# Three more order-fourteen conditions on the two-hidden inlet alone

The [real order-thirteen tableau](../dirk14-two-hidden-causal-moment-real-order-thirteen/README.md) pays one scalar condition across the cut after stage twelve. At order fourteen, that single condition extends to a small relation between two scalar functionals on cubics, and one more on quadratics. Two directly marked order-fourteen conditions already have opposite nonzero residuals. Changing the reverse suffix, its five-site interpolation, or its projected corrections cannot fix either residual while the specified early clocks, scalar rule, earned contexts and stated cut chronology stay the same. This is not an unrestricted width-twenty exclusion.

## The two smallest new tests and their rooted costs

Use $c$ for the physical abscissa, $P$ for the nonzero quartic, $Q(c)=c/\ell-\tau$ for its coprime affine pole polynomial, $g=P/Q$ on rough rows and zero on measured rows. Assume the geometry, degree-thirteen scalar rule, genuine three-vertex-cost reverse marked row $bg$, and genuine forward profiles of the predecessor. The prefix consists of the origin, two hidden rows, six distinct roughs with hull $B_6$, and the three internal measured sites. The suffix has the other seven roughs and the terminal measured site at $1$. Write $M_0(X)=X\prod_{m}(X-m)$, over the three internal measured sites $m$. Both hidden entries of a vector may be adjusted independently with $h,ch$. All rough marks and the indicated weights are nonzero, no rough collides with a virtual root, and $Q$ does not vanish on these sites.

The order-thirteen argument chooses $p=M_0 S_2$ with a monic quadratic $S_2$, and a cubic $q$, such that the actual vector $v=p(c)+g q(c)$, corrected on the hidden entries, vanishes on the first twelve rows. It also uses the row
$$
 r=b(1-c)P(c)-bg(1-c)Q(c),
$$
which vanishes on every rough row and on the terminal measured site. Its scalar model is $(1-X)P(X)$. Its scalar part has clock degree five; its marked part has degree two times the genuine zero-model row $bg$ of cost three. Thus $r$ can be realized by linear combinations of rooted-tree contexts of cost at most five. The scalar part of $v$ has degree six. Its zero-model part is genuine through grade six, since $f=Qg$ is genuine at grade four, $cf,c^2f$ are available through six, and a genuine size-seven combination with nonzero residue at the pole supplies the fourth independent $g$ direction. Hidden corrections cost at most four. Grade is tree size minus one.

Then $rAv=0$ by lower triangularity and the cut. Realizing the left row, the one extension $A$, and the right vector costs at most $5+1+6=12$ vertices beyond the root: order thirteen therefore identifies this zero with the continuous expression
$$
 \int_0^1 p(x)\int_x^1(1-s)P(s)\,ds\,dx .
$$
At order fourteen multiply **the left row** by $1-c$, or **the right vector** by $c$. Each is an ordinary linear combination of the same tree contexts, with at most one more rooted leaf: the costs are respectively $6+1+6=13$ and $5+1+7=13$, requiring trees of size at most fourteen. Both expressions still vanish by the same supports. Consequently both following real integrals are necessary:
$$
 \int_0^1 p(x)\int_x^1(1-s)^2P(s)\,ds\,dx=0,\qquad
 \int_0^1 x p(x)\int_x^1(1-s)P(s)\,ds\,dx=0 .
$$
These implications use the original tree order condition, not an assumption that the desired next full reverse action is already constructed. Multiplying a zero-model row or vector by a clock remains zero-model. In particular the marked term of $r$ does not contribute to these continuous integrals.

## All scalar conditions from these two marked cut spaces

On the six early rough abscissae set
$$
 \nu(S)=\sum_{B_6(u)=0}\frac{Q(u)M_0(u)S(u)}{P(u)B_6'(u)} .
$$
To cancel $M_0S$ by $g q$ on those six sites, require $q(u)=-Q(u)M_0(u)S(u)/P(u)$. Six-point interpolation gives $\deg q\le4$ exactly when $\nu(S)=0$. Subject to this equation, $\deg q\le3$ exactly when also $\nu(XS)=0$ (the two top interpolation coefficients). The hidden columns then cancel the hidden entries, regardless of their abscissae. The measured entries already vanish by $M_0$.

Let $\omega_m$ denote the original measured scalar weights and define
$$
 \mathcal L_j(S)=\sum_{m}\omega_m(1-m)^{1+j}P(m)
                 \int_0^m M_0(x)S(x)\,dx
$$
over **only the three internal measured** sites. This is exactly the continuous cut expression for left row $(1-c)^j r$ and right scalar $p=M_0S$. Switch the order of integration and apply the nine-node scalar quadrature to $(1-X)^{1+j}P(X)\int_0^X p$. For $j=0,\deg S\le3$, or $j=1,\deg S\le2$, its degree is at most thirteen. The four virtual terms vanish by $P$, the terminal term by $1-X$, the origin term by the primitive. No late physical weight, pole-fitting coefficient, or row of $A$ appears.

Through grade seven the genuine right span contains $\mathcal P_7+g\mathcal P_4$ plus the hidden columns. This does **not** count $c^4g$ as a naive four extra grades on top of $g$: polynomial division by $Q$ writes each $gP_4$ column as $fP_3$ plus a constant times the already genuine $g$. Therefore $rAv=0$ at order fourteen gives $\mathcal L_0(S)=0$ for every cubic in $\ker\nu$. With left row $(1-c)r$ the budget is one lower, so $\mathcal L_1(S)=0$ for every quadratic in $\ker\nu\cap\ker(\nu X)$. In dual form these necessary conditions are
$$
 \mathcal L_0\vert_{\mathcal P_3}\in\operatorname{span}(\nu),\qquad
 \mathcal L_1\vert_{\mathcal P_2}\in\operatorname{span}(\nu,\nu X).
$$
They are not claimed sufficient. The first relation subsumes the original paid order-thirteen cut and its right clock multiple; the second includes the new left-clock cut. The dimensions here describe this particular cut family, not all rooted order-fourteen tests.

For the actual order-thirteen geometry, the two integrals are respectively $5.1930880700856\cdot10^{-7}$ and $-5.0938163185460\cdot10^{-6}$, both separated from zero. **cut.py** computes them twice, by coefficientwise integration and by the three internal measured terms. It also separates the first two-column minor of $(\nu,\mathcal L_0)$ from zero at about $0.01058879318$ and the three-column determinant of $(\nu,\nu X,\mathcal L_1)$ at about $-0.02818134763$. The original unmarked order-thirteen cut continues to be zero. Run **python -B cut.py** with python-flint 0.9.0; see the [certified replay](expected.txt). The proof concerns this front and chronology; it makes no assertion about other numbers of early roughs, other positions of internal measured sites, or the unrestricted real DIRK14 minimum.
