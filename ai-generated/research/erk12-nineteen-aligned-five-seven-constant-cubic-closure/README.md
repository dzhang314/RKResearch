# The genuine mixed adjoint closes the constant cubic ERK12 case

**Result.** No real strict nineteen-stage ordinary rooted
order-twelve ERK tableau satisfies the protected aligned full
spread \((f_5,f_6)=(5,7)\), \(\dim L_4=4,\ \dim L_5=5\),
with the coupled head lengths \(r=6,\ q=5,\ Bw\ne0\),
and both \(d\in U\) and the actual \(v=Ad\) a constant
multiple of \(w\). Here \(B=\operatorname{diag}(b)\) and
\(d=Ac-c^2/2\). This completes the
[constant-cubic normalization](../erk12-nineteen-aligned-five-seven-six-head-constant-cubic/README.md);
nonconstant multipliers and other width-nineteen charts
are not excluded by this leaf.

Use grade equal to rooted size minus one, \(C=\operatorname{diag}(c)\),
and the actual numerical spaces \(E_j\).
The genuine full annihilator is \(W=\operatorname{Ann}(E_6)=L_5
=sP_4(C)\), where row \(s\) is a nonzero constant multiple
of \(Bw\). By the constant-cubic normalization, rescale the
genuine grade-three pure \(v\) to obtain
\[
                     v_i=D(c_i)\quad (3\le i\le18),\qquad
 D(X)=132X^5-330X^4+300X^3-120X^2+20X-1 .
\]
All sixteen stated original physical positions have nonzero
\(w_i,b_i\), hence nonzero \(s_i\), and these sixteen
numerical labels are distinct. This does not require any
comparison of their clocks with the two endpoints or raw
physical row 2.

The actual second adjoint residual is
\(h=2b(I-C)A-b(I-C)^2\in L_2\), which annihilates \(E_9\)
at the genuine cost \(2+9=11\). It is nonzero: the only
strict successor of physical 18 is the unit terminal,
where \(b_{19}(1-c_{19})=0\). Hence
\(h_{18}=-b_{18}(1-c_{18})^2\ne0\) by the protected
\(b_{18}(1-c_{18})\ne0\).
Both \(h\) and its third clock mark \(hC^3\) lie in \(W\),
by their actual grades 2 and at most 5. Write
\(h=sL(c)\) with \(L\in P_4\). A polynomial for
\(hC^3\) in \(sP_4\) must agree with \(X^3L\) at all
sixteen active labels. The difference has degree at most
seven, so it vanishes identically. Thus \(L\) is nonzero
of degree at most one.

For each genuine \(u\in E_6\), the entrywise product
\(v\odot u\) is in \(E_9\): extend the rooted-sum product
from the rooted generators by bilinearity, and use
\(3+6=9\). Consequently
\[
                     (h\odot v)u=h(v\odot u)=0,
                     \qquad h\odot v\in W.
\]
On all sixteen active rows this mixed row is
\(s_i L(c_i)D(c_i)\). Its polynomial representation in
\(sP_4\) would therefore agree with \(LD\) at sixteen
distinct real labels. Both sides have degree at most
six, but the nonzero \(LD\) has degree at least five.
This is impossible. The argument uses the original
row, original coordinatewise products, and actual
grades, not a shorter tableau or an assumed ordinary
reverse rule.

The only fixed arithmetic input is the already replayed
constant-cubic normalization. This final mixed-row
obstruction uses only polynomial root counting after that
normalization; no additional modular search is required.
