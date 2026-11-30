# The positive Jacobi high shadow cannot be a real literal ingress

Consider the endpoint-corrected chart with the interior ordinary Lobatto-seven sites a (the five roots of \(J_5\)). With old scale e nonzero, require original rank twelve across the first twelve rows and the actual first-nine-zero through-six primitive model \(P=X^2(X-1)Q_{\le3}\), \(P'(y)=\rho P'(x)\), in old normalized coordinates. The effective size-five leakage is \(H=h/F\), \(h=X(X-1)J_5\) in physical coordinates; the early size-six response is the three-value interpolation gauge with \(k/F\), \(k=XJ_5\). All early effective clocks are distinct and the first x and y leakage readings are live. This is a literal-ingress exclusion, not a general order or stage bound.

Suppose the five scalar high weights \(\Omega_a=q_a(1-a)Z_6(a)/F(a)\) are proportional to the Gauss-five weights for positive measure \(X(1-X)\,dX\) on these sites, with nonzero proportionality factor. An ordinary Lobatto weight q_a multiplied by \(a(1-a)\) is exactly the corresponding Gaussian weight: the ordinary degree-eleven identity gives the five-node Gaussian moments through degree nine. With \(Z_6=XZ_5\) and Z5 monic on the five nonorigin early effective clocks, the assumed weight ratio gives \(Z_5(a)=\lambda F(a)\) at all five roots. Hence globally \(Z_5=J_5+\lambda F\), and at each early physical site H equals \(\lambda X(1-X)\). The corresponding \(k/F\) there equals \(-\lambda X\).

In normalized variables the quadratic early leakage is \(\lambda eX(1-eX)\). If \(e\ne3/2\), its integral over \([0,1]\) is nonzero. Thus the genuine first-nine-zero inputs, restricted to early sites, include every polynomial \(g=X(X-x)(X-y)Q_2\): choose the leakage coefficient to enforce the original constraint \(P(1)=0\). At the next site conditions the size-six response is ordinary \(\int g\) minus X times the quadratic interpolant of \((\int g)/X\) at x,y,d; the primitive of the leakage has degree at most three and cancels in this interpolation. After d, both actual inputs \(g=X(X-x)(X-y)(X-d)\) and X times that polynomial are zero on chronological support. At the following u the two exact interpolation quotients force
\[
 u=S/4,\qquad P=3 S^2/8,
 \quad S=x+y+d,\quad P=xy+xd+yd.
\]
Over the reals \(P\le S^2/3\), with equality only if x=y=d; these quotient conditions are impossible for distinct x,y,d. This uses no numerical branch or order condition beyond the two true chronological rows.

At the remaining e=3/2, the same quadratic leakage has zero normalized integral. Its primitive is a nonzero member of the actual full three-dimensional first-nine-zero primitive kernel, and the true input obtained by subtracting the rational H has zero values at all first twelve physical rows (including the old axes). This is a genuine global shape direction: a degree-seven numerator cannot vanish at all fourteen distinct scalar sites unless it is the zero polynomial, and the rational degree-seven leakage is not quadratic. Thus the first twelve V6 restriction has a nonzero kernel inside the at-most-twelve-dimensional model and cannot have rank 12. This also excludes the exceptional scale.

~~~sh
python3 -B check.py
sha256sum -c MANIFEST.sha256
~~~
