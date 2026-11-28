# Monic ordinary recovery excludes both cubic-star terminal contacts

This closes the two **reduced** \(Q_h(x)=0\) contact fields left by the [full cubic-star symmetric restriction](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-star-cubic-symmetric-finite/README.md). The place is \(p=977,\ u=754\) of the characteristic-zero coefficient field. The assumptions are the same strict ten-stage SDIRK8 one-defect nine-distinct chart, actual ordinarily silent and reverse-live physical eighth, genuine quadratic \(T\), \(S=(X-\rho)\ell_4+\eta\ell_3,\ \eta\ne0\), star front and nonzero cubic amplitudes on the four actual heads. In particular **actual** \(Q_h(x)\ne0\) by physical chronology. It is allowed to reduce to zero and is never inverted here, nor are \(S(x),F(x)\) inverted as residue values.

## Two complete residue fields and true projective shape

The full exact diagonal, pair and ratio ingress is as in the companion. The two \((\bar\gamma,\bar\theta,\bar z)\) fields of this remaining type are exactly \((919,790,122)\) and \((821,228,242)\), with multiplicities \(1,1,1\) in each. All true unit-leading parents required for these parameters are retained. The genuine six-row shape pencil has reduced rank two in each field; the signed cross product of two independent rows defines a nonzero projective representative of the unique original shape line. Thus the shape coordinates, up to their common integral scale, are recovered with a unit pivot. The exact source polynomials in that scale are \(S\) and \(F=\gamma B(x)T\). Both \(S(x)\) and \(F(x)\) reduce to zero in **both** fields.

Let \(B=(X-a)(X-b)\), \(Q_h=d_2(X-q)(X-q_5)\), \(N_4=BQ_h/d_2\), \(x=c_{10}, c=c_9\). Define the genuine monic ordinary factors
\[
 D_6=N_4(X-x)(X-c),\qquad W=(X-c_6)(X-c_7)=X^2+mX+n,\qquad D_8=D_6W.
\]
This is an identity of products with their actual physical labels, not interpolation with a divided node difference. In both residue fields \(d_2\) is a unit, so \(D_6\) and its counterparts \(D_6X,D_6X^2\) are integral and remain monic wherever appropriate, including when two genuinely different physical clocks reduce to the same value.

## Recover the unknown monic quadratic without cofactor scales

Use the true ordinary signed identity \(\mathcal B(S,D_8)=\mu' F^2\). The divided-difference bilinear form is
\(\mathcal B(U,V)=U W_V-V W_U,\ W_V(X)=I_Y((V(X)-V(Y))/(X-Y)),\ I(Y^j)=1/(j+1)\). It involves only fixed rational moment denominators; in particular no actual clock difference is divided in this calculation. The projective shape scale and the factor \(\gamma B(x)\) only change the unknown constant \(\mu'\); its reduction need not be nonzero.

By linearity in \(D_8\), the coefficient rows of
\[
             m\mathcal B(S,XD_6)+n\mathcal B(S,D_6)-\mu'F^2
                       =-\mathcal B(S,X^2D_6)
\]
are true linear equations on \((m,n,\mu')\). The independent paid terminal derivative is also retained, without dividing \(D_8'(x),D_8'(c),Q_h(x)\), or a tail polynomial value. In both fields the first three coefficient rows (powers \(X^0,X^1,X^2\)) have a unit determinant. Thus the actual \(m,n,\mu'\) are integral at the place by solving those exact three equations, with no assumption that the old scaled cofactor \(\widehat D\) keeps a leading coefficient. Both full reduced systems are consistent. The recovered monic quadratics are
\[
 \bar W=
 \begin{cases}
 X^2+797X+484,& \bar\gamma=919,\\
 X^2+412X+9,& \bar\gamma=821.
 \end{cases}
\]
This construction works before and independently of any test using the actual sixth.

## The actual sixth is not a root

By the genuine [sixth-clock cancellation](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-star-cubic-symmetric-finite/README.md#actual-sixth-a-quadratic-after-the-true-four-clock-cancellation), write
\[
 \gamma B(x)S-H_4(X/\gamma)F=N_4J,\qquad
 \mathcal P_6(X)=\gamma^4 E(X/\gamma)J(X)+9d_2 F(X).
\]
The original cancelled factor at physical sixth was \(N_4(c_6)\ne0\) in the source chronology; here there is no cancellation of a residue gap. The equation \(\mathcal P_6(c_6)=0\) holds whether or not the actual sixth amplitude is zero. Monicity of \(W\) and integrality of \(m,n\) make actual \(c_6\) integral. But the degree-two \(\bar{\mathcal P}_6\) displayed by exact replay is \(311X^2+14X+489\) at \(\bar\gamma=919\) and \(47X^2+242X+85\) at \(\bar\gamma=821\). In both fields \(\gcd(\bar W,\bar{\mathcal P}_6)=1\). There would be no common reduced actual sixth. No seventh-as-sixth condition or assumption is made.

## Reproduction and remaining scope

In the repository the import uses the adjacent full-symmetric packet. Run `python3 qx.py` with `python-flint==0.9.0`. If the packets are in separate directories, put the companion research directory on `PYTHONPATH`. The script rebuilds the exact projections and the complete \(\gamma,\theta,z\) classification, verifies both monic recovery systems and prints the matrices and the quadratic Bézout vectors between the Lean-vector markers. The [portable arithmetic module](../../lean/RKCert/ReviewedNative/SDIRK8StarCubicQxFinite.lean) checks those vectors with kernel evaluation on Lean 4.34.1, 4.35.0, 4.36.0, and 4.37.0-rc1. It verifies both leading determinants, both systems, and both full modular Bézout identities; the chronological and characteristic-zero extraction is source-level.

Combined with the [twelve fixed-peg closures](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-star-cubic-fixed-peg/README.md), this leaves eight reduced fields in the full cubic-star chart: five \(D_h\) shape-rank losses and three regular monic-recovery rank losses (degrees \(1,7,19\)), total diagonal weight \(45\). This does not close the full chart or change the unrestricted ten-to-eleven interval.
