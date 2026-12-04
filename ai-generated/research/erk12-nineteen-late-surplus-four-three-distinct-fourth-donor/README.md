# A distinct sixth and seventh clock excludes a scored fourth row

**Theorem.** In the real 19-stage ordinary ERK12 aligned late-surplus,
full-spread, one-escape four/three chart, suppose \(c_6\ne c_7\).
Then physical **4 cannot be a scored off-double model**. In particular,
if \(c_4=c_5\) is not the doubled clock, the unique off-double
nonmodel donor is **4**, and 5 is the scored model, not vice versa.
No decision is made here about an equal-clock 6,7 pair.

Suppose to the contrary that 4 is scored. Then \(c_4=c_5\ne\beta\),
where \(\beta\) is the forward doubled failure, and the silent donor
is 5. By the [first-doubled-peer theorem](../erk12-nineteen-late-surplus-four-three-early-doubled-peer/README.md),
exactly one of 3,6,7 is an early doubled peer: their numerical
clocks are pairwise distinct. The other two are individually scored
model rows. The remaining doubled peer must eventually occur, but
its position is not yet assumed. The [honest witness](../erk12-nineteen-late-surplus-four-three-no-ninth-witness/README.md)
at the different fixed failure cannot be earlier than 10. We will
show that neither possible placement for 8 leaves a possible row 9.

## The actual first seven determine a finite set of input polynomials

Let \(\epsilon\) be the other proper forward failure, \(\rho\)
the normalized cubic of leading coefficient \(-1\) with roots at the
remaining three interior Lobatto clocks, \(s=c_3,\ x=c/s,\ A_0=A/s\),
\(w_3\) the actual correspondingly normalized amplitude, and put
\[
 V=w/w_3,\quad P(X)=\rho(sX)/w_3,\quad D=\beta/s,\quad
 H=X^2(2-X),\quad W=A_0((x-1)V).
\]
All three sites 3,6,7 have harmonic amplitude \(H(x_i)\), by the
[actual first-seven driver identities](../erk12-nineteen-nonneutral-four-three-pure-six-zero-path/README.md).
At the scored 4 we have \(x_4=2,V_4=P(2)=-4\); in particular
\(w_3=-\rho(2s)/4\). If 3 is doubled, \(s=\beta\) and the two
other resolved harmonic coordinates \(h_1,h_2\) are two distinct
roots of \(P-H\). If 3 is model, then \(w_3=\rho(s)\),
\(\rho(2s)+4\rho(s)=0\), and \(h_1,h_2\) are 1 and one other
root of \(P-H\). In both cases put \(v=H(D)\).
The [stationary](../erk12-nineteen-late-surplus-four-three-exceptional-stationary-fibre/README.md)
and [nonstationary](../erk12-nineteen-late-surplus-four-three-exceptional-nonstationary-five/README.md)
classification implies neither early doubled amplitude is zero or
the model value: in the nonstationary exceptional cases the only
possible zero or model amplitude away from 18 is the first reverse
measurement, which is physically later than both early peers.

Put
\[
 W_0=-X^3(3X^2-15X+20)/12,\qquad
 W_1=(14-3X^2-3X)/12.
\]
Every scored model row has \(W=V L(x)\) for one quadratic \(L\).
It takes value zero at 2 and \(W_1(h)+W_0(h)/P(h)\) at
\(h=h_1,h_2\). Write \(U_0=W-VL(x)\). On physical 5,
\((U_0)_5=-(4+V_5)/3\); on the first doubled peer it equals
\[
 u=W_0(D)+(W_1(D)-L(D))v .
\]
On the entire doubled nondirty fibre the true square gives
\(U_0=k V(V-P(D))\) with \(k\ne0\), so \(k=u/[v(v-P(D))]\).
Indeed \(W\) supplies the grade-five non-dirty accessory and
the other \(V\)-polynomial part is fixed by its three model
measurements, on which the accessory vanishes. At least four
different doubled amplitudes imply the square is nonzero there.

For any \(N\in X\mathcal P_4(X)\) let \(M_N\) be the quadratic
satisfying \(M_N(r)=-N(r)/P(r)\) at \(r=2,h_1,h_2\), and
\(\lambda_N=3N(2)/4\). Impose just one linear condition
\[
          N(D)+vM_N(D)+\lambda_Nu=0 .                              \tag{1}
\]
Then \(z_N=N(x)+VM_N(x)+\lambda_N U_0+\gamma_Nd_f\) is an
actual grade-at-most-five input vanishing on all original rows
through seven. This follows at the three models by interpolation,
at the doubled peer from (1), and at 5 from \(P(2)=-4\) and the
displayed \(U_0\)-read. The origin is zero; \(\gamma_N\) cancels
dirty 2. Use the four polynomials \(N_i=a(X+X^2)X^i-
a(X^i)(X+X^2)\), \(i=2,\ldots,5\), with \(a\) the left side
of (1). The replay verifies its pivot \(a(X+X^2)\ne0\).

Put \(I_N(X)=\int_0^X N(z)\,dz,\ J=(X-2)(X-h_1)(X-h_2)\).
On nondirty rows the corresponding *actual primitive* is
\[
                  I_N(x)+V C_N(x)+U_0\,T_N(x),                    \tag{2}
\]
where \(C_N\) is at most cubic and \(T_N\) at most affine; this is
the true \(F_6\) description, not an assumption of exactness at
new model rows. At each of the three resolved model nodes this
primitive is zero by causality, so \(C_N(r)=-I_N(r)/P(r)\).
It also vanishes on the early doubled peer.

## If 8 is doubled

When 6,7 have distinct clocks the true driving identity gives
\(W_8=W_0(x_8)+W_1(x_8)V_8\), since no earlier unmatched
term contributes. The two distinct amplitudes \(v,v_8\)
therefore solve the same quadratic in \(V\); by its product,
\[
     v_8=-W_0(D)/(kv),\qquad q=(v+v_8-P(D))/(v v_8).
\]
The primitive (2) vanishes on both doubled peers, since none
of its inputs is nonzero before 8. Its two equations give
\(C_N(D)=-q I_N(D)\): divide by their nonzero amplitudes and
interpolate \(1/V\) on the two nodes at \(V=P(D)\). This
fourth value determines \(C_N\).

All following vectors are indexed by the same four \(N\)'s.
The inputs at 8 are
\(z_8=(N(D)+v_8 M_N(D)+\lambda_N k v_8(v_8-P(D)))_N\).
Row 9 is now necessarily a new model. Its primitive can use
only row 8, so its normalized clock \(X\) would satisfy
\[
       Y(X)\in\operatorname{span}\{z_8\},\qquad
       Y_N(X)=[I_N(X)+P(X)C_N(X)]/J(X).
\]
The divided polynomial has degree at most three, and its
denominator factor is nonzero at every possible new model
clock. The first exact line-membership obstruction below rules
this out.

## If 8 is model

Let \(y=x_8\). The same driving identity and the true model
read give \(W_0(y)+(W_1(y)-L(y))P(y)=0\). This polynomial
vanishes at all three roots of \(J\); removing \(J\) leaves a
quadratic. Both of its roots, with multiplicity, are checked;
the new model abscissa is not one of the removed nodes.
The still-zero actual primitive at 8 determines the fourth
interpolation value \(C_N(y)=-I_N(y)/P(y)\). At this model
the input vector is now \(z_8=(N(y)+P(y)M_N(y))_N\).

A model 9 would force the same line membership, but now
\(Y_N=(I_N+P C_N)/(J(X)(X-y))\) has degree at most two.
The second exact line obstruction excludes this possibility.
For a doubled 9, put \(C=(C_N(D))_N,\ I=(I_N(D))_N,\)
\(T=-(I+vC)/u\). The value of (2) at any doubled amplitude
\(v_9\ne v\) is precisely
\[
         I+v_9C+k v_9(v_9-P(D))T
              =(v_9-v)[C+k(v_9+v-P(D))T].
\]
It still has to lie on the line of the actual four inputs
\(z_8\). But the columns \(C,T,z_8\) are independent by the
third exact gate. Neither alternative for 9 is possible.

## Exact check of every parameter, not a sampled tableau search

Run `python3 -B check.py` with `python-flint` installed.
At the split primes 653 and 709 the five fixed roots give all
20 ordered failure pairs. The first placement has three choices
of the unordered harmonic pair (equivalently the omitted root
of the separable cubic); the second has three \(s\)'s and two
choices for the other harmonic root. This gives \(60+120=180\)
prefix parameters; the model-eighth quadratic doubles the
dimension to 360. Over the finite extension of degree 24
the replay requires every polynomial to have full expected
degree and completely split, and every guard to hold. It counts
eighth-root multiplicities, including at the second prime.
No possible degenerate specialization is silently omitted.
The gate for each line membership uses the minors
\(Y_i z_j-Y_j z_i\) in lexicographic index order; the first
minor and the sum of the others have nonzero **homogeneous**
resultant of the displayed degree. For the three-column rank
gate the same rows \(0,1,3\) work at every component.

For the transfer, start with the finite free algebra of ordered
distinct fixed-root pairs over the rationals. Adjoin the monic
normalizations of the indicated cubic, harmonic selection
(polynomial division by the 1-root in the second placement), and
if needed the remaining quadratic for \(y\). In the first
placement the two harmonic nodes are the roots complementary to
the selected omitted cubic root; their interpolants and every
gate above are symmetric in these two nodes. Leading
coefficients, distinctness for the harmonic interpolation,
and inverses used in the calculations have unit determinants
at a good split reduction. Over a split residue extension,
the determinant of multiplication by any gate is the product
of its evaluations counted with multiplicity; the replay checks
these products are nonzero. Hence the corresponding rational
determinants are nonzero, including in case a special fibre
has a repeated eighth root. Nothing requires a real tableau
to be transported to a finite field. This is a written
conditional-chart exclusion with exact arithmetic, not a
Lean-native endpoint or an unrestricted 19-stage impossibility.
