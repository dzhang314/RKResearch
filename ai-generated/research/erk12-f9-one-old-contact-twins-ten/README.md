# An exact 20-stage real order-ten control with a live same-clock scalar at the forward midpoint

This is a new real strict 20-stage topology, using nine rather
than eight forward rows, and just one nonzero older reverse
history. It gives an actual method of **exact ordinary order
ten**, not eleven or twelve. The first order-eleven failure
is an exact nonzero rational number. It does not improve the
overall real ERK12 bound.

## Actual decoder, scalar mesh, and two different midpoint histories

Scale the exact real nine-row forward family from the original
[order-twelve construction](../erk12-twenty-one-real) by
\(\rho=6/5\). Its degree-four decoder \(D_F\) and its physical
row/evaluation identities at \(0,\rho/2,\rho\) are checked
directly. The genuine size-six bottom discrepancy space is
\[
 H_6 = K_\rho \langle 1,(2X/\rho-1)^2\rangle,\qquad
                     K_\rho=X(X-\rho)(2X-\rho).
\]
Together with the original eligible size-seven sources (all
children of size at most five), it gives \(K_\rho P_3\).
All source assertions are obtained independently by building
the actual original forward rooted derivatives.

Use physical reverse labels \(q=1-\rho/2=2/5\) and
\(k=1-\rho=-1/5\). There are two effective signed old histories,
at \(0,q\), with literal Euler row at \(q\). Each has an identical
receiving mirror with opposite weight. Use the normalized clock
\(Y=T/q\). The first actual scalar is also at \(T=q\) but
takes \(1/2\) of that older Euler label in its normalized row
and \(1/2\) of origin. It is **not** the original old receiving
history. Its actual quadratic defect is zero while the old
Euler defect at the same clock is \(-1/2\). It has a real
outgoing tap into the first nonzero regular receiver. Its
primal row is therefore different from the literal forward
midpoint row, with which it merely shares its clock.

The actual scalar chronology is
\[
 (q,0,3/5,t,1-t,1/2,6/5,\beta,1-\beta,k,1),
 \qquad t=1/15,\qquad
 \beta=(1-\sqrt{29301/16819})/2 .
\]
The signed scalar weights \(\lambda_i\) are the exact cardinal
integrals; \(\gamma_i=\int_0^1 \prod_{j\ne i}(T-T_j)\,dT\)
are their bare numerators. The node polynomial is odd under
reflection about \(1/2\), so its integral is zero.
Cardinal interpolation plus this one relation gives degree
eleven; all 12 moments are also checked in the exact quadratic
field. All \(|\lambda_i|>1/200\), all scalar gaps exceed \(1/30\),
and all bare numerators are live. The orientation and strict
guards use exact radical arithmetic, not approximate signs.

## Genuine lower causal payments

The scalar \(T=0\) is a sterile reverse baseline; it remains a
physically separate primal stage at clock one. Set the actual
quadratic and cubic defects to zero on the eight regular sites
(at neither \(q\) nor \(k\)). In \(Y\) units the first new nonzero
regular clock is \(s=3/2\), which is exactly forced because the
only available nonzero old clock is 1, and the first two pure
primitive targets are \(s^2/2,s^3/3\). The immediately subsequent
regular receipt has actual \(Y\)-clock \(t/q\). The old quadratic
defect tests force use of the truthful \(q\) copy instead of
the old Euler for both rows, and the real pure moments determine
their genuine chronological taps.

Let \(f=L(LY-Y^2/2)\). At actual old \(q\), \(f=0\);
at scalar \(q\), \(f=-1/4\); on all regular rows \(f=0\).
Use the actual cofactor parts \(G=\gamma(LY^3-Y^4/4)\),
\(H=\gamma Lf\). Both are in \(Y P_1\) after fitting the exact first
two nonzero regular values. They are independent. At the next
regular clock \(x=(1-t)/q\), both previous nonzero regular
histories and the scalar copy at local clock 1 are the actual
nonconstant donors. Using \(Y(Y-s)(Y-t/q)\) gives the original
remaining pure quartic condition
\[
 G(x)+4(1-s)(1-t/q)H(x)+
                  \gamma_x I_x[Y(Y-s)(Y-t/q)]=0 .
\]
This is not a replacement of the actual \(Lf\) read: the scalar
copy at 1 must receive tap \(-4H(x)/\gamma_x\).
Holding the nine specified labels fixed for any chosen \(t\),
the missing symmetric pair is \(T^2-T+v\), so the displayed
condition is affine in \(v\). The exact solution is
\[
           v(t)=\frac{7574t-921}{22(1844t-21)}.
\]
For \(t=1/15\) the original slope is nonzero and
\(v=-6241/33638\), as verified from the actual cardinal formula.
Subsequent regular rows use the actual causal independent frame
\(Y,Y^2,Y^3,f\) on the scalar \(q\) and the three paid nonzero
regular donors. Both contacts \(q,k\) have their own real rows.
Two original word recursions check all 31 through-four reverse
words on the actual low data.

## Literal physical folds and exact order

Transpose in the actual signed old and scalar weights, reverse
the actual chronology, and attach \((I-TE)D_F\). Add to each
negative old column the later scalar mate coefficient in the
normalized ratio of weights, and subtract that addition from
the equal positive old column. The raw reverse histories are
unchanged, and the two normalized primal rows agree literally.
This folds the two negative old rows, one at scalar \(T=0\)
and one at scalar \(q\). The raw \(T=1\) row is literal primal
zero and folds into the forward origin. The actual last active
\(k\) row is \(I_\rho D_F\) after that fold, so merges into the
true forward row at \(\rho\). These are four actual full-row
equalities, not assumed clock-only aliases. The product has
\(9+4+11-4=20\) distinct, strict physical rows, with a live
incoming midpoint coefficient from the actual first nonzero
regular and a live merged midpoint weight.

Independently enumerate rooted trees by grafting a leaf at
every genuine vertex and by child multiset partitions. A
vector recursion and a separate stage-scalar recursion on
the literal physical tableau agree on all elementary weights
through size eleven. Both pay all **1,205** exact equations
through ordinary ten. The chain of size eleven fails, with
actual elementary weight minus target
\(-316327843/39293100000000\). These are exact field equalities
rather than decisions based on small residuals.

## Replay

Python 3 plus SymPy for the symbolic affine derivation and
python-flint for the exact field. Outside the repository set
RK_RESEARCH_DIR to the canonical ai-generated/research directory.
No Lean claim.

    python3 -B mesh_identity.py | cmp - mesh.log
    python3 -B front_check.py | cmp - front.log
    python3 -B physical.py | cmp - physical.log
    python3 -B trees.py | cmp - trees.log
    sha256sum -c MANIFEST.sha256
