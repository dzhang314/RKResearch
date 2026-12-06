# The thirteen-clock interior minimal-donor chart is impossible

**Theorem.** A real nineteen-stage order-twelve explicit method cannot lie in the thirteen-distinct-abscissa, neutral aligned late-surplus, fully spread, head-one single-clock second-adjoint chart with an interior minimal donor having three genuine recipient abscissae. We exclude the last surviving case by a six-vector dimension argument. No search over coefficients or remaining clock ratios is needed. This is not an unrestricted nineteen-stage exclusion.

Here is exactly what the preceding work supplies. The [complete nonfixed-secondary exclusion](../erk12-late-surplus-one-adjoint-thirteen-nonfixed-secondary-exclusion/README.md) puts the secondary changing abscissa \(H\) at a positive fixed node different from the first nonzero clean abscissa \(s\). The [first truthful stage theorem](../erk12-late-surplus-one-adjoint-thirteen-first-truthful-stage-ten/README.md) gives the first nine physical rows: origin, the pure dirty row, six distinct nonzero clean abscissae, and one further different cubic class at \(e=2s\). At \(H\) only the nontruthful class occurs. The first four distinct nonzero labels in normalized coordinates \(z_i=c_i/s\) include \(1,2\) and have aligned inputs. The fifth, denoted \(w\), genuinely departs in its cubic. The sixth, \(l\), is last and occurs only once. No ordering of the two remaining initial labels, of the Gaussian nodes, or of \(H\) is required. A truthful positive fixed stage follows this prefix.

**Proof idea.** Sixth-grade defects constant at label 2 have at most five independent columns on the six numerical labels. The four aligned labels already account for four dimensions. One corrected primitive detects the first departure at \(w\). An independent corrected primitive would detect a further discrepancy at \(l\); the dimension bound makes that discrepancy vanish. This is precisely the discrepancy the subsequent truthful row needs in order to integrate a strictly positive quantity.

Write \(L=A/s,\ Z=\operatorname{diag}(z_i)\) and use the original defects \(\mathbf v,\boldsymbol\chi\). Put
\[
 u=(Z-2I)\mathbf v,\qquad k=\boldsymbol\chi+(Z+7I)u/4,\qquad
 B(z)=z^2(z-2)^2/4,\quad K(z)=-z^2(6z^2-23z+21)/12,\quad J(z)=5 I_B(z)/4,
\]
where \(I_S(z)=\int_0^z S(x)\,dx\). Thus \(k\) is a genuine defect of grade at most five and \(J=K+(z+7)B/4\). At the four aligned labels \(u=B,\chi=K\); this includes both observed physical classes at 2.

### The original scalar moments relate the two departures

At any current clean row \(i\) in the prefix one has the exact identity
\[
          k_i-J(z_i)=\frac54\sum_{j<i,\ {\rm clean}}L_{ij}
                                  \bigl(u_j-B(z_j)\bigr).                      \tag{1}
\]
Indeed the clean incoming sum of \(u\) is \(\chi_i+(2z_i-10/3)v_i\) by \(L\mathbf v=(I-Z)\mathbf v\), \(\boldsymbol\chi=LZ\mathbf v+4\mathbf v/3\), and dirty \(v=0\). The clean scalar moments of degrees \(2,3,4\) at \(z=z_i\) are
\[
 m_2=z^3/3+4v_i/3,\quad m_3=z^4/4+(2-z)v_i,\quad
 m_4=z^5/5+\tfrac45[\chi_i-(z^2-2/3)v_i].
\]
Subtract the clean incoming sum of \(B\), namely \(m_4/4-m_3+m_2\). These are the [original fourth-moment identities](../erk12-late-surplus-one-adjoint-solitary-offgauss-four-clean/README.md); the replay also checks the algebra.

In particular \(k=J\) at every initial clean label **through \(w\)**, since all predecessors of \(w\) still have \(u=B\). Let \(\delta=u_w-B(w)\ne0\), let \(\lambda\) be the actual incoming \(L\) coefficient from \(w\) to \(l\), and write \(\epsilon=k_l-J(l)\). Equation (1) gives \(\lambda\delta=4\epsilon/5\). We do not divide by \(\lambda\). The clean origin row is truthful and contributes zero.

For \(Y,V\) take the [corrected primitive defects](../erk12-late-surplus-one-adjoint-thirteen-resonant-positive-fixed-alignment/README.md) of \(K,zB\) with actual marked inputs \(\chi,Zu\), respectively. Specifically, for the pair \((S,q)\) the original vector is \(I_S(\mathbf z)-LS(\mathbf z)+Lq-2S(f/s)\mathbf v/(f/s)\), with \(f\) the dirty abscissa. On a clean row it equals \(I_S(z_i)+\sum_{j<i,\mathrm{clean}}L_{ij}(q_j-S(z_j))\); the dirty incoming sum is cancelled. These are genuine sixth-grade defects. Through \(w\) their values are \(I_K,I_{zB}\). At \(l\) the only prior mismatch is at \(w\); because \(k_w=J(w)\), it satisfies \(\chi_w-K(w)=-(w+7)\delta/4\). Thus their respective last-row corrections are
\[
                     -(w+7)\lambda\delta/4,\qquad w\lambda\delta .             \tag{2}
\]

### Four aligned evaluations leave room for only one more

Sample the six distinct nonzero clean labels, taking either class at 2 for every defect constant there. The space of such sixth-grade evaluations is contained in
\[
                       W=\langle u,Zu,Z^2u,\chi,Z\chi\rangle .
\]
Indeed the [clean sixth-grade space](../erk12-late-surplus-one-adjoint-thirteen-two-cubic-gauss-exclusion/README.md) has general form \(vQ_3(Z)+\chi D_1(Z)\) with subscripts indicating degree bounds; the dirty contribution vanishes. The two different \(v\)-values at 2 have the same \(\chi=1/3\), so the cubic multiplier must vanish at 2. **No constancy at \(H\) is required.**

On the initial four labels these five columns evaluate the polynomial space \(z^2\mathcal P_4(z)\). To see this, \(B Q_2+K D_1=0\) forces \(D_1\) to have a double zero at 2 since \(K(2)=1/3\), hence \(D_1=0\) and then \(Q_2=0\). The five independent polynomials all lie in the indicated five-dimensional space. Ordinary interpolation at four distinct nonzero real numbers makes the restriction of \(W\) to those four positions have rank four. Its kernel therefore has dimension **at most one**.

First exhibit a member of this kernel which is nonzero at \(w\). The polynomial identity
\[
       I_K(z)=(z-13/5)J(z)-z(z-2)B(z)/4
\]
shows that \(Y-(Z-13I/5)k+Z(Z-2I)u/4\) vanishes on the four aligned labels, and takes the nonzero value \(w(w-2)\delta/4\) at \(w\). All its terms have grade at most six and are constant on the two observed classes at 2, so it belongs to \(W\).

Now consider a second member
\[
                          2Y+3V-(2Z-14I/5)k .
\]
It vanishes through \(w\), by the identity \(2I_K(z)+3I_{zB}(z)=(2z-14/5)J(z)\), which follows by differentiation using \(J'=5B/4\). It too lies in \(W\). Since the kernel on the four aligned labels has dimension at most one and its first member is nonzero at \(w\), the second member must be identically zero on all six. But by (2) and \(\lambda\delta=4\epsilon/5\) its value at \(l\) is exactly
\[
           2[-(w+7)\lambda\delta/4]+3w\lambda\delta
                             -(2l-14/5)\epsilon=2(w-l)\epsilon .
\]
The labels differ, so \(\epsilon=0\). We have proved \(k=J\) on **every** clean predecessor of the first truthful positive fixed row.

That row annihilates the genuine fifth-grade defect \(k\) and integrates every ordinary scalar polynomial of degree at most five, including \(J\). Its total dirty incoming coefficient vanishes, and \(k\) itself vanishes on the dirty site. With \(y\ne0\) its normalized abscissa this forces \(I_J(y)=0\). In fact
\[
                        I_J(y)=y^4\bigl((y-3)^2+1\bigr)/96>0 .
\]
This contradiction completes the chart. It is independent of the signs of the abscissae, all free tableau entries and the value of the donor endpoint.

Run the shared input verifier and the exact symbolic replay with SymPy. The replay checks both primitive identities, the clean scalar-moment subtraction, the last-row value, and the aligned-space determinant; the proof above supplies the rank and chronology arguments.
