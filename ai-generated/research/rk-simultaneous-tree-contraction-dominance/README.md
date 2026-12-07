# Simultaneous tree contractions and universal principal-error dominance

Status: mathematical proof and exact rational RK-step replay, independently peer audited. The construction below realizes signed combinations of different tree defects in **one state error**, rather than isolating one tree per observable or changing coordinates of an existing ODE.

## 1. Realize any simultaneous contraction in an actual state-space error

Let \(p\ge1\), \(n=p+1\), and let \(\mathcal T_n\) be the rooted trees with \(n\) vertices. For a tableau of order at least \(p\), define its signed relative principal residual vector by
\[
                r_t\coloneqq
                    t!\,\mathbf b^\top\Phi_t(A)-1
                     \qquad(t\in\mathcal T_n).
\tag{1}
\]

**Theorem.** Given any real matrix \(L\) with columns indexed by \(\mathcal T_n\) and \(k\) rows, there is one autonomous triangular polynomial ODE, with zero initial state, on which every RK tableau of order at least \(p\) has exact one-step state error
\[
                              (0,h^n L\mathbf r).
\tag{2}
\]
The first coordinates in (2) are paid descendant coordinates and have zero error; the last \(k\) are ordinary state coordinates, not a subsequent observation of the state. The formula holds at every real step size \(h\) in exact arithmetic. The construction works for implicit tableaux as well as explicit ones.

For each tree \(t\) whose column of \(L\) is nonzero, give every nonroot vertex \(v\) its own scalar state variable \(y_v\), using disjoint copies for different trees. If \(t_v\) denotes the subtree rooted at \(v\), define
\[
                     y_v'=\prod_{w\text{ child of }v} y_w,
                  \qquad y_v(0)=0 ,
\tag{3}
\]
where the empty product is one. Order the state variables from descendants to ancestors. The exact solution follows by this same induction: if each child has solution \(h^{|t_w|}/t_w!\), multiply and integrate to obtain
\[
                            y_v(h)=\frac{h^{|t_v|}}{t_v!}.
\tag{4}
\]

The RK stages on (3) can be evaluated in this variable order, regardless of the triangularity of \(A\). In fact, there is a unique solution of the stage equations for every \(h\), since each variable's slope refers only to already determined variables. Write \(K_v\) for its vector of stage slopes and \(Y_v\) for its vector of stage values. Induction on descendant order gives
\[
                 K_v=h^{|t_v|-1}\Phi_{t_v}(A),\qquad
                 Y_v=h^{|t_v|} A\Phi_{t_v}(A).
\tag{5}
\]
The leaf slope is \(\mathbf1\); for an internal vertex, the product of its child stage values yields exactly the rooted-tree weight recursion and the displayed power of \(h\). Therefore the RK output at this variable is
\[
                   y_v^{\mathrm{RK}}(h)
                       =h^{|t_v|}\mathbf b^\top\Phi_{t_v}(A).
\tag{6}
\]
All these subtrees have at most \(p\) vertices, so (6) equals (4) for every tableau under consideration.

Instead of giving each original root its own output variable, introduce \(k\) common state coordinates, none of which is used as a predecessor:
\[
              z_\ell'=
              \sum_{t\in\mathcal T_n}
                  L_{\ell t}\,t!\!
                 \prod_{w\text{ child of the root of }t}y_w,
                   \qquad z_\ell(0)=0 ,
\quad 1\le\ell\le k .
\tag{7}
\]
Equations (4) and (5), used at the missing roots, give respectively
\[
         z_\ell(h)=h^n\sum_t L_{\ell t},\qquad
         z_\ell^{\mathrm{RK}}(h)
               =h^n\sum_t L_{\ell t}\,t!\,\mathbf b^\top\Phi_t(A).
\]
Their difference is exactly (2). There are no other state errors.

Different occurrences of identical subtrees use different descendant variables in this general construction; hence no symmetry factors are needed in (3)–(7). If instead one uses conventional B-series error coefficients, the columns of \(L\) are simply rescaled by the corresponding nonzero factors. The realization result is independent of that diagonal normalization.

The dimension is at most \(p\,|\operatorname{supp} L|+k\), where the support here counts nonzero columns. For a single linear combination one may normalize the sum of absolute coefficients in (7) to at most one by multiplying that equation by a positive constant. Such a rescaling preserves any strict error comparison. Then every polynomial coefficient has magnitude at most one, all exact solution coordinates stay in \([-1,1]\) for \(|h|\le1\), and all derivative tensors of the right-hand side on that cube have coordinate-maximum operator-norm bounds depending only on \(n\) (the monomials have degree at most \(n-1\), and the coefficient absolute sums per equation are at most one). Thus the ranking witnesses below need not use arbitrarily large derivative coefficients or coordinate scalings.

## 2. Characterize universal principal-error dominance

Consider two methods of order at least \(p\), with respective residual vectors \(\mathbf r,\mathbf s\) at grade \(n=p+1\). Suppose the first has no greater **principal local error norm** than the second on every smooth autonomous ODE and initial state. Here the principal error means the coefficient of \(h^n\) in the one-step error, before considering any higher grades.

**Corollary.** This universal dominance holds if and only if
\[
                         \mathbf r=\lambda\mathbf s
                         \quad\text{for some }|\lambda|\le1 .
\tag{8}
\]
If \(\mathbf s=0\) the condition is \(\mathbf r=0\).

Sufficiency follows from the standard principal B-series error formula: its state vector is a linear contraction of the signed residuals (1) with the elementary differentials, so the proportionality in (8) scales the entire vector, in any norm.

For necessity, take \(k=1\) in (2). Since only the final state coordinate has an error, the proposed comparison implies
\[
                  |\ell^\top\mathbf r|
                          \le|\ell^\top\mathbf s|
                         \qquad\text{for all real }\ell .
\tag{9}
\]
In particular the kernel of the functional defined by \(\mathbf s\) lies in that of the functional defined by \(\mathbf r\). If \(\mathbf s\ne0\), this says the latter functional is a scalar multiple of the former; evaluating (9) away from its kernel gives \(|\lambda|\le1\). If \(\mathbf s=0\), (9) directly forces \(\mathbf r=0\).

The result is stronger than failure of a particular normalization or norm: no two nonparallel signed principal residual vectors can be assigned a universally correct strict ranking on all such ODEs. If the vectors are nonparallel, there are two trees \(t,u\) for which the corresponding two-by-two determinant of their components is nonzero. Choose two linear combinations supported only at \(t,u\), one annihilating \(\mathbf r\) and the other annihilating \(\mathbf s\). Both choices can be realized on the same descendant structure, with only the final equation's coefficients changed. On one ODE the first method has zero full-state error and the second nonzero error; on the other the roles reverse, at **every nonzero step size** in exact arithmetic. The required dimension is at most \(2p+1\).

The comparison is therefore an exact finite-step statement on these calibration ODEs, not just a sign reversal of an asymptotic coefficient. For arbitrary ODEs, condition (8) characterizes the principal grade only; it need not control higher-order terms at a finite step. For rational tableaux the annihilating combinations can be rational. For arbitrary real tableaux a sufficiently close rational choice preserves the strict inequality, because both contractions are continuous and the original separation is nonzero. The bounded-coefficient normalization after (7) can also be applied in these witnesses.

## 3. A three-dimensional, purely nonlinear RK4 reversal

The general result already applies to classical RK4 and the \(3/8\) rule. Their identical stability polynomial does not make their signed grade-five residual vectors proportional. In fact one can demonstrate the reversal using just two **nonchain** trees and three state variables.

Take zero initial state and
\[
                x'=1,\qquad y'=x,\qquad
                       z'=\alpha x^4+\beta x^2 y .
\tag{10}
\]
Its exact endpoint is
\[
             x(h)=h,\qquad y(h)=h^2/2,\qquad
                    z(h)=h^5(\alpha/5+\beta/10).
\tag{11}
\]
Every method of order at least two reproduces the first two coordinates exactly. The final RK coordinate is, by direct substitution of the stage values of \(x\) and \(y\),
\[
     z_{\mathrm{RK}}(h)=h^5\left(
          \alpha\,\mathbf b^\top\mathbf c^{\odot4}
           +\beta\,\mathbf b^\top C^2 A\mathbf c\right).
\tag{12}
\]
The two elementary weights in (12) are grade-five nonlinear weights. Their exact values on the two methods are

| Tableau | \(\mathbf b^\top\mathbf c^{\odot4}\) | \(\mathbf b^\top C^2 A\mathbf c\) |
|---|---:|---:|
| Classical RK4 | \(5/24\) | \(5/48\) |
| \(3/8\) rule | \(11/54\) | \(7/72\) |
| Exact targets | \(1/5\) | \(1/10\) |

Consequently:

- \((\alpha,\beta)=(1/2,-1)\): classical RK4 has zero full-state error, while the \(3/8\) rule has final-coordinate error \(h^5/216\).
- \((\alpha,\beta)=(3/4,1)\): the \(3/8\) rule has zero full-state error, while classical RK4 has final-coordinate error \(h^5/96\).

Both comparisons hold exactly for every step size. All coefficients in (10) have magnitude at most one. The shape of the first two equations is unchanged, and neither construction uses a chain deficit or a nonlinear coordinate change. It is simply two different linear combinations of nonlinear rooted-tree errors in the same actual state coordinate.

## 4. Exact replay and scope

The exact rational script constructs the simultaneous ODE (3),(7) for the full grade-\((p+1)\) tree list at orders one through six, with three different shared-output combinations. It computes the RK steps directly in variable dependency order, and for the explicit tableaux separately by the ordinary stage loop. It checks 1,614 descendant endpoints, 117 shared-output contractions, and 1,677 independent stage-loop coordinate comparisons, as well as 96 paid order identities. Backward Euler, implicit midpoint and the trapezoidal method check the implicit variable-order construction. The final compressed three-dimensional reversal is checked on both tableaux at three nonzero rational step sizes, including a negative one.

This is a manufactured exact calibration theorem; it adds no independent application systems to an empirical ODE inventory. It does explain why no single intrinsic truncation norm yields a universal ranking across all smooth problems, except the collinear special case. Choosing a norm or a small ensemble that performs well for realistic ODE distributions remains a meaningful empirical problem.
