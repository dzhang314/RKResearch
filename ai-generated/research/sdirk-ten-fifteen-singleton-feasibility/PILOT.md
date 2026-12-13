# One exact pilot: the two three-stage filters are not sufficient

This is a single algebraic data set passing both three-row filters of the [singleton reduction](README.md), but not the fourth-row filter. It is not a Runge–Kutta tableau and does not exclude the whole seven-clock case.

Take $a=\tfrac12$, $\gamma=32/225$, and use $y=2c-1$, $x=(c-\gamma)/\gamma$, $z=2g/\gamma^2$. The four-node monic trace and cubic in the $y$ coordinate are
\[
 r(y)\coloneqq y^4-\tfrac{10}{9}y^2+\tfrac5{21},\qquad
 \rho(y)\coloneqq y^3-\tfrac35 y .
 \tag{1}
\]
The cubic is orthogonal under the four-node measure: symmetry handles $1,y^2$, and removing the central node does not change the second and fourth moments $1/3,1/5$. Write $\kappa(u)=1+2u-u^2$ as in the main reduction.

Use the star opening with $x_1=0,x_2=u,x_3=2-u$, and $z_1=1,z_2=z_3=\kappa(u)$. Write $y_k=2\gamma(1+x_k)-1$. To obtain seven clock abscissae, use the root of the quartic equation described below and take
\[
        S(y)\coloneqq y\prod_{k=1}^3(y^2-y_k^2),\qquad D=0 .
 \tag{2}
\]
Set $m=10/9,n=5/21$ and let $A_1,A_2,A_3$ be the elementary symmetric functions of the three numbers $y_k^2$. The remainder of $S$ modulo $r$ has cubic and linear coefficients
\[
        d\coloneqq m^2-n-m A_1+A_2,\qquad
        e\coloneqq -mn+n A_1-A_3 .
 \tag{3}
\]
Choose a real solution of $5e+3d=0$ in $(-0.883767680,-0.883767679)$. The checker verifies opposite signs at the rational endpoints and $d\ne0$ throughout. This equation has degree four (the highest coefficient is nonzero). Equations (2)–(3) make $S/d$ an admissible second equation with trace $\rho$ modulo $r$.

On the first equation choose $q_0,q_2,q$ by requiring $r(y_k)=z_k(q_0+q_2 y_k^2+q z_k)$ at the three pairs. This is a linear system and the checker verifies its denominators are nonzero. It also verifies $q\ne0$, the seven distinct real clock values, and at each of them
\[
             r(y)\ne0,\qquad (q_0+q_2y^2)^2+4q\,r(y)>0 .
 \tag{4}
\]
The two $z$ roots at every clock are therefore real, nonzero and distinct. Both equations have the expected leading terms with no common point at infinity: the leading term of $S$ forces $y=0$, where the leading $z^2$ term in the first polynomial does not vanish. Both quadratic roots and all seven roots of $S$ are simple, so the two-polynomial test and its exact moment weights apply. The first three pairs above and their reflected copies can be placed at their respective front and rear chronological positions, with the same normalized residuals. Thus the first three necessary rows at both ends pass.

The fourth row cannot follow. For the star opening, $\delta(x,z)=z-\kappa(x)$ in equation (13) of the main reduction. The coefficient of $z$ in $S_0\delta$ is nonzero at every one of the seven clocks, as verified in the checker. At the three already used clocks, the unique solution of $S_0\delta=0$ is the already used pair (each satisfies it by the literal star calculation). At the three reflected clocks and the center, substitution of that unique solution into the first polynomial gives strictly nonzero values. This rules out every unused pair for the fourth row in this particular data set.

### Replay

Run `python3 check.py` without optimization. It uses exact rational arithmetic and an interval calculation on the displayed rational bracket. It also verifies the diagonal polynomial in (4) of the main reduction. No floating-point approximations, inference from an empty sample, or reduction of unknown tableau entries to a finite field is used. This example only distinguishes the first-three filters from the full chronological condition.
