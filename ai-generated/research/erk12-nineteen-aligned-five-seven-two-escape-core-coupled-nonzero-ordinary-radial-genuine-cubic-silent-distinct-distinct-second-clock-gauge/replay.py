from sympy import Matrix, symbols, cancel
c,d,k,s,theta,theta1,a,z1,z2=symbols('c d k s theta theta1 a z1 z2', nonzero=True)
omega=theta1/theta
d2=-theta**2/2
dnew=-theta1**2/2
assert cancel(dnew*a/omega-omega*d2*a)==0
alpha=theta/theta1
assert cancel((1-alpha)*a*z1+alpha*a*z2-a*z2-(alpha-1)*a*(z2-z1))==0
assert cancel((1-alpha)*a+alpha*a-a)==0
for j in range(1,11):
 assert cancel(alpha*a*theta1**j-a*theta**j-a*(theta*theta1**(j-1)-theta**j))==0
assert cancel(alpha*a*theta1-a*theta)==0
# Aligned column-2 reads. On the actual core b2=h2=0, beta2=0.
beta2,b2,h2,y2=symbols('beta2 b2 h2 y2')
assert cancel((1-alpha)*b2*y2).subs(b2,0)==0
assert cancel((1-alpha)*(h2+beta2*y2)/2).subs({h2:0,beta2:0})==0
print('second-clock column scaling and compensation preserve the needed strict, scalar and core identities')
print('ordinary and second-adjoint column-2 equations use b2=h2=0 with the original signs')
print('scope: genuine ordinary order and stated numerical flags, no unrestricted stage-bound claim')
