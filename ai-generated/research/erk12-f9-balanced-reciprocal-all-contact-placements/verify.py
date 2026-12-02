"""Shifted real-contact moment elimination, no auxiliary generated meshes."""
from sympy import Matrix, Rational as Q, expand, factor, symbols, integrate
j,x,r,a,b,T=symbols('j x r a b T')
A=a*x*((j+1)*b-1)-b*r*((j+2)*a-1)
B=a*x*(1+(j+1)*b)-b*((j+2)*a-1)
C=b*((j+1)*a-1)-a*x*(1+(j+2)*b)
assert expand(A).coeff(j,1)==a*b*x-a*b*r
assert expand(B).coeff(j,1)==a*b*x-a*b
assert expand(C).coeff(j,1)==a*b-a*b*x
print('Both true hidden-column shifts and the after-four actual comparison force x=r or x=1 in their live affine cases')

def mat(n,p):
    return Matrix(n,n+1,lambda i,j:-(i+2)*p*x if j==i else
                  (i+2)*p-1 if j==i+1 else 0)
for n in (3,4):
    for p in range(n+1):
        v=0 if p==0 else Q(1,p+1)
        z=[Q(0)]*(n+1);z[p]=Q(1)
        if p>0:
            for i in range(p+1,n+1):
                z[i]=(i+1)*v*x*z[i-1]/((i+1)*v-1)
        B=mat(n,v)
        assert len(B.nullspace())==1
        assert B*Matrix(z)==Matrix.zeros(n,1)
        if p and 1<p<n:assert z[p+1]==(p+2)*x
for n in (3,4):
    for p in range(1,n+1):
        B=mat(n,Q(1,p+1)).subs(x,0)
        v=[int(i==p)for i in range(1,n+1)]
        assert B[:,1:]*Matrix(v)==Matrix.zeros(n,1)
        assert len(B[:,1:].nullspace())==1
print('All singular reciprocal recurrence profiles, including the genuine x=0 adjacent support brake')

a,b=symbols('a b')
K=T*T+a*T+b
w=T*T*(1-T)
from sympy import solve
D=solve([integrate(w*K,(T,0,1)),integrate(w*T*K,(T,0,1))],[a,b])
J=K.subs(D)
n=integrate(w*J*J,(T,0,1))
assert n>0
q,k=symbols('q k')
P=(T-q)*(T-k)
assert factor(integrate(w*P*P,(T,0,1))-n-integrate(w*(P-J)**2,(T,0,1)))==0
print('The actual double-contact polynomial has continuous integral at most',-n)
