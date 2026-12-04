import itertools
import sympy as s
X,T,U,z,r=s.symbols('X T U z r')
a,b,c,d,x,y,k,u,v=s.symbols('a b c d x y k u v')
A=s.Matrix([[0,0,0],[a,0,0],[b,c,0]])
C=s.diag(x,y,k); R=A*A+A*C-C*A
g=s.Matrix([0,v,0]); E=s.Matrix([u,d,0])
assert (R*g)[0]==(R*g)[1]==0
assert s.expand((R*g)[2]-(y-k)*c*v)==0
assert s.expand((R*E)[1]-(x-y)*a*u)==0
assert s.expand(s.Matrix.hstack(R*g,R*E)[1:,:].det()-a*c*u*v*(k-y)*(x-y))==0
print('strict commutator minor: two nonzero successive clock differences force the 11,10 tap to vanish')
# Two distinct simple X-roots; heterogeneous specializations lose T degree.
# This fixed-degree determinant is the bidegree-(m,n) homogeneous resultant.
def padded(f,h,m,n,variable=T):
    p=s.Poly(f,variable);q=s.Poly(h,variable)
    fv=[p.nth(i) for i in range(m,-1,-1)]
    hv=[q.nth(i) for i in range(n,-1,-1)]
    return s.Matrix([[0]*i+fv+[0]*(n-1-i) for i in range(n)]
                  + [[0]*i+hv+[0]*(m-1-i) for i in range(m)]).det()
xx=(X-z)*(X-2-r); F=z*T**2+T-3
V=(T-3)+(X-z)*(T-3+r)+z
v1=s.expand(V.subs(X,z)); v2=s.expand(V.subs(X,2+r))
RR=s.resultant(xx,V,X)
assert s.expand(RR-v1*v2)==0
d1=padded(F,v1,2,1);d2=padded(F,v2,2,1)
dd=s.Poly(padded(F,RR,2,2)-d1*d2,z,r)
assert dd.is_zero
ff=s.Poly(d1*d2,z,r)
assert all(sum(m)>=2 for m,h in ff.terms())
assert all(d.subs({z:0,r:0})==0 for d in (d1,d2))
assert s.Poly(F.subs({z:0,r:0}),T).degree()==1
print('two roots, one common finite scale: padded resultant and both first derivatives vanish, even with a leading-degree drop')
