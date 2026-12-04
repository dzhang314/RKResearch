
import sympy as S
from itertools import combinations
X,a,b,c=S.symbols('X a b c')
K=X*(X-S.Rational(1,4))*(X-S.Rational(1,2))
D=K*(X**3-a*X**2+b*X-c)
Z=S.Rational(-1,9513504)
i=lambda p,k=0:sum(x/S.Rational(j[0]+k+1)for j,x in S.Poly(S.expand(p),X).terms())
inte=lambda p:sum(x*X**(j[0]+1)/S.Rational(j[0]+1)for j,x in S.Poly(S.expand(p),X).terms())
f=lambda p,k:i((1-X)*p,k)
H=S.Matrix([[f(D*X**j,r)+Z*int(r==3 and j==2)for j in range(3)]for r in range(4)])
Q=S.Matrix.hstack(H[:,1]-H[:,0],H[:,2]-H[:,1],S.Matrix([f(inte(D),r)for r in range(4)]))
P=[S.Poly(Q[list(I),:].det(),a,b,c).clear_denoms()[1].primitive()[1].as_expr()for I in combinations(range(4),3)]

w=S.symbols('w')
h0=K*(X**2-(a-w)*X+b-a*w+w*w)
ex=H.row_join(S.Matrix([f(inte(h0),r)for r in range(4)])).det()
P.append(S.Poly(ex,a,b,c,w).clear_denoms()[1].primitive()[1].as_expr())
P.append(w**3-a*w*w+b*w-c)
print('sym normalized degrees',[S.total_degree(p)for p in P],flush=True)

t,y=S.symbols('t y')
J=K*(X-t)*(X-y)
hc=K*((4*X-1)**2-(4*t-1)**2)
A=S.Matrix([[f(J*X**j,r)for j in range(3)]for r in range(4)])
b0=S.Matrix([f(inte(hc),r)for r in range(4)])
G4=S.Poly(A.row_join(b0).det(),t,y).clear_denoms()[1].primitive()[1]
# Substitute the unordered quadratic roots for the first two clocks.
u0=a-w;v0=b-a*w+w*w
fh=S.Poly(S.expand(G4.as_expr().subs(y,u0-t)),t)
r0=fh.rem(S.Poly(t*t-u0*t+v0,t))
aa,bb=r0.nth(0),r0.nth(1)
NN=S.Poly(S.expand(aa*aa+u0*aa*bb+v0*bb*bb),a,b,c,w).primitive()[1].as_expr()
print('norm degree',S.total_degree(NN),'terms',len(S.Poly(NN,a,b,c,w).terms()),flush=True)


# The first two state-approximation fits and the nonflat condition.
MA=S.Matrix([[f(K*(X-t)*X**j,r)for j in range(4)]for r in range(4)])
base_r=S.Matrix([f(inte(K),r)for r in range(4)])
W=66*t**4-132*t**3+84*t**2-18*t+1
num0=MA[:,0:3].row_join(base_r).det()
assert S.Poly(S.cancel(MA.det()/W),t).degree()==0
cub0=264*t**3-462*t**2+217*t-16
assert S.Poly(S.cancel(num0/cub0),t).degree()==0
num1=A[:,0:2].row_join(b0)[0:3,:].det()
# G4 is the 4x4 moment-fit compatibility; num1 is the W' state's degree-seven numerator.
rr=S.resultant(G4.as_expr(),num1,y)
assert rr!=0 and S.degree(S.gcd(rr,cub0),t)==0
print('genuine H6 state pair cannot both have degree below the highest mode')
G=S.groebner(P,w,c,b,a,order='grevlex',domain='QQ',method='buchberger')
assert G.is_zero_dimensional and len(G.polys)==23
R=G.reduce(NN)[1]
ZB=S.groebner([q.as_expr()for q in G.polys]+[R],w,c,b,a,order='grevlex',domain='QQ',method='buchberger')
assert ZB.is_zero_dimensional
L=ZB.fglm('lex')
Qx=66*a**4-396*a**3+876*a**2-846*a+301
assert L.reduce(Qx**2)[1]==0
Br=(11*a*a-22*a+14)/11
Cr=(a-1)*(11*a*a-33*a+25)/11
for x,y0 in ((b,Br),(c,Cr)):
    r0=L.reduce(x-y0)[1]
    assert r0.free_symbols<={a} and S.rem(r0,Qx,a)==0
V=(X**3-a*X**2+Br*X-Cr)*(X-2+a)-W.subs(t,X)/66
assert all(S.rem(x,Qx,a)==0 for x in S.Poly(S.expand(V),X).all_coeffs())
assert S.degree(S.gcd(W,cub0),t)==0
print('exact rational chronological H7 sieve: first three original donors are roots of')
print(W)
print('the exact primary H6 fit is then singular and incompatible (contradictory Cramer minor)')
print('no ordinary real order12 in the specified moving honest-half state-lift architecture')
