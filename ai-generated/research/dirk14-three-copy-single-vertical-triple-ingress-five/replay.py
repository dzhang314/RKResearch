import sympy as S

q=S.Rational
Y,z=S.symbols("Y z")
def eq(a,b):
    assert S.cancel(a-b)==0
def J(P,x):
    return sum(a*x**(j[0]+1)/(j[0]+1)for j,a in S.Poly(P,Y).terms())
def card(xs,i):
    y=xs[i]
    return S.prod((Y-x)/(y-x)for k,x in enumerate(xs) if i!=k)
def interp(xs,ys):
    return S.expand(sum(a*card(xs,i)for i,a in enumerate(ys)))
X=list(map(S.Integer,[0,1,3,1,6]))
V=S.Matrix([[0,0,0,0,0],[q(1,2),q(1,2),0,0,0],
            [0,q(9,4),q(3,4),0,0],
            [q(5,9),-q(7,12),q(1,36),1,0],
            [6,72,9,-81,0]])
w=S.Matrix([1,1,1,-q(1,4),1]); W=S.diag(*w); A=W*V*W.inv()
assert A.is_lower
D=[]
for j in range(6):
    p=S.Matrix([wi*xi**j for wi,xi in zip(w,X)])
    Q=S.Matrix([wi*xi**(j+1)/(j+1)for wi,xi in zip(w,X)])
    D.append(A*p-Q)
G=D[2]; H=A*G; g=W.inv()*G; s=W.inv()*H
assert D[0]==D[1]==S.zeros(5,1)
assert g==S.Matrix([0,q(1,6),0,q(1,3),0])
assert s==S.Matrix([0,q(1,12),q(3,8),q(17,72),-15])
assert G[1]+G[3]==q(1,12)
assert H[2]*H[4]!=0
pair=S.Matrix([[G[i],H[i]]for i in (1,3)])
assert pair.det()!=0
assert S.Matrix([[w[i],G[i]]for i in (1,3)]).det()!=0
Xmat=S.diag(*X)
assert A*Xmat*G==H
support=S.Matrix.hstack(G,H,Xmat*H,Xmat**2*H)
assert support[1:5,:].det()!=0

def fit(A0,degree):
    c,d=pair.inv()*S.Matrix([A0[1],A0[3]])
    inds=[1,2,4][:degree+1]
    P=interp([X[i]for i in inds],[d]+[A0[i]/H[i]for i in inds[1:]])
    assert S.Poly(P,Y).degree()<=degree
    assert all(S.cancel(a-c*g-h*P.subs(Y,x))==0 for a,g,h,x in zip(A0,G,H,X))
    return c,P
K3,L3=fit(D[3],0)
K4,L4=fit(D[4],1)
K5,L5=fit(D[5],2)
a0,m0=fit(A*H,1)
a1,m1=fit(A*Xmat*H,2)
eq(L3,6);eq(L4,(144*Y+528)/25);eq(m0,q(37,20)-Y/5)
print("Actual signed five-row tableau: all six scalar and four marked identities pass; S gives independent exterior and return reads.")

xs=[0,S.Integer(1),S.Integer(3),z]
F=S.prod(Y-y for y in xs)
P3=Y*(Y-1)*(Y-3)
LF=S.Poly(F,Y).nth(3)*L3+L4.subs(Y,z)
eq(LF,-6*(z+12)/25)
assert J(F,z).subs(z,-12)!=0
eq(S.Poly(P3,Y).nth(3)*L3,6)
sz=S.cancel(-J(F,z)/LF)
target=[z,z*z/2,z**3/3,z**4/4+sz*L3]
tot=[S.cancel(sum(S.Poly(card(xs,i),Y).nth(j)*a for j,a in enumerate(target)))for i in range(4)]
self1=S.cancel((sz-tot[1]*g[1])/(g[3]-g[1]))
row=S.Matrix([[tot[0],tot[1]-self1,tot[2],self1,tot[3]]])
res=(row*S.Matrix([s[0],s[1],s[2],s[3],sz]))[0]-sz*m0.subs(Y,z)
eq(res,z**3*(z-6)**2*(z-3)*(z-1)/(6*(z+12)**2))
assert row.subs(z,6)==V[4,:] and sz.subs(z,6)==s[4]
assert J(F.subs(z,6),1)!=0
print("Second exterior is actually realized at 6; original scalar pole and the blind immediate triple-return guard are exact.")
