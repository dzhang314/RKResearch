#!/usr/bin/env python3
"""Exact replay of the scoped Heun moving-prefix order-twelve exclusion."""
import sympy as S
from functools import lru_cache, reduce
from math import prod
from itertools import combinations
F=S.Rational
Z=F(0); O=F(1)
X=S.symbols("X")
A0=S.Matrix([[0]*3,[1,0,0],[F(1,2),F(1,2),0]])
D=S.Matrix([[1-X,3*X*(1-X),3*X**2-2*X]])
Dint=D.applyfunc(lambda f:S.integrate(f,(X,0,X)))
K=lambda t:t*(t-1)
Q=lambda t:K(t)**2
Qp=lambda t:2*K(t)*(2*t-1)
J=lambda t:-(1-t)**2*(2*t+1)/6
@lru_cache(None)
def n(t):return 1+sum(map(n,t))
@lru_cache(None)
def trees(k):
    if k==1:return ((),)
    prior=[v for j in range(1,k) for v in trees(j)]
    def rec(i,r):
        if r==0: yield (); return
        for j in range(i,len(prior)):
            t=prior[j];a=n(t)
            if a>r:break
            for tail in rec(j,r-a):yield (t,)+tail
    return tuple(rec(0,k-1))
def profile_fun(A):
    @lru_cache(None)
    def actual(t):
        s=[O]*len(A)
        for child in t:
            u=actual(child);k=n(child)
            s=[s[i]*k*sum(A[i][j]*u[j] for j in range(i)) for i in range(len(A))]
        return tuple(s)
    return actual
head=profile_fun(A0.tolist())
def h(t):return S.expand(X**(n(t)-1)-(D*S.Matrix(head(t)))[0])

# The old normalized rooted recurrence and the actual moving rank-two prefix.
assert D.subs(X,0)==S.eye(3)[0,:] and D.subs(X,1)==S.eye(3)[2,:]
assert Dint.subs(X,1)==A0[2,:]
assert all(h(t)==0 for k in (1,2) for t in trees(k))
tau=((),());chain=(((),),)
assert S.expand(h(tau)-X*(X-1))==0
assert S.expand(h(chain)+2*X*(X-1))==0
b=F(1,5);a=F(19,35)
Jt=lambda t:-(1-t)**2*(3*t*t+2*t+1)/12
JJ=lambda t:-(1-t)**3*(1+t)/12
assert J(b)/K(a)==Jt(b)/(K(a)*a)
Z0=S.symbols("T")
hs=h((chain,)).subs(X,1-Z0)
assert S.expand(hs-3*K(Z0)+3*Z0*K(Z0)+6*J(Z0))==0
assert -3*J(a)==6*J(a)*h((tau,)).subs(X,1)
assert 6*J(a)==6*J(a)*h((chain,)).subs(X,1)
s0,x0,y0=S.symbols("Uy x0 y0")
TT=[a,b,x0,y0]
def bclean(v):return S.cancel(v)
kq=[[K(t)for t in TT],[K(t)*t for t in TT],[Z]+[J(t)for t in TT[1:]]]
rr=S.zeros(4)
rr[1,0]=J(TT[1])/K(TT[0])
rr[2,:2]=(S.Matrix([u[:2]for u in kq[:2]]).inv()*S.Matrix([J(TT[2]),Jt(TT[2])])).T
d0=S.Matrix([u[:3]for u in kq])
dd=S.factor(d0.det())
assert S.expand(dd+F(2432,16078125)*(x0-1)*(5*x0-1)*(43*x0-15))==0
rr[3,:3]=(d0.inv()*S.Matrix([J(TT[3]),Jt(TT[3]),JJ(TT[3])+s0])).T
M1=S.zeros(7)
M1[:3,:3]=A0
DD=S.Matrix([list(D.subs(X,1-t))for t in TT])
II=S.Matrix([list(Dint.subs(X,1-t))for t in TT])
M1[3:,:3]=II-rr*DD
M1[3:,3:]=rr
M1=M1.applyfunc(bclean)
cc=(M1*S.ones(7,1)).applyfunc(bclean)
@lru_cache(None)
def stage(t):
    out=S.ones(7,1)
    for child in t:
        out=out.multiply_elementwise(n(child)*M1*stage(child)).applyfunc(bclean)
    return out
U=S.Matrix([[-JJ(TT[1])],[rr[2,1]*J(TT[1])-JJ(TT[2])],[s0]]).applyfunc(bclean)
Z5=[(M1*stage(t)-cc.applyfunc(lambda z:z**5/5))[4:7,0].applyfunc(bclean)for t in trees(5)]
F0=S.Matrix.hstack(U,*Z5)


IUT=S.Matrix([[UF,UF*t]for UF,t in zip(U,[b,x0,y0])])
ip=IUT[:2,:].inv().applyfunc(S.cancel)
M=[]
for j in range(1,10):
    alpha=(ip*F0[:2,j]).applyfunc(S.cancel)
    e0=S.factor(S.cancel(F0[2,j]-(IUT[2,:]*alpha)[0]))
    nun,den=e0.as_numer_denom()
    P=S.Poly(nun,s0)
    assert P.degree()<=1
    M.append(P)

den=(x0-y0)*(43*x0-15)*(y0-1)**2*(5*y0-1)*(215*x0**2-14*x0+23)
V0=[S.factor(S.cancel((M[0].nth(1)*M[j].nth(0)-M[j].nth(1)*M[0].nth(0))/den))for j in [2,7,8]]

proj=[S.resultant(p,q,y0)for p,q in combinations(V0,2)]
for v in proj:assert v!=0
projG=S.Poly(S.gcd_list(proj),x0).monic()
quint=4018191975*x0**5-325735061*x0**4-1571933694*x0**3+338329218*x0**2-128610617*x0+15321315
XQ=S.Poly(quint,x0,domain=S.QQ).monic()
assert XQ.is_irreducible
assert projG==S.Poly((x0-1)*(5*x0-1)*(43*x0-15)**2*(215*x0**2-14*x0+23)*quint,x0).monic()
assert S.discriminant(215*x0**2-14*x0+23,x0)<0
assert S.cancel(U[0]-F(32,625))==0 and S.cancel(U[1]-(x0-1)**2*(215*x0**2-14*x0+23)/360)==0
Kn=S.QQ.algebraic_field((XQ,x0))
xr=Kn.unit
def cx(v):
    N,J=S.cancel(v).as_numer_denom()
    def a(v):
        q=Kn.zero
        for cc in S.Poly(v,x0).all_coeffs():q=q*xr+Kn.convert(cc)
        return q
    return a(N)/a(J)
poly=lambda z,var:S.Poly.from_dict({I:cx(cc) for I,cc in S.Poly(z,var).terms()},var,domain=Kn)
def ev(p,k):
    o=Kn.zero
    for w in p.rep.to_list():o=o*k+w
    return o
yy=poly(V0[0],y0)
for v0 in V0[1:]:yy=yy.gcd(poly(v0,y0))
print('Quintic projection y degree',yy.degree(),flush=True)
assert yy.degree()==1
yr=-yy.monic().rep.nth(0)
def xyv(v):
    N,J=S.cancel(v).as_numer_denom()
    return ev(poly(N,y0),yr)/ev(poly(J,y0),yr)
MZ=[]
for ii,p0 in enumerate(M):
    num=xyv(p0.nth(0))
    coef=xyv(p0.nth(1))
    MZ.append((num,coef))
idp=next((i for i,(v,w) in enumerate(MZ)if w!=Kn.zero),None)
assert idp is not None
ur=-MZ[idp][0]/MZ[idp][1]

bad=[i for i,(v,w) in enumerate(MZ)if v+w*ur!=Kn.zero]
assert idp==2 and bad==[7,8]
print('Third-row generic resultants: quintic projection fails original columns 8 and 9.',flush=True)
xsp=F(15,43);ys,q=S.symbols('ys k')
TR=[a,b,xsp,ys]
S2=S.Matrix([[K(z)for z in [a,b]],[z*K(z) for z in [a,b]]])
B0=S.zeros(4)
B0[1,0]=J(b)/K(a)
B0[2,:2]=(S2.inv()*S.Matrix([J(xsp),Jt(xsp)])).T
B0[3,2]=q
B0[3,:2]=(S2.inv()*S.Matrix([J(ys)-q*K(xsp),Jt(ys)-q*K(xsp)*xsp])).T
B0=B0.applyfunc(S.expand)
U0=S.Matrix([[-JJ(b)],[B0[2,1]*J(b)-JJ(xsp)],[B0[3,1]*J(b)+B0[3,2]*J(xsp)-JJ(ys)]]).applyfunc(S.expand)
assert not U0[-1].has(q)
DD=S.Matrix([list(D.subs(X,1-t))for t in TR]); II=S.Matrix([list(Dint.subs(X,1-t))for t in TR])
AQ=S.zeros(7);AQ[:3,:3]=A0;AQ[3:,:3]=(II-B0*DD).applyfunc(S.expand);AQ[3:,3:]=B0
@lru_cache(None)
def st(t):
    out=S.ones(7,1)
    for child in t:
        out=out.multiply_elementwise(n(child)*AQ*st(child)).applyfunc(S.expand)
    return out
C0=AQ*S.ones(7,1)
M=S.Matrix([[U0[i],TR[i+1]*U0[i]]for i in range(3)])
Pin=M[:2,:].inv()
diff=[]
for t in trees(5):
    Zt=(AQ*st(t)-C0.applyfunc(lambda u:u**5/5))[4:7,0]
    zz=S.Poly(S.factor(S.expand(Zt[-1]-(M[2,:]*Pin*Zt[:2,:])[0])).as_numer_denom()[0],q)
    assert zz.degree()<=1
    diff.append(zz)
res=[S.factor(P.nth(1)*Q.nth(0)-Q.nth(1)*P.nth(0))for P,Q in combinations(diff,2)]

yg=S.Poly(S.gcd_list(res),ys).monic()
assert yg==S.Poly((ys-1)**2*(5*ys-1)*(43*ys-15)*(491*ys-127),ys).monic()
voc=F(127,491)
v0=[S.Poly(p.as_expr().subs(ys,voc),q)for p in diff]
pg=S.Poly(S.gcd_list([p.as_expr()for p in v0]),q).monic()
assert pg.degree()==1
qfix=-pg.nth(0)
oldr=B0.subs({ys:voc,q:qfix})
assert oldr[3,2]==qfix
uz=U0.subs(ys,voc)
u0,ux,uy=list(uz)
assert (u0,ux,uy)==(F(32,625),F(186592,3577815),F(2995734560,58120048561))
Tr=[a,b,xsp,voc,F(3,14)]
qold=[[K(t)for t in Tr],[t*K(t)for t in Tr],[0]+[J(t)for t in Tr[1:]]]
yy,vv=S.symbols('r4free1 r4free2')
rim=S.zeros(5)
rim[:4,:4]=oldr
for j,u in zip((2,3),(yy,vv)):rim[4,j]=u
out=(S.Matrix([u[:2]for u in qold[:2]]).inv()*S.Matrix([g(Tr[4])-sum(w[j]*rim[4,j]for j in [2,3])for w,g in zip(qold,[J,Jt])])).T
rim[4,:2]=out
D1=S.Matrix([list(D.subs(X,1-t))for t in Tr])
I1=S.Matrix([list(Dint.subs(X,1-t))for t in Tr])
AQ=S.zeros(8)
AQ[:3,:3]=A0
AQ[3:,:3]=I1-rim*D1
AQ[3:,3:]=rim
C0=AQ*S.ones(8,1)
@lru_cache(None)
def st4(t):
    out=S.ones(8,1)
    for child in t:
        out=out.multiply_elementwise(n(child)*AQ*st4(child)).applyfunc(S.expand)
    return out
UU=S.Matrix([u0,ux,uy,sum(w*v for w,v in zip(rim[4,:],qold[2]))-JJ(Tr[4])])
BA=S.Matrix([[UU[i],UU[i]*Tr[i+1]]for i in range(4)])
assert BA[:2,:].det()!=0
iv=BA[:2,:].inv()
EQ=[]
for t in trees(5):
    col=(AQ*st4(t)-C0.applyfunc(lambda z:z**5/5))[4:8,0]
    er=(col-BA*(iv*col[:2,:])).applyfunc(S.expand)
    assert er[:3,:]==S.zeros(3,1)
    EQ.append(er[-1])
LM,LR=S.linear_eq_to_matrix(EQ,(yy,vv))
assert LM.rank()==2 and LM.row_join(LR).rank()==3
assert LM.row_join(LR)[[0,2,7],:].det()==F(31502404657152,11927020330427231544025)
print("Third-row singular x=15/43 forces y=127/491; fourth original row has rank 2/3.",flush=True)
# Literal independent late columns, divided by their own nonzero scores.
v=F(6,7);w=F(11,14);u=F(5,7);l=F(9,14); eta=v/(3*v-2*w)
offs=(-O,-a,-2*a*v/3)
tail=(l,u,w,v)
rho={Z:Z}
late3={}
def erow(site,later,with_n,with_d=None):
    A=[];B=[]
    for i in range(3):
        A.append([t**i for t in later]+[-offs[i]])
        B.append(site**(i+1)/(i+1))
    if with_n:
        A.append([rho[t]for t in later]+[-eta*(site-v)])
        B.append(Z)
    if with_d is not None:
        A.append([t**3 for t in later]+[-with_d])
        B.append(site**4/4)
    # Solve at leading independent rows and verify all tail equations.
    L=S.Matrix(A);R=S.Matrix(B)
    ids=L.T.rref()[1]
    assert len(ids)==L.cols
    ans=L[list(ids),:].inv()*R[list(ids),:]
    assert L*ans==R and ans[-1]!=0
    rho[site]=ans[-1]
    late3[site]=(sum(t**3*z for t,z in zip(later,ans[:-1]))-site**4/4)/rho[site]
erow(v,[Z],False)
erow(w,[v,Z],True)
erow(u,[w,v,Z],True)
z0=S.symbols("z")
d3=S.interpolate([(q,late3[q])for q in (u,w,v)],z0)
assert S.degree(d3,z0)==2
erow(l,[u,w,v,Z],True,d3.subs(z0,l))
assert tuple(rho[t]for t in tail)==(F(3251745,5130304),F(37,57),F(605,912),F(90,133))
print("Four literal nonzero nu/score ratios and genuine quadratic D3.",flush=True)


# Endpoint-pinned polynomial exclusions, with x and y independently free.
x,t,k=S.symbols('x t k')
half=F(1,2)
J4=66*t**4-132*t**3+84*t**2-18*t+1
J5=(2*t-1)*J4/132
Q=(27720*t**6-83160*t**5+93030*t**4-47460*t**3+10689*t**2-819*t+5)/27720
Hfix=(t-F(1,5))*prod(t-F(j,14)for j in range(3,13))
ratio=[rho[q]for q in tail]
d0=S.interpolate([(h,-h*J5.subs(t,h)/r) for h,r in zip(tail,ratio)],t)
dp=prod(t-h for h in tail)

from itertools import combinations
r0=S.symbols('r0')
G=t*(t-1)*J5
assert Q==S.expand(S.integrate(S.cancel((G-G.subs(t,r0))/(t-r0)),(r0,0,1)))
assert all(S.integrate(G*t**j,(t,0,1))==0 for j in range(5))
assert Q.subs(t,0)!=0 and S.gcd(Q,J5)==1
D=S.factor(d0-(d0.subs(t,0)/dp.subs(t,0))*dp)
D3=S.cancel(D/t)
assert S.degree(D,t)==4 and S.degree(D3,t)==3 and S.Poly(D3,t).is_irreducible
assert S.gcd(J5,D)==1
assert D3.subs(t,0)!=0 and D3.subs(t,1)!=0
print('Endpoint-pinned d',D,flush=True)
R=S.invert(S.rem(Q*Hfix,J4,t),J4,t)
hhalf=t-half
def poly(z):return S.Poly(z,t)
Dstar=D*hhalf
def coeff(u):return S.Poly(S.rem(u*R*Dstar,J4,t),t).nth(3)
z=S.symbols('z')
aa=[t-1,t-z,(t-1)*(t-z),S.div(D3,t-z,t)[0]]
for i,aa0 in enumerate(aa):
    v=coeff(aa0)
    print('Independent x,y: unmatched case',i,'coefficient degree',S.degree(v,z),'gcd',S.degree(S.gcd(v,D3.subs(t,z)),z),flush=True)
    if i==0:assert v!=0
    else: assert S.gcd(v,D3.subs(t,z))==1
# One additional matched Jacobi root. Work over its whole quartic field.
ff=S.Poly(J4.subs(t,z),z).monic()
assert ff.is_irreducible and ff.discriminant()!=0 and ff.count_roots(-S.oo,S.oo)==4
K=S.QQ.algebraic_field((ff,z))
tt=S.Poly(t,t,domain=K);z0=K.unit
j4=S.Poly(J4,t,domain=K);j3=j4.exquo(S.Poly.from_dict({(1,):K.one,(0,):-z0},t,domain=K))
q0=S.Poly(S.rem(Q*Hfix,J4,t),t,domain=K)
assert q0.gcd(j3).degree()==0
R0=(S.Poly(Dstar,t,domain=K)*q0.invert(j3)).rem(j3)
assert not R0.is_zero
G0=S.Poly(D3,t,domain=K)
v0=R0.rep.nth(2);vone=(R0*(tt-1)).rem(j3).rep.nth(2)
vlin=(R0*tt).rem(j3).rep.nth(2)
pr=S.Poly.from_dict({(1,):-v0,(0,):vlin},t,domain=K)
assert v0!=K.zero and vone!=K.zero and pr.gcd(G0).degree()==0
print('Independent x,y: one matched noncentral root, all three quotients excluded.',flush=True)
# Two matched roots force equality of the values at two unmatched roots.
M=S.Matrix([[S.Poly(S.rem(R*Dstar*t**j,J4,t),t).nth(i)for j in range(4)]for i in range(4)])
cp=M.charpoly(z).as_poly()
assert not cp.discriminant()==0
print('Independent x,y: all four noncentral values are distinct; two-match excluded.',flush=True)
