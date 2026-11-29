from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
RESEARCH=Path(sys.argv[1]).resolve() if len(sys.argv)>1 and not sys.argv[1].startswith("--") else HERE.parent
sys.path.insert(0,str(RESEARCH/"dirk13-eighteen-repeated-pair-real"))
from exact_tower import *
import sympy as S
import data as a
from flint import arb as Ball,ctx
from functools import lru_cache

K=Field(Q,-q(a.F.nth(1))/q(a.F.nth(2)),-q(a.F.nth(0))/q(a.F.nth(2)),'k')
k=K.gen
def base_coeff(c):
    v=K(0)
    for h in c.to_list():v=v*k+q(h)
    return v
def conv0(symp):
    return Poly(K,[base_coeff(c) for c in reversed(symp.rep.to_list())])
P0,A0,I0,M0,q5,B0,Q0,C0,R0=map(conv0,[a.P,a.A,a.I,a.M,a.q5,a.B,a.VQ,a.C,a.R])
V=Field(K,-q5[1],-q5[0],'v')
v=V.gen;Y=Poly(V,[0,1]);P,A,I,M,B,Q1,C,R=[Poly(V,p.c) for p in (P0,A0,I0,M0,B0,Q0,C0,R0)]
hv=-I(v)/A(v);eta=(hv-P(v))/M(v)
P1=P+M*eta;P2=Y*P+M*(eta*v);M6=M*(Y-v)
kap=V(a.Kap);lam=V(a.la)
T=lambda p:lam*p[3]+B*p[4]+C*p[5]
D=P2.J()-Y*P1.J()
E=T(P2)-Y*T(P1)+(Y-1)*kap+Y*Q1-R
b0=T(P1)-kap-Q1
w=V('-1/12')
aw=E(w)
bw=D(w)-P1(w)*aw-eta*M6(w)*b0(w)
cw=-P1(w)*D(w)-eta*M6(w)*P1.J()(w)
H=Field(V,-bw/aw,-cw/aw,'h')
hw=H.gen
X=Poly(H,[0,1]);zp=H(0)
y=[zp,H(1),H(a.r),H(1),H(a.u),H(a.z),H(v),H(w)]
g=[zp,H(a.g1),zp,H(a.g2),zp,zp,zp,zp]
h=[zp,zp,H(a.hr),H(a.hd),H(a.hu),H(k),H(hv),hw]
kap=H(kap);lam=H(lam);B,Q1,C,R=[Poly(H,p.c) for p in (B,Q1,C,R)]
def low(t,g,h):
    return [t,t*t/2,t**3/3+g,t**4/4+3*g/2+lam*h,
            t**5/5+9*g/5+B(t)*h,t**6/6+2*g+C(t)*h,g/2+h,Q1(t)*h,R(t)*h]
feat=[[yy**j for yy in y] for j in range(6)]+[g,h,[yy*hh for yy,hh in zip(y,h)],
        [yy**6 for yy in y],[yy**2*hh for yy,hh in zip(y,h)],[yy**3*hh for yy,hh in zip(y,h)]]
def expr(z):
    z=S.Poly(z,a.k,domain=S.QQ)
    v=K(0)
    for c in z.all_coeffs(): v=v*k+q(c)
    return H(v)
rows=[[expr(qq) for qq in row]+[zp]*2 for row in a.rows]+[[zp]*8 for _ in range(2)]
def dp(a,b):
    return sum((x*y for x,y in zip(a,b)),0)
for i in [6,7]:
    m=i+1
    rows[i][:m]=mat_solve([row[:m] for row in feat[:m]],low(y[i],g[i],h[i])[:m])
for i,rr in enumerate(rows):
    assert [dp(rr,ff) for ff in feat[:9]]==low(y[i],g[i],h[i])
ix=range(2,8)
labels=[y[i] for i in ix]
td,ts,tt=[fit(H,labels,vals) for vals in (
    [(dp(rows[i],feat[9])-y[i]**7/7-15*g[i]/7)/h[i] for i in ix],
    [dp(rows[i],feat[10])/h[i] for i in ix],
    [dp(rows[i],feat[11])/h[i] for i in ix])]
ijs=[0,1,2,4,5,6,7]
p=fit(H,[y[i] for i in ijs],[h[i]+kap*g[i] for i in ijs])
L6=hull(H,labels);M=X*L6
qr=[divmod(X**j*p,M) for j in range(4)]
nu=p[6];m=qr[1][1][6]/nu
pp=m*p-qr[1][1]
assert pp.deg()<=5
Co=R-m*Q1+kap*(1-m)+B*pp[4]+C*pp[5]+lam*pp[3]
Fa=(pp*Co+(m-X)*pp.J()).div(M)
assert Fa.deg()==1
t=-Fa[0]/Fa[1];eta1=nu/(m-t);am=p(t)+eta1*M(t)
Te=lambda r:lam*r[3]+B*r[4]+C*r[5]+td*r[6]
d0=[];L0=[];Bv=[];E1=[]
for j,(q0,r0) in enumerate(qr):
    Kj=[Q1,R,ts,tt][j]
    l=Kj+kap-Te(r0)
    bb=(p*l-r0.J()).div(M)
    L0.append(l);Bv.append(bb)
    d0.append(td[5]*r0[6]-Kj[5])
    E1.append(t**j*eta1+q0(t))
V1=[f(t)+eta1*l(t) for f,l in zip(Bv,L0)]
proj=lambda x,j: x[j]-d0[j]*x[0]/d0[0]
rho=proj(V1,3)/proj(E1,3)
th=(rho*E1[0]-V1[0])/d0[0]
mu=th*t/(am-th*t*t)
assert qr[0][0]==0 and qr[1][0]==nu and qr[2][0]==nu*(X+m)
assert E1[1]==m*E1[0] and E1[2]==m*m*E1[0]
assert all(v+d*(mu*am/(t*(1+mu*t)))==rho*e for v,d,e in zip(V1,d0,E1))
print('Exact first-high affine shortcut and all twelve reads hold in the three-layer tower.',flush=True)

U=1+mu*X
Lj=[U*l+L6*(mu*d) for l,d in zip(L0,d0)]
Bv=[U*l+(p.div(X))*(mu*d) for l,d in zip(Bv,d0)]
ell=[-m*X,m+X,-1,0]
dn=dp(ell,Lj);NN=-dp(ell,Bv)
print('second equation linear denominator degree',dn.deg(),'numerator degree',NN.deg(),flush=True)
Ee=[q0*dn+X**j*NN for j,(q0,r) in enumerate(qr)]
Ve=[b*dn+l*NN for b,l in zip(Bv,Lj)]
F2=deter3([[E1[j],Ee[j],Ve[j]] for j in (0,1,3)])
print('second exact determinant degree',F2.deg(),flush=True)
Q2=F2
for u in [X,U,X-t]:
    n=0
    while True:
        d,r=divmod(Q2,u)
        if r:break
        n+=1;Q2=d
    print('linear factor exponent',n,flush=True)
print('remaining degree',Q2.deg(),flush=True)
G=Q2.divc(Q2.lc())
assert G.deg()==4
co1=G[3]/2
co0=(G[2]-co1*co1)/2
q2=X*X+co1*X+co0
assert q2*q2==G
print('Exact coefficientwise square of a monic quadratic confirmed.',flush=True)

ctx.dps=140
ball=lambda x:Ball(str(x))
dk=ball(a.F.nth(1))**2-4*ball(a.F.nth(0))*ball(a.F.nth(2))
assert dk>0 and 0 not in ball(a.F.nth(2))
kk=(-ball(a.F.nth(1))-dk.sqrt())/(2*ball(a.F.nth(2)))
assert ball('-1.9428601')<kk<ball('-1.9428597')
def KB(x):
    if not isinstance(x,Elt):return ball(x)
    if x.K is K:return KB(x.a)+kk*KB(x.b)
    if x.K is V:return KB(x.a)+vv*KB(x.b)
    if x.K is H:return KB(x.a)+hh*KB(x.b)
    raise AssertionError
dv=KB(q5[1])**2-4*KB(q5[0])
assert dv>0
vv=(-KB(q5[1])-dv.sqrt())/2
assert ball('1.21194078')<vv<ball('1.21194079')
dh=KB(bw)**2-4*KB(aw)*KB(cw)
assert dh>0 and 0 not in KB(aw)
hh=(-KB(bw)-dh.sqrt())/(2*KB(aw))
assert 0 not in hh and 0 not in KB(mu)
assert ball('6.63860245359591855172075081103225193474') < KB(t) < ball('6.63860245359591855172075081103225193476')
def ba(p,x):
    r=Ball(0)
    for c in reversed(p.c):r=r*x+KB(c)
    return r
oo=KB(co1);cc=KB(co0);ds=oo*oo-4*cc;assert ds>0
ss=[(-oo-ds.sqrt())/2,(-oo+ds.sqrt())/2]
for t2 in ss:
    assert all(0 not in t2-KB(ii) for ii in y+[t])
    assert 0 not in ba(U,t2) and 0 not in ba(dn,t2)
    ht=ba(p,t2)+(ba(NN,t2)/ba(dn,t2))*ba(M,t2)
    assert 0 not in ht
    rt=[ba(x0,t2)/ba(dn,t2) for x0 in Ee]
    vv0=[ba(x0,t2)/(ba(dn,t2)*ba(U,t2)) for x0 in Ve]
    assert 0 not in KB(E1[0])*rt[3]-KB(E1[3])*rt[0]
    print('Paid second high clock and amplitude',t2.str(20),ht.str(20),flush=True)


# Third high row: callers may move t3 within the explicitly guarded branch.
eta=lambda t:ba(NN,t)/ba(dn,t)
calE=lambda t,e:[t**j*e+ba(q0,t) for j,(q0,r0) in enumerate(qr)]
calV=lambda t,e:[(ba(b0,t)+e*ba(l,t))/ba(U,t) for b0,l in zip(Bv,Lj)]
BE1=[KB(x) for x in E1]
from flint import arb_mat as Mat
import itertools

def third(t2,t3,orientation=-1):
    e2=eta(t2)
    E2=calE(t2,e2)
    def f(z):
        return Mat([BE1,E2,calE(t3,z),calV(t3,z)]).det()
    c0,cp,cm=[f(ball(k)) for k in (0,1,-1)]
    c1=(cp-cm)/2;c2=(cp+cm-2*c0)/2
    disc=c1*c1-4*c2*c0
    assert disc>0 and 0 not in c2
    e3=(-c1+orientation*disc.sqrt())/(2*c2)
    h2=ba(p,t2)+e2*ba(M,t2)
    h3=ba(p,t3)+e3*ba(M,t3)
    assert all(0 not in t3-z for z in [*[KB(a) for a in y+[t]],t2])
    assert 0 not in h3
    E3=calE(t3,e3);V3=calV(t3,e3)
    ids=next(ids for ids in itertools.combinations(range(4),3)
             if 0 not in Mat([[a[i] for i in ids] for a in (BE1,E2,E3)]).det())
    coeff=Mat([[a[i] for a in (BE1,E2,E3)] for i in ids]).solve(Mat([[V3[i]] for i in ids]))
    assert all(0 in v-sum(k*a[i] for k,a in zip(coeff,(BE1,E2,E3))) for i,v in enumerate(V3))
    return h2,h3,ids

def literal(t2,t3,orientation=-1):
    h2,h3,basis=third(t2,t3,orientation)
    ys=[*[KB(x) for x in y+[t]],t2,t3]
    hs=[*[KB(x) for x in h+[am]],h2,h3]
    gs=[*[KB(x) for x in g],ball(0),ball(0),ball(0)]
    ff=[[o**j for o in ys] for j in range(6)]+[gs,hs,[o*a for o,a in zip(ys,hs)],
        [o**6 for o in ys],[o**2*a for o,a in zip(ys,hs)],[o**3*a for o,a in zip(ys,hs)]]
    Dc=U*td-L6*(mu*td[5]);Sc=U*ts-L6*(mu*ts[5]);Tc=U*tt-L6*(mu*tt[5])
    rows0=[[KB(v) for v in r]+[ball(0)]*3 for r in rows]
    target=lambda u,e,d:[u,u*u/2,u**3/3+e,u**4/4+3*e/2+KB(lam)*d,
           u**5/5+9*e/5+ba(B,u)*d,u**6/6+2*e+ba(C,u)*d,
           e/2+d,ba(Q1,u)*d,ba(R,u)*d,u**7/7+15*e/7+d*ba(Dc,u)/ba(U,u),
           d*ba(Sc,u)/ba(U,u),d*ba(Tc,u)/ba(U,u)]
    for i,sel in [(8,[7]),(9,[7,11]),(10,[[7,8,10,11][j] for j in basis])]:
        j=i+1
        ix=[0,1,2,3,4,5,9,6]+sel
        R1=Mat([ff[k][:j] for k in ix])
        assert 0 not in R1.det()
        es=target(ys[i],gs[i],hs[i])
        r=list(R1.solve(Mat([[es[k]] for k in ix])))
        rows0.append(r+[ball(0)]*(11-j))
    assert len(rows0)==11
    for i,v in enumerate(rows0):
        assert all(0 in dp(v,u)-t0 for u,t0 in zip(ff,target(ys[i],gs[i],hs[i])))
    return ys,gs,hs,rows0,target

if __name__=="__main__":
    for q0 in ss:
        _,_,h0,_,_=literal(q0,ball(2))
        print("All 132 physical reads on eleven reverse rows, guarded third clock 2:",
              "second",q0.str(15),"third amplitude",h0[-1].str(18),flush=True)
