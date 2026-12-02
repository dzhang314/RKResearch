"""Original strict twenty physical rows at the exact joint canonical root."""
from uz_release import *
from uz_full_verify import p,r,v,u,t,vt,A,B,C,s,bF,h as hi,k as evA,aQ as F
from fractions import Fraction as Fr
from pathlib import Path
from itertools import product,combinations
from functools import lru_cache
from hashlib import sha256
import os,json
def det(a,b):return a[0]*b[1]-a[1]*b[0]
def ck(a,b):
    f=a-b
    assert 0 in f and abs(f)<F("1e-39"),f
m={k:([evA(v)for v in r] if isinstance(r,list)else evA(r))
  for k,r in hi.items()if k in ['co','Y','sig','W','root','rat']}
m['k']=gen(p,s,u,t,vt,F)
cfg=m['k'];pm,lp,nd,ev,ip,J,dv=ar(F)
o,z=F(1),F(0)
def solve(A,b):
    U=[list(r)+[b]for r,b in zip(A,b)]
    for i in range(len(b)):
        j=next(j for j in range(i,len(b))if 0 not in U[j][i])
        U[i],U[j]=U[j],U[i]
        d=U[i][i];U[i]=[x/d for x in U[i]]
        for j in range(len(U)):
            if j!=i:
                v=U[j][i];U[j]=[x-v*y for x,y in zip(U[j],U[i])]
    S=[r[-1]for r in U]
    for r,x in zip(A,b):ck(dot(r,S),x)
    return S
co=m['co'];Y=m['Y'];xx=[1-y for y in Y]
L=cfg['L'];Df=lambda y:(y*y/2-y**3/3)/8
Gs=lambda y:y*(y-1)*(y-s)
J0=lambda y:ev(cfg['J0'],y)
g=[J(nd(x for j,x in enumerate(Y)if i!=j))for i in range(11)]
wt=[q/ev(nd(x for j,x in enumerate(Y)if i!=j),y)for i,(q,y)in enumerate(zip(g,Y))]
ys=[1,s,u,t,r/p];a=A/p
B0=g[0]*cfg['dp']/(1-p);B1=g[1]*cfg['ds']/(1-p*s)
BF=lambda y:cfg['lin'](B0,B1,y)
Dd=lambda i:(1-Y[i])*BF(Y[i]/p)/g[i]
Cc=lambda i:L(Y[i]/p)*BF(Y[i]/p)/g[i]
sh=8*(s-a)
Pp=lambda i:Cc(i)+sh*Dd(i)
Sigma=m['sig']
# Reverse terminal chronology A,C,B, so K=5, J=7, L=6 in Y.
K0,J0x,L0x=5,7,6
# The penultimate row really has rank one on the two-space, not
# zero, so the contact-free determinant pays the earlier complement.
xj,xl=xx[J0x],xx[L0x]
take=lambda k:[Qh(xx[k])[i+2]-(xj+xl)*Qh(xx[k])[i+1]+xj*xl*Qh(xx[k])[i]for i in range(2)]
nonzero=[m['sig'][L0x]*v-m['sig'][J0x]*w for v,w in zip(take(J0x),take(L0x))]
assert any(0 not in v for v in nonzero)
vf=Cpol(bF)
k=next(i for i,v in enumerate(vf)if 0 not in v)
Hb=[]
for j in range(4):
    if j==k:continue
    row=[z]*4;row[j]=o;row[k]=-vf[j]/vf[k]
    Hb.append(row)
eh=lambda h,z0:z0*(z0-1)*ev(h,z0)
s1=[wt[L0x]*eh(h,xx[L0x])for h in Hb]
s2=[wt[J0x]*eh(h,xx[J0x])for h in Hb]
def Rhigh(j):
    return [wt[j]*(dot(h,Qh(xx[j]))-Sigma[j]/Sigma[L0x]*dot(h,Qh(xx[L0x])))for h in Hb]
YJ,YK=Rhigh(J0x),Rhigh(K0)
i=next(i for i in range(3)if 0 not in s1[i])
hLJ=YJ[i]/s1[i]
j,k=next((j,k)for j,k in combinations(range(3),2)if 0 not in s2[j]*s1[k]-s2[k]*s1[j])
hJK,hLK=solve([[s2[i],s1[i]]for i in (j,k)],[YK[i]for i in (j,k)])
for e,f,k0 in zip(s1,YJ,range(3)):
    ck(e*hLJ,f)
    ck(s2[k0]*hJK+s1[k0]*hLK,YK[k0])
assert all(0 not in g for g in (hLJ,hJK,hLK))
print("six actual final weighted source equations; live causal taps",*(v.str(15,radius=False)for v in (hLJ,hJK,hLK)))

de=a*(3-2*s)/(2*(2*s-3*a));kr=(de+o/2)/a
A1=(s*s/2-s**3/3)/(a*(1-a));B1s=(s**3/3-a*s*s/2)/(1-a)
ep=(1-s)/(s*s);Ap=(o/6+ep*s*(s-1))/(a*(1-a));Bp=a*a*Ap/(2*de)
v1=[1-kr,kr];vs=[s-A1-B1s,A1,B1s];vp=[1-Ap-Bp-ep,Ap,Bp,ep]
G=[[],[a],v1,vs,[2*v-w for v,w in zip(vp,v1+[z,z])]]
Cl=[z,a,o,o];d=[z,-a*a/2,de,-de]
M=[[y**i for y in Cl]for i in range(3)]+[d]
D0=lambda y:y*(y-1)
uTap=(Dd(2)-Df(u))*8/D0(s)
def actions(i,ct=z):
    y=ys[i]
    return solve([[D0(s)/8,D0(u)/8],[Gs(s),Gs(u)]],
                [Dd(i)-Df(y)-ct*D0(t)/8,Cc(i)-J0(y)-ct*Gs(t)])
jj=cfg['jj'];ct=ev(cfg['E4'],r)*J(pm(pm(cfg['K'],m['W']),jj[0]))/(g[4]*cfg['dx'][0])
ts=actions(3);rs=actions(4,ct)
early=[[ep],[],[uTap],ts,rs+[ct]]
def insert(y,v,n):
    seen=[s,u,t][:len(v)]
    x=solve(M,[y**(j+1)/(j+1)-dot(v,[x**j for x in seen])for j in range(3)]+[z])
    out=[z]*n
    for i,u0 in zip((0,1,2,4),x):out[i]=u0
    for i,u0 in zip((3,5,6),v):out[i]=u0
    return out
G.extend([insert(u,[uTap],5),insert(t,ts,6),insert(r/p,rs+[ct],7)])
cl=[z,a,o,s,o,u,t,r/p]
sites=[z,o,t,r/p];basis=[]
for j,y in enumerate(sites):
    h=nd(x for i,x in enumerate(sites)if i!=j);basis.append([v/ev(h,y)for v in h])
Va=[nd(sites)]
for vval in ([z,Dd(0),Dd(3),Dd(4)],[z,Pp(0),Pp(3),Pp(4)]):
    Va.append([dot(vval,[L0[j]for L0 in basis])for j in range(4)]+[z])
Phi=[[z]*5,[Dd(i)for i in range(5)],[Pp(i)for i in range(5)]]
data=[[],[],[]]
lag=lambda i,y:prod((y-x)/(ys[i]-x)for j,x in enumerate(ys[:4])if i!=j)
for j,(f,Xg) in enumerate(zip(Va,Phi)):
    inn=[ev(f,ys[i])-Xg[i]for i in (1,2,3)]
    data[j]=[g[i]*(-ev(ip(f),y)+dot(Tp,inn))for i,(y,Tp)in enumerate(zip(ys[:4],early))]
Targ=lambda i,y:[sum(d[k]*lag(k,y)for k in range(4))/g[i]+ev(ip(f),y)for d,f in zip(data,Va)]
Qobs=lambda i:[ev(f,Y[i]/p)-d0 for f,d0 in zip(Va,[z,Dd(i),Pp(i)])]
OB={i:Qobs(i)for i in range(9)}
old=[0,1,2,4,6,7];dd=[z,-a*a/2,de,-de,z,z]
R6=[[cl[i]**j for i in old]for j in range(4)]+[dd,[cl[i]*d for i,d in zip(old,dd)]]
def put(i,JS,taps):
    y=Y[i]/p
    rhs=[y**(j+1)/(j+1)-dot(taps,[(Y[k]/p)**j for k in JS])+(Pp(i)if j==3 else z)for j in range(4)]+[z,4*a*Dd(i)]
    OO=solve(R6,rhs)
    rr=[z]*len(cl)
    steps={1:3,2:5,8:8,5:9,7:10}
    for k,q in zip(old,OO):rr[k]=q
    for k,q in zip(JS,taps):rr[steps[k]]=q
    cl.append(y);G.append(rr)
rhs=Targ(8,v/p)
i,j=next((i,j)for i,j in combinations(range(3),2)if 0 not in OB[1][i]*OB[2][j]-OB[1][j]*OB[2][i])
tv=solve([[OB[1][k],OB[2][k]]for k in (i,j)],[rhs[k]for k in (i,j)])
for k in range(3):ck(tv[0]*OB[1][k]+tv[1]*OB[2][k],rhs[k])
put(8,[1,2],tv)
for i in (K0,J0x,L0x):
    Jx={K0:[],J0x:[K0],L0x:[K0,J0x]}[i]
    aa={K0:[],J0x:[hJK/p],L0x:[hLK/p,hLJ/p]}[i]
    V=[v-dot(aa,[OB[g][j]for g in Jx])for j,v in enumerate(Targ(i,Y[i]/p))]
    b0=solve([list(v)for v in zip(*[OB[k]for k in (1,2,8)])],V)
    put(i,[1,2,8]+Jx,b0+aa)
Erow=[z]*len(cl)
for f,j in zip(basis,(0,2,6,7)):
    d=ev(ip(f),1/p)
    if j==2:Erow[2],Erow[4]=d/2,d/2
    else:Erow[j]=d
G.extend([Erow,[z]*(len(cl)+1)]);cl.extend([1/p,z])
n=16
R=[r+[z]*(n-len(r))for r in [[],[a],[],[a]]]
for row in G[2:]:
    rr=row[:2]+[z,z]+row[2:];R.append(rr+[z]*(n-len(rr)))
R=[[p*x for x in row]for row in R]
w=[o,o,-o,-o,wt[0]/2,wt[1],wt[0]/2,*wt[2:5],wt[8],wt[5],wt[7],wt[6],wt[10],wt[9]]
c0=[z,p*a,z,p*a]+[p*y for y in cl[2:]]
mate=[15,11]
for i,row in enumerate(R):
    ck(sum(row,z),c0[i])
    assert all(v.is_zero()for v in row[i:])
    assert row[14].is_zero()and row[15].is_zero()
for row in R[4:]:
    for j,k in enumerate(mate):
        x=row[k]/w[k]
        row[j]+=x;row[j+2]-=x
# Replay all actual reverse words after the two signed folds and before
# the forward attachment. No inference from the final projected cofactors.
poolidx=[(4,6),(5,),(7,),(8,),(9,),(11,),(13,),(12,),(10,)]
Awords={"":([o]*16,o)}
for q in range(1,6):
    for ll in product("LY",repeat=q):
        word="".join(ll);f,c1=Awords[word[1:]]
        f,c1=([dot(row,f)for row in R],c1/q)if word[0]=="L"else([y*x for y,x in zip(c0,f)],c1)
        Awords[word]=f,c1
        for i,j in ((0,2),(1,3)):ck(f[i],f[j])
        pv=[sum(f[j]for j in slot)/len(slot)for slot in poolidx]
        e=[x-c1*y**q for x,y in zip(pv,Y)]
        if q<=3:
            for d0 in e:ck(d0,z)
        else:
            na=2 if q==4 else 3
            pol=solve([[v**i for i in range(na+1)]for v in Y[:na+1]],[g[i]*e[i]for i in range(na+1)])
            for d0,y,x in zip(g,Y,e):ck(d0*x,ev(pol,y))
print("original reverse word replay: all lengths <=3 true; all fourth/fifth errors in true RP2/RP3")
base=Path(os.environ['RK_RESEARCH_DIR'])/"erk11-fourteen-joint-positive-shifts"/"opening.json"
assert sha256(base.read_bytes()).hexdigest()=='cecfcb9f06d3b9d59cee5b6a57a41e3116fdf649b01489feb5ffd148a3b533f8'
Src=json.loads(base.read_text())
th=2/bF
def jval(v):
    return ev(list(map(F,v[0])),th)/ev(list(map(F,v[1])),th)
A=[[jval(v)/th for v in row]for row in Src['A']]
DF=[[jval(v)*th**j for v in row]for j,row in enumerate(Src['Pi'])]
assert all(0 not in v for v in [*w,*[jval(v)for v in Src['pivots']]])
PC=[1-y for y in c0];BW=[z]*8
for i in range(n-1,-1,-1):
    LL=list(range(n-1,i,-1))
    TT=[w[j]*R[j][i]/w[i]for j in LL]
    hh=[ev(ip(f),PC[i])-dot(TT,[ev(f,PC[j])for j in LL])for f in zip(*DF)]
    A.append(hh+TT);BW.append(w[i])
loc=lambda i:8+n-1-i
alias={loc(2):loc(15),loc(3):loc(11),loc(14):0,loc(15):7}
A0=[];W0=[];idx={}
for i,row in enumerate(A):
    rr=[z]*len(A0)
    for j,x in enumerate(row):rr[idx[j]]+=x
    if i in alias:
        k=idx[alias[i]]
        idx[i]=k;W0[k]+=BW[i]
        for a,b in zip(rr,A0[k]+[z]*(len(rr)-k)):ck(a,b)
    else:
        assert all(any(0 not in a-b for a,b in zip(rr,row+[z]*(len(rr)-len(row))))for row in A0)
        idx[i]=len(A0);A0.append(rr);W0.append(BW[i])
assert list(map(len,A0))==list(range(20))
print('literal 24 to 20 by the two signed-old and two physical endpoint fusions; all strict/different')
# Direct independently enumerate all original trees on the folded physical tableau.
@lru_cache(None)
def attach(t):
    A={tuple(sorted(t+((),)))}
    for i,u in enumerate(t):A.update(tuple(sorted(t[:i]+(v,)+t[i+1:]))for v in attach(u))
    return frozenset(A)
@lru_cache(None)
def order(t):return 1+sum(order(u)for u in t)
@lru_cache(None)
def fac(t):return order(t)*prod(fac(u)for u in t)
def name(t):return '['+''.join(map(name,t))+']'
@lru_cache(None)
def phi(t):return [prod(v)for v in zip(*(flow(u)for u in t))]if t else [o]*20
@lru_cache(None)
def flow(t):return [dot(row,phi(t))for row in A0]
V=[()];n=0;count=0
for j in range(1,13):
    for t in V:
        x=fac(t)*dot(W0,phi(t))-1
        if j<=11:
            ck(x,z);n+=1
        elif 0 not in x:count+=1
    if j<=11:V=sorted({t for w in V for t in attach(w)})
assert n==3047 and len(V)==4766 and count
t=()
for _ in range(11):t=(t,)
chain=fac(t)*dot(W0,phi(t))-1
assert -F("3.282")<chain<-F("3.281")
print("actual literal census 3047 through eleven; separated size-12 residuals",count)
print("true size-12 unary-chain normalized defect in (-3.282,-3.281)")
# Independent genuine early adjoint deficit with the unique final taps,
# straight from the original raw weighted chronology.
cols=[(4,6),(5,),(7,),(8,),(9,),(11,),(13,),(12,),(10,)]
h=Hb[0]
act=[sum(w[j]*eh(h,PC[j])*sum(R[j][i]for i in c)for j in range(4,14))for c in cols]
tar=[wt[j]*(dot(h,Qh(xx[j]))-Sigma[j]/Sigma[L0x]*dot(h,Qh(xx[L0x])))for j in range(9)]
dd=[v-u for v,u in zip(act,tar)]
for j in (5,6,7):ck(dd[j],z)
assert all(0 not in dd[j]for j in (1,2,8))
m5=sum(q*y**5 for q,y in zip(dd,Y[:9]))
assert 0 not in m5
print("true early columns s,u,v have a nonzero high deficit; final slots pay")
print("degree-five polynomial read is strictly nonzero:",m5.str(15,radius=False))
