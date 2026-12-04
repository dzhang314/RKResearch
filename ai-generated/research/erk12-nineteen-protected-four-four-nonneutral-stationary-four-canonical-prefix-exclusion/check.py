from itertools import permutations,combinations
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'erk12-nineteen-protected-four-four-neutral-complementary-paired-p-sixteen-complete'))
from lobatto import K,J,monic,roots
from polynomial import P0,T,ONE,ZERO

class E:
    __slots__=('v',)
    def __init__(s,v=0):s.v=(v.v if isinstance(v,E) else P0(v).div(E.mod)[1])
    def __add__(a,b):return E(a.v+E(b).v)
    __radd__=__add__
    def __neg__(a):return E(-a.v)
    def __sub__(a,b):return a+(-E(b))
    def __rsub__(a,b):return E(b)-a
    def __mul__(a,b):return E(a.v*E(b).v)
    __rmul__=__mul__
    def __bool__(a):return bool(a.v)
    def __pow__(a,n):
       assert n>=0
       z=E(1)
       while n:
        if n%2:z=z*a
        n//=2
        if n:a=a*a
       return z
    def inv(a):
       aa,bb=E.mod,a.v;u,v=ZERO,ONE
       while bb:
        q,r=aa.div(bb);aa,bb,u,v=bb,r,v,u-q*v
       assert aa.degree()==0
       return E(u/aa.c[0])
    def __truediv__(a,b):return a*E(b).inv()
    def __rtruediv__(a,b):return E(b)*a.inv()
def xp(s):return [E(v) for v in s]
def add(f,g):
 return [(f[i] if i<len(f) else E(0))+(g[i] if i<len(g) else E(0)) for i in range(max(len(f),len(g)))]
def scal(f,x):return [z*x for z in f]
def mul(f,g):
 h=[E(0)]*(len(f)+len(g)-1)
 for i,u in enumerate(f):
  for j,v in enumerate(g):h[i+j]=h[i+j]+u*v
 return h
def val(f,x):
 r=E()
 for c in f[::-1]:r=r*x+c
 return r
def integ(f):return [E(0)]+[c/K(i+1) for i,c in enumerate(f)]
def det(a):
 if len(a)==1:return a[0][0]
 return sum(((-1)**j)*x*det([r[:j]+r[j+1:] for r in a[1:]]) for j,x in enumerate(a[0]))
def run(pp,e0,a0,mu):
 C=P0([c*2**i*(i+2) for i,c in enumerate(pp.c)])
 E.mod=C/C.c[-1]
 P2=P0([v*2**i for i,v in enumerate(pp.c)])
 assert E.mod.gcd(P2+4*pp)==ONE and E.mod.gcd(pp*P2)==ONE
 t=E(T); sig=2*t;a=E(a0); x=xp([0,1]);p=E(pp);pt=[E(c)/p for c in pp.c];R=val(pt,sig);Pa=val(pt,a)
 h0,h1,h2=E(-pp.c[0]),-pp.c[0]-pp.c[1]*t,t**3+p
 D4=mul(mul([-t,E(1)],[-sig,E(1)]),[h0*t*t,h1*t,h2])
 ds=[val(D4,b) for b in mu]
 def residual(F):
    w=[val(F,mu[i])/ds[i] for i in range(3)]
    h=xp([0,0,0])
    for i in range(3):
       j=(i+1)%3;k=(i+2)%3;u,v=mu[j],mu[k];z=mu[i]
       h=add(h,scal(xp([u*v,-u-v,1]),w[i]/((z-u)*(z-v))))
    return h
 D=mul(xp([0,0,1]),mul([-sig,E(1)],[-sig,E(1)]))
 F0=integ(D);F2=integ(F0)
 H0=residual(F0);H2=residual(F2)
 assert not H0[2] and E.mod.gcd(H0[1].v)==ONE
 first=H2[2]*H0[0]**2-H2[1]*H0[0]*H0[1]+H2[0]*H0[1]**2
 assert E.mod.gcd(first.v)==ONE
 Lz=(val(D4,a)*val(H0,a)-val(F0,a))/Pa
 tau=3*val(F0,sig)/4
 U0=-val(F0,a)/tau;U1=-Lz/tau
 M0=[];M1=[];Js=[];Ls=[];Hs=[];Ns=[];Qs=[];Bs=[];Es=[]
 for k in range(4):
    N=mul(D4,xp([int(k==0),int(k==1)]))
    q=[N[0]/pt[0],E(int(k==2)),E(int(k==3))]
    ph=add(N,scal(mul(pt,q),E(-1)))
    beta=-3*R*val(q,sig)/4
    F=integ(ph);H=residual(F);Y=val(F,a)
    Ns.append(val(N,a));Qs.append(val(q,a));Bs.append(beta);Es.append(val(F,e0))
    M0.append(val(N,a)-Pa*val(q,a)+beta*U0)
    M1.append(val(q,a)+beta*U1)
    Js.append(Y);Ls.append((val(D4,a)*val(H,a)-Y)/Pa);Hs.append(H)
 RRR=[Js,Ls,M0,M1];second=det(RRR);assert not second
 cof=None
 for sel in combinations(range(4),3):
   w=[(-1)**i*det([[RRR[l][j] for j in sel] for l in range(4) if l!=i]) for i in range(4)]
   if all(E.mod.gcd(y.v).degree()==0 for y in [w[0],w[2]]):cof=w;break
 assert cof
 rr,bb,cc,dd=cof;V1=dd/cc;U8=U0+V1*U1;lam=bb/rr
 assert all(E.mod.gcd(y.v).degree()==0 for y in [U8,lam,lam-Pa,lam-V1])
 wr=lam*(lam-Pa)/(V1-lam)**2
 V2=lam+wr*(V1-lam);U9=wr*U8
 assert E.mod.gcd((V2-V1).v).degree()==0
 M8=[n-(Pa-V1)*q+b*U8 for n,q,b in zip(Ns,Qs,Bs)]
 M9=[n-(Pa-V2)*q+b*U9 for n,q,b in zip(Ns,Qs,Bs)]
 def minors(row):
    return [det([[r[i] for i in sel] for r in (M8,M9,row)]) for sel in combinations(range(4),3)]
 gH=E.mod
 for g in minors(Es):gH=gH.gcd(g.v)
 IXmin=list(zip(*[minors([H[j] for H in Hs]) for j in range(3)]))
 def res(f,g):
    c,b,aa=f;d,e,f2=g
    return (aa*d-c*f2)**2-(aa*e-b*f2)*(b*d-c*e)
 obl=E.mod
 for sel in combinations(range(4),3):
    h=[det([[row[i] for i in sel] for row in (M0,M1,[H[j] for H in Hs])]) for j in range(3)]
    gate=res(H2,h)
    obl=obl.gcd(gate.v)
    if obl.degree()==0:break
 test10=E.mod
 for j,h in enumerate(IXmin):
  for g in IXmin[:j]:test10=test10.gcd(res(h,g).v)
 return obl.degree(),gH.degree(),test10.degree()
for ie,ia in permutations(range(5),2):
 e,a=roots[ie],roots[ia];mu=[z for z in roots if z!=e and z!=a];pp=P0(monic(mu))
 z=run(pp,e,a,mu);assert z==(0,0,0)
 print("e=%d a=%d: canonical 8 and 9 excluded; rank three fixes both a-raws; all honest/canonical 10 gates exclude." % (ie,ia))
