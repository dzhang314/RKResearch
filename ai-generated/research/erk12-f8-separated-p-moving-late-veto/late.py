"""Exact fixed algebraic mesh, actual late-pair H contact for variable theta."""
import os,sys
from pathlib import Path
from hashlib import sha256
from fractions import Fraction
from itertools import permutations
from functools import reduce
from flint import arb,arb_mat
import sympy as S
base=Path(os.environ.get("RK_MOVING_FIFTH_PACKET",str(Path(__file__).resolve().parent.parent/"erk12-f8-separated-p-moving-fifth-root")))
assert sha256((base/"verify.py").read_bytes()).hexdigest()=="699b3aba33345167d2b17d2cc35a1ba0e3b8155ed2beedce6223bafd4f2e1c06"
assert sha256((base/"kernel.py").read_bytes().rstrip()+b"\n").hexdigest()=="be1f7df95f6780fd23d1df48ac97ede5e14cb8938b91883767c9b51dde7f7988"
sys.path.insert(0,str(base))
from verify import aQ, rq, labels, nu, pm, ev, prod, Is, Q4

def narrow(l,h):
    l,h=Fraction(l),Fraction(h)
    q=ev(Q4,aQ(l));s=1 if q>0 else -1
    for i in range(80):
        m=(l+h)/2;y=ev(Q4,aQ(m))
        if 0 in y:break
        if (1 if y>0 else -1)==s:l=m
        else:h=m
    assert h-l<Fraction(1,10**42)
    return arb(rq((l+h)/2),rq((h-l)/2))
roots=[narrow(a,b)for a,b in Is]
p,t,s,v,u=labels
assert 0 not in t-p and 0 not in s-t and 0 not in s-p
zS=aQ(27,11); sn=s/p; tn=t/p
L1=lambda y:3*(sn*sn-zS)*y*y-2*(sn-zS)*y**3
L4=lambda y:y**5/5-(sn*sn+sn+1)*y**3/3+(sn*sn+sn)*y*y/2
def cross(v,w):return [v[1]*w[2]-v[2]*w[1],v[2]*w[0]-v[0]*w[2],v[0]*w[1]-v[1]*w[0]]
F=cross([L1(j)for j in (arb(1),tn,sn)],[L4(j)for j in (arb(1),tn,sn)])
nrm=sum(x*y for x,y in zip(F,(arb(1),nu,zS)))
assert 0 not in nrm
F=[x/nrm for x in F]
D=sn*(sn-1); g0=(1-sn)/sn**2
m=-(sn-1)*(4*sn*sn-3)/(4*(sn+3));gam=3*(sn+1)/(sn+3)
Ev=lambda y:y**2/2+gam*(y**3/3-y**2/2)-y**4/4
al=(nu*m-Ev(tn))/(D*(sn+1-gam))
L=[-arb(1)/6-g0*D,tn**3/3-tn*tn/2-al*D,sn**3/3-sn*sn/2]
DN=arb_mat([[arb(1),nu,zS],[arb(1),tn*nu,sn*zS],L]).det()
assert 0 not in DN
Y=[p,t,s,v,u,*roots[:3]]
g=[];lam=[];Qd=[]
for i,y in enumerate(Y):
    other=[arb(0),arb(1)]+[x for j,x in enumerate(Y)if j!=i]
    P=reduce(pm,([-x,arb(1)]for x in other),[arb(1)])
    g.append(sum(x/(j+1)for j,x in enumerate(P)))
    lam.append(g[-1]/prod(y-z for z in other))
    Qd.append(prod(y-z for j,z in enumerate(Y)if i!=j))
assert all(0 not in x for x in (*g,*lam,*Qd,*Y))
R=[1/x for x in g]

def solve(A,b):
    R=[list(row)+[x]for row,x in zip(A,b)]
    for j in range(len(A)):
        i=next(i for i in range(j,len(A))if 0 not in R[i][j])
        R[j],R[i]=R[i],R[j]
        a=R[j][j];R[j]=[x/a for x in R[j]]
        for i in range(len(A)):
            if i!=j:
                a=R[i][j];R[i]=[x-a*y for x,y in zip(R[i],R[j])]
    return [r[-1]for r in R]
W2=solve([[sum(y**(i+j)*a/(y*d)for y,a,d in zip(Y,R,Qd))for j in range(3)]for i in range(3)],
        [sum(F[j]*R[j]*Y[j]**i for j in range(3))for i in range(3)])
shape=[(y-1)*R[i]*ev(W2,y)for i,y in enumerate(Y)]
assert all(0 not in shape[i]for i in range(5,8))
print("actual non-dark adjoint profile dual, stable N and final three nonzero normalization guards")

X=[1-y for y in Y]
gs=lambda x:132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
QH=lambda x:[x**(j+3)/(j+3)-x**(j+2)/(j+2)+x*gs(x)/((j+2)*(j+3))for j in range(4)]
b=S.symbols("b")
aa=(24-45*b+20*b*b)/(30*(1-b)**2)
vv=2*aa/b
om=vv**3*(3*vv*vv-15*vv+20)/16
poly=[S.cancel(aa*(aa-1)*aa**j-om*b*(b-1)*b**j)for j in range(4)]
nde=[S.fraction(u)for u in poly]
den=S.lcm_list([d for _,d in nde])
nums=[S.cancel(l*den)for l in poly]
gcd=S.gcd_list(nums)
assert S.cancel(gcd-(10*b*b-15*b+6)*(20*b*b-45*b+24)*(30*b**3-80*b*b+75*b-24))==0
assert S.cancel(gcd-(30*(1-b)**2)**3*aa*(aa-1)*(aa-b))==0
assert S.gcd(S.Poly(den,b),S.Poly(gcd,b)).degree()==0
assert all(f.degree()==1 and (f.eval(0)==0 or f.eval(1)==0) for f,_ in S.factor_list(S.Poly(den,b))[1])
print("exact guard saturation: only forbidden a=0,1,b common factors")
C=[S.Poly(S.cancel(n/gcd),b)for n in nums]
assert [c.degree()for c in C]==[7,7,8,9]
cc=[[aQ(str(c.nth(j)))for j in range(1+max(p.degree()for p in C))]for c in C]
def syl(f,g):
    d=len(f)-1;e=len(g)-1
    def row(P,i):return [arb(0)]*i+list(reversed(P))+[arb(0)]*(d+e-len(P)-i)
    return arb_mat([row(f,i)for i in range(e)]+[row(g,i)for i in range(d)])
signs=[]
for J,L in permutations(range(5,8),2):
    V=[a-shape[J]/shape[L]*b for a,b in zip(QH(X[J]),QH(X[L]))]
    R0=[V[i+1]-X[L]*V[i]for i in range(3)]
    k=max(range(3),key=lambda i: float(abs(R0[i].mid())))
    assert 0 not in R0[k]
    f=[]
    for i in range(3):
        if i!=k:
            pol=[R0[k]*(v-X[L]*u)-R0[i]*(x-X[L]*y)for y,x,u,v in zip(cc[k],cc[k+1],cc[i],cc[i+1])]
            while pol and pol[-1].is_zero():pol.pop()
            assert len(pol)>2 and 0 not in pol[-1]
            f.append(pol)
    d=syl(*f).det()
    assert 0 not in d
    sg = 1 if d>0 else -1
    assert [len(a)-1 for a in f]==[8,9]
    print((J,L),"exact Sylvester sign",sg)
    signs.append(sg)
assert signs==[-1,-1,1,-1,-1,1]
