from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from itertools import permutations
from math import prod
from pathlib import Path
from runpy import run_path
from flint import arb_mat

p=Path(__file__).resolve().parents[1]/"dirk14-degree-eight-inactive-old-move"/"replay.py"
assert sha256(p.read_bytes()).hexdigest()=="c0cc228dd56befd80f7f9192f2afe3c985086318b9b9131da97f353952e67b20"
buf=StringIO()
with redirect_stdout(buf):old=run_path(str(p))
assert buf.getvalue()==p.with_name("expected.txt").read_text()
d=old["d"]
bb,Z,O,Q,RR,J5,jac6=[old[k]for k in ("bb","Z","O","Q","RR","J5","jac6")]
S,X=d["S"],d["x"]

class Jet:
    def __init__(self,v,d=None):
        self.v=v
        self.d=(Z,)*3 if d is None else tuple(d)
    @staticmethod
    def coerce(x):
        return x if isinstance(x,Jet)else Jet(bb(x)if isinstance(x,int)else x)
    def __add__(self,x):
        x=self.coerce(x)
        return Jet(self.v+x.v,[a+b for a,b in zip(self.d,x.d,strict=True)])
    __radd__=__add__
    def __neg__(self):
        return Jet(-self.v,[-a for a in self.d])
    def __sub__(self,x):return self+-self.coerce(x)
    def __rsub__(self,x):return self.coerce(x)+-self
    def __mul__(self,x):
        x=self.coerce(x)
        return Jet(self.v*x.v,[a*x.v+self.v*b for a,b in zip(self.d,x.d,strict=True)])
    __rmul__=__mul__
    def inv(self):
        assert 0 not in self.v
        i=O/self.v
        return Jet(i,[-i*i*x for x in self.d])
    def __truediv__(self,x):return self*self.coerce(x).inv()
    def __rtruediv__(self,x):return self.coerce(x)*self.inv()
    def __pow__(self,k):
        assert k>=0
        if not k:return Jet(O)
        return Jet(self.v**k,[k*self.v**(k-1)*a for a in self.d])

tr=lambda M:[list(v)for v in zip(*M,strict=True)]
C0=Jet(Z)
C1=Jet(O)
def dot(A,B):
    return sum((x*y for x,y in zip(A,B,strict=True)),start=C0)
def det(M):
    n=len(M)
    return sum(((-1)**sum(q[i]>q[j]for i in range(n)for j in range(i+1,n))*
           prod((M[i][q[i]]for i in range(n)),start=C1)
           for q in permutations(range(n))),start=C0)
def solve(M,b):
    a=det(M)
    return [det([[b[i]if k==j else x for k,x in enumerate(L)]
                 for i,L in enumerate(M)])/a for j in range(len(M))]
def ev(co,x):
    z=C0
    for a in reversed(co):z=z*x+a
    return z
def eval2(F,r,u):return sum((r**i*u**j*bb(c)for (i,j),c in F.terms()),start=C0)

def evaluated(a,abc):
    u,v,q=[Jet(x,[O if i==j else Z for j in range(3)])for i,x in enumerate(abc)]
    lam=Jet(O-a)
    s,z,xq=[C1-lam*t for t in (u,v,q)]
    K=lambda X:(X-C1)*ev(jac6,X)
    K5=lambda X:(X-C1)*ev(J5,X)
    s6,z6,q6=map(K,(s,z,xq))
    low=56*u**3-84*u*u+40*u-6
    r=(49*u**4-70*u**3+31*u*u-4*u)/low
    rlead=eval2(d["Rlead"],r,u)
    alpha=-eval2(d["Rcnst"],r,u)/rlead
    def FF(co):
        return alpha*ev(co,r)-sum((Jet(co[j])*sum((r**k/(j-k)for k in range(j)),start=C0)
                          for j in range(1,len(co))),start=C0)
    F=[FF(A)for A in d["C"]]
    E=lambda t:[ev(A,t)for A in d["C"]]
    J=lambda t:[ev(A,t)for A in d["I"]]
    U,V,Qv=E(u),E(v),E(q)
    G0=tr([F[:2],U[:2]])
    ut=solve(G0,J(u)[:2])
    R1=[ut[0]*f+ut[1]*x-j for f,x,j in zip(F,U,J(u),strict=True)]
    M2=tr([F,U,V,[-t for t in R1]])
    vt=solve(M2,J(v))
    M3=tr([F,U,V,Qv])
    kt=q6/s6
    qt=solve(M3,[j+kt*f for j,f in zip(J(q),R1,strict=True)])
    f0=[FF([Z]*j+[O])for j in range(4)]
    f7=FF([Z]*7+[O])
    G4=[[Jet(bb(c))for c in (int(j==0),1,Q(1,j+1),Q(1,j+2))]for j in range(4)]
    def reads(t,prev,tp):
        stages=prev+[t]
        rhs=[t**(j+1)/(j+1)-tp[0]*f0[j]-dot(tp[1:],[x**j for x in stages])for j in range(4)]
        gc=solve(G4,rhs)
        rho_ideal=dot(gc,[Z,O,bb(Q(1,8)),bb(Q(1,9))])+tp[0]*f7+dot(tp[1:],[x**7 for x in stages])-t**8/8
        marked=dot(tp[1:],[(K(C1-lam*x))for x in stages])
        return [gc[2],rho_ideal,gc[3],tp[0],marked]
    ru,rv,rq=reads(u,[],ut),reads(v,[u],vt[:3]),reads(q,[u,v],qt)
    aa=Jet(a)
    R=tr([[K5(t),K(t),t*K(t)]for t in (aa,s,z)])
    la=solve(R,[K5(xq),q6,xq*q6])
    diff=[dot(la,g)-h for g,h in zip(tr([[C1,C0,C0,C0,C0],ru,rv]),rq,strict=True)]
    Eqs=(vt[-1]-z6/s6,diff[0],diff[1])
    guard=[low,rlead,det(G0),det(M2),det(M3),s6,z6,q6,det(R)]
    return dict(locals())

def mm_multiply(M,v):
    return [sum((a*b for a,b in zip(L,v,strict=True)),start=Z)for L in M]
def vals(D):return [r.v for r in D["Eqs"]]
def deriv(D):return [r.d for r in D["Eqs"]]
def cert(seed,scale):
    a=RR[2]
    c=[bb(t).mid()for t in seed]
    for _ in range(8):
        X0=evaluated(a,c)
        A=arb_mat(deriv(X0)).inv().tolist()
        c=[(q-y).mid()for q,y in zip(c,mm_multiply(A,vals(X0)),strict=True)]
    X0=evaluated(a,c)
    A=[[e.mid()for e in L]for L in arb_mat(deriv(X0)).inv().tolist()]
    rad=bb("1e-45")
    from flint import arb
    wide=[q+arb(0,rad.upper())for q in c]
    D=evaluated(a,wide)
    contract=[]
    for i,L in enumerate(A):
        s=Z
        for j,g in enumerate(tr(deriv(D))):
            z=bb(int(i==j))-sum((t*x for t,x in zip(L,g,strict=True)),start=Z)
            s+=abs(z).upper()
        contract.append(s)
    assert max(contract)<bb(".25")
    assert max(abs(t).upper()for t in mm_multiply(A,vals(X0)))<rad/2
    for R in D["guard"]:assert 0 not in R.v
    small=[Z,D["z"].v,D["xq"].v,a,D["s"].v,O]
    assert all(abs(x-y).lower()>bb(".08")for i,x in enumerate(small)for y in small[i+1:])
    assert D["r"].v<0
    assert abs(D["kt"].v).lower()>bb(".2")
    assert abs(D["vt"][-1].v).lower()>bb(".6")
    assert abs(D["diff"][3].v).lower()>bb(".001")
    assert 0 in D["diff"][2].v
    kappa=-D["diff"][4]/D["diff"][3]
    L,H=scale
    assert bb(L)<kappa.v<bb(H)
    return dict(locals())


def mark_ledger(G):
    D=G["D"]
    u=D["u"]
    FF=D["FF"]
    p=lambda j:[Z]*j+[O]
    G4=[[Jet(bb(c))for c in (int(j==0),1,Q(1,j+1),Q(1,j+2))]for j in range(4)]
    diag=FF(d["I"][0])/D["F"][0]
    ZG=solve(G4,[FF([Z]*(j+1)+[bb(Q(1,j+1))])-diag*FF(p(j))for j in range(4)])
    eps,self0=D["ut"]
    ug=solve(G4,[u**(j+1)/(j+1)-eps*FF(p(j))-self0*u**j for j in range(4)])
    actual=ZG[3]/ug[3]*D["s6"]
    asked=G["kappa"]
    gate=actual*D["diff"][3]+D["diff"][4]
    return dict(locals())

GEOM=[cert((".52574733",".19283989","1.18277636"),(".000747",".000748")),
      cert((".51579918",".82009020",".36927512"),(".000524",".000526"))]
RANGES=[
    (("2.8366e-5","2.8368e-5"),("6.9218e-5","6.9219e-5")),
    (("1.8482e-5","1.8484e-5"),("-6.0403e-7","-6.0400e-7")),
]
for i,(G,(T,R)) in enumerate(zip(GEOM,RANGES,strict=True),1):
    M=mark_ledger(G)
    guard=M["ug"][3]
    assert abs(guard.v).lower()>bb(".1")
    for U,(L,H) in ((M["actual"],T),(M["gate"],R)):assert bb(L)<U.v<bb(H)
    undivided=M["ug"][3]*G["D"]["diff"][4]+M["ZG"][3]*G["D"]["s6"]*G["D"]["diff"][3]
    assert 0 not in undivided.v
    print(f"Branch {i}: guarded real three-equation root; fourth original A(rho6) gate strictly nonzero for every live held seed.")
