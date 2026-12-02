"""Outward exact contraction for the four selected original compatibility gates."""
from fractions import Fraction
from flint import arb,ctx,fmpq,fmpq_mat
from kernel import contacts, penultimate, resultant, det, ev
from functools import lru_cache
from itertools import combinations
from math import prod
from hashlib import sha256
from pathlib import Path
import os
import runpy
ctx.prec=780
z=arb(0); u=arb(1)
N=3
def Q(a,d=1):
    q=Fraction(a)/d
    return arb(fmpq(q.numerator,q.denominator))
class AD:
    def __init__(self,a,D=None):
        self.value=a if isinstance(a,arb)else Q(a)
        self.d=tuple(D)if D is not None else (z,)*N
    @staticmethod
    def promote(x):return x if isinstance(x,AD)else AD(x)
    def __add__(self,y):
        y=self.promote(y);return AD(self.value+y.value,(u+v for u,v in zip(self.d,y.d)))
    __radd__=__add__
    def __neg__(self):return AD(-self.value,(-x for x in self.d))
    def __sub__(self,y):return self+-self.promote(y)
    def __rsub__(self,y):return self.promote(y)+-self
    def __mul__(self,y):
        y=self.promote(y);return AD(self.value*y.value,(a*y.value+self.value*b for a,b in zip(self.d,y.d)))
    __rmul__=__mul__
    def __truediv__(self,y):
        y=self.promote(y);guard(y)
        b=self.value/y.value
        return AD(b,((a-b*v)/y.value for a,v in zip(self.d,y.d)))
    def __rtruediv__(self,y):return self.promote(y)/self
    def __pow__(self,n):
        assert n>=0
        return AD(1)if n==0 else AD(self.value**n,(x*n*self.value**(n-1)for x in self.d))
def val(x):return x.value if isinstance(x,AD)else x
def guard(x):assert 0 not in val(x),val(x)
def eq(x,cut='1e-75'):
    x=val(x);assert 0 in x and abs(x)<Q(cut),x
def D(a,d=1):return AD(Q(a,d))

def dot(v,w,z):return sum((a*b for a,b in zip(v,w)),z)
boxes=[['0.534646012112815843354949590343558657685828921644092111445548464689535006307296531804773729408855657888401870991395417476312525615453737', '0.11796806054500249210343178858281299423476351113906805667884574365652905037538741759339949719802183926785543846595629135232113539166376', '0.304797182664700560711457741101865718608270483665659228032384031893780577829345926803566549826265295107912876891055170898037346899892877'], ['0.326922204455362039793756680913852852194794606188465964136407995296397089498821274358136624844997606825841164331876688767012692782387821', '0.065233989139100422962113331054229212724180484568488323849501557965728959097137613690620717090994898158806897282859575396955790749157512', '0.19871065546548996922331417013117150360451524566720368423773208710226124895832145501752161191431180204664388224162457546875136282590742'], ['-0.430267474218250476222187223149485834485917440260537745702144520624975644803008581244602320803518455539629760470188211668594098709313727', '-0.0611509376195387372727855253857811946479539822719848928796834323677846857765554211685387430424793628025800904735705292689587193257825805', '-0.284396920874472357365855638905237242468619465775134322900799753263930582285313309986910026708663245182315232381028481034824570602437751']]
radius=Q('1e-103')

def contract(c):
    center=list(map(Q,c));I=[[u if j==i else z for j in range(N)]for i in range(N)]
    def run(V):return contacts([AD(x,k)for x,k in zip(V,I)],D,guard)
    f0,_=run(center);F,K=run([arb(x,radius)for x in center])
    J=fmpq_mat([[x.mid().fmpq()for x in q.d]for q in f0]);R=J.inv()
    RR=[[arb(R[i,j])for j in range(N)]for i in range(N)]
    err=max(abs(dot(v,[f.value for f in f0],z)) for v in RR)
    rates=[sum((abs(I[i][j]-dot(v,[f.d[j]for f in F],z))
                for j in range(N)),z)for i,v in enumerate(RR)]
    assert err<Q('1e-126') and err<radius/4
    assert all(x<Q('1e-88')for x in rates)
    assert all(0 in f.value for f in F)
    conv=lambda v:[conv(x)for x in v]if isinstance(v,list)else val(v)
    return {k:conv(v)for k,v in K.items()}

def solve(A,b):
    A=[list(row)+[v]for row,v in zip(A,b)];n=len(A)
    for i in range(n):
        j=max(range(i,n),key=lambda k:float(abs(A[k][i])))
        A[i],A[j]=A[j],A[i]
        p=A[i][i];guard(p)
        A[i]=[x/p for x in A[i]]
        for j in range(i+1,n):
            a=A[j][i]
            A[j]=[x-a*y for x,y in zip(A[j],A[i])]
    x=[]
    for i in range(n-1,-1,-1):x=[A[i][-1]-dot(x,A[i][i+1:-1],z)]+x
    return x

def fw(K):
    # All orientation guards and original physical F8 ingress are earned.
    root=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
    src=root/'erk-dense-five-four-dirty-contact'/'build.py'
    assert sha256(src.read_bytes()).hexdigest()=='1abf52ccc0333d39e9a5491a28157c33a05fa694931cc048e1482a47677462e1'
    xy=runpy.run_path(str(src))['xy']
    a=Q(1,4);th=u/K['x'];y=th*K['y']
    b=y*(2*a-1)/(2*((y+1)*a-y))
    for v in (a,b,a-b,a-1,b-1,2*a-1,2*b-1,6*a*b-4*a-4*b+3,
              2*a*b-2*a-2*b+1,th,th-1,th-y,th-u/2):guard(v)
    v=xy(a,th,None,b_fixed=b,prefix=True)
    eq(v['y']-y)
    L,c,d=v['L'],v['c'],v['d']
    for x in (a,b,u,y,z):guard(ev(v['Q'],x,Q))
    assert all(abs(x)>Q('1e-5')for x in (d[1],d[2],d[3],d[5]))
    p=v['nd']([z,u,y,u/2])
    I=v['I'](p,th);guard(I)
    eta=(2*a-1)/a
    mu=-u/(5*a*(2*b-1))-eta
    J=-I/(eta+mu)
    A=[[x**k for x in c]for k in range(4)]+[[x**k*a for x,a in zip(c,d)]for k in range(3)]
    b0=[th**(j+1)/(j+1)for j in range(4)]+[z,z,J]
    row=solve(A,b0)
    for x,u0 in zip(A,b0):eq(dot(row,x,z)-u0)
    eq(dot(row,[a**4 for a in c],z)-th**5/5-mu*J)
    L=L+[row]; c=c+[th]; d=d+[z]
    B=[[x**j for j in range(5)]+[a*x**j for j in range(3)]for x,a in zip(c,d)]
    cols=[solve(B,[u if j==i else z for j in range(8)])for i in range(8)]
    D0=[[v*th**j for v in r]for j,r in enumerate(list(zip(*cols))[:5])]
    L=[[x/th for x in row]for row in L]
    @lru_cache(None)
    def size(t):return 1+sum(map(size,t))
    @lru_cache(None)
    def density(t):return size(t)*prod(map(density,t))
    @lru_cache(None)
    def phi(t):
        w=[u]*8
        for v in t:w=[x*dot(r,phi(v),z)for x,r in zip(w,L)]
        return w
    @lru_cache(None)
    def graft(t):
        return frozenset([tuple(sorted(t+((),)))]+[
             tuple(sorted(t[:i]+(q,)+t[i+1:]))for i,s in enumerate(t)for q in graft(s)])
    T={()};count=0
    for n in range(1,7):
        for t in T:
            rt=[-dot(r,phi(t),z) for r in D0]+([z]if n==6 else [])
            rt[n-1]+=Q(n,density(t))
            if n<=5:
                for x in rt:eq(x)
                count+=1
            else:
                q=ev(rt,K['x'],Q)
                eq(ev(rt,K['y'],Q)-K['am'][1]*q)
                eq(ev(rt,u,Q)-K['am'][2]*q)
        if n<6:T={q for t in T for q in graft(t)}
    assert count==17 and len(T)==20

if __name__=='__main__':
    import sys
    mode=sys.argv[1:] or ['--root']
    assert mode in (['--root'],['--penultimate'])
    for i,site in enumerate(boxes):
        K=contract(site)
        if mode==['--root']:
            fw(K)
            print("exact isolated root",i+1,"with guarded real F8 and 17+20 original profiles")
        else:
            P,Qp=penultimate(K,Q,guard,eq)
            assert len(P)==len(Qp)==5
            R=resultant(P,Qp,Q,guard)
            guard(R)
            print("true penultimate quotient resultant",i+1,R.str(17))
    if mode==['--root']:
        print("Three separate rational contractions, radius 1e-103, correction <1e-126, norm <1e-88")
