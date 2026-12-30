"""Exact paired benchmark for Appendix A.1 of arXiv:2310.02817."""
from fractions import Fraction as F
import math

def dot(a,b): return sum(x*y for x,y in zip(a,b))
def mv(A,x): return [dot(row,x) for row in A]
def powers(A,x):
    for _ in range(len(x)):
        yield x
        x=mv(A,x)

rows=[[],[1],[F(461,3920),F(99,3920)],[F(314,605),F(126,605)],
      [F(13193,197316),F(39332,443961),F(86632,190269),-F(294151,5327532)],
      [F(884721,773750),F(52291,696375),-F(155381744,135793125),
       -F(53297233,355151250),F(74881422,85499375)]]
A=[list(map(F,row))+[F(0)]*(6-len(row)) for row in rows]
b=list(map(F,[F(113,2880),F(7,1296),F(91238,363285),-F(1478741,1321920),
              F(147987,194480),F(77375,72864)]))
c=mv(A,[F(1)]*6)
assert c==[0,1,F(1,7),F(8,11),F(5,9),F(4,5)]
one=[F(1)]*6
Ac=mv(A,c)
C2=[x*x for x in c]
assert [sum(b),dot(b,c),dot(b,C2),dot(b,Ac),dot(b,[x**3 for x in c]),
        dot(b,[x*y for x,y in zip(c,Ac)]),dot(b,mv(A,C2)),dot(b,mv(A,Ac))]==[
            F(1),F(1,2),F(1,3),F(1,6),F(1,4),F(1,8),F(1,12),F(1,24)]
q=[x-y/2 for x,y in zip(Ac,C2)]
q2=[x-y**3/3 for x,y in zip(mv(A,C2),c)]
for v in (q,q2):
    assert all(dot(b,w)==0 for w in powers(A,v))
R=[F(1)]+[dot(b,v) for v in powers(A,one)]
assert R==[F(1,math.factorial(k)) for k in range(5)]+[F(0)]*2

def L(k):
    coeff=[F(0)]*11
    for j,v in enumerate(powers(A,q)):
        for i,w in enumerate(powers(A,[x**k*y for x,y in zip(c,v)])):
            coeff[i+j]+=dot(b,w)
    while coeff[-1]==0: coeff.pop()
    return coeff
def evalpoly(poly,x): return sum(a*x**k for k,a in enumerate(poly))
L1,L2=L(1),L(2)
assert L1==[0,F(1,40),-F(31,4320),F(1,320)]
rho=evalpoly(R,F(-1))
assert rho==F(3,8) and evalpoly(L1,F(-1))==-F(61,1728)
limit1=-F(1,2)*evalpoly(L1,F(-1))/(1-rho)
limit2=-evalpoly(L1,F(-1))/(1-rho)**2+F(1,2)*evalpoly(L2,F(-1))/(1-rho)
assert limit1==F(61,2160) and limit2==F(62167,1069200)
midlimit=-F(1,2)*evalpoly(L1,-F(7,8))/(1-evalpoly(R,-F(7,8)))
print("L1",L1,"L2",L2,"limits",limit1,limit2,"flat midpoint",midlimit)

def transfer(A,b,q,D,e,h):
    E=[]
    for i,row in enumerate(A):
        E.append(e+h*h*q[i]+sum(row[j]*D[j]*E[j] for j in range(i)))
    return e+sum(b[i]*D[i]*E[i] for i in range(len(b)))

def direct(A,b,c,D,y,t,h):
    # h times the slope, including the exact forcing t_i.
    K=[]
    for i,row in enumerate(A):
        ti=t+h*c[i]
        Y=y+sum(row[j]*K[j] for j in range(i))
        K.append(h*ti+D[i]*(Y-ti*ti/2))
    return y+dot(b,K)

def run(N,profile,exact=True,check=False,until=None):
    T=F if exact else float
    h=T(1)/N
    a=[list(map(T,row)) for row in A]; bb=list(map(T,b))
    cc=list(map(T,c)); qq=list(map(T,q))
    e=T(0); y=T(0); maxgain=T(0)
    for n in range(N if until is None else until):
        t=n*h
        D=[profile(t+h*x) for x in cc]
        G=transfer(a,bb,[T(0)]*6,D,T(1),h)
        maxgain=max(maxgain,abs(G))
        e=transfer(a,bb,qq,D,e,h)
        if check:
            y=direct(a,bb,cc,D,y,t,h)
            assert y-(t+h)**2/2==e
    return e,maxgain

def constant(t): return -1+0*t
def affine(t): return -(1+t)/2
def flat(t): return -1+(1-t)**2/2

for N in (2,4,8,16):
    for f,p in ((constant,3),(affine,3),(flat,4)):
        e,G=run(N,f,check=True)
        assert G<1
        if f==constant: assert e==0
        print("exact",f.__name__,N,float(e*N**p),float(G))
for N in (128,512,2048,8192):
    for f,p in ((affine,3),(flat,4)):
        e,G=run(N,f,exact=False)
        print("float",f.__name__,N,e*N**p,G)
        assert G<1
        if N==8192:
            assert abs(e*N**p-float(limit1 if f==affine else limit2))<5e-4

interior,_=run(8192,flat,exact=False,until=4096)
print("flat midpoint",interior*8192**3,float(midlimit))
assert abs(interior*8192**3-float(midlimit))<5e-4
