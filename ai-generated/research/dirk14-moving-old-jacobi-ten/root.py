"""Outward 3D old Jacobi-locus certificate; no numerical solver is used."""
from fractions import Fraction
from flint import arb,fmpq,ctx
from pathlib import Path
import json
from poly import ev,add,sc,hull,inter
ctx.prec=768
def Q(x):
    q=Fraction(x)
    return arb(fmpq(q.numerator,q.denominator))
O,I=Q(0),Q(1)
def vv(x):
    return x if isinstance(x,arb) else Q(x)
class D:
    def __init__(self,v,g=None):
        self.v=vv(v)
        self.g=(O,O,O) if g is None else tuple(g)
    @staticmethod
    def lift(w):return w if isinstance(w,D) else D(w)
    def __add__(a,b):
        b=D.lift(b);return D(a.v+b.v,[x+y for x,y in zip(a.g,b.g)])
    __radd__=__add__
    def __neg__(a):return D(-a.v,[-x for x in a.g])
    def __sub__(a,b):return a+-D.lift(b)
    def __rsub__(a,b):return D.lift(b)+-a
    def __mul__(a,b):
        b=D.lift(b);return D(a.v*b.v,[x*b.v+a.v*y for x,y in zip(a.g,b.g)])
    __rmul__=__mul__
    def __truediv__(a,b):
        b=D.lift(b);assert 0 not in b.v
        t=a.v/b.v;return D(t,[(x-t*y)/b.v for x,y in zip(a.g,b.g)])
    def __rtruediv__(a,b):return D.lift(b)/a
    def __pow__(a,n):
        assert n>=0
        if n==0:return D(I)
        t=a.v**n
        return D(t,[n*(a.v**(n-1))*v for v in a.g])
def drv(a):return [j*c for j,c in enumerate(a)if j]
J6=list(map(Q,("4/429","-24/143","150/143","-40/13","60/13","-24/7","1")))
def equations(v):
    r,x,Y=v
    N=[14*r*(64*r**3-127*r**2+78*r-14),
       -7*(64*r**4-345*r**3+245*r*r+r-14),
       -42*(96*r**4-14*r**3-34*r*r-15*r+7),
       7*(832*r**4+228*r**3-577*r*r-117*r+69),
       -2*(1120*r**4+2848*r**3-2092*r*r-871*r+336),
       576*(r+1)*(5*r*r-5*r+1),-192*(5*r*r-5*r+1)]
    XX=[D(O),D(I),1-r,1-x]
    B4=hull(XX);db=drv(B4)
    H=[D(O)]
    for i,t in enumerate(XX):
        w=ev(J6,t)/ev(db,t)**2
        H=add(H,sc(hull(XX[:i]+XX[i+1:]),w))
    return [ev(N,x),ev(H,Y),ev(J6,Y)-ev(B4,Y)*ev(drv(H),Y)]
mid=list(map(Q,(
    "0.1781189662709864712469328185422863188742159797361406212751525236877739444598110386321818833029189137873851169608484",
    "0.3864715368417108167237032219798713241581448525173740291478201535379428734208328932494663700026142415720393672725921",
    "0.4213793897104650593478679572834231394941426119796121484841040885803666026377056596406358261963466483926686434022452")))
rad=Q("1e-85")
box=[(x-rad).union(x+rad)for x in mid]
C=[list(map(Q,s.split()))for s in (
    "-0.0675634214155205748317196933777137208012105501 -5.34035529158520837239447401430209821347944996 17.9400642204700892521226668519336990109897323",
    "-0.00773284745459396230472298885482473099859965708 -12.6038422094230933116767072328510000368220869 42.3405796648041506137224916446564430320644954",
    "0.0110502039082246148359661940837683441778249076 -19.604141700995779695487953127456585406070521 -248.386645472744476813619946115309830466293742")]
F=equations(list(map(D,mid)))
Jb=[x.g for x in equations([D(t,[I if i==j else O for j in range(3)])for i,t in enumerate(box)])]
dot=lambda a,b:sum((x*y for x,y in zip(a,b)),O)
defect=[[arb(int(i==j))-dot(C[i],[w[j]for w in Jb])for j in range(3)]for i in range(3)]
assert all(sum((abs(x)for x in row),O)<Q("1/4")for row in defect)
assert all(abs(dot(row,[v.v for v in F]))<rad/4 for row in C)
print("strict 3D contraction: real old ninth compatibility and both old Jacobi equations")

r,x,Y=box;y=1-Y
sites=[O,I,1-r,1-x,Y]
assert all(0 not in t-u for i,t in enumerate(sites)for u in sites[:i])
assert arb(".17")<r<arb(".19") and arb(".38")<x<arb(".39")
assert arb(".42")<Y<arb(".43")
assert all(0 not in v for v in
     ((2*r-1),(3*r-2),(4*r-3),(4*r-1),(16*r-5),(170*r*r-165*r+36),
      (r+1),(3*r+5),(5*r*r-5*r+1),x,x-1,x-r))
data=json.loads(Path(__file__).with_name("old8.json").read_text())
for entry in data["c"]+[entry for row in data["A"] for entry in row]:
    assert 0 not in ev(list(map(Q,entry[1])),r)
pp=[O,I/4,I/2,3*I/4,I,-I,r]
hs=[O,I/384,-I/48,I/128,O,-(r+1)*(3*r+5)/(6*(3*r-2)*(16*r-5)),O]
assert all(0 not in t-u for i,t in enumerate(pp)for u in pp[:i])
p=inter(pp,[-h*(t-1)for t,h in zip(pp,hs)])
q=inter(pp,[-h*(t*t-1)for t,h in zip(pp,hs)])
assert 0 not in ev(p,x)*ev(q,y)-ev(q,x)*ev(p,y)
print("all real old denominators, exact two-copy feature pivot and grade-seven rank live")
# Nonzero 4x4 lower minor in the actual 5x6 old moment map.
from itertools import combinations
B5=hull(sites)
def mom(p,n):return sum((t/(i+n+1)for i,t in enumerate(p)),O)
H=[[mom(B5,k+j)for k in range(1,6)]for j in range(3)]
H += [[mom(B5,k+j+1)/(k+1)for k in range(1,6)]for j in range(2)]
def live_det(A):
    A=[row[:]for row in A]
    for k in range(len(A)):
        ij=next((i for i in range(k,len(A))if 0 not in A[i][k]),None)
        if ij is None:return False
        A[k],A[ij]=A[ij],A[k]
        for i in range(k+1,len(A)):
            mu=A[i][k]/A[k][k]
            for j in range(k+1,len(A)):A[i][j]-=mu*A[k][j]
    return True
assert any(live_det([[H[i][j]for j in J]for i in K])
           for K in combinations(range(5),4)for J in combinations(range(5),4))
print("old five-functional high map has exact rank four, not just a rank-drop candidate")
