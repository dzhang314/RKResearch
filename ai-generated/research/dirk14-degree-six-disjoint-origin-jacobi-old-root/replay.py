"""Outward exact old-rank locus with a genuinely disjoint future origin."""
from fractions import Fraction
from flint import arb,fmpq,ctx
from pathlib import Path
import json
import sys
from runpy import run_path
old=Path(__file__).resolve().parent.parent/"dirk14-moving-old-jacobi-ten"
sys.path.insert(0,str(old))
from poly import ev,add,sc,hull,inter
ctx.prec=768
def Q(x):
    q=Fraction(x)
    return arb(fmpq(q.numerator,q.denominator))
O,I=Q(0),Q(1)
scale=Q('103/100')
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
    XX=[D(I-scale),D(I),1-D(scale)*r,1-D(scale)*x]
    B4=hull(XX);db=drv(B4)
    H=[D(O)]
    for i,t in enumerate(XX):
        w=ev(J6,t)/ev(db,t)**2
        H=add(H,sc(hull(XX[:i]+XX[i+1:]),w))
    return [ev(N,x),ev(H,Y),ev(J6,Y)-ev(B4,Y)*ev(drv(H),Y)]
mid=list(map(Q,(
    "0.170730845047935779470261198658609697883884381246696582928424091706732512045324996464235104764191759268638511461470560225103571",
    "0.36913265217395285301172342080917791183656774147239596837773100137526611764983887603605637154780855006183498638506579127362671",
    "0.43045477145345058528466929072145127752284999381663222134067042730327451237957690872728863173071485961848935342973818081833771")))
rad=Q("1e-65")
box=[(x-rad).union(x+rad)for x in mid]
C=[list(map(Q,s.split()))for s in (
    "-0.060782050818332163198599808805419295934045353521399014147109279372 -4.9517946097592578096429079913144777403003817813919016073055516756 11.64675621944708958799793841696874925473257503055211431855427803",
    "-0.011373841497983615927919885634740356735463438018365118160345698436 -11.559270135957638272666117299911810791314950856874492669494972042 27.187719192331133351377842984708316387940075329675407055791698902",
    "0.011305992542451806640608159400782503913473890472052579981712945847 -17.345629011500051115502271937654649256255792135183415249590313501 -216.89849779280801182190182895568277353470555725950682117781311252")]
F=equations(list(map(D,mid)))
Jb=[x.g for x in equations([D(t,[I if i==j else O for j in range(3)])for i,t in enumerate(box)])]
dot=lambda a,b:sum((x*y for x,y in zip(a,b)),O)
defect=[[arb(int(i==j))-dot(C[i],[w[j]for w in Jb])for j in range(3)]for i in range(3)]
assert all(sum((abs(x)for x in row),O)<Q("1e-55")for row in defect)
assert all(abs(dot(row,[v.v for v in F]))<Q("1e-115") for row in C)
print("Strict changed-scale 768-bit contraction: original ninth compatibility and both exact Jacobi rank equations.")

r,x,Y=box;y=(1-Y)/scale
sites=[I-scale,I,1-scale*r,1-scale*x,Y]
assert all(abs(t-u)>Q(".17") for i,t in enumerate(sites)for u in sites[:i])
assert all(abs(t)>Q(".029") for t in sites)
B5=hull(sites)
assert abs(ev(B5,O))>Q(".006")
assert Q(".17")<r<Q(".172") and Q(".368")<x<Q(".37")
assert Q(".43")<Y<Q(".431")
assert all(0 not in v for v in
     ((2*r-1),(3*r-2),(4*r-3),(4*r-1),(16*r-5),(170*r*r-165*r+36),
      (r+1),(3*r+5),(5*r*r-5*r+1),x,x-1,x-r))
data=json.loads((old/"old8.json").read_text())
for entry in data["c"]+[entry for row in data["A"] for entry in row]:
    assert 0 not in ev(list(map(Q,entry[1])),r)
pp=[O,I/4,I/2,3*I/4,I,-I,r]
hs=[O,I/384,-I/48,I/128,O,-(r+1)*(3*r+5)/(6*(3*r-2)*(16*r-5)),O]
assert all(0 not in t-u for i,t in enumerate(pp)for u in pp[:i])
p=inter(pp,[-h*(t-1)for t,h in zip(pp,hs)])
q=inter(pp,[-h*(t*t-1)for t,h in zip(pp,hs)])
assert 0 not in ev(p,x)*ev(q,y)-ev(q,x)*ev(p,y)
print("All physical old sites avoid the future origin, and the original scale/denominator and two-copy feature pivots are live.")


# Recheck the independent literal rational-function old bank and its
# normalized ninth compatibility, then the actual full/zero-constant
# old moment pivots on the newly solved box.
run_path(str(old/"generic.py"))
run_path(str(old/"compat.py"))
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"dirk14-degree-six-reversible-quadratic-old-root"))
from gate import solve, moment
H=[[moment(B5,k+j)for k in range(7)]for j in range(3)]
H += [[moment(B5,k+j+1)/(k+1)for k in range(7)]for j in range(2)]
live=lambda p:0 not in p
_,piv=solve([row[:5]for row in H],[O]*5,live)
det=I
for p in piv:det*=p
assert Q("1.8e-24")<abs(det)<Q("1.9e-24")
basis=[]
for s in (5,6):
    sol,piv=solve([row[1:5]for row in H[:4]],[-row[s]for row in H[:4]],live)
    p=[O]+sol+[I if j==s else O for j in (5,6)]
    assert all(0 in dot(row,p)for row in H)
    basis.append(p)
e2=sum((v*moment(B5,j+3)for j,v in enumerate(basis[0])),O)
assert Q("3.80e-9")<e2<Q("3.81e-9")
print("Exact ranks 5 on P6 and 4 on X P5, both kernel polynomials vanish at 0, with a live unpadded degree-thirteen e2 test.")

# The only possible common old kernel root is the intentionally released origin.
def rem_exact(a,b):
    a=list(a)
    while len(a)>=len(b):
        assert 0 not in b[-1]
        q=a[-1]/b[-1]; k=len(a)-len(b)
        for j in range(len(b)-1):a[k+j]-=q*b[j]
        a.pop()  # exact leading elimination
    return a
p,q=basis
a,b=q[1:],p[1:-1]
for k in (3,2,1,0):
    a,b=b,rem_exact(a,b)
    assert len(b)==k+1 and 0 not in b[-1]
delta_r=r**3*(320*r**6-768*r**5-20*r**4+1561*r**3-1687*r*r+693*r-98)/(
    2688*(5*r*r-5*r+1))
assert 0 not in delta_r
print("The old common factor is exactly X; the other leading-coordinate defect remains live at the actual moving r.")
