"""Outward exact real isolated first-shared-t certificate."""
from fractions import Fraction
from functools import reduce
from math import prod
from flint import arb,fmpq,ctx
from kernel import run3
ctx.prec=515
def rq(x,d=1):
    a=Fraction(x)/Fraction(d)
    return fmpq(a.numerator,a.denominator)
def aQ(x,d=1):return arb(rq(x,d))
class D:
    def __init__(self,x,d=None):
        self.x=x if isinstance(x,arb) else aQ(x)
        self.d=d if d is not None else (arb(0),arb(0),arb(0))
    @staticmethod
    def co(y):return y if isinstance(y,D) else D(y)
    def __add__(self,y):
        y=self.co(y)
        return D(self.x+y.x,tuple(a+b for a,b in zip(self.d,y.d)))
    __radd__=__add__
    def __neg__(self):return D(-self.x,tuple(-a for a in self.d))
    def __sub__(self,y):return self+-self.co(y)
    def __rsub__(self,y):return self.co(y)+-self
    def __mul__(self,y):
        y=self.co(y)
        return D(self.x*y.x,tuple(a*y.x+self.x*b for a,b in zip(self.d,y.d)))
    __rmul__=__mul__
    def __truediv__(self,y):
        y=self.co(y)
        assert 0 not in y.x
        x=self.x/y.x
        return D(x,tuple((a-x*b)/y.x for a,b in zip(self.d,y.d)))
    def __rtruediv__(self,y):return self.co(y)/self
    def __pow__(self,k):
        assert isinstance(k,int) and k>=0
        return D(1) if k==0 else D(self.x**k,tuple(k*self.x**(k-1)*a for a in self.d))

def dQ(x,d=1):return D(aQ(x,d))
center=(
"-2.098333075935915374547922543137498581468060330078716773565803565815431654006418919945690496015208643052571503669",
"-0.01167027103658822457169634815709765511264365324460904194197863263866267287466679509876468917372033488677161405219",
"1.258745920996603796080523859873873031028532256850119510963500103604938913116376705689561191917537973611944621911",
)
C=(
("-0.7041867325665095281820845383136705715784802611840028","0.2552855779966116702209199773976701481472078854214938","347.8840753253226156372555208605893845021465710277948"),
("0.09788681775463995937074523350050505653474878597385014","-0.03117699199137085350366996311503877169089640248516154","-42.48567081406766111567322629052727127861381060682176"),
("0.4337370292612772429791902359123636884026816317345174","-90.77524659986321306996849617793439239888012946808528","-162.6588663342009262928693639870592930903728451862137"),
)
CM=[[aQ(a)for a in rr]for rr in C]
rad=rq(1,10**65)
box=[arb(rq(z),rad)for z in center]
Fx=run3([D(a,tuple(arb(int(i==j))for j in range(3)))for i,a in enumerate(box)],dQ)
Fc=run3([D(aQ(a))for a in center],dQ)
CG=[[sum(w*val.d[k]for w,val in zip(rr,Fx))for k in range(3)]for rr in CM]
CF=[sum(w*val.x for w,val in zip(rr,Fc))for rr in CM]
assert all(abs(a)<aQ(1,10**98)for a in CF)
assert all(sum(abs(arb(int(i==j))-w)for j,w in enumerate(rr))<aQ(1,10**39)for i,rr in enumerate(CG))
print("real exact 3D first-shared-t root: radius 1e-65, center displacement <1e-98, outward contraction <1e-39")
res,Q4,A,di,Pi,shape,cf,Pstar,phi,card=run3(box,aQ,True)
tau,tc,g,k,beta,Ts,Tu=shape
p,s,u,t,zero,one=A
assert t>aQ("1.25") and tau<aQ("-2.15")
assert all(0 not in x for x in (*di,*cf,g,k,beta,Ts,Tu,Pstar))
assert beta > aQ("22")
assert 0 in card  # algebraic identity follows independently from the original absent r cardinal
def pm(A,B):
    C=[arb(0)]*(len(A)+len(B)-1)
    for j,a in enumerate(A):
        for k,b in enumerate(B):C[j+k]+=a*b
    return C
def ev(A,x):
    a=arb(0)
    for u in reversed(A):a=a*x+u
    return a
bounds=[
("0.10992433624972685446297865211459","0.10992433624972685446297865211461"),
("0.34322431549482086187097179152800","0.34322431549482086187097179152802"),
("0.62309730440039038024211166316421","0.62309730440039038024211166316424"),
("0.86879449095387322325153868335378","0.86879449095387322325153868335381"),
]
R=[]
for l,h in bounds:
    a,b=aQ(l),aQ(h);fa,fb=ev(Q4,a),ev(Q4,b)
    assert (fa>0>fb)or(fb>0>fa)
    R.append(arb((rq(l)+rq(h))/2,(rq(h)-rq(l))/2))
assert Q4[-1]>0
order=[p,s,zero,*R,u,one,t]
assert all(a+aQ(".028")<b for a,b in zip(order,order[1:]))
# Signs of every actual cardinal mass at every actual scalar node.
M=[];full=A+R
for i,x in enumerate(full):
    nd=[y for j,y in enumerate(full)if j!=i]
    q0=reduce(pm,([-y,arb(1)]for y in nd),[arb(1)])
    b=sum(x/(j+1)for j,x in enumerate(q0))/prod(x-y for y in nd)
    assert abs(b)>aQ("0.0000049") and abs(b)<aQ(".28")
    M.append(1 if b>0 else -1)
assert M==[-1,1,-1,-1,1,1,1,1,1,1]
print("actual exterior t, all four real free clocks separated, all ten live signed masses and five nonzero earlier/shared innovation taps")
