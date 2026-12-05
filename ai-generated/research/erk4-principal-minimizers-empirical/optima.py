#!/usr/bin/env python3
"""Generate all six proven ERK4(4) optima at certified high precision.

The exact algebraic definitions are in the two earlier optimum certificates.
Univariate roots: exact rational bisection. Bivariate: exact gradient bound
and previously proved (relative) or independently checked (conventional)
strong convexity. No rounded display table is treated as the exact optimum.
"""
from fractions import Fraction as F
from pathlib import Path
import sys,json,math,os
import sympy as S
import gmpy2 as G
H=Path(__file__).resolve().parent
sys.path.insert(0,os.environ.get('RK_RELATIVE_OPTIMA',str(H.parent/'erk4-lexminimax')))
from exact_norms import U,V,W,Q,L2,positive
R=S.Rational
TARGET=500
def F0(x):return F(str(x))
def asS(x):return R(x.numerator,x.denominator)
def qv(x):return G.mpq(x.numerator,x.denominator)
def bisect(coeff,lo,hi):
    def ev(x):
        z=F(0)
        for a in coeff:z=z*x+a
        return z
    a=ev(lo);b=ev(hi);assert a*b<0
    while hi-lo>F(1,1<<TARGET):
        x=(lo+hi)/2;s=ev(x)
        if not s:return x,x
        if a*s>0:lo=x;a=s
        else:hi=x;b=s
    assert ev(lo)*ev(hi)<0
    return lo,hi
class I:
    __slots__=('l','h')
    def __init__(self,x,y=None):
        if isinstance(x,I):self.l,self.h=x.l,x.h
        else:self.l=F(x);self.h=F(x if y is None else y)
        assert self.l<=self.h
    def __add__(self,x):x=I(x);return I(self.l+x.l,self.h+x.h)
    __radd__=__add__
    def __neg__(self):return I(-self.h,-self.l)
    def __sub__(self,x):return self+-I(x)
    def __rsub__(self,x):return I(x)+-self
    def __mul__(self,x):
        x=I(x);v=[self.l*x.l,self.l*x.h,self.h*x.l,self.h*x.h];return I(min(v),max(v))
    __rmul__=__mul__
    def __truediv__(self,x):
        x=I(x);assert x.l*x.h>0
        return self*I(1/x.h,1/x.l)
    def __rtruediv__(self,x):return I(x)/self
    def mid(self):return (self.l+self.h)/2
    def width(self):return self.h-self.l

def reconstruct(u,v):
    D=3-4*(u+v)+6*u*v;d=v*(v-u)/(2-4*u);d4=(3-4*v)*(1-u)/(2*D)
    b4=D/(12*(1-u)*(1-v));b3=(2*u-1)/(12*v*(v-u)*(v-1));b2=(2*v-1)/(12*u*(u-v)*(u-1));b1=1-b2-b3-b4
    a32=d/u;a43=1/(24*b4*d);a42=(d4-a43*v)/u
    return ((),(u,),(v-a32,a32),(1-a42-a43,a42,a43)),(b1,b2,b3,b4)
def certify_clocks():
    # Relative L2 Hessian >= I on its published local rectangle.
    B=(F(-7,100),F(-9,200),F(-1,40),F(-1,250))
    def stationary(obj,x,y,guess,box,convexity):
        grad=[S.diff(obj,z)for z in (x,y)]
        ans=S.nsolve(grad,(x,y),guess,prec=190,tol=R(1,10**180),maxsteps=200)
        # Use 160-digit rational center, gradient computed exactly over Q.
        center=[F0(S.N(z,160))for z in ans];xx={x:asS(center[0]),y:asS(center[1])}
        val=[S.cancel(z.subs(xx))for z in grad]
        delta=F(1,1<<TARGET)
        assert sum(z*z for z in val)<asS(delta)**2
        assert box[0]<center[0]-delta<center[0]+delta<box[1] and box[2]<center[1]-delta<center[1]+delta<box[3]
        # ||center-root|| <= ||gradient|| under 1-strong-convexity on box
        print('exact gradient enclosure <2^-%d for %s stationary point'%(TARGET,convexity),flush=True)
        return I(center[0]-delta,center[0]+delta),I(center[1]-delta,center[1]+delta)
    m=I(*bisect([8448,10976,-2164,-944,611,-52],F(103,1000),F(13,125)))
    rl=I(*bisect([3328,-19968,37888,-14208,-17],F(-1193,10**6),F(-1192,10**6)))
    ru,rv=stationary(L2,U,V,(-.0577,-.01475),B,'relative L2 (existing exact H-I certificate)')
    out={'relative-lex':(2*(1-m)/5,3*(1+(2-17*m)/(3+12*m))/5),
         'relative-L1':(2*(1+rl)/5,I(F(3,5))),
         'relative-L2':(2*(1+ru)/5,3*(1+rv)/5)}
    # Conventional scaled objective and prior strict root region.
    # Quantitative upgrade: ensure Hessian-I is positive on the entire
    # certified conventional L2 box.
    d,a=U,V;H0=1+d-a*(1+3*d);T=(5+15*d)*a*a+(7*d*d-26*d+5)*a+d*d+d
    den=4*d*H0;ss=T/den
    obj0=(1-5*d)**2/2+R(5,4)*(5*a-1)**2+R(17,144)*(1-5*d*a)**2
    obj=obj0+ss**2
    cg=S.Poly(den**4,U,V);z=[S.expand(2*T*S.diff(T,x)*den-2*T*T*S.diff(den,x))for x in (d,a)]
    def hess(i,j):
        x,y=(d,a)[i],(d,a)[j]
        return S.Poly(S.diff(obj0,x,y)*den**4+S.diff(z[i],y)*den-3*z[i]*S.diff(den,y),U,V)
    c11=hess(0,0)-cg;c22=hess(1,1)-cg;c12=hess(0,1);assert c12==hess(1,0)
    BC=(F(1,5),F(7,20),F(1,10),F(3,10))
    print('Conventional L2 exact quantitative H-I certificates',positive(c11,BC),positive(c11*c22-c12*c12,BC),flush=True)
    cr=I(*bisect([176,508,-1109,-568,619,-104],F(249,1000),F(1,4)))
    cd=I(*bisect([55,220,283,-18,-18],F(1,5),F(9,25)))
    d2,a2=stationary(obj,d,a,(.2845,.183),BC,'conventional L2')
    out.update({'conventional-lex':((2-cr)/5,(2-cr)/(2*(1+2*cr))),
                'conventional-L1':((1-cd)/2,I(F(3,5))),
                'conventional-L2':((1-d2)/2,(1+a2)/2)})
    return out

def weights(T):
    A,b=T;from functools import lru_cache
    @lru_cache(None)
    def ph(t):
        if not t:return (F(1),)*4
        return tuple(math.prod(v)for v in zip(*(ax(k)for k in t)))
    @lru_cache(None)
    def ax(t):
        z=ph(t);return tuple(sum(a*z[j]for j,a in enumerate(row))for row in A)
    def wt(t):return sum(a*x for a,x in zip(b,ph(t)))
    return wt
def tree_info():
    from collections import Counter
    from functools import lru_cache
    @lru_cache(None)
    def size(t):return 1+sum(map(size,t))
    @lru_cache(None)
    def tree(n):
        if n==1:return ((),)
        base=[t for k in range(1,n)for t in tree(k)]
        def parts(r,start):
            if r==0:yield ()
            for j in range(start,len(base)):
                t=base[j];k=size(t)
                if k>r:break
                for z in parts(r-k,j):yield (t,)+z
        return tuple(parts(n-1,0))
    @lru_cache(None)
    def fac(t):return size(t)*math.prod(map(fac,t))
    @lru_cache(None)
    def sym(t):return math.prod(map(sym,t))*math.prod(math.factorial(v)for v in Counter(t).values())
    return tree,fac,sym
def check(T):
    tree,fac,sym=tree_info();wt=weights(T)
    for j in range(1,5):
        for t in tree(j):assert wt(t)*fac(t)==1
    r=[wt(t)*fac(t)-1 for t in tree(5)]
    e=[x/F(fac(t)*sym(t))for t,x in zip(tree(5),r)]
    assert max(map(abs,r))>=1 and len(r)==9
    return r,e
def outtab(T):return [[list(map(str,row))for row in T[0]],list(map(str,T[1]))]
def inttab(T):return [[[[str(a.l),str(a.h)]for a in row]for row in T[0]],[[str(a.l),str(a.h)]for a in T[1]]]
def rounded_interval(T,TI,q):
    # Every actual algebraic coefficient rounds to the same stored binary
    # coefficient as the rational reconstruction, on the certified intervals.
    with G.context(precision=q):
        for a,i in zip([v for r in T[0]for v in r]+list(T[1]),[v for r in TI[0]for v in r]+list(TI[1])):
            x=G.mpfr(qv(i.l));y=G.mpfr(qv(i.h));z=G.mpfr(qv(a))
            assert x==y==z,(q,a,i.l,i.h)
def main():
    P=certify_clocks();tree,fac,sym=tree_info();r={}
    fixed={'classical':(((),(F(1,2),),(F(0),F(1,2)),(F(0),F(0),F(1))),(F(1,6),F(1,3),F(1,3),F(1,6))),
           'three-eighths':(((),(F(1,3),),(-F(1,3),F(1)),(F(1),-F(1),F(1))),(F(1,8),F(3,8),F(3,8),F(1,8)))}
    for name,T in fixed.items():
        v,e=check(T);r[name]={'tableau':outtab(T),'residuals':[str(x)for x in v],'errors':[str(x)for x in e]}
    for name,(u,v) in P.items():
        T=reconstruct(u.mid(),v.mid());TI=reconstruct(u,v);rr,ee=check(T)
        width=max(x.width()for row in TI[0]for x in row);width=max(width,max(x.width()for x in TI[1]))
        assert width<F(1,1<<480)
        for q in (11,24,53,192,256,352,384):rounded_interval(T,TI,q)
        r[name]={'clocks':[[str(u.l),str(u.h)],[str(v.l),str(v.h)]],'tableau':outtab(T),
                 'residuals':list(map(str,rr)),'errors':list(map(str,ee))}
        print(name,'c2,c3',float(u.mid()),float(v.mid()),'all 8 conditions exact, coefficients interval width<2^-480 and rounding certified at 11/24/53/192/256/352/384 bits',flush=True)
    # The rational tableau approximants are exact order4 and stay within the
    # certified algebraic coefficient intervals. Store enough to replay.
    (H/'tables.json').write_text(json.dumps({'tree_order':[repr(t)for t in tree(5)],'methods':r},separators=(',',':'),sort_keys=True)+'\n')
if __name__=='__main__':main()
