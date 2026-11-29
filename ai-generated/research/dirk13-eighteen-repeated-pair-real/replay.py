"""Certified real roots and physical 18-stage tableau for exact ordinary DIRK13."""
import json,itertools
from functools import cache
from math import prod
from pathlib import Path
from flint import arb as Ball,arb_mat as Mat,ctx
import sympy as S
import data as a
ctx.dps=165
Q=S.Rational
N=10

def b(x):return Ball(str(x))
def pc(xs):
    p=[Ball(1)]
    for x in xs:p=[(p[j-1] if j else Ball(0))-x*(p[j] if j<len(p) else Ball(0)) for j in range(len(p)+1)]
    return p

def ev(p,x):
    s=Ball(0)
    for y in reversed(p):s=s*x+y
    return s

def inte(p):return [Ball(0)]+[x/(j+1) for j,x in enumerate(p)]
def sol(A,V):
    a=Mat(A);assert 0 not in a.det()
    return list(a.solve(Mat([[o] for o in V])))
def padd(p,q):return [(p[j] if j<len(p) else Ball(0))+(q[j] if j<len(q) else Ball(0)) for j in range(max(len(p),len(q)))]
def scale(p,c):return [x*c for x in p]
def shift(p):return [Ball(0)]+list(p)
def coeff(p,i):return p[i] if i<len(p) else Ball(0)
def signed(x):return 1 if x>0 else -1 if x<0 else 0

# Algebraic generator and the selected first-tail exact square root.
f0,f1,f2=[b(a.F.nth(j)) for j in range(3)]
disc=f1*f1-4*f2*f0;assert disc>0
hz=(-f1-disc.sqrt())/(2*f2)
assert b('-1.9428601')<hz<b('-1.9428597')

def kball(el):
    t=Ball(0)
    for u in el.to_list():t=t*hz+Ball(int(u.numerator))/int(u.denominator)
    return t

def pb(p):return list(reversed([kball(u) for u in p.rep.to_list()]))

q5=pb(a.q5);disc=q5[1]**2-4*q5[0];assert q5[2]==1 and disc>0
v=(-q5[1]-disc.sqrt())/2;assert b('1.21194078')<v<b('1.21194079')
Av,Iv=ev(pb(a.A),v),ev(pb(a.I),v);assert 0 not in Av
hv=-Iv/Av; assert 0 not in hv
p,m=pb(a.P),pb(a.M); mv=ev(m,v);assert 0 not in mv
eta=(hv-ev(p,v))/mv; assert 0 not in eta
B,T,C,R=map(pb,[a.B,a.VQ,a.C,a.R]);kap=b(a.Kap);lam=b(a.la)
tpoly=lambda p:padd(padd([lam*coeff(p,3)],scale(B,coeff(p,4))),scale(C,coeff(p,5)))
P1=padd(p,scale(m,eta));P2=padd(shift(p),scale(m,eta*v));M6=padd(shift(m),scale(m,-v));JP1=inte(P1)
D2=padd(inte(P2),scale(shift(JP1),-1)); H0=padd(padd(tpoly(P1),[-kap]),scale(T,-1))
H1=padd(padd(tpoly(P2),scale(shift(tpoly(P1)),-1)),padd([-kap,kap],padd(shift(T),scale(R,-1))))
Ypre=[Ball(1),b(a.r),b(a.u),b(a.z),v];Gpre=[b(a.hd/2),b(a.hr),b(a.hu),hz,hv]
assert all(0 not in x for x in Gpre)
JAC=[]
for j in [5,6]:
    p0=S.Poly(S.jacobi(j,1,1,2*a.X-1),a.X)
    JAC.append([b(p0.nth(k)) for k in range(j+1)])

class D:
    """Two-variable forward derivative enclosed by Arb."""
    def __init__(self,q,x=0,y=0):
        if isinstance(q,D):self.q,self.x,self.y=q.q,q.x,q.y
        else:self.q,self.x,self.y=Ball(q),Ball(x),Ball(y)
    def __add__(self,e):
        e=D(e);return D(self.q+e.q,self.x+e.x,self.y+e.y)
    __radd__=__add__
    def __neg__(self):return D(-self.q,-self.x,-self.y)
    def __sub__(self,e):return self+-D(e)
    def __rsub__(self,e):return D(e)+-self
    def __mul__(self,e):
        e=D(e);return D(self.q*e.q,self.x*e.q+self.q*e.x,self.y*e.q+self.q*e.y)
    __rmul__=__mul__
    def __truediv__(self,e):
        e=D(e);assert 0 not in e.q
        h=self.q/e.q
        return D(h,(self.x-h*e.x)/e.q,(self.y-h*e.y)/e.q)
    def __rtruediv__(self,e):return D(e)/self
    def sqrt(self):
        assert self.q>0
        h=self.q.sqrt();return D(h,self.x/(2*h),self.y/(2*h))

def second(w):
    co,dp,pp,jp,ll,m=[ev(p,w) for p in [H1,D2,P1,JP1,H0,M6]]
    bm=dp-pp*co-m*ll*eta
    cm=-pp*dp-m*jp*eta
    disc=bm*bm-4*co*cm
    if not isinstance(disc,D):assert disc>0 and 0 not in co
    ans=(-bm-disc.sqrt())/(2*co)
    # The missing scalar degree-six read is uniquely paid by the H feature.
    sa=ans.q if isinstance(ans,D) else ans
    assert 0 not in sa
    return ans

def fg(w,s):
    w,s=D(w,1,0),D(s,0,1)
    y=[D(q) for q in Ypre]+[w];h=[D(q) for q in Gpre]+[second(w)]
    wt=[yy/(h[i]*prod((yy-zz for j,zz in enumerate(y) if i!=j),start=D(1))) for i,yy in enumerate(y)]
    return [sum((ww*ev(p,s*yy) for ww,yy in zip(wt,y)),D(0)) for p in JAC]

W0='-0.0831979832695055024808647360410220985138931946395129134829311320185041610906252753880004881254075153288371339'
S0='-0.0702868146555319492792374421883191729182642003514456066273991374330921556073587736714193447480618683835433324'

def root_box():
    rad='1e-75';w0,s0=b(W0),b(S0)
    wb,sb=w0+Ball(0,rad),s0+Ball(0,rad)
    values=fg(w0,s0);ranges=fg(wb,sb)
    d=Mat([[f.x,f.y] for f in ranges]);di=Mat([[f.x.mid(),f.y.mid()] for f in values]).inv()
    mid=Mat([[di[i,j].mid() for j in range(2)] for i in range(2)])
    er=Mat([[1,0],[0,1]])-mid*d
    ofs=mid*Mat([[f.q] for f in values]); cap=b(rad)/2
    assert all(sum(abs(er[i,j]).upper() for j in range(2))<b('0.5') for i in range(2))
    assert all(abs(ofs[i,0]).upper()<cap for i in range(2))
    print('Strict common Jacobi-moment contraction maps the 10^-75 box into itself; derivative norm < 1/2.',flush=True)
    return wb,sb

def roots4(T4):
    bs=[('.19','.21'),('.45','.49'),('.70','.75'),('.90','.94')]
    out=[]
    for l,h in bs:
        l,h=Q(l),Q(h);s1,s2=signed(ev(T4,b(l))),signed(ev(T4,b(h)));assert s1*s2==-1
        while h-l>Q(1,10**55):
            m=(l+h)/2; sm=signed(ev(T4,b(m)));assert sm
            if sm==s1:l=m
            else:h=m
        l,h=b(l),b(h);out.append((l+h)/2+Ball(0,((h-l)/2).upper()))
    assert len(out)==4
    return out

def make():
    w,s=root_box(); hw=second(w);assert 0 not in s
    ww=[*Ypre,w];hh=[*Gpre,hw]
    deg6=ev(M6,w);assert 0 not in deg6 and 0 not in hw-ev(P1,w)
    xp=[s*v for v in ww];la=[x/(h*prod(x-y for j,y in enumerate(xp) if i!=j)) for i,(x,h) in enumerate(zip(xp,hh))]
    gram=[[Ball(1)/((i+j+2)*(i+j+3)) for j in range(5)] for i in range(5)]
    T4=sol(gram,[sum(f*x**j for f,x in zip(la,xp)) for j in range(5)]);lc=T4[4];assert 0 not in lc
    gr=roots4(T4)
    allsites=[Ball(0),*xp,gr[0],gr[1],Ball(1),gr[2],gr[3]];assert len(allsites)==12
    assert all(0 not in x-y for i,x in enumerate(allsites) for y in allsites[:i])
    cof=[ev(inte(pc(allsites[:i]+allsites[i+1:])),Ball(1)) for i in range(12)]
    assert all(0 not in h for h in cof)
    W0=[h/prod(x-y for j,y in enumerate(allsites) if i!=j) for i,(x,h) in enumerate(zip(allsites,cof))]
    assert all(0 not in q for q in W0)
    h0=[Ball(0)]+[-x/(lc*h) for x,h in zip(allsites[1:9],cof[1:9])]
    assert all(0 in p-q for p,q in zip(h0[1:7],hh))
    split=lambda p:[p[0],p[1],p[2],p[1],*p[3:9]]
    Y=[x/s for x in split(allsites)];W=split(W0);W[1]/=2;W[3]/=2
    G=[Ball(0),b(a.g1),Ball(0),b(a.g2)]+[Ball(0)]*6
    H=split(h0);H[1]=Ball(0);H[3]*=2
    print('Four distinct certified density roots; twelve scalar labels and thirteen nonzero physical weights.',flush=True)
    feat=[[q**j for q in Y] for j in range(6)]+[G,H,[y*h for y,h in zip(Y,H)]]
    M=[[Ball(0)]*N for _ in range(N)]
    for j,row in enumerate(a.rows):M[j][:6]=[b(S.expand(q).coeff(a.k,0))+b(S.expand(q).coeff(a.k,1))*hz for q in row]
    def target(i):
        y,g,h=Y[i],G[i],H[i]
        return [y,y*y/2,y**3/3+g,y**4/4+b(Q(3,2))*g+lam*h,y**5/5+b(Q(9,5))*g+ev(B,y)*h,y**6/6+2*g+ev(C,y)*h,
                g/2+h,ev(T,y)*h,ev(R,y)*h]
    for j,n in [(6,7),(7,8),(8,9),(9,9)]:M[j][:n]=sol([f[:n] for f in feat[:n]],target(j)[:n])
    for i in range(N):assert all(0 in sum(v*z for v,z in zip(M[i],f))-tt for f,tt in zip(feat,target(i)))
    revN=[[s*W[j]*M[j][i]/W[i] for j in range(N)] for i in range(N)]
    xf=[1-x for x in split(allsites)];c1,c2=1-gr[2],1-gr[3]
    def BB(x):return x*(x-c1)*(x-c2)
    sig=[2*BB(x)*(3*x*x-2*(c1+c2)*x+c1*c2) for x in xf];assert 0 not in sig[-1]
    for i,row in enumerate(revN):row[-1]+=(BB(xf[i])**2-sum(z*h for z,h in zip(row,sig)))/sig[-1]
    for i in range(N):
        row=[W[j]*revN[j][i]/(s*W[i]) for j in range(N)]
        assert all(0 in sum(v*z for v,z in zip(row,f))-tt for f,tt in zip(feat,target(i)))
    print('All 7/8/9 causal pivots nonzero; nine real reverse reads and restored N sigma=F checked.',flush=True)
    old=json.loads((Path(__file__).resolve().parent.parent/'dirk13-two-free-copy-eight-bank/generic-eight.json').read_text())
    rat=c2/c1
    def cp(v):
        p,q=v;den=ev(list(map(Ball,q)),rat);assert 0 not in den
        return ev(list(map(Ball,p)),rat)/den
    A=[[c1*cp(z) for z in row]+[Ball(0)]*N for row in old['A']];D0=[[cp(z)/c1**j for z in row] for j,row in enumerate(old['D'])];c0=[c1*cp(z) for z in old['c']]
    revN=[list(reversed(row)) for row in reversed(revN)];xf.reverse();W.reverse()
    for i,row in enumerate(revN):
        x=xf[i];ll=[x**(j+1)/(j+1)-sum(w*y**j for w,y in zip(row,xf)) for j in range(6)]
        A.append([sum(v*h for v,h in zip(ll,col)) for col in zip(*D0)]+row)
    bb=[W0[9],Ball(0),Ball(0),Ball(0),Ball(0),W0[10],Ball(0),W0[11]]+W;c=c0+xf
    assert len(A)==len(bb)==18 and all(A[i][j]==0 for i in range(18) for j in range(i+1,18));assert all(0 in sum(row)-x for row,x in zip(A,c))
    assert c1!=0 and c2!=0 and 0 not in c1-c2
    assert sum(0 not in x for x in bb)==13
    assert all(x.is_finite() for row in A for x in row) and all(x.is_finite() for x in bb+c)
    assert all(0 in sum(t*x**j for t,x in zip(bb,c))-Ball(1)/(j+1) for j in range(13))
    err=14*sum(t*x**13 for t,x in zip(bb,c))-1;assert 0 not in err
    print('Literal real 18-row lower triangular tableau, every actual row sum, and strict order-fourteen bush defect',err.str(20),flush=True)
    return A,bb

@cache
def parts(n,m=1):return [()] if not n else [(j,*v) for j in range(m,n+1) for v in parts(n-j,j)]

def rooted(A,bw):
    ids=[[]];taps=[];den=[];total=0
    for n in range(1,14):
        ids.append([])
        for p in parts(n-1):
            for U in itertools.product(*[itertools.combinations_with_replacement(ids[j],p.count(j)) for j in sorted(set(p))]):
                t=tuple(j for w in U for j in w);o=[Ball(1)]*18
                for j in t:o=[x*y for x,y in zip(o,taps[j])]
                g=n*prod(den[j] for j in t);er=g*sum(x*y for x,y in zip(o,bw))-1
                assert 0 in er,(n,t,er)
                ids[n].append(len(den));den.append(g)
                taps.append([sum(x*y for x,y in zip(row,o)) for row in A] if n<13 else None)
        total+=len(ids[n]); print('Order',n,'independent actual trees enclosed:',len(ids[n]),flush=True)
    assert total==20299
    print('All 20,299 independently replayed. Equalities follow from the graded proof, not intervals.',flush=True)

if __name__=='__main__':rooted(*make())
