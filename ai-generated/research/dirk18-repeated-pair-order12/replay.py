"""Exact low prefix, real root certificate, and independent 18-row tree replay."""
import json,itertools,sys
from functools import cache
from math import prod
from pathlib import Path
import sympy as S
from flint import arb as R,arb_mat as M,ctx
ctx.dps=145
Q=S.Rational
X,k=S.symbols('X k')
N=10; L=Q(4); r=Q(-4,5); u=Q(4,121); z=Q(-1,3)
lm=3*(r-1)*(r-2); g1,g2=Q(1,6),-Q(1,6); delta=g2-g1
H_r=r**3/(36*(r-1)); H_d=delta*(r-Q(1,2))/lm
H_u=S.factor(u**3*(2*r-1)*(5*r*u-10*r-3*u*u+5*u)/(36*(r-1)*(4*r*r*u+r*r-13*r*u+r+4*u)))
F=10449677616192*k*k-18802426320*k+7535125
fp=S.Poly(F,k); roots=fp.intervals(eps=Q(1,10**100)); assert len(roots)==2
(lo,hi),m=roots[0]; assert m==1 and Q('0.00060249')<lo<hi<Q('0.00060250')
ha=R(str(lo)); hb=R(str(hi)); H_z=(ha+hb)/2+R(0,((hb-ha)/2).upper())
EY=[Q(0),Q(1),r,Q(1),u,z]; EG=[Q(0),g1,Q(0),g2,Q(0),Q(0)]
EH=[Q(0),Q(0),H_r,H_d,H_u,k]

def sd(a,b):return S.factor(sum(v*w for v,w in zip(a,b)))
def pc(xs):
    q=[R(1)]
    for a in xs:q=[(q[j-1] if j else R(0))-(a*q[j] if j<len(q) else R(0)) for j in range(len(q)+1)]
    return q
def ev(xs,x):
    q=R(0)
    for t in reversed(xs):q=t+x*q
    return q
def int01(xs):return sum(t/(j+1) for j,t in enumerate(xs))
def si(a,b,k):return list(M(a).solve(M([[v] for v in b])))
def card(xs,ys,x):return sum(v*prod((x-b)/(a-b) for j,b in enumerate(xs) if i!=j) for i,(a,v) in enumerate(zip(xs,ys)))
def sign(x):
    if x>0:return 1
    if x<0:return -1
    return 0

def sprefix():
    mat=[[Q(0)]*6 for _ in range(6)]
    mat[1][1]=Q(1,2)
    mat[2][1]=r**3/(6*(r-1));mat[2][2]=r/2-mat[2][1]/r
    td=Q(1,2)-delta/(r-1); tr=delta/(r*(r-1))
    mat[3][3]=(g2/2+H_d-g1*td)/delta;mat[3][1]=td-mat[3][3];mat[3][2]=tr
    for i in range(1,4):mat[i][0]=EY[i]-sum(mat[i][1:])
    vals=[(sd(mat[i],[x**4 for x in EY])-EY[i]**5/5-Q(9,5)*EG[i])/EH[i] for i in [2,3]]
    act=[sd(mat[i],EH)/EH[i] for i in [2,3]]
    P=S.interpolate(list(zip([r,Q(1)],vals)),X);T=S.interpolate(list(zip([r,Q(1)],act)),X)
    for i,v,h in [(4,u,H_u),(5,z,k)]:
        cs=[Q(1),r,u] if i==4 else [Q(1),r,u,z]
        rhs=[v*v/2,v**3/3,v**4/4+lm*h]
        if i==5:rhs.append(v**5/5+h*P.subs(X,v))
        ag=S.Matrix([[c**j for c in cs] for j in range(1,len(cs)+1)]).inv()*S.Matrix(rhs)
        d2=(h-g1*ag[0])/delta
        mat[i][1:i+1]=[ag[0]-d2,ag[1],d2,*ag[2:]]
        mat[i][0]=v-sum(mat[i][1:])
    def eq0(a):
        b,d=S.fraction(S.cancel(a));assert d!=0 and S.rem(b,F,k)==0
    for i,(v,g,h) in enumerate(zip(EY,EG,EH)):
        row=mat[i]
        for j,tar in enumerate([v,v*v/2,v**3/3+g,v**4/4+Q(3,2)*g+lm*h,v**5/5+Q(9,5)*g+h*P.subs(X,v)]):eq0(sd(row,[c**j for c in EY])-tar)
        eq0(sd(row,EG)-g/2-h)
        eq0(sd(row,EH)-h*T.subs(X,v))
    return mat,P,T
S0,VP,VQ=sprefix(); print('Exact first six reversed rows: local cubic pair, spread head, and all seven order-12 reads.',flush=True)

def iso6(poly):
    J=S.Poly(S.jacobi(6,1,1,2*X-1),X)
    points=[]
    for (a,b),m in J.intervals(eps=Q(1,10**12)):
        a-=Q(1,10**5);b+=Q(1,10**5)
        sa,sb=sign(ev(poly,R(str(a)))),sign(ev(poly,R(str(b))))
        assert a>0 and b<1 and sa*sb==-1
        while b-a>Q(1,10**85):
            c=(a+b)/2; sc=sign(ev(poly,R(str(c))));assert sc
            if sc==sa:a=c
            else:b=c
        aa,bb=R(str(a)),R(str(b));points.append((aa+bb)/2+R(0,((bb-aa)/2).upper()))
    assert len(points)==6 and all(points[j]<points[j+1] for j in range(5));return points

def make():
    rh=lambda a:R(str(a))
    early=list(map(rh,[Q(1)/L,r/L,u/L,z/L]));hEarly=[rh(H_d/2),rh(H_r),rh(H_u),H_z]
    sa=[t/(h*prod(t-v for j,v in enumerate(early) if i!=j)) for i,(t,h) in enumerate(zip(early,hEarly))]
    IP=[[R(1)/((i+j+2)*(i+j+3)) for j in range(5)] for i in range(5)]
    D4=si(IP,[sum(w*x**j for w,x in zip(sa,early)) for j in range(5)],5)
    J=S.Poly(S.jacobi(6,1,1,2*X-1),X)
    gam=10**16
    density=[gam*rh(J.nth(j)/J.LC())+(D4[j] if j<5 else R(0)) for j in range(7)]
    roots=iso6(density); print('Six guarded interior density roots:',*[a.str(12) for a in roots],flush=True)
    # Last two roots supply old copy clocks; first four are reverse tails.
    oldsites=[R(1),roots[4],roots[5]]
    allsites=[R(0),*early,*roots[:4],*oldsites]; assert len(allsites)==12
    assert all(0 not in p-q for i,p in enumerate(allsites) for q in allsites[:i])
    M0=[int01(pc(allsites[:i]+allsites[i+1:])) for i in range(12)]
    B0=[v/prod(a-o for j,o in enumerate(allsites) if j!=i) for i,(a,v) in enumerate(zip(allsites,M0))]
    assert all(0 not in x for x in B0)
    hh=[R(0)]+[-s/(gam*q) for s,q in zip(allsites[1:9],M0[1:9])]
    assert all(0 in p-q for p,q in zip(hh[1:5],hEarly))
    # Physically split the first proper label into two independent stages.
    sw=lambda v:[v[0],v[1],v[2],v[1],*v[3:9]]
    Y=[rh(L)*v for v in sw(allsites)]; W=sw(B0); W[1]/=2; W[3]/=2
    G=[R(0),rh(g1),R(0),rh(g2)]+[R(0)]*6
    H=sw(hh); H[1]=R(0);H[3]*=2
    assert all(0 in p-q for p,q in zip(H[:6],[rh(0),rh(0),rh(H_r),rh(H_d),rh(H_u),H_z]))
    feat=[[v**j for v in Y] for j in range(5)]+[G,H]; mat=[[R(0)]*N for _ in range(N)]
    ball=lambda e:rh(e.subs(k,0))+rh(e.coeff(k))*H_z if e.has(k) else rh(e)
    for i in range(6):mat[i][:6]=[ball(v) for v in S0[i]]
    Bfun=lambda tensor,v:ev([rh(tensor.coeff(X,j)) for j in range(2)],v)
    def targets(i):
        x=Y[i];g=G[i];h=H[i]
        return [x,x*x/2,x**3/3+g,x**4/4+rh(Q(3,2))*g+rh(lm)*h,x**5/5+rh(Q(9,5))*g+Bfun(VP,x)*h,g/2+h,Bfun(VQ,x)*h]
    for i in range(6,N):mat[i][:7]=si([rr[:7] for rr in feat],targets(i),7)
    for i in range(N):assert all(0 in sum(a*b for a,b in zip(mat[i],rr))-e for rr,e in zip(feat,targets(i)))
    # Pull back from deweighted reverse coordinates to the lower forward N.
    N0=[[W[j]*mat[j][i]/(W[i]*rh(L)) for j in range(N)] for i in range(N)]
    xf=[1-v/rh(L) for v in Y]; a,b=1-roots[4],1-roots[5]
    def Bb(x):return x*(x-a)*(x-b)
    sigma=[2*Bb(v)*(3*v*v-2*(a+b)*v+a*b) for v in xf];assert 0 not in sigma[-1]
    for i,row in enumerate(N0):row[-1]+=(Bb(xf[i])**2-sum(q*t for q,t in zip(row,sigma)))/sigma[-1]
    for i in range(N):
        row=[rh(L)*W[j]*N0[j][i]/W[i] for j in range(N)]
        assert all(0 in sum(q*w for q,w in zip(row,rr))-v for rr,v in zip(feat,targets(i)))
    print('Seven-feature pivot live, all reverse reads and Hermite-column restore guarded.',flush=True)
    # Independent literal old-bank ingress, including true physical clock sums.
    p=Path(__file__).resolve().parent.parent/'dirk13-two-free-copy-eight-bank/generic-eight.json'
    old=json.loads(p.read_text());rat=b/a
    def cv(q):
        d,e=q;return ev(list(map(R,d)),rat)/ev(list(map(R,e)),rat)
    A=[[a*cv(v) for v in row]+[R(0)]*N for row in old['A']]; DD=[[cv(v)/a**j for v in row] for j,row in enumerate(old['D'])]
    cf=[a*cv(v) for v in old['c']]
    xf=list(reversed(xf)); W=list(reversed(W)); N0=[list(reversed(row)) for row in reversed(N0)]
    for i,row in enumerate(N0):
        x=xf[i];m=[x**(j+1)/(j+1)-sum(w*y**j for w,y in zip(row,xf)) for j in range(6)]
        A.append([sum(v*D[j] for v,D in zip(m,DD)) for j in range(8)]+row)
    b=[B0[9],R(0),R(0),R(0),R(0),B0[10],R(0),B0[11]]+W
    assert len(A)==len(b)==18 and all(A[i][j]==0 for i in range(18) for j in range(i+1,18))
    assert all(0 in sum(rr)-t for rr,t in zip(A,cf+xf))
    assert sum(0 not in q for q in b)==13
    print('Literal 18-stage block, thirteen live physical weights on twelve scalar labels, all true row sums.',flush=True)
    return A,b

@cache
def parts(n,m=1):return [()] if not n else [(j,*v) for j in range(m,n+1) for v in parts(n-j,j)]

def replay(A,b):
    tt=[[]];taps=[];den=[];names=[];first=None
    for n in range(1,14):
        tt.append([]);bad=0
        for p in parts(n-1):
            for U in itertools.product(*[itertools.combinations_with_replacement(tt[j],p.count(j)) for j in sorted(set(p))]):
                t=tuple(j for w in U for j in w);x=[R(1)]*18
                for j in t:x=[a*b for a,b in zip(x,taps[j])]
                d=n*prod(den[j] for j in t);e=d*sum(a*u for a,u in zip(x,b))-1
                if n<=12:assert 0 in e,(n,t,e)
                if 0 not in e:
                    bad+=1
                    if first is None:
                        first=(n,t,e.str(16));print('First definite tree failure',first,'child trees',[names[j] for j in t],flush=True)
                tt[n].append(len(den));den.append(d);names.append('('+''.join(names[j] for j in t)+')' if n<13 else '')
                taps.append([sum(a*b for a,b in zip(row,x)) for row in A] if n<13 else None)
        print('order',n,'trees',len(tt[n]),'strictly nonzero residuals',bad,flush=True)
    assert first and first[0]==13

if __name__=='__main__':replay(*make())
