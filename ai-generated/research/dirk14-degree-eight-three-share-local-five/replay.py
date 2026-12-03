import sympy as S
from math import prod
from flint import arb,ctx
ctx.dps=215
Q=S.Rational
Y=S.Symbol("Y")
F=lambda x,y:3*Y*Y-5*(x+y)*Y+10*x*y
SS=list(map(Q,(1,2,3)))
s,t,u=SS
hats=[S.cancel(x*(x-Y)/F(y,z))for x,y,z in ((s,t,u),(t,s,u),(u,s,t))]
def symbolic(nu):
    def rsolve(X,b):
        return list(S.Matrix([[x**j for x in X]for j in range(1,len(X)+1)]).inv()*S.Matrix(b))
    la=s*nu+s**3/(6*hats[0])
    a=s/2+nu*hats[0]/s
    p,d=rsolve([s,t],[t*t/2+nu*hats[1],t**3/3+la*hats[1]])
    rr=(u-s)/(t-s)
    rs=(a*s**3-s**4/4)/hats[0]
    rt=(p*s**3+d*t**3-t**4/4)/hats[1]
    L=rsolve([s,t,u],[u*u/2+nu*hats[2],u**3/3+la*hats[2],u**4/4+hats[2]*(rs+rr*(rt-rs))])
    mt=(p*hats[0]+d*hats[1])/hats[1]
    return S.cancel(sum(x*y for x,y in zip(L,hats,strict=True))/hats[2]-(a+rr*(mt-a)))
cube=6*Y**3-45*Y*Y+110*Y-90
ss0=symbolic(Q(0))
assert S.cancel(symbolic(Q(1))-ss0)==0
assert S.cancel(ss0-2*Y**2*cube**2/(3*(Y-3)*(Y-2)*(Y-1)*F(2,3)*F(1,3)*F(1,2)))==0
assert S.expand(S.Poly(Y*(Y-1)*(Y-2)*(Y-3),Y).integrate().as_expr()-Y**2*cube/30)==0
print("Three-share amplitude cancels exactly; the first proper off geometry is the literal cubic square.")

Z,O=arb(0),arb(1)
def bb(x):
    r=Q(x)
    return arb(int(r.p))/int(r.q)
def nz(x):
    assert 0 not in x,x
    return x
def check(x):assert 0 in x and abs(x).upper()<bb("1e-69"),x
def box(lo,hi):return bb((lo+hi)/2)+arb(0,bb((hi-lo)/2).upper())
def dot(a,b):return sum((x*y for x,y in zip(a,b,strict=True)),start=Z)
def pp(f,x):return sum((a*x**j for j,a in enumerate(f)),start=Z)
def integ(f,x=O):return sum((a*x**(j+1)/(j+1)for j,a in enumerate(f)),start=Z)
def hull(X):
    h=[O]
    for t in X:h=[a-t*b for a,b in zip([Z]+h,h+[Z],strict=True)]
    return h
def mat(X,n):return [[x**j for x in X]for j in range(n)]
def solve(A,b):
    W=[list(L)+[f]for L,f in zip(A,b,strict=True)]
    n=len(W)
    for j in range(n):
        ix=[r for r in range(j,n)if 0 not in W[r][j]]
        assert ix
        r=max(ix,key=lambda i:abs(W[i][j]).lower())
        W[j],W[r]=W[r],W[j]
        m=nz(W[j][j]);W[j]=[x/m for x in W[j]]
        for i in range(n):
            if i!=j:
                m=W[i][j];W[i]=[x-m*y for x,y in zip(W[i],W[j],strict=True)]
    return [L[-1]for L in W]
def det3(M):
    return sum((M[0][i]*(M[1][(i+1)%3]*M[2][(i+2)%3]-M[1][(i+2)%3]*M[2][(i+1)%3])for i in range(3)),start=Z)
def root(f,df,L,H,n):
    lo,hi=map(Q,(L,H))
    nz(df(box(lo,hi)))
    s=O if nz(f(bb(lo)))>0 else -O
    assert s*nz(f(bb(hi)))<0
    while hi-lo>Q(1,10**n):
        m=(lo+hi)/2
        if s*nz(f(bb(m)))>0:lo=m
        else:hi=m
    r=box(lo,hi);check(f(r))
    return r

Y0=root(lambda x:6*x**3-45*x*x+110*x-90,lambda x:18*x*x-90*x+110,
        "3.42991260250","3.42991260253",145)
ss=bb(Q(7,60))
s,t,u,v=ss,2*ss,3*ss,ss*Y0
X=[Z,s,t,u,v]
f=solve(mat(X[:4],4),[v**(j+1)/(j+1)for j in range(4)])+[Z]
for j in range(5):check(dot(f,[x**j for x in X])-v**(j+1)/(j+1))
assert all(f[i]>bb(".038")for i in (0,1,2,3))
hvals=[O/nz(f[i]*prod((X[i]-X[j]for j in (1,2,3)if i!=j),start=O))for i in (1,2,3)]
nu=-s*s/nz(4*hvals[0])
H=[Z]+[nu*t0 for t0 in hvals]+[Z]
la=s/3
ds=s/4
R=[[Z],[s-ds,ds]]
p,d=solve([[s,t],[s*s,t*t]],[t*t/2+H[2],t**3/3+la*H[2]])
R.append([t-p-d,p,d])
lin=(u-s)/nz(t-s)
dj=lambda L,k,j:dot(L,[x**j for x in X[:len(L)]])-X[k]**(j+1)/(j+1)
g0=dj(R[1],1,3)/nz(H[1])
g1=dj(R[2],2,3)/nz(H[2])
q=solve([[x**j for x in (s,t,u)]for j in (1,2,3)],
        [u*u/2+H[3],u**3/3+la*H[3],u**4/4+(g0+lin*(g1-g0))*H[3]])
R+=[[u-sum(q,start=Z)]+q,f]
assert all(len(L)==i+1 for i,L in enumerate(R))
for i,L in enumerate(R):
    check(dj(L,i,0))
    check(dj(L,i,1)-H[i])
    check(dj(L,i,2)-la*H[i])
    check(dj(L,i,3)-H[i]*(g0+(X[i]-s)*(g1-g0)/(t-s)))
gH=[dot(L,H[:len(L)])for L in R]
g0=gH[1]/nz(H[1]);g1=gH[2]/nz(H[2])
for i in range(5):check(gH[i]-H[i]*(g0+(X[i]-s)*(g1-g0)/(t-s)))
check(dot(f,[h*x for h,x in zip(H,X,strict=True)]))
assert all(abs(H[i]).lower()>bb(".003")for i in (1,2,3))
d4=[dj(R[i],i,4)for i in range(5)]
assert bb("-1.927e-10")<det3([[H[i],X[i]*H[i],d4[i]]for i in (1,2,3)])<bb("-1.926e-10")
check(d4[4])
print("Five literal normalized reverse rows and actual D0-D4, Mh and M(Xh) checks, full three-share grade-nine rank.")

# Four precise new fits come from one signed degree-eight Jacobi hull.
P4=hull([s,t,u,v])
M4=[integ([Z]*(j+1)+P4)-integ([Z]*(j+2)+P4)for j in range(8)]
Q4=solve([[M4[i+j]for j in range(4)]for i in range(4)],[-x for x in M4[4:]])+[O]
df=[j*a for j,a in enumerate(Q4)if j]
roots=[root(lambda z:pp(Q4,z),lambda z:pp(df,z),L,U,116)for L,U in
       ((".0487704",".0487709"),(".6115528",".6115534"),
        (".7994923",".7994928"),(".9370148",".9370154"))]
G=[Z,s,t,u,v]+roots+[O]
assert all(abs(a-b).lower()>bb(".048")for i,a in enumerate(G)for b in G[i+1:])
W=[]
for i,t0 in enumerate(G):
    L=hull(G[:i]+G[i+1:])
    W.append(integ(L)/nz(pp(L,t0)))
assert all(abs(w).lower()>bb(".014")for w in W)
newids=(0,1,2,3,4,5,6)
oldids=(9,1,2,3,7,8)
nn=[W[i]/2 if i in (1,2,3)else W[i]for i in newids]
ww=[W[i]/2 if i in (1,2,3)else W[i]for i in oldids]
XX=[G[i]for i in newids]
XO=[G[i]for i in oldids]
for j in range(14):check(dot(nn,[a**j for a in XX])+dot(ww,[a**j for a in XO])-O/(j+1))
assert all(0 not in b for b in nn+ww)
M=[[nn[i]*v/nz(nn[j])for j,v in enumerate(L)]for i,L in enumerate(R)]
for j in range(5):
    for i in range(5):
        res=dot(M[i],[nn[k]*XX[k]**j for k in range(i+1)])-nn[i]*XX[i]**(j+1)/(j+1)
        check(res-nn[i]*dj(R[i],i,j))
for j in (0,1):
    mh=dot(M[4],[nn[i]*H[i]*XX[i]**j for i in range(5)])
    check(mh)
assert W[3]<bb("-.0542") and all(w>bb(".014")for i,w in enumerate(W)if i!=3)
print("Genuine old/new physical split: all fourteen true scalar conditions and individually live signed weights; no old tableau assumed.")
