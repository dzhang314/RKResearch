import sympy as S
from math import prod
from itertools import permutations
from flint import arb,ctx
ctx.dps=215
Q=S.Rational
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


Yv=S.Symbol("T")
J7=[bb(a)for a in reversed(S.Poly(S.jacobi(7,1,1,2*Yv-1),Yv).monic().all_coeffs())]
dJ7=[j*a for j,a in enumerate(J7)if j]
RR=[]
for L,R in ((".05012099",".05012102"),(".16140684",".16140688"),(".31844125",".31844129"),
            (".49999998",".50000002"),(".68155871",".68155875"),
            (".83859312",".83859316"),(".94987898",".94987902")):
    if Q(L)<Q(1,2)<Q(R):
        check(pp(J7,O/2))
        nz(pp(dJ7,box(Q(L),Q(R))))
        RR.append(O/2)
    else:
        RR.append(root(lambda x:pp(J7,x),lambda x:pp(dJ7,x),L,R,148))
s,t,u,v,yy,zz,o=[RR[i]for i in (5,4,1,3,6,0,2)]
S4=[s,t,u,v]
X=[Z,s,t,u,v,yy,zz]
assert all(abs(x-y).lower()>bb(".049")for i,x in enumerate([Z,O]+RR)for y in ([Z,O]+RR)[i+1:])
F=solve(mat(X[:5],5),[yy**(j+1)/(j+1)for j in range(5)])+[Z]
assert all(abs(f).lower()>bb(".03")for f in F[:5])
wS=[nz(prod((x-y for j,y in enumerate(S4)if i!=j),start=O)*F[i+1])for i,x in enumerate(S4)]
def shape(theta):return [(O+theta*x)/w for x,w in zip(S4,wS,strict=True)]
def proper(X,b):
    return solve([[x**j for x in X]for j in range(1,len(X)+1)],b)
def shared3(h,nu):
    C=s*nu+s**3/(6*nz(h[0]))
    aa=s/2+nu*h[0]/s
    pp0,tt=proper([s,t],[t*t/2+nu*h[1],t**3/3+C*h[1]])
    ll=(u-s)/nz(t-s)
    As=(aa*s**3-s**4/4)/nz(h[0])
    At=(pp0*s**3+tt*t**3-t**4/4)/nz(h[1])
    L=proper([s,t,u],[u*u/2+nu*h[2],u**3/3+C*h[2],u**4/4+h[2]*(As+ll*(At-As))])
    ms=aa
    mt=(pp0*h[0]+tt*h[1])/h[1]
    gs=dot(L,h[:3])/nz(h[2])-(ms+ll*(mt-ms))
    return gs,[[Z],[s-aa,aa],[t-pp0-tt,pp0,tt],[u-sum(L,start=Z)]+L],As,At,ms,mt,C
def f0(theta):
    h=shape(theta)
    return shared3(h,Z)[0]*prod(h[:3],start=O)
sample=list(map(bb,(-1,0,1,2)))
coeff=solve([[q**j for j in range(4)]for q in sample],[f0(q)for q in sample])
for j in (3,4):check(pp(coeff,bb(j))-f0(bb(j)))
dc=[j*x for j,x in enumerate(coeff)if j]
theta=root(lambda x:pp(coeff,x),lambda x:pp(dc,x),"-1.48669541019","-1.48669541015",122)
assert bb("2.2e6")<pp(dc,theta)<bb("2.4e6")
g=shape(theta)
for H in g:nz(H)
base,_,*_=shared3(g,Z)
check(base)
check(shared3(g,O)[0]-base)
nu=-s*s/nz(4*g[0])
test,R,_,_,_,_,C=shared3(g,nu)
check(test)
h=[v*nu for v in g]
la=C/nz(nu)
check(la-s/3)
H=[Z]+h+[Z,Z]
D_j=lambda L,i,j:dot(L,[x**j for x in X[:len(L)]])-X[i]**(j+1)/(j+1)
un=lambda L,i,j:dot(L,[h*x**j for h,x in zip(H[:len(L)],X[:len(L)],strict=True)])
aff=lambda q,p,x:q+(x-s)*(p-q)/nz(t-s)
d3s=D_j(R[1],1,3)/nz(h[0]);d3t=D_j(R[2],2,3)/nz(h[1])
a1=un(R[1],1,0)/h[0];a2=un(R[2],2,0)/h[1]
d4row=[[x**j for x in S4]for j in (1,2,3)]+[h]
L=solve(d4row,[v*v/2+h[3],v**3/3+la*h[3],v**4/4+h[3]*aff(d3s,d3t,v),h[3]*aff(a1,a2,v)])
R+=[[v-sum(L,start=Z)]+L,F]
Jmat=mat(X,5)+[H,[a*b for a,b in zip(X,H,strict=True)]]
R.append(solve(Jmat,[zz**(j+1)/(j+1)for j in range(5)]+[Z,Z]))
assert all(len(L)==i+1 for i,L in enumerate(R))
for i,L in enumerate(R):
    check(D_j(L,i,0))
    check(D_j(L,i,1)-H[i])
    check(D_j(L,i,2)-la*H[i])
    check(D_j(L,i,3)-H[i]*aff(d3s,d3t,X[i]))
    check(un(L,i,0)-H[i]*aff(a1,a2,X[i]))
    if i in (5,6):
        check(D_j(L,i,4))
        check(un(L,i,1))
d4=[D_j(R[i],i,4)for i in range(1,5)]
gX=[un(R[i],i,1)for i in range(1,5)]
def det4(M):
    return sum(((-1)**sum(p[i]>p[j]for i in range(4)for j in range(i+1,4))*prod((M[i][p[i]]for i in range(4)),start=O)for p in permutations(range(4))),start=Z)
K=det4([[h[i],S4[i]*h[i],d4[i],gX[i]]for i in range(4)])
assert bb("-6.510e-7")<K<bb("-6.508e-7")
print("Four-share polarized height has a simple guarded real root; all seven literal reverse rows, four independent local target columns, two proper off rows live.")

G=[Z]+RR+[O]
W=[]
for i,x in enumerate(G):
    L=hull(G[:i]+G[i+1:])
    W.append(integ(L)/nz(pp(L,x)))
assert all(a>bb(".0138")for a in W)
newids=(0,6,5,2,4,7,1)
oldids=(8,6,5,2,4,3)
NN=[W[q]/2 if q in (6,5,2,4)else W[q]for q in newids]
OO=[W[q]/2 if q in (6,5,2,4)else W[q]for q in oldids]
XO=[G[q]for q in oldids]
for a,b in zip(X,[G[q]for q in newids],strict=True):check(a-b)
for j in range(16):check(dot(NN,[x**j for x in X])+dot(OO,[x**j for x in XO])-O/(j+1))
M=[[NN[i]*a/nz(NN[j])for j,a in enumerate(L)]for i,L in enumerate(R)]
Hw=[a*b for a,b in zip(NN,H,strict=True)]
for i,L in enumerate(M):
    for j in range(5):check(dot(L,[NN[k]*X[k]**j for k in range(i+1)])-NN[i]*X[i]**(j+1)/(j+1)-NN[i]*D_j(R[i],i,j))
    for j in (0,1):
        check(dot(L,[Hw[k]*X[k]**j for k in range(i+1)])-NN[i]*un(R[i],i,j))
        if i in (5,6):check(dot(L,[Hw[k]*X[k]**j for k in range(i+1)]))
print("Exact nine-site Lobatto split: sixteen true scalar moments, all physical weights positive, and actual raw weighted D0-D4/MH/M(XH) checks.")
