from functools import lru_cache
from hashlib import sha256
from math import prod
from pathlib import Path
from runpy import run_path

import sympy as S
from flint import arb as Ball, ctx

ctx.dps=240
Z,O=Ball(0),Ball(1)
Y=S.symbols("Y")
R=S.Rational
PTH=Path(__file__).resolve().parent.parent/"dirk14-degree-seven-half-trapezoid-old"
assert sha256((PTH/"SHA256SUMS").read_bytes()).hexdigest()==(
    "dd16c665a825f6554c46d432f0f6b9e9b2fdedead0cb5fc0d58447b46dd37e3b")
assert sha256((PTH/"replay.py").read_bytes()).hexdigest()==(
    "3aa73a7af444201adb1c3720134ba4af8f7b8825007df71e29804f6d15b7cd5f")
OLD=run_path(str(PTH/"replay.py"))


def b(a):
    q=S.Rational(a)
    return Ball(int(q.p))/int(q.q)


def nz(x):
    assert 0 not in x,x
    return x


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def ev(p,x):
    return sum(c*x**i for i,c in enumerate(p))


def im(p,j=0):
    return sum(c/(i+j+1)for i,c in enumerate(p))


def hull(xs):
    p=[O]
    for x in xs:
        a=[Z]*(len(p)+1)
        for i,c in enumerate(p):
            a[i]-=x*c
            a[i+1]+=c
        p=a
    return p


def prodp(p,q):
    r=[Z]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):
            r[i+j]+=a*b
    return r


def solve(A,b):
    n=len(b)
    A=[list(a)+[v]for a,v in zip(A,b)]
    for j in range(n):
        k=max(range(j,n),key=lambda i:abs(A[i][j]).lower())
        A[k],A[j]=A[j],A[k]
        d=nz(A[j][j])
        for k in range(j+1,n+1):
            A[j][k]/=d
        for i in range(n):
            if i!=j:
                v=A[i][j]
                for k in range(j+1,n+1):
                    A[i][k]-=v*A[j][k]
    return [v[-1]for v in A]


old=OLD["nine_and_copies"]()
c,h,g,A,pure=[old[k]for k in ("c","h","g","rows","pure")]
Xo=[1-x for x in c]
def cp(j):return [x**j for x in c]
def hp(j):return [x**j*y for x,y in zip(c,h)]
E=S.Matrix(list(zip(*([cp(j)for j in range(8)]+[hp(j)for j in range(3)]+[g])))).inv()[:8,:]
d=hp(3)
dp=E*S.Matrix(d)
assert dp[-1]!=0
rho=[a-f/7 for a,f in zip(OLD["act"](A,cp(6)),cp(7))]
adj=OLD["act"](A,d)
C6=E*S.Matrix(rho); C7=E*S.Matrix(adj)
assert S.Matrix([[rho[i],adj[i]]for i in pure[2:4]]).det()==R(-18253697,6785291755192320)
counts,oldranks=OLD["census"](c,h,g,A,pure)
assert counts[-1]==200 and oldranks[-5:]==[1,2,4,5,8]
assert S.Matrix.hstack(*[S.Matrix(hp(j)) for j in range(5)],S.Matrix(g)).rank()==6
print("Literal rational old bank: 200 rooted profiles, and two independent measured original sixth/marked primitive columns.",flush=True)
def ref(p):
    q=S.Poly(sum(u*(1-Y)**j for j,u in enumerate(p)),Y)
    return [b(q.nth(i))for i in range(q.degree()+1)]

B=S.Poly(S.prod(Y-Xo[i]for i in pure),Y)
ell=[-59053547896875,-36718620553125,-14536846996875,-3645181693125,
   595071343125,1784565186075,1801771787445,1469171612411]
def L(f):return sum(a*f.nth(j)for j,a in enumerate(ell))
def intq(p,j=0):return sum(a/(k+1+j)for (k,),a in p.terms())
xs=list(map(R,["1/16","1/8","1/4","3/4"]))
G=S.Poly(S.prod(Y-x for x in xs),Y)
def exactref(u):
    return S.Poly(sum(a*(1-Y)**j for j,a in enumerate(E*S.Matrix(u))),Y)
low=[]
for f in [exactref(d),exactref(hp(4))]+[
          S.Poly(Y**j,Y)-exactref([(1-x)**j for x in c])for j in range(8,13)]:
    q,r=S.div(f,B)
    assert r.is_zero and L(q)==0
    low.append(q)
assert S.Matrix([[u.nth(j)for j in range(8)]for u in low]).rank()==7
H=G*B
T=S.Matrix([[intq(H,i+j)for j in range(3)]for i in range(2)]+
            [[L(G*S.Poly(Y**j,Y))for j in range(3)]])
p=T.inv()*S.Matrix([-intq(H,3),-intq(H,4),-L(G*S.Poly(Y**3,Y))])
S3=S.Poly(Y**3+sum(x*Y**j for j,x in enumerate(p)),Y)
Q=G*S3
assert intq(Q*B)==intq(Q*B,1)==L(Q)==0
rest=[]
for (u,v),mu in S3.intervals(eps=R(1,10**115)):
    assert mu==1 and 0<u<v<1
    rest.append(b((u+v)/2)+Ball(0,b((v-u)/2).upper()))
assert len(rest)==3 and S3.discriminant()!=0
for x,(lo,hi) in zip(rest,((".404",".405"),(".590",".591"),(".957",".958"))):
    assert b(lo)<x<b(hi)
print("Exact degree-13 scalar hull with live three-by-three pivot and exact exceptional ell(Q7)=0.",flush=True)
XX=[Z]+[b(x)for x in xs[:3]]+rest[:2]+[b(xs[3]),rest[2]]
assert all(x<y for x,y in zip(XX,XX[1:]))
sites=[b(Xo[i])for i in pure]+XX[1:]
for i,x in enumerate(sites):
    for y in sites[:i]:nz(x-y)
weights=[]
for i,x in enumerate(sites):
    ca=hull(sites[:i]+sites[i+1:])
    weights.append(nz(im(ca)/nz(ev(ca,x))))
oldw=[Z]*12
for i,w in zip(pure,weights[:5]):oldw[i]=w
oldw[7]/=2
w=[oldw[7]]+weights[5:]
Qr=[hull(XX[1:i]+XX[i+1:]) for i in range(1,8)]
Qr_der=[ev(q,x)for q,x in zip(Qr,XX[1:])]
Bv=[ev([b(B.nth(j))for j in range(6)],x)for x in XX]
elld=[b(R(a,ell[0]))for a in ell]
T0=[Z]+[O/nz(x*y)for x,y in zip(Bv[1:],Qr_der)]
T1=[Z]+[dot(elld,q)/nz(x*y)for q,x,y in zip(Qr,Bv[1:],Qr_der)]
card=[hull(XX[:j]+XX[j+1:])for j in range(8)]
coeff=[nz(wi*ev(p,x))for wi,p,x in zip(w,card,XX)]
beta=[O/a for a in coeff]
pivot=nz(dot(T1,beta))
src=[ref(C6),ref(C7)]
R0=[]
for f in src:
    z=[-im(prodp(p,f))/c for p,c in zip(card,coeff)]
    a=-dot(T1,z)/pivot
    U=[u+a*b for u,b in zip(z,beta)]
    for j in range(7):
       assert 0 in dot([wi*x**j for wi,x in zip(w,XX)],U)+im(f,j)
    assert 0 in dot(T1,U)
    R0.append(U)
gamma,U=R0
assert 0 not in gamma[0] and 0 not in U[0]
for f in low[:2]:
    F=[ev([b(f.nth(j))for j in range(3)],x)*y for x,y in zip(XX,Bv)]
    assert 0 in dot(T1,F) and 0 in dot(T0,F)
print("Two actual moment-completed printed residuals have the true cardinal null pivot and are both annihilated by hat-theta.",flush=True)
# choose alpha=0 first; this is a degree-11 build, not an order-14 claim
def raw(alpha):
 pp=[[x**j for x in XX]for j in range(6)]
 G=[a*(w[1]*XX[1]**3/(6*nz(T1[1])))for a in T1]
 D0=[alpha*a for a in T1]
 s=[Z]*8
 T=[[Z]*8]
 def target(i,j,dd):
    return XX[i]**(j+1)/(j+1)+dd[i]/w[i]
 for i in (1,2):
    T.append(solve([p[:i+1]for p in pp[:i+1]],[target(i,0,D0),target(i,1,s),target(i,2,G)][:i+1])+[Z]*(7-i))
 D3=[w[i]*(dot(T[i],pp[3])-XX[i]**4/4)for i in (1,2)]
 p=solve([[T0[i],T1[i]]for i in (1,2)],D3)
 H=[p[0]*u+p[1]*v for u,v in zip(T0,T1)]
 for i in range(3,8):
    ix=[0,1,2,i]
    a=solve([[d[j]for j in ix]for d in pp[:4]],[target(i,j,v)for j,v in enumerate([D0,s,G,H])])
    row=[Z]*8
    for j,v in zip(ix,a):
       row[j]=v
    T.append(row)
 for j,v in enumerate([D0,s,G,H]):
    for i in range(8):
       assert 0 in w[i]*(dot(T[i],pp[j])-XX[i]**(j+1)/(j+1))-v[i]
 for i in range(8):
    assert all(T[i][j].is_zero()for j in range(i+1,8))
 if not alpha.is_zero():
    assert b("-.000680")<D0[1]<b("-.000679")
 for t in (D0,s,G,H):
    assert 0 in dot(t,[ev(ref(dp),x)for x in XX])
 M=[[w[i]*a/w[j]for j,a in enumerate(v)]for i,v in enumerate(T)]
 N=[list(row)for row in zip(*M)]
 return N

def assemble(alpha):
 N=raw(alpha)
 def Ec(f):
    return [ev([b(y)for y in f],O-x)for x in XX]
 def J(f):
    return [R(0)]+[v/(i+1)for i,v in enumerate(f)]
 lam=nz(b(dp[-1]))
 k6=[x+y for x,y in zip(gamma,Ec(C6))]
 ud=Ec(dp)
 k7=[(U[i]-Ec(J(dp))[i]+Ec(C7)[i]+dot(N[i],ud)-b(dp[-2])*k6[i])/lam
     for i in range(8)]
 tab=[[b(x)for x in row]+[Z]*(20-len(row))for row in A]
 oldcol=[[E[i,j]for i in range(8)]for j in range(12)]
 K=[[Ec(J(d))[i]-dot(N[i],Ec(d))+b(d[6])*k6[i]+b(d[7])*k7[i]for d in oldcol]
    for i in range(8)]
 tab.extend((K[i]+N[i][::-1])for i in range(7,-1,-1))
 c0=[b(x)for x in c]+[(O-x)for x in XX[::-1]]
 w0=oldw+w[::-1]
 assert all(tab[i][j].is_zero()for i in range(20)for j in range(i+1,20))
 assert all(0 in sum(a)-x for a,x in zip(tab,c0))
 for j in range(14):
    assert 0 in dot(w0,[x**j for x in c0])-O/(j+1)
 return tab,w0,c0

def census(A,wgt,n,tbad,lo,hi):
    @lru_cache(None)
    def phi(tree):
        if not tree:
            return (O,)*20
        return tuple(prod(v,start=O)for v in zip(*(act(k)for k in tree)))
    @lru_cache(None)
    def act(t):
        return tuple(dot(a,phi(t))for a in A)
    count=0
    for p in range(1,n+1):
        for q in OLD["trees"](p):
            e=dot(wgt,phi(q))-O/OLD["den"](q)
            assert 0 in e and abs(e).upper()<b("1e-95"),(p,q,e)
            count+=1
    assert OLD["size"](tbad)==n+1
    e=dot(wgt,phi(tbad))-O/OLD["den"](tbad)
    assert b(lo)<e<b(hi)
    print(f"All {count} original trees through size {n} enclosed. Strict original next-order error in ({lo},{hi}).",flush=True)

A2,b2,c2=assemble(Z)
census(A2,b2,11,((),(),(),(((),)*6,)),"-5.338829e-10","-5.338827e-10")
A3,b3,c3=assemble(b(R(1,10**6)))
census(A3,b3,9,(((),)*5+(((),()),),),"-5.620565e-9","-5.620563e-9")
