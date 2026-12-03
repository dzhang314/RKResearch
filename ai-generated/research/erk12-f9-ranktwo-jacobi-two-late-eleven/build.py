"""Actual six early directions, their guarded causal interpolation, and physical rows."""
from root import *
X,T,la,nu0,phi0,targetQ,targetN,beta0,d00,d01,a50=contract(False)
def jetr(xs):
    f=[o]
    for x in xs:
        g=[z]*(len(f)+1)
        for i,a in enumerate(f):g[i]-=a*x;g[i+1]+=a
        f=g
    return f
def dot(a,b):return sum((x*y for x,y in zip(a,b,strict=True)),z)
def ar(f):return list(map(cb,f))
def e(f,x):return Pval(ar(f),x)
def eq(a,b):
    q=a-b
    assert q.contains(0)and abs(q)<ab("1e-30"),q
xx=X+[o]
T=[o-y for y in xx]
nodes=[z,o,ab("1/2"),*X]
L=[]
for j,y in enumerate(nodes):
    g=jetr(nodes[:j]+nodes[j+1:])
    L.append(intb(g)/Pval(g,y))
la=L[3:]+[ab("1/8")]
L[1]-=la[-1]
assert all(abs(v)>ab(".08")for v in la[:8])
raw_k=[e(K3,y)for y in X]
H0=[[e(h,a)for a in xx]for h in H]
Gh=[[g*(e(v[:4],a)+cb(v[4])/(a-cb(zeta)))for g,a in zip(raw_k,X,strict=True)],
    [g*e(fstar,a)for g,a in zip(raw_k,X,strict=True)]]
for h,v0 in zip(H,Gh,strict=True):
    v0.append((cb(integ(J(h)))-dot(la[:8],v0))/la[8])
    for j in range(6):eq(dot(v0,[l*x**j for l,x in zip(la,T,strict=True)]),cb(integ(tmark(J(h),j))))
    eq(v0[0],z)
eq(Gh[0][1]*H0[1][0],Gh[1][1]*H0[0][0])
r=ab("1/5");t=o-r
a=T[7];b0=2*t*a/3
N=[]
for j,xj in enumerate(X):
    N.append((xj-cb(zeta))/(raw_k[j]*Pval(jetr(X[:j]+X[j+1:]),xj)))
nu=[x*(la[7]*a*a/(2*t*N[7]))for x in N]+[z]
Eh0,Eh1=H0
D2=Eh0[0]*Eh1[1]-Eh1[0]*Eh0[1]
assert not D2.contains(0)
def tw(u,v):return [(u*Eh1[1]-v*Eh0[1])/D2,(Eh0[0]*v-Eh1[0]*u)/D2]
lamW=[[l*x**j for l,x in zip(la,T,strict=True)]for j in range(4)]
Phi=[[l*x-u for l,x,u in zip(la,T,nu,strict=True)],
     [l*x*x/2-t*u for l,x,u in zip(la,T,nu,strict=True)],
     [l*x*x*x/3-b0*u for l,x,u in zip(la,T,nu,strict=True)]]
Q=arb_mat([r[6:]for r in lamW[:3]])
assert not Q.det().contains(0)
raw0=[[z]*9 for _ in range(6)]
raw0[1][0]=Gh[0][1]/Eh0[0]
for i in range(2,6):
    raw0[i][:2]=tw(Gh[0][i],Gh[1][i])
Sdirs=[]
for i in range(3,6):
    for j in range(2,i):
        d=[[z]*9 for _ in range(6)]
        d[i][j]=o
        d[i][:2]=tw(-Eh0[j],-Eh1[j])
        Sdirs.append(d)
assert len(Sdirs)==6
def complete(A,base):
    B=[r[:]for r in A]+[[z]*9 for _ in range(3)]
    for j in range(6):
        Z=[(P[j]if base else z)-dot(w[:6],[r[j]for r in A])
           for w,P in zip(lamW[:3],Phi,strict=True)]
        s=Q.solve(arb_mat([[v]for v in Z]))
        for i in range(3):B[6+i][j]=s[i,0]
    if base:
        B[7][6]=Phi[1][6]/lamW[1][7]
        B[8][6]=(Phi[0][6]-lamW[0][7]*B[7][6])/lamW[0][8]
        B[8][7]=Phi[0][7]/lamW[0][8]
    return B
B0=complete(raw0,True)
SD=[complete(b,False)for b in Sdirs]
def apply(w,B,f):return dot(w,[dot(b,f)for b in B])
assert all((a-b).contains(0)for a,b in zip(nu,nu0,strict=True))
for F,G in zip(Phi,phi0,strict=True):
    assert all((a-b).contains(0)for a,b in zip(F,G,strict=True))
def cov(a,B):return [dot(a,w)for w in zip(*B,strict=True)]
W3=lamW[3]
cq,nq=cov(W3,B0),cov(nu,B0)
delta=[z]*6
for j,inds in ((2,(1,3)),(3,(2,4))):
    Mp=arb_mat([[cov(a,SD[i])[j]for i in inds]for a in (W3,nu)])
    assert not Mp.det().contains(0)
    ans=Mp.solve(arb_mat([[targetQ[j]-cq[j]],[targetN[j]-nq[j]]]))
    for i,k in zip(inds,range(2),strict=True):delta[i]=ans[k,0]
delta[5]=(targetQ[4]-cq[4])/cov(W3,SD[5])[4]
B=[[a+sum((delta[k]*SD[k][i][j]for k in range(6)),z)for j,a in enumerate(row)]
   for i,row in enumerate(B0)]
for row,target in ((cov(W3,B),targetQ),(cov(nu,B),targetN)):
    for a,b0 in zip(row,target,strict=True):eq(a,b0)
for w,p in zip(lamW[:3],Phi,strict=True):
    for j in range(9):eq(dot(w,[b[j]for b in B]),p[j])
for i in range(9):
    assert all(B[i][j]==z for j in range(i,9))
    for h,g in zip(H0,Gh,strict=True):eq(dot(B[i],h),g[i])
assert all(any(not (v0-(rp[j]if j<len(rp)else z)).contains(0)
               for j,v0 in enumerate(ri))for i,ri in enumerate(B)for rp in B[:i])
print("Actual causal last-three-row Vandermonde, strict first two reads, full high images")
tap=-t/la[8]
old=2
D=[list(map(ab,C))for C in Dz]
def evalpoly(f,x):return Pval(f,x)
cols=list(zip(*D,strict=True))
E=[[evalpoly(f,x)for x in xx]for f in cols]
JE=[[evalpoly([z]+[a/(j+1)for j,a in enumerate(f)],x)for x in xx]for f in cols]
A=[list(map(ab,a))for a in Az]
for i,row in enumerate(B):
    if i==8:
        F0=list(map(ab,Az[old]))+[z]*(9-len(Az[old]))
        A.append([a+dot(nu,v)for a,v in zip(F0,E,strict=True)]+[-v for v in nu[:8]])
    pre=[v[i]-dot(row,u)for v,u in zip(JE,E,strict=True)]
    if i==8:pre[old]-=tap
    A.append(pre+row[:i]+([tap]if i==8 else []))
b=[z]*9+la[:8]+[-o,la[8]]
b[0],b[7],b[8]=L[0],L[2],L[1]
b[old]=o
assert [len(a)for a in A]==list(range(19))
for row,x in zip(A,list(map(ab,c0))+X+[r,o],strict=True):eq(sum(row,z),x)
assert all(any(not (v-(pp[j]if j<len(pp)else z)).contains(0)
               for j,v in enumerate(rr))for i,rr in enumerate(A)for pp in A[:i])
print("Nineteen distinct physical strict rows reconstructed")
