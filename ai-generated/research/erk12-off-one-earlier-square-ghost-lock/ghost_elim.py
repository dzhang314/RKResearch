"""Exact eliminant in the ghost shift after a required actual first-new-clock read."""
from itertools import permutations
from math import comb
from flint import fmpq, fmpq_poly, fmpq_mpoly_ctx, nmod_poly

Q=fmpq
C=fmpq_mpoly_ctx.get(('e','u'))
e,u=C.gens()
rho=[-6,105,-560,1260,-1260,462]
def pv(a,x):
    v=0
    for t in a[::-1]:v=v*x+t
    return v
E=pv(rho,e)
trimE=lambda p:p%E if not isinstance(p,int) else C.constant(p)
def add(f,g):
    return [a+b for a,b in zip(list(f)+[0]*max(0,len(g)-len(f)),list(g)+[0]*max(0,len(f)-len(g)),strict=True)]
def mul(f,g):
    w=[0]*(len(f)+len(g)-1)
    for i,a in enumerate(f):
      for j,b in enumerate(g):w[i+j]+=a*b
    return list(map(trimE,w))
def sc(f,a):return [trimE(v*a)for v in f]
def sx(x,n):
    W=[C.constant(1)]
    for _ in range(n):W=mul(W,[-x,1])
    return W
def de(f):return [j*a for j,a in enumerate(f)if j]
# j(X) is 462*J. Use exact monic quartic reduction for X.
j=[trimE(sum(rho[m]*e**(m-i-1)for m in range(i+1,6)))for i in range(5)]
jm=sc(j,Q(1,462))
def mod(f):
    f=list(f)+[0]*max(0,4-len(f))
    while len(f)>4:
        a=f.pop();k=len(f)-4
        for z in range(4):f[k+z]=trimE(f[k+z]-a*jm[z])
    return list(map(trimE,f))
def det(M):
    S0=C.constant(0);n=len(M)
    for p in permutations(range(n)):
        sg=(-1)**sum(p[i]>p[j]for i in range(n)for j in range(i+1,n))
        h=C.constant(sg)
        for i in range(n):h=trimE(h*M[i][p[i]])
        S0=trimE(S0+h)
    return S0
C0=[0]*5
for i in range(5):
    j_t=trimE(sum(comb(m,i)*j[m]*u**(m-i)for m in range(i,5)))
    C0=add(C0,sc(sx(u,i),j_t*(60//(i-5))))
aa=trimE(sum(C0))
B0=add(sc(add(j,sc(sx(u,4),-462)),5*aa),sc(de(C0),462*(1-u)**5))
assert not B0[-1]
B=B0[:4]
D=add(sc(de(B),sum(j)),sc(de(j),-sum(B)))
M=list(zip(*(mod([0]*k+B)for k in range(4)),strict=True))
den=det(M)
V=[]
for i in range(4):
    Ms=[list(m)for m in M]
    for k in range(4):Ms[k][i]=D[k]
    V.append(det(Ms))
v0,v1,v2,v3=V
num=trimE(462*v2-j[3]*v3);dd=trimE(462*v3)
G1=trimE((462*v1-j[2]*v3)*dd-j[3]*num*v3-num*num)
G0=trimE((462*v0-j[1]*v3)*dd*dd-j[2]*num*v3*dd-j[3]*num*num*v3-num**3)

def cols(f):
    dat=f.to_dict();d0,d1=f.degrees()
    return [fmpq_poly([dat.get((j,i),0)for j in range(d0+1)])for i in range(d1+1)]

K=fmpq_poly(rho)
def trim(f):
    while f and not f[-1]:f.pop()
    return f
def inv(f):
    g,x,u=f.xgcd(K);assert g==1
    return x
def part(a,b):
    a=list(a);x=inv(b[-1]);qs=[fmpq_poly()] * max(0,len(a)-len(b)+1)
    while len(a)>=len(b):
        j=len(a)-len(b)
        f=(a[-1]*x)%K;qs[j]=f
        for i,c in enumerate(b[:-1]):a[j+i]=(a[j+i]-f*c)%K
        a.pop();trim(a)
    return trim(qs),a
def gcd(a,b):
    while b:
        a,b=b,part(a,b)[1]
    x=inv(a[-1])
    return [(t*x)%K for t in a]

def proof():
    r=nmod_poly(rho,31)
    assert r.degree()==5
    x=nmod_poly([0,1],31);z=x
    for i in range(1,6):
        z=z.pow_mod(31,r)
        if i==1:assert (z-x).gcd(r)==1
    assert z==x
    assert G1.degrees()==(4,24) and G0.degrees()==(4,36)
    H=gcd(cols(G1),cols(G0))
    assert len(H)==17
    gg=gcd(H,cols(den))
    assert len(gg)==13
    G,left=part(H,gg)
    assert not left and G==[fmpq_poly([a])for a in (1,-4,6,-4,1)]
    assert gcd(G,cols(den))==[fmpq_poly([1])]
    print("Radau scale irreducible mod31; raw e-field gcd degree16, live determinant removes degree12;")
    print("remaining exact candidate (u-1)^4, NOT discarded by saturation.",flush=True)

if __name__=='__main__':proof()
