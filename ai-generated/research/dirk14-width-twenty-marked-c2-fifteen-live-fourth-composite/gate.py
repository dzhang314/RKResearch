#!/usr/bin/env python3
import sys
mode=sys.argv[1]
p=1237
a,u,v,z,y,r,k,lu=184,1202,1057,161,173,521,227,274
D=[1,-27,225,-825,1485,-1287,429]
xs=[z,y,r]
L=[1,k]

def I(a,b):
    return a*pow(b%p,-1,p)%p

def T(f):
    f=[c%p for c in f]
    while f and not f[-1]:
        f.pop()
    return f

def E(f,x):
    out=0
    for c in reversed(f):
        out=(x*out+c)%p
    return out

def A(f,g):
    q=[0]*max(len(f),len(g))
    for i,c in enumerate(f):q[i]+=c
    for i,c in enumerate(g):q[i]+=c
    return T(q)

def S(f,b):return T([b*c for c in f])

def M(f,g):
    if not f or not g:return []
    q=[0]*(len(f)+len(g)-1)
    for i,x in enumerate(f):
        for j,y in enumerate(g):q[i+j]+=x*y
    return T(q)

def prod(q):
    out=[1]
    for b in q:out=M(out,[-b,1])
    return out

def div(f,g):
    f=T(f); q=[0]*max(0,len(f)-len(g)+1)
    while len(f)>=len(g):
        k0=len(f)-len(g);z0=I(f[-1],g[-1]);q[k0]=z0
        for i,x in enumerate(g):f[k0+i]-=z0*x
        f=T(f)
    return T(q),f

def J(f):return T([0]+[I(c,i+1) for i,c in enumerate(f)])

def der(f):return T([i*x for i,x in enumerate(f)][1:])

def lag(x,y):
    out=[]
    for i,xi in enumerate(x):
        den=prod(x[:i]+x[i+1:])
        out=A(out,S(den,I(y[i],E(den,xi))))
    return out

def solve(mat,b):
    mat=[[x%p for x in row]+[y%p] for row,y in zip(mat,b)]
    n=len(mat)
    for j in range(n):
        hit=next(i for i in range(j,n) if mat[i][j])
        mat[j],mat[hit]=mat[hit],mat[j]
        row=[I(y,mat[j][j]) for y in mat[j]]
        mat[j]=row
        for i in range(n):
            if i!=j:
                c=mat[i][j]
                mat[i]=[(x-c*y)%p for x,y in zip(mat[i],row)]
    return [q[-1] for q in mat]

def interp(x,y):
    if mode=='fast':return lag(x,y)
    return T(solve([[pow(c,j,p) for j in range(len(x))] for c in x],y))

def det(mat):
    mat=[[n%p for n in row] for row in mat]
    d=1
    for j in range(len(mat)):
        hit=next((i for i in range(j,len(mat)) if mat[i][j]),None)
        if hit is None:return 0
        if hit!=j:
            mat[j],mat[hit]=mat[hit],mat[j]
            d=-d
        c=mat[j][j]
        d=d*c%p
        for i in range(j+1,len(mat)):
            b=I(mat[i][j],c)
            mat[i]=[(x-b*y)%p for x,y in zip(mat[i],mat[j])]
    return d%p

def ell(f):return (lu*E(f,u)+E(f,v))%p

def mon(n):return [0]*n+[1]

P,rm=div(D,[-a,1])
assert not rm and E(der(D),a)
assert len({0,a,u,v,z,y,r})==7
m=[ell(mon(i)) for i in range(7)]
assert (2*m[3]-3*z*m[2]+z*z*m[1])%p==0
assert (z-2*y)%p and (m[2]-z*m[1])%p
for t in xs:
    assert E(P,t)*E(L,t)%p
def w(x):return I(-E(P,x),E(L,x))

lz=I(-z**3,6*(m[2]-z*m[1]))
if mode=='fast':
    ly=I(lz*y**3*(2*z-y),z**3*(2*y-z))
else:
    Q2=M([0,1],prod([z,y]))
    ly=I(E(J(Q2),y),ell(Q2))
Mb=interp([z,y],[I(lz,w(z)),I(ly,w(y))])

if mode=='fast':
    r4z=(lz*(m[4]-z*m[3])+I(z**5,20))%p
    r4y=(ly*(m[4]-(z+y)*m[3]+z*y*m[2])+I(y**4*(3*y-5*z),60))%p
    Nb=interp([z,y],[I(r4z,w(z)),I(r4y,w(y))])
else:
    # Reconstruct each original early exterior row on its actual prefix.
    H_u=I(u**3,6)
    H_v=-lu*H_u%p
    A32=I(H_v-I(v**3,6),u*(u-v))
    A33=I(v*v-2*u*A32,2*v)
    assert (A32*u*u+A33*v*v-I(v**3,3))%p==H_v
    assert (lu*H_u+H_v)%p==0
    rows=[]
    for j,x in enumerate(xs):
        axis=w(x)*E(Mb,x)%p
        clocks=[0]+xs[:j+1]
        weights=solve([[pow(c,n,p) for c in clocks] for n in range(len(clocks))],
                      [I(x**(n+1),n+1)-axis*m[n] for n in range(len(clocks))])
        def evm(n):
            return (axis*m[n]+sum(t*pow(c,n,p) for t,c in zip(weights,clocks)))%p
        assert all((evm(n)-I(x**(n+1),n+1))%p==0 for n in range(4))
        rows.append((clocks,weights,(evm(4)-I(x**5,5))%p,(evm(5)-I(x**6,6))%p))
    Nb=interp([z,y],[I(rows[j][2],w(c)) for j,c in enumerate([z,y])])
    assert (w(r)*E(Nb,r)-rows[2][2])%p==0

V2=M([0,1],prod([z,y]))
X2=M([0,1],V2)
J3=A(J(X2),S(M([0,1],J(V2)),-1))
D3=A(M(Mb,[ell(X2),-ell(V2)]),S(Nb,-1))
H3=A(M(L,J3),M(P,D3))
assert E(H3,r)==0 and E(der(H3),r)
print(f'earlier clean root and literal third primitive: derivatives {E(der(D),a)}, {E(der(H3),r)}')

f=interp([0]+xs,[0]+[w(c) for c in xs])
kf=(f+[0]*4)[3]
xf=M([0,1],f)
if mode=='fast':
    T0=interp(xs,[I(E(J(f),c),w(c))-E(Mb,c)*ell(f) for c in xs])
    T1=interp(xs,[I(E(J(xf),c),w(c))+kf*E(Nb,c)-E(Mb,c)*ell(xf) for c in xs])
    vals=[]
    for j,x in enumerate(xs):
        nodes=[0]+xs[:j+1]
        h=interp(nodes,[pow(c,5,p) for c in nodes])
        r5=(E(J(h),x)+w(x)*E(Mb,x)*(m[5]-ell(h))-I(x**6,6))%p
        vals.append(I(r5,w(x)))
else:
    def from_rows(j,n):
        clocks,weights,_,_=rows[j]
        return sum(t*pow(c,n,p)*w(c) for c,t in zip(clocks,weights) if c)%p
    T0=interp(xs,[I(from_rows(j,0),w(c)) for j,c in enumerate(xs)])
    T1=interp(xs,[I(from_rows(j,1),w(c)) for j,c in enumerate(xs)])
    vals=[I(rows[j][3],w(c)) for j,c in enumerate(xs)]
Sb=interp(xs,vals)
Rg=A(A(M([0,1],T0),S(T1,-1)),A(M(Mb,[-ell(xf),ell(f)]),S(Nb,kf)))
Hc,rm=div(A(M(P,Rg),M(L,J(J(f)))),prod(xs))
assert not rm
V3=M([0,1],prod(xs));X3=M([0,1],V3)
J4=A(J(X3),S(M([0,1],J(V3)),-1))
D4=A(A(M(Mb,[ell(X3),-ell(V3)]),S(Sb,-1)),S(M([-sum(xs),-1],Nb),-1))
Hs,rm=div(A(M(L,J4),M(P,D4)),prod(xs))
assert not rm
assert Hs==[1207,916,1034,967,1176] and Hc==[439,374,360,934,289,828]
if mode=='fast':
    left,right=Hc,Hs
    while right:
        left,right=right,div(left,right)[1]
    assert len(left)==1
else:
    sy=[]
    for f,g in ((Hs,Hc),(Hc,Hs)):
        for i in range(len(g)-1):
            sy.append([0]*i+f+[0]*(len(g)-2-i))
    assert len(sy)==9 and all(len(row)==9 for row in sy)
    assert det(sy)
print(f'nonzero full-degree independent live fourth at {p}: scalar {Hs}; composite {Hc}; gcd 1')
assert (max(4+4,3+5),max(1+5,3+1,4+2),1+1)==(8,6,2)
assert max(2+8,1+5+6,10+2)==12
print('all-prefix quadratic budgets: reduced degree 8, or 7 when an exterior origin precedes the fourth')
