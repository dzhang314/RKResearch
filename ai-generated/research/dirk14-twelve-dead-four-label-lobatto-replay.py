#!/usr/bin/env python3
# Finite-field certificate for the four-dead-label Lobatto bootstrap.
from itertools import combinations
from math import comb, prod

p=1237
D=[1,-27,225,-825,1485,-1287,429]
roots=[184,435,507,731,803,1054]
assert all(p%d for d in range(2,36))
assert all(j%p for j in range(1,8)) and D[-1]%p
assert [sum(c*comb(i,j)*(-1)**j for i,c in enumerate(D) if i>=j)
        for j in range(len(D))]==D  # D(1-y)=D(y)
def ev(poly,x):
    y=0
    for c in poly[::-1]: y=(x*y+c)%p
    return y
assert len(set(roots+[1]))==7 and all(roots) and all(ev(D,r)==0 for r in roots)
assert ev(D,0)==ev(D,1)==1
def conv(f,g):
    c=[0]*(len(f)+len(g)-1)
    for i,v in enumerate(f):
        for j,w in enumerate(g):
            c[i+j]=(c[i+j]+v*w)%p
    return c
X=roots+[1]
expect=[1192,787,994,395]
for k,e in zip(range(2,6),expect):
    vals=[]
    for u in X:
        for prior in combinations([v for v in X if v!=u], k-1):
            f=[0,1]
            for v in prior+(u,):
                f=conv(f,[-v,1])
            vals.append(ev([0]+[v*pow(i+1,-1,p)%p for i,v in enumerate(f)],u))
    assert len(vals)==7*comb(6,k-1) and all(vals)
    assert prod(vals)%p==e
    print("tuple size",k,"nonzero residues",len(vals),"product",e)

# Grade-seven scalar hull at the pinned nonzero-pool four-late cut.
# The prefix above is the original length guard; use the same split place.
from itertools import permutations

def hull(nodes):
    f=[1]
    for x in nodes:
        f=conv(f,[-x,1])
    return f

def inv(x):
    return pow(x % p,-1,p)

def J(f):
    return [0]+[c*inv(j+1)%p for j,c in enumerate(f)]

def card(nodes):
    out={}
    for x in nodes:
        f=hull(y for y in nodes if y!=x)
        q=inv(ev(f,x))
        out[x]=[q*c%p for c in f]
    return out

def det(rows):
    rows=[[v%p for v in row] for row in rows]
    out=1
    for j in range(len(rows)):
        i=next((i for i in range(j,len(rows)) if rows[i][j]),None)
        if i is None:
            return 0
        if i!=j:
            rows[i],rows[j],out=rows[j],rows[i],-out
        row=rows[j]
        out=out*row[j]%p
        z=inv(row[j])
        for i in range(j+1,len(rows)):
            q=rows[i][j]*z%p
            rows[i]=[(a-q*b)%p for a,b in zip(rows[i],row)]
    return out

cc,cp,wg=[0,0],[1,1],[1,1]
qc,qp=[0,0],[1,1]
for h,r in permutations(roots,2):
    S=[x for x in roots if x not in (h,r)]+[1]
    omega={x:ev(J(f),r) for x,f in card([0,r,*S]).items()}
    L=card([0,*S])
    Jtab={x:J(f) for x,f in L.items()}
    JH=J(hull([0,*S]))
    C={x:ev(JH,x) for x in S}
    assert all(omega[x] for x in S) and all(C.values())
    for a,b in combinations(S,2):
        k=int(1 in (a,b))
        fa,fb=inv(omega[a]*(a-b)),inv(omega[b]*(b-a))
        wg[k]=wg[k]*omega[a]*omega[b]%p
        Jf=J([(fa*u+fb*v)%p for u,v in zip(L[a],L[b])])
        for x,y in combinations([x for x in S if x not in (a,b)],2):
            v=(ev(Jf,x)*C[y]-ev(Jf,y)*C[x])%p
            assert v, (h,r,a,b,x,y)
            cc[k]+=1
            cp[k]=cp[k]*v%p

    for psi in S:
        U=[x for x in S if x!=psi]
        other={x:hull(-t for t in U if t!=x)[::-1] for x in U}
        F=[[0]*5 for k in (0,1)]
        for y in U:
            den=inv(C[y]*ev(hull(t for t in U if t!=y),y))
            for x in U:
                val=((ev(Jtab[x],y)-omega[x]*inv(omega[psi])*ev(Jtab[psi],y))
                     *C[x]*den)%p
                coef=conv([1,y],other[x])
                for k in (0,1):
                    F[k]=[(a+pow(y,k,p)*val*b)%p for a,b in zip(F[k],coef)]
        v=det([[0]*j+f+[0]*(3-j) for f in F for j in range(4)])
        assert v, (h,r,psi,F)
        k=int(psi==1)
        qc[k]+=1
        qp[k]=qp[k]*v%p

assert cc==[540,360] and cp==[797,528] and wg==[1103,1098]
assert qc==[120,30] and qp==[362,7]
print("DIRK14 grade-seven scalar hull:",cc,cp,wg)
print("DIRK14 grade-seven dead-kernel quartics:",qc,qp)

# Stage-seven repeated origin after the third roots clock.
# Reuse the split 1237 grade-seven scalar hull helpers.
def dot(xs,ys):
    return sum(x*y for x,y in zip(xs,ys)) % p

def tap(nodes,x,d,e=0):
    return {y:(ev(J(c),x)+c[2]*d+(c[3] if len(c)>3 else 0)*e) % p
            for y,c in card(nodes).items()}

count, product, guard = 0, 1, 1
for a,u,v,w in permutations(roots,4):
    g = lambda x:(5*x*x-5*a*x+a*a) % p
    T = {x:(x-a)*g(x) % p for x in (u,v,w)}
    assert all(T.values())
    guard = guard*T[u]*T[v]*T[w] % p
    du = u**3*inv(6) % p
    dv,dw = [du*T[x]*inv(T[u]) % p for x in (v,w)]
    assert du and dv and dw
    d = {0:0,u:du,v:dv,w:dw}
    ivu = inv(v-u)
    eu,ee = 3*u*inv(2) % p,(u+v+v**3*(v-2*u)*inv(12*dv)) % p
    ew = (eu*(v-w)+ee*(w-u))*ivu % p
    bv = tap((0,u,v),v,dv)
    zu,zv = u*inv(2) % p,dot(bv.values(),[d[x] for x in bv])*inv(dv) % p
    zw = (zu*(v-w)+zv*(w-u))*ivu % p
    bw = tap((0,u,v,w),w,dw,ew*dw)
    delta = (dot(bw.values(),[d[x] for x in bw])*inv(dw)-zw) % p
    assert delta, (a,u,v,w)
    count += 1
    product = product*delta % p
assert (count,product,guard) == (360,640,1012)
print("pinned stage-seven repeated origin:",count,product,guard)
