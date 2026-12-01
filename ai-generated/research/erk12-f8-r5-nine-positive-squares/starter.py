"""Actual F8/R5 nine-scalar causal square and crossed-size-six entrance."""
from quad import *
from math import prod
from itertools import product
from front import V,profile
def dot(u,v):return sum((a*b for a,b in zip(u,v,strict=True)),Z)
def mvec(A,u):return [sum((a*b for a,b in zip(r,u)),Z) for r in A]
def poly(A,B):
    v=[Z]*(len(A)+len(B)-1)
    for i,a in enumerate(A):
        for j,b in enumerate(B):v[i+j]+=a*b
    return v
def nd(A):
    b=[O]
    for a in A:b=poly(b,[-K(a),O])
    return b
def intg(poly,x=O):return sum((p*x**(j+1)/(j+1)for j,p in enumerate(poly)),Z)
def ev(A,x):
    s=Z
    for a in A[::-1]:s=s*x+a
    return s
def refs(i,n):return [K(j==i)for j in range(n)]
def eqs(A,B,seed=None):
    n=len(A[0]);X=[a+[b]for a,b in zip(A,B,strict=True)]
    j=0;piv=[]
    for k in range(n):
        i=next((i for i in range(j,len(X))if X[i][k]),None)
        if i is None:continue
        X[j],X[i]=X[i],X[j]
        t=X[j][k];X[j]=[w/t for w in X[j]]
        for i,row in enumerate(X):
            if i!=j and row[k]:X[i]=[a-row[k]*b for a,b in zip(row,X[j])]
        piv.append(k);j+=1
        if j==len(X):break
    if any(row[-1]for row in X[j:]):return None,len(piv)
    c=[Z]*n if seed is None else list(seed)
    free=[i for i in range(n) if i not in piv]
    for j,k in enumerate(piv):
        c[k]=X[j][-1]-sum((X[j][i]*c[i]for i in free),Z)
    assert all(dot(a,c)==b for a,b in zip(A,B))
    return c,len(piv)
def inv(A):
    rows=list(zip(*(eqs(A,refs(i,len(A)))[0]for i in range(len(A)))))
    return [list(a)for a in rows]
a,b,r1,r2=map(K,[Q(1,6),Q(1,3),Q(5,6),Q(2,3)])
g=K(0,Q(3,11))
mid=O/2
ys=[mid,(1-g)/2,b,(1+g)/2,a,r1,r2]
yc=ys+[Z,O]
assert len(set(yc))==9 and all(Z<t<O for t in ys)
assert all(t!=r1*K(Q(2,3))for t in [a,b])
def cardinal(z):
    c=[]
    for u in z:
        f=nd(v for v in z if u!=v)
        c.append([a/ev(f,u)for a in f])
    return c
lam=list(map(intg,cardinal(yc)))
assert all(Z<w for w in lam)
assert all(dot(lam,[y**k for y in yc])==O/(k+1)for k in range(12))
print('Exact positive scalar mesh, min mass',min(map(float,lam)))

def reverse():
    p=r1*r1*(3*b-2*r1)/(6*a*(b-a))
    q=r1*r1*(2*r1-3*a)/(6*b*(b-a))
    e2=-a*a/2;e3=-p*e2/q;v=(e3+b*b/2)/a
    R=[[],[a],[b-v,v],[r1-p-q,p,q]]
    D4=inv([[O,x,x*x,d]for x,d in zip([Z,a,b,r1],[Z,e2,e3,Z])])[:3]
    R.append([intg(w,r2)for w in zip(*D4)])
    assert mvec(R,[O]*5)==[Z,a,b,r1,r2]
    oldc=[Z,a,b,r1,r2]
    dc=cardinal([Z,r1,r2]);D=[[],[Z]*3,[Z]*3,[],[]]
    for j,s in zip([0,3,4],dc):D[j]=s
    states={():([O]*5,[O])}
    oldB=nd([Z,r1,r2])
    for n in range(1,7):
        for W in product('LY',repeat=n):
            if n>=4 and W[0]!='Y':continue
            if W[1:] not in states:continue
            d,p=states[W[1:]]
            states[W]=([u*c for u,c in zip(d,oldc)],[Z]+p)if W[0]=='Y'else (mvec(R,d),[Z]+[a/(i+1)for i,a in enumerate(p)])
    E=[]
    for W,(d,p) in states.items():
        z=mvec(list(zip(*D)),d);n=max(len(z),len(p))
        e=[u-v for u,v in zip(p+[Z]*(n-len(p)),z+[Z]*(n-len(z)))]
        if len(W)<=2:assert not any(e)
        if len(W)==3:
            assert [a*e[-1]for a in oldB]==e
            E.append(e)
        if 3<=len(W):assert all(not ev(e,x)for x in [Z,r1,r2])
    assert any(any(e)for e in E)
    print('Literal real R5: actual two cubic horizons, one-dimensional true old V3, clock-prefix caps verified at both horizons.')
    return R,D,oldc,dc
R,D,oldc,dc=reverse()
H=[Z,-O,3*O,-2*O] # Y(1-Y)(2Y-1)
HF=[ [Z]*j+H for j in range(5)]
W=[[lam[i]*ev(F,yc[i])for i in range(7)]for F in HF]
PF=[ [Z]*j+nd([Z,r1,r2])for j in range(4)]
pv=[[ev(F,y)for y in ys]for F in PF];ip=[[intg(F,y)for y in ys]for F in PF]
taps=[(i,j)for i in range(7)for j in range(i)]
pairs=[(i,j)for i,n in enumerate((4,3,3,2,1))for j in range(n)]
baseM=[[W[i][k]*pv[j][l]for k,l in taps]for i,j in pairs]
baseB=[dot(W[i],ip[j])for i,j in pairs]
hsite=[0,ys.index(r1),ys.index(r2)];hsite[0]=7 # raw old origin, not first scalar midpoint
def cmass(c,g):
    return [sum((W[g][k]*v for (k,l),v in zip(taps,c) if l==j),Z)for j in range(7)]+[Z,Z]
def signal(c,g):
    C=cmass(c,g)
    k=[u/v-(intg(HF[g])-intg(HF[g],y))for u,v,y in zip(C,lam,yc)]
    A=[dot(lam,[ka*ev(d,y)for ka,y in zip(k,yc)])for d in dc]
    return k,A
def Bprod(K0,A0,K1,A1,mu,f=lambda y:O):
    ans=dot(lam,[f(y)*x*z for y,x,z in zip(yc,K0,K1)])
    return ans+sum((f(yc[j])*(-K0[j]*v-K1[j]*u+u*v*m)
                   for j,u,v,m in zip(hsite,A0,A1,mu)),Z)
def select():
    G0,N=eqs(baseM,baseB);assert N==13
    for i in range(22):
        seed=[Z]*21 if not i else refs(i-1,21)
        G,N=eqs(baseM,baseB,seed);assert N==13
        kh,Ah=signal(G,0)
        if not all(Ah):continue
        MM=[[f(yc[j])*a*a for j,a in zip(hsite,Ah)]for f in (lambda y:O,lambda y:y)]
        bb=[-Bprod(kh,Ah,kh,Ah,[Z]*3,f)for f in (lambda y:O,lambda y:y)]
        # Keep the first inverse mass fixed to an exact rational candidate.
        for m0 in map(K,[1,-1,2,-2,Q(1,2),Q(-1,2),3,-3]):
            m,rr=eqs([a[1:]for a in MM],[b-m0*a[0]for b,a in zip(bb,MM)])
            if rr!=2 or not all(m):continue
            mu=[m0]+m
            al=lambda j,t: Bprod(kh,Ah,*signal(t,j),mu)
            Mr=[row[:]for row in baseM];Br=baseB[:]
            for l in range(6):
                Mr.append([W[0][i]*K(j==l)for i,j in taps]);Br.append(cmass(G,0)[l])
            for j in (1,2):
                off=al(j,[Z]*21)
                Mr.append([al(j,refs(i,21))-off for i in range(21)]);Br.append(-off)
            gg,n=eqs(Mr,Br)
            if gg is None:continue
            assert signal(gg,0)==(kh,Ah)
            assert all(not Bprod(kh,Ah,kh,Ah,mu,f)for f in (lambda y:O,lambda y:y))
            assert all(not al(j,gg)for j in (1,2))
            print('Actual quadratic and crossed prime-six gates paid; augmented linear rank',n,'chosen inverse old masses',list(map(float,mu)))
            assert [m.sgn()for m in mu]==[1,1,-1]
            print('max scalar tap',max(map(lambda x:abs(float(x)),gg)))
            return gg,mu
    raise AssertionError('no exact entrance in bounded free seeds')
def assemble(C,mu):
    F,DF,_=profile()
    F=[list(map(K,z))for z in F]
    DF=[list(map(K,z))for z in DF];DF=list(zip(*DF))
    dim=19
    M=[1/mu[0],O,O,1/mu[1],1/mu[2]]
    rw=M+[-m for m in M]+lam
    assert all(rw)
    RR=[v+[Z]*(dim-len(v))for v in R+R]
    m={yc.index(y):i for i,y in enumerate(oldc)}
    def gamma(i,j):
        return C[taps.index((i,j))]
    for i,y in enumerate(yc):
        v=[intg(w,y)for w in D]+[Z]*(dim-5)
        for j in range(i if i<7 else 0):
            z=gamma(i,j)
            v[10+j]+=z
            for k,d in enumerate(D):v[k]-=z*ev(d,yc[j])
            if j in m:
                k=m[j]
                v[k]+=z*M[k]/lam[j]
                v[k+5]-=z*M[k]/lam[j]
        RR.append(v)
    assert all(not any(row[i:])for i,row in enumerate(RR))
    assert all(row[i+5]/rw[i+5]==row[10+j]/rw[10+j]for row in RR for j,i in m.items())
    c=oldc+oldc+yc;xp=[O-y for y in c]
    assert mvec(RR,[O]*dim)==c
    raw=F[:]; out=[Z]*8
    for i in range(dim-1,-1,-1):
        J=list(range(dim-1,i,-1))
        z=[RR[j][i]*rw[j]/rw[i]for j in J]
        v=[intg(f,xp[i])-dot(z,[ev(f,xp[j])for j in J])for f in DF]
        raw.append(v+z);out.append(rw[i])
    aliases={8:0,9:6}
    for j,i in m.items():aliases[8+18-(i+5)]=8+18-(10+j)
    A=[];B=[];who=[]
    assert len(raw)==27
    for i,row in enumerate(raw):
        p=[Z]*len(A)
        for j,x in enumerate(row):p[who[j]]+=x
        if i in aliases:
            k=who[aliases[i]]
            assert p==A[k]+[Z]*(len(p)-len(A[k]))
            B[k]+=out[i]
        else:
            assert all(p!=q+[Z]*(len(p)-len(q))for q in A)
            k=len(A);A.append(p);B.append(out[i])
        who.append(k)
    assert len(A)==20 and [len(a)for a in A]==list(range(20))
    print('27 literal raw rows, five matched old folds and two exact physical endpoint fusions to 20:',aliases)
    return A,B
def true_tree(A,w):
    from functools import lru_cache
    @lru_cache(None)
    def root(t):
        if not t:return [O]*20
        return [prod(v,start=O)for v in zip(*(flow(s)for s in t))]
    @lru_cache(None)
    def flow(t):return mvec(A,root(t))
    def ok(t):return dot(w,root(t))*V.fac(t)==1
    tt=V.levels[4]
    gg=[u for u in V.levels[5]if max(map(V.size,u))<=4]
    cnts=[0]*3; shapes=[set(),set(),set()]
    for t in tt:
        for u in tt:
            assert ok((t,u));cnts[0]+=1;shapes[0].add(tuple(sorted((t,u))))
            assert ok((t,u,()));cnts[1]+=1;shapes[1].add(tuple(sorted((t,u,()))))
        for u in gg:
            assert ok((t,u));cnts[2]+=1;shapes[2].add(tuple(sorted((t,u))))
    assert [len(v)for v in shapes]==[45,45,99]
    print('Distinct original rooted shapes:',[len(v)for v in shapes])
    print('Independent actual rooted square (size 11,12) and crossed sizes 5+6 counts:',cnts)
    trees=[()]; paid=0
    for n in range(1,13):
        ff=[t for t in trees if not ok(t)]
        if ff:
            assert (n,len(ff),paid)==(10,78,486)
            fmt=lambda x:'['+''.join(map(fmt,x))+']'
            p=ff[0];e=dot(w,root(p))*V.fac(p)-1
            print('486 exact ordinary conditions through nine. First unpaid grade',n,'with',len(ff),
                  'failures, first shape',fmt(p),'and defect',float(e))
            break
        paid+=len(trees)
        trees=sorted({u for t in trees for u in V.graft(t)})
if __name__=='__main__':
    C,mu=select(); A,w=assemble(C,mu);true_tree(A,w)
