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
from mesh import coeff
from math import isqrt
assert not (isqrt(D.numerator)**2==D.numerator and isqrt(D.denominator)**2==D.denominator)
seed=[Q(-3,5),Q(-1,10),Q(1,3),Q(2,3)]
k0,k1=coeff(seed)
assert k0==Q(-15463,19855) and k1==Q(-34,1083) and k1*k1-4*k0==D
nr=(K(-k1)-K(0,1))/2
pr=(K(-k1)+K(0,1))/2
r1,r2=K(Q(1,3)),K(Q(1,2))
ys=[(1+nr)/2]+[K((1+i)/2)for i in seed]+[(1+pr)/2,r1,r2]
a,b=ys[1:3]
yc=ys+[Z,O]
assert len(set(yc))==10 and all(Z<t<O for t in ys)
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
W=[[lam[i]*ev(F,yc[i])for i in range(8)]for F in HF]
PF=[ [Z]*j+nd([Z,r1,r2])for j in range(4)]
pv=[[ev(F,y)for y in ys]for F in PF];ip=[[intg(F,y)for y in ys]for F in PF]
taps=[(i,j)for i in range(7)for j in range(i)]
pairs=[(i,j)for i,n in enumerate((4,3,3,2,1))for j in range(n)]
baseM=[[W[i][k]*pv[j][l]for k,l in taps]for i,j in pairs]
baseB=[dot(W[i],ip[j])for i,j in pairs]
hsite=[0,ys.index(r1),ys.index(r2)];hsite[0]=8 # raw old origin, not first scalar midpoint
def cmass(c,g):
    return [sum((W[g][k]*v for (k,l),v in zip(taps,c) if l==j),Z)for j in range(8)]+[Z,Z]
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
    P=nd([Z,r1]);B=PF[0]
    assert not intg(P,r2) and intg(P,r1)
    QP=[sum((d[i]*intg(P,x)for d,x in zip(dc,[Z,r1,r2])),Z)for i in range(3)]
    QB=[sum((d[i]*intg(B,x)for d,x in zip(dc,[Z,r1,r2])),Z)for i in range(3)]
    row=[W[0][i]*ev(QP,ys[j])for i,j in taps]
    Ai=baseM+[row];Bi=baseB+[dot(W[0],[intg(QP,y)for y in ys])]
    for n in range(22):
        G,N=eqs(Ai,Bi,[Z]*21 if not n else refs(n-1,21));assert N==14
        CH=cmass(G,0);kh,Ah=signal(G,0)
        if not Ah[0] or not Ah[2]:continue
        assert not Ah[1]
        mu2=-Bprod(kh,Ah,kh,Ah,[Z]*3,lambda y:y)/(r2*Ah[2]**2)
        mu0=-Bprod(kh,Ah,kh,Ah,[Z,O,mu2])/(Ah[0]**2)
        mu=[mu0,O,mu2]
        if not all(mu):continue
        AA=Ai+[[W[0][i]*K(j==l)for i,j in taps]for l in range(6)]
        BB=Bi+CH[:6]
        AA.append([CH[i]*pv[0][j]for i,j in taps])
        BB.append(dot(CH[:8],ip[0])-dot(lam,[t*ev(QB,y)for t,y in zip(kh,yc)]))
        for k in (1,2):
            const=Bprod(kh,Ah,*signal([Z]*21,k),mu)
            AA.append([Bprod(kh,Ah,*signal(refs(i,21),k),mu)-const for i in range(21)])
            BB.append(-const)
        gg,rk=eqs(AA,BB)
        if gg is None:continue
        assert signal(gg,0)==(kh,Ah)
        assert all(not Bprod(kh,Ah,kh,Ah,mu,f)for f in (lambda q:O,lambda q:q))
        assert all(not Bprod(kh,Ah,*signal(gg,k),mu)for k in (1,2))
        print('Exact relative rank',rk,'of the lower, h-primitive, and two cross systems; inverse old masses',list(map(float,mu)))
        assert [x.sgn()for x in mu]==[-1,1,1]
        print('Scalar tap bound',max(abs(float(v))for v in gg))
        return gg,mu
    raise ValueError('no surviving exact field fixture at this mesh')
def assemble(C,mu):
    F,DF,_=profile(None)
    F=[list(map(K,z))for z in F]
    DF=[list(map(K,z))for z in DF];DF=list(zip(*DF))
    dim=20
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
    aliases={8:0,9:6,10:7}
    for j,i in m.items():aliases[8+19-(i+5)]=8+19-(10+j)
    A=[];B=[];who=[]
    assert len(raw)==28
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
    assert all(row[j]==0 for row in RR for j in (17,18,19))
    assert who[7]==who[10]==who[18] and B[who[7]]==lam[7]-M[4]
    assert len(A)==20 and [len(a)for a in A]==list(range(20))
    print('28 literal raw rows, five matched old folds and three exact forward fusions to 20:',aliases)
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
    cnts=[0]*3; unique=[set(),set(),set()]
    for t in tt:
        for u in tt:
            assert ok((t,u));cnts[0]+=1;unique[0].add(tuple(sorted((t,u))))
            assert ok((t,u,()));cnts[1]+=1;unique[1].add(tuple(sorted((t,u,()))))
        for u in gg:
            assert ok((t,u));cnts[2]+=1;unique[2].add(tuple(sorted((t,u))))
    assert [len(u)for u in unique]==[45,45,99]
    print('Exact distinct true high-root counts:',[len(u)for u in unique])
    print('Independent actual rooted square (size 11,12) and crossed sizes 5+6 counts:',cnts)
    trees=[()];paid=0
    for n in range(1,13):
        ff=[t for t in trees if not ok(t)]
        if ff:
            assert (n,len(ff),paid)==(11,470,1205)
            print('Exact 1205 through ten. First unpaid ordinary grade',n,'with',len(ff),'failures; no higher ordinary claim.')
            fm=lambda t:'['+''.join(map(fm,t))+']'
            t=ff[0];d=dot(w,root(t))*V.fac(t)-1
            assert fm(t)=='[[][][][][[[][[][]]]]]'
            assert K('0.0001243135')<d<K('0.0001243136')
            print('First actual failure',fm(t),float(d))
            break
        paid+=len(trees)
        trees=sorted({u for t in trees for u in V.graft(t)})
if __name__=='__main__':
    C,mu=select(); A,w=assemble(C,mu);true_tree(A,w)
