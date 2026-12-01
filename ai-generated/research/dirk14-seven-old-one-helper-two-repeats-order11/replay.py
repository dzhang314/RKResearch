"""Exact four-dimensional rational field replay of the literal 20-stage fold."""
import importlib.util
from pathlib import Path
from fractions import Fraction
from flint import fmpq

d=fmpq(73653,91637)
assert d.numerator.isqrt()**2 != d.numerator
assert (15*d).numerator.isqrt()**2 != (15*d).numerator
# (a+b*g)+(c+e*g)*sqrt(15), g^2=d, positive roots.
class E:
    __slots__=("a",)
    def __init__(self,a=0,b=0,c=0,e=0):
        self.a=tuple(map(fmpq,(a,b,c,e)))
    @staticmethod
    def cv(x): return x if isinstance(x,E) else E(x)
    @staticmethod
    def raw(t):
        v=object.__new__(E);v.a=t;return v
    def __bool__(self):return any(self.a)
    def __hash__(self):return hash(self.a)
    def __eq__(self,v):return self.a==E.cv(v).a
    def __add__(self,v):
        a,b,c,e=self.a;f,g,h,i=E.cv(v).a
        return E.raw((a+f,b+g,c+h,e+i))
    __radd__=__add__
    def __neg__(self):return E.raw(tuple(-x for x in self.a))
    def __sub__(self,v):
        a,b,c,e=self.a;f,g,h,i=E.cv(v).a
        return E.raw((a-f,b-g,c-h,e-i))
    def __rsub__(self,v):return E.cv(v)-self
    def __mul__(self,v):
        a,b,c,e=self.a;f,g,h,i=E.cv(v).a
        if not (c or e or h or i):
            return E.raw((a*f+d*b*g,a*g+b*f,c,e))
        return E.raw((a*f+d*b*g+15*(c*h+d*e*i),a*g+b*f+15*(c*i+e*h),
                      a*h+d*b*i+c*f+d*e*g,a*i+b*h+c*g+e*f))
    __rmul__=__mul__
    def inv(self):
        a,b,c,e=self.a
        r=a*a+d*b*b-15*(c*c+d*e*e)
        s=2*a*b-30*c*e
        norm=r*r-d*s*s
        assert norm
        return E.raw((r/norm,-s/norm,fmpq(0),fmpq(0)))*E.raw((a,b,-c,-e))
    def __truediv__(self,v):return self*E.cv(v).inv()
    def __pow__(self,n):
        assert n>=0
        r=O
        a=self
        while n:
            if n&1:r=r*a
            n//=2
            if n:a=a*a
        return r
    def __repr__(self):return "["+",".join(map(str,self.a))+"]"

Z,O,g=E(),E(1),E(0,1)
q=lambda a,b=1:E(fmpq(a,b))
def sm(a):return sum(a,Z)
def dot(a,b):return sm(x*y for x,y in zip(a,b) if x and y)
def pmul(a,b):
    c=[Z]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return c
def prod(a):
    p=[O]
    for x in a:p=pmul(p,x)
    return p
def ev(p,x):
    r=Z
    for y in reversed(p):r=r*x+y
    return r
def pol_sum(a,b):
    c=[Z]*max(len(a),len(b))
    for i,u in enumerate(a):c[i]+=u
    for i,u in enumerate(b):c[i]+=u
    return c
def I(p):return sm(v/(j+1)for j,v in enumerate(p)if j%2==0)
def J(p):
    r=[v/(2*(j+1))for j,v in enumerate(p)]
    return [sm(r),*[-u for u in r]]
def Jc(p,x):return sm(v*x**(j+1)/(j+1)for j,v in enumerate(p))
def lag(a):
    return [[x/ev(p,u)for x in p] for j,u in enumerate(a)
            for p in [prod([-v,O]for i,v in enumerate(a)if i!=j)]]
def solve(A,b):
    A=[list(r)+[s]for r,s in zip(A,b)]
    for j in range(len(A)):
        i=next(i for i in range(j,len(A))if A[i][j])
        A[j],A[i]=A[i],A[j]
        u=A[j][j].inv()
        A[j]=[v*u for v in A[j]]
        for i in range(len(A)):
            if i!=j:
                v=A[i][j]
                if v:A[i]=[a-v*b for a,b in zip(A[i],A[j])]
    return [row[-1]for row in A]
def rank(A):
    rr=[]
    for s in A:
        r=s[:]
        for j,a in rr:
            if r[j]:r=[b-r[j]*c for b,c in zip(r,a)]
        if any(r):
            j=next(i for i,x in enumerate(r)if x)
            u=r[j].inv()
            rr.append((j,[v*u for v in r]))
    return len(rr)
def push(N,w):
    return [sm(w[i]*N[i][j]for i in range(j,len(N))if N[i][j])
            for j in range(len(N))]
def sig(c):return [c*(c-O)*(c**j-q(6,(j+2)*(j+3)))for j in range(1,4)]
def js(c):return [c**(j+3)/(j+3)-c**(j+2)/(j+2)-
                  q(6,(j+2)*(j+3))*(c**3/3-c*c/2)for j in range(1,4)]

def build_raw():
    # Chronology: helper; first a,b; seven distinct other proper clocks;
    # later b,a; final X=0. All active physical weights are live.
    a,b,k=q(1,15),q(1,3),q(2,3)
    assert fmpq(89,100)**2 < d < fmpq(9,10)**2
    base=[-a,-b,Z,-k,k,-g,g]
    loc=[q(3,5),a,b,*base,b,a,-O]
    X=[(O+u)/2 for u in loc]; c=[O-t for t in X]
    support=[-O,O,a,b,*base]
    assert len(set(support))==11 and loc[0] not in support
    hull=prod([-v,O]for v in support)
    assert all(not I([Z]*j+hull)for j in range(3))
    co={u:I(f)for u,f in zip(support,lag(support))}
    assert all(co.values()) and co[a]/2 and co[b]/2
    w=[Z,co[a]/2,co[b]/2,*[co[u]for u in base],co[b]/2,co[a]/2,co[-O]/2]
    bw=[co[O],co[-O]/2]
    assert all(dot([co[u]for u in support],[u**j for u in support])==
               (q(1,j+1)if j%2==0 else Z)for j in range(14))

    B=[-O,Z,O]
    W=[[Z]*j+prod((B,[-a,O],[-b,O])) for j in range(3)]
    Wv=[[Z,*[ev(p,u)for u in loc[1:]]]for p in W]
    donor=[3,4,5]
    T=[[v[j]for j in donor]for v in Wv]
    assert rank(T)==3
    out=[5,6,7,8,9,10,12]
    cards=lag([loc[i]for i in out])
    M=[[Z]*(i+1)for i in range(13)]
    for i,f in zip(out,cards):
        u=solve(T,[I(pmul(f,J(p)))for p in W])
        for j,x in zip(donor,u):M[i][j]=x
    assert all(not dot(M[11],v)for v in Wv)
    assert dot(M[10],Wv[0])

    # Universal chronological correction of the true first three D_j.
    D2=[Z]*13
    D2[11]=w[11]*X[11]**3/6
    D2[1]=-D2[11]
    tgt=[10,11,12]
    V=[[X[i]**j for i in tgt]for j in range(3)]
    for j in range(3,13):
        dx=solve(V,[w[j]*X[j]**(k+1)/(k+1)+(D2[j]if k==2 else Z)-
                    sm(M[i][j]*X[i]**k for i in range(j,13))for k in range(3)])
        for i,v in zip(tgt,dx):
            if i<j:assert not v
            else:M[i][j]+=v
    N=[[Z]*(i+1)for i in range(13)]
    S=list(map(list,zip(*map(sig,c))))
    R=[row[:3]for row in S]
    assert rank(R)==3
    assert R[0][0]*R[1][1]-R[0][1]*R[1][0]==q(448,703125)
    assert c[1]==q(7,15)
    for i in range(1,13):
        N[i][3:]=[p/w[i]for p in M[i][3:]]
        b0=[u-dot(N[i][3:],row[3:i+1])for u,row in zip(js(c[i]),S)]
        k=min(3,i+1)
        N[i][:k]=solve([r[:k]for r in R[:k]],b0[:k])
        assert [dot(N[i],r)for r in S]==js(c[i])
    assert N[1]==[q(5488,18225),q(28,225)]

    D=[]
    for k0 in range(7):
        defk=[v-wi*x**(k0+1)/(k0+1) for v,wi,x in
              zip(push(N,[wi*x**k0 for wi,x in zip(w,X)]),w,X)]
        assert all(not dot(defk,v)for v in Wv+S)
        D.append(defk)
    assert not any(D[0]+D[1]) and D[2]==D2
    for v in Wv:
        assert not dot(N[1],v) and not dot(N[2],v) and not dot(N[11],v)
    gap=dot(N[10],Wv[0])-dot(N[2],Wv[0])
    assert gap
    H=push(N,D2)
    assert all(not dot(H,v)for v in Wv+S)
    print("Exact 1-helper S restores, live 3x3 pivot; P13 scalar rule with both genuinely live repeated proper pairs.",flush=True)
    print("Actual D0=D1=0, proper-pair D2, all seven original Z7 moment groups; one size-eight pair flat, the other nonflat.",flush=True)
    return N,c,X,w,bw,D,Wv

def literal():
    path=Path(__file__).resolve().parent.parent/"dirk14-seven-old-two-proper-repeats-p4"/"replay.py"
    spec=importlib.util.spec_from_file_location("old_verified",path)
    o=importlib.util.module_from_spec(spec);spec.loader.exec_module(o)
    co,_,A,D0=o.named()
    def cv(x):
        p=[fmpq(str(v))for v in reversed(x.to_list())]+[fmpq(0)]*2
        return E(p[0],0,p[1],0)
    nd,cn,X,w,bw,D,W=build_raw()
    d0=[[cv(p.get((k,),o.Z))for k in range(5)]for j in range(7)
        for p in [D0([o.O if i==j else o.Z for i in range(7)])]]
    eo=[[ev(p,x)for x in cn]for p in d0]
    A=[list(map(cv,r))for r in A]+[[Jc(p,x)-dot(r,f)for p,f in zip(d0,eo)]+r
                                  for x,r in zip(cn,nd)]
    c=[*map(cv,co),*cn]
    b=[bw[0],Z,Z,Z,Z,Z,bw[1],*w]
    assert len(c)==len(b)==len(A)==20 and all(len(r)==i+1 for i,r in enumerate(A))
    assert [sm(r)for r in A]==c and A[0]==[Z]
    assert b[7]==Z and all(b[8:]) and b[8]==b[18] and b[9]==b[17]
    assert c[8]==c[18] and c[9]==c[17]
    assert all(dot(b,[x**j for x in c])==q(1,j+1)for j in range(14))
    C=[O-x for x in c]
    for j in range(7):
        v=[a-bi*x**(j+1)/(j+1)for a,bi,x in
           zip(push(A,[bi*x**j for bi,x in zip(b,C)]),b,C)]
        assert v==[-dot(a,D[j])for a in eo]+D[j]
    tree,sz=o.trees(12)
    assert sum(map(len,tree[:12]))==3047 and len(tree[12])==4766
    f={():Fraction(1)}
    v={():[O]*20}; acts={():c}
    ncoeff=[]
    Sm=[]
    for j in range(1,4):
        p=[-q(6,(j+2)*(j+3)),*[Z]*(j-1),O]
        Sm.append(pmul([Z,-O,O],p)+[Z]*(3-j))
    assert rank(Sm)==3
    count={}
    first=None
    for k in range(1,13):
        for t in tree[k]:
            if t:
                p=Fraction(1);u=[O]*20
                for st in t:
                    p*=f[st]/sz[st]
                    if st not in acts:acts[st]=[dot(r,v[st])for r in A]
                    u=[a*h for a,h in zip(u,acts[st])]
                f[t]=p;v[t]=u
            amp=q(f[t].numerator,f[t].denominator)
            diff=dot(b,v[t])-amp/k
            if diff:
                if first is None:first=(k,t,diff)
                count[k]=count.get(k,0)+1
            if k<=7:
                pure=[amp*x**(k-1)for x in c]
                assert all(v[t][j]==p for j,p in enumerate(pure)if j in (0,6,*range(8,20)))
                if k<=6:assert v[t][7]==pure[7]
                decoder=[dot(v[t][:7],[p[j]for p in d0])for j in range(5)]
                pf=[Z]*7
                pf[k-1]=amp
                pp=[pf[j]-(decoder[j]if j<5 else Z)for j in range(7)]
                if k<=5:assert not any(pp)
                if k==6:assert rank([*Sm,pp[:6]])==3 and not pp[6]
                # Divide by c(c-1) exactly.
                rt=pp[:];cf=[Z]*5
                for j in range(6,1,-1):
                    cf[j-2]=rt[j];rt[j-1]+=rt[j];rt[j]=Z
                assert not any(rt)
                ncoeff.append(cf+[v[t][7]-pure[7]])
    assert len(ncoeff)==85 and rank(ncoeff)==6
    assert list(count)==[12]
    assert first is not None and first[:2] == (12,((),(),(),tuple([()]*7)))
    assert first[2]==q(12737,6735960000)
    for t in tree[7]:
        for j in range(7):
            assert dot(b,[u*x**j for u,x in zip(acts[t],c)])==q(f[t].numerator,
                                         7*(j+8)*f[t].denominator)
    print("85 actual original inputs: exact Z7 coefficient rank 6; 20 lower triangular rows and all seven original (not surrogate) adjoint lifts.",flush=True)
    print("All 3047 complete original rooted conditions through size 11; all 336 retained size-seven-child clock pads through size 14.",flush=True)
    print("Strict order-12 failure: root with three leaves and the size-eight bush; failures in full size-12 census =",count[12],flush=True)
    print("Exact defect in [1,g,sqrt(15),g*sqrt(15)] =",first[2],flush=True)
    return A,b,c
if __name__=='__main__':
    literal()
