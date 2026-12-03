"""Independent replay over the *whole* reduced scalar fibre; Python standard library only.

No FLINT, resultant factorization, selected residue root, or generated coefficient table
other than the original integer scalar and three original sextics are consumed.
"""
from array import array
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
from math import prod
from pathlib import Path
import json, os, sys

R=Path(os.environ.get("RK_RESEARCH_DIR",Path(__file__).resolve().parent.parent))
CONTROL=R/"sdirk-eight-depth-nine-no-vertical-ends"/"controls.json"
M=R/"sdirk-eight-nine-chain-single-vertical-unique-parameters"/"minors.json"
assert sha256(CONTROL.read_bytes()).hexdigest()=="3d451c1ea3e0c156b0bd76afa383e65923b0d1c2ac1aec658c42ebb747f8f037"
assert sha256(M.read_bytes()).hexdigest()=="338f4802109382a26fba7493131be6edabbea21311dd87d96c43a56e018143cc"
assert array("I").itemsize==4 and sys.byteorder=="little"

def trim(v):
    v=list(v)
    while v and v[-1]==0:v.pop()
    return tuple(v)
def plus(v,w,s=1):
    return trim(((v[i] if i<len(v) else 0)+s*(w[i] if i<len(w) else 0))%p for i in range(max(len(v),len(w))))
@lru_cache(maxsize=65536)
def packed(v):return int.from_bytes(array("I",v).tobytes(),"little")
def conv(v,w):
    if not v or not w:return ()
    a=array("I");a.frombytes((packed(v)*packed(w)).to_bytes(4*(len(v)+len(w)-1),"little"))
    return trim(z%p for z in a)
def div(a,b):
    inv=pow(b[-1],-1,p);q=[0]*max(0,len(a)-len(b)+1);a=list(a)
    while len(a)>=len(b):
        k=len(a)-len(b);h=inv*a[-1]%p;q[k]=h
        for j,z in enumerate(b):a[k+j]=(a[k+j]-h*z)%p
        while a and not a[-1]:a.pop()
    return trim(q),tuple(a)
def inverse(a):
    v,w=F,a;x,y=(),(1,)
    while w:
        h,r=div(v,w);v,w=w,r;x,y=y,plus(x,conv(h,y),-1)
    if len(v)!=1:return None
    return trim((z*pow(v[0],-1,p))%p for z in x)
def mul(v,w):
    u=conv(v,w)
    if len(u)<=deg:return u
    h=len(u)-deg
    qr=conv(tuple(reversed(u[deg:])),recip)[:h]
    q=tuple(reversed(qr+(0,)*(h-len(qr))))
    return plus(u[:deg],conv(q,F)[:deg],-1)

class S:
    def __init__(self,v=0):
        self.v=v.v if isinstance(v,S) else (tuple(v) if isinstance(v,(tuple,list)) else trim((v%p,)))
    def __add__(self,v):return S(plus(self.v,S(v).v))
    __radd__=__add__
    def __sub__(self,v):return S(plus(self.v,S(v).v,-1))
    def __rsub__(self,v):return S(v)-self
    def __neg__(self):return S(tuple((-z)%p for z in self.v))
    def __mul__(self,v):return S(mul(self.v,S(v).v))
    __rmul__=__mul__
    def __bool__(self):return bool(self.v)
    def __eq__(self,v):return self.v==S(v).v
    def __pow__(self,n):
        assert n>=0
        if n==0:return S(1)
        if n%2:return self*(self**(n-1))
        a=self**(n//2);return a*a

def unit(key,z):
    z=S(z);x=inverse(z.v)
    assert x is not None and z*S(x)==1,key
    units[key]=dict(p=list(z.v),inv=list(x))
    return S(x)

def linear(m,b):
    n=len(m);A=[list(map(S,r))+[S(t)]for r,t in zip(m,b)];D=S(1)
    for k in range(n):
        for j in range(k,n):
            inv=inverse(A[j][k].v)
            if inv is not None:break
        else:raise AssertionError("No unit pivot in the full algebra")
        if j!=k:A[k],A[j]=A[j],A[k];D=-D
        D*=A[k][k];A[k]=[x*S(inv)for x in A[k]]
        for j in range(n):
            if j!=k and A[j][k]:
                m=A[j][k];A[j]=[a-m*b for a,b in zip(A[j],A[k])]
    return D,[a[-1]for a in A]

@lru_cache(None)
def factorial_word(w):
    # At scalar order n, extension costs n and adjoining a clock leaf costs one.
    # N = A-gI, so each skipped extension changes the sign and raises the g-power.
    terms=[(1,1,0,1)]
    for z in w:
        if z=="N":terms=[t for n,e,j,s in terms for t in ((n+1,n*e,j,s),(n,e,j+1,-s))]
        elif z=="C":terms=[(n+1,e,j,s)for n,e,j,s in terms]
        else:assert z=="I"
    out=[0]*8
    for n,e,j,s in terms:
        q,r=divmod(40320,n*e);assert r==0;out[j]+=s*q
    return out

def literal_pencil(g,u,v,a):
    def he(r,ref):
        b=2*(3*r-2);k=-2*(4*r-(1+2*r-r*r)*(2-r))
        return [("CN",-b),("IN",b*(1-g*(1+r))),("NN",k)]if ref else [("NC",b),("NI",-b*g*(1+r)),("NN",k)]
    left,right=he(u,False),he(v,True)
    cubic=[S(1)]
    for x in (g,g*(1+u),g*(1+2*u)):
        cubic=[b-x*z for b,z in zip([S(0)]+cubic,cubic+[S(0)])]
    E=[[(w+"N",q)for w,q in left],[("C"*j,h)for j,h in enumerate(cubic)]]
    O=[[("N"+w,q)for w,q in right],[(h+w,m*q)for w,q in right for h,m in (("I",1-a),("C",-1))]]
    powers=[g**j for j in range(8)]
    @lru_cache(None)
    def read(w):return sum(z*h for z,h in zip(factorial_word(w),powers)if z)
    return [[[sum(a*b*read(i+k+j)for i,a in x for j,b in y)for x in E]for y in O]for k in ("","C","N")]

def determinant2(a):return a[0][0]*a[1][1]-a[0][1]*a[1][0]
def grade_words(g,v,cl,N):
    def strict(z):return [sum(a*b for a,b in zip(r,z))for r in N]
    def A(z):return [a+g*b for a,b in zip(strict(z),z)]
    def C(z):return [a*b for a,b in zip(cl,z)]
    def shift(z):return [x-g*y for x,y in zip(C(z),z)]
    def defect(z):return [a-b-c for a,b,c in zip(C(A(z)),A(C(z)),A(A(z)))]
    one=[S(1)]*len(cl)
    de=[a-pow(2,-1,p)*c for a,c in zip(A(cl),C(cl))]
    s=3*v-2;k=4*v-(1+2*v-v*v)*(2-v)
    acc=[2*s*(x-g*(1+v)*y)-2*k*t for x,y,t in zip(C(strict(one)),strict(one),strict(strict(one)))]
    return strict,C,shift,defect,de,acc

def phase(u,prime):
    global p,F,recip,deg,units
    p=prime;units={};packed.cache_clear()
    D=next(z["field"]for z in json.loads(CONTROL.read_text())if z["kind"]=="single"and z["u"]==u)
    F=tuple(x*pow(D[-1],-1,p)%p for x in D);deg=len(D)-1
    assert deg*(p-1)**2<2**32 and F[-1]==1
    Fr=F[::-1];rr=[1]
    for j in range(1,deg):rr.append(-sum(Fr[i]*rr[j-i]for i in range(1,j+1))%p)
    recip=tuple(rr)
    m=json.loads(M.read_text())[u-1];I=m["minors"][0]["rows"]
    H=[[S(trim(x%p for x in f))for f in row]for row in m["sextics"]]
    shifted=[[S(0)]*j+r+[S(0)]*(3-j) for r in H for j in range(4)]
    gram=[shifted[i][1:] for i in I];D,X=linear(gram,[-shifted[i][0]for i in I])
    unit("nine original coefficient rows determinant",D)
    v=X[0];g=S((0,1))
    assert all(z==v**i for i,z in enumerate([1]+X))
    assert all(sum(z*v**i for i,z in enumerate(r))==0 for r in H)
    for key,z in [("g",g),("v",v),("v-1",v-1),("v-2",v-2)]:unit(key,z)
    strict=lambda a:determinant2(literal_pencil(g,u,v,a)[2])
    e0=strict(S(0));a=-e0*unit("strict original slope",strict(S(1))-e0)
    B,K,T=literal_pencil(g,u,v,a)
    unit("mass determinant",determinant2(B))
    w=unit("first strictly transferred head pair",T[0][0])
    ro=T[1][0]*w;si=T[0][1]*w
    c4=1-(K[0][1]-si*K[0][0])*unit("first middle clock divisor",B[0][1]-si*B[0][0])
    c5=1-(K[1][0]-ro*K[0][0])*unit("second middle clock divisor",B[1][0]-ro*B[0][0])
    t=g*v;beta=1+2*v-v*v;s=3*v-2;k=4*v-beta*(2-v)
    ss=2*t*s*unit("second strict tap divisor",k)
    unit("opening source s",s);unit("normalized second strict tap",ss)
    cl=[g,g+t,g+2*t];N=[[],[t],[2*t-ss,ss]]
    for c in (a,c4):
        j=len(N);cl.append(c);one=[S(1)]*len(cl)
        def experiment(taps):
            n,C,h,R,d,H=grade_words(g,v,cl,N+[taps])
            values=[n(one)[-1]-h(one)[-1],2*n(h(h(one)))[-1]-n(n(h(one)))[-1]-h(n(h(one)))[-1],
                    h(d)[-1]-beta*n(d)[-1]]
            if j==4:values.append(ro*n(H)[-1]-(c-a)*H[-1])
            return values
        if j==4:
            _,_,_,_,_,H=grade_words(g,v,cl[:-1],N);unit("third-row normalized head",H[-1])
        zero=experiment([0]*j)
        columns=[[s-b for s,b in zip(experiment([int(i==k)for i in range(j)]),zero)]for k in range(j)]
        pivot,row=linear(list(zip(*columns)),[-x for x in zero])
        unit("strict row "+str(j)+" determinant",pivot);unit("physical subdiagonal "+str(j),row[-1])
        assert all(z==0 for z in experiment(row));N.append(row)
    n,C,h,R,d,H=grade_words(g,v,cl,N);one=[S(1)]*5
    cols=[R(z)for z in (one,cl,C(cl),n(n(one)))]
    square=[z*z for z in d]
    den,_=linear(list(zip(*(r[:4]for r in cols))),[0]*4)
    num,_=linear(list(zip(*(cols+[square]))),[0]*5)
    separate=-num*unit("prefix fourth rank determinant",den)
    unit("ordinary/signed square obstruction",separate)
    late=[g*(2 if u==1 else 1),1-c5,1-c4,1-a,1-g*(1+2*v),1-g*(1+v),1-g]
    nodal=sum(((-1)**j*pow(8-j,-1,p)*prod(t)for j in range(8)for t in combinations(late,j)),S(0))
    unit("silent weighted endpoint nodal obstruction",nodal)
    return dict(phase=u,p=prime,degree=len(F)-1,rows=I,
                values={k:list(z.v)for k,z in [("v",v),("a",a),("c4",c4),("c5",c5),("square",separate),("nodal",nodal)]},
                units=units)

if __name__=="__main__":
    prime=int(sys.argv[1])if len(sys.argv)>1 else 1009
    for u in (1,2):
        r=phase(u,prime)
        print(u,prime,r["degree"],len(r["units"]),sha256(json.dumps(r,sort_keys=True).encode()).hexdigest(),flush=True)
