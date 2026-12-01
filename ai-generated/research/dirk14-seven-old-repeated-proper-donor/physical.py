"""Outward literal evaluation of an exact real repeated-proper raw construction."""
from fractions import Fraction
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path
from flint import fmpq
from flint import arb

HERE=Path(__file__).resolve().parent
from scalar import U,B,J,numerator,real_nodes

Z,O=arb(0),arb(1)
nz=lambda x:x>0 or x<0
sm=lambda a:sum(a,Z)
dot=lambda a,b:sm(x*y for x,y in zip(a,b))

def sig(c):
    return [c*(c-O)*(c**j-6*O/((j+2)*(j+3)))for j in range(1,4)]

def jsig(c):
    return [c**(j+3)/(j+3)-c**(j+2)/(j+2)-
            6*O*(c**3/3-c*c/2)/((j+2)*(j+3))for j in range(1,4)]

def old():
    P=HERE.parent/'dirk14-seven-old-two-proper-repeats-p4/replay.py'
    spec=spec_from_file_location("unchanged_literal_old",P)
    o=module_from_spec(spec);spec.loader.exec_module(o)
    return o

def ev(p,x):
    a=Z
    for c in reversed(p.coeffs()):a=x*a+arb(c)
    return a

def solve(A,b):
    A=[list(a)+[u]for a,u in zip(A,b)]
    for j in range(len(A)):
        ii=next(i for i in range(j,len(A))if nz(A[i][j]))
        A[j],A[ii]=A[ii],A[j]
        u=A[j][j];A[j]=[v/u for v in A[j]]
        for i in range(len(A)):
            if i!=j:
                a=A[i][j]
                A[i]=[v-a*w for v,w in zip(A[i],A[j])]
    return [r[-1]for r in A]

def push(N,w):
    return [sm(w[i]*N[i][j]for i in range(j,len(N))) for j in range(len(N))]

def raw(D):
    F,P,Hp,kap,u,T,P7,nn,mu=D
    roots=real_nodes(P,Hp,kap,u,F)
    r,s,t,v=map(arb,F)
    f=arb(u);x=(O+f)/2
    co=lambda p:ev(kap,p)/ev(Hp.derivative(),p)
    ord=[r,s,t,v,r,*roots]
    w=[co(p)for p in ord];w[0]/=2;w[4]/=2
    old=[co(O),co(-O)]
    fixed=[3*O/5,O/5,f,*ord,f]
    N=[[Z]*(i+1)for i in range(13)]
    N[-1][-1]=x
    X=[(O+q)/2 for q in fixed]
    W=[Z,Z,O,*w,-O]
    E=[B*(U-u)*U**j for j in range(4)]
    num=[numerator(P7,J(s0))for s0 in E]
    # A weighted ordinary-on-ordinary lower triangular block.
    M=[[Z]*(i+1)for i in range(9)]
    # First actual r- and the second ordinary row have zero reads on W.
    for i in range(2,9):
        k=min(i+1,4)
        ll=[[ev(p,v)for v in ord[:k]]for p in E[:k]]
        m=[ev(p,ord[i])/ev(P7.derivative(),ord[i])for p in num[:k]]
        M[i][:k]=solve(ll,m)
    rev=X[3:12]
    for j in range(9):
        want=w[j]*(rev[j]*rev[j]/2-x*rev[j])
        M[-1][j]+=(want-sm((a-x)*row[j]for a,row in zip(rev[j:],M[j:])))/(rev[-1]-x)
        N[-1][3+j]=-(w[j]*rev[j]-sm(row[j]for row in M[j:]))
        for i in range(j,9):
            N[i+3][j+3]=M[i][j]/w[i]
    c=[O-a for a in X]
    sigma=[sig(c0)for c0 in c]
    A=list(map(list,zip(*sigma[:3])))
    for i in range(2,13):
        rhs=[a-dot(N[i][3:],[S[j]for S in sigma[3:i+1]])for j,a in enumerate(jsig(c[i]))]
        N[i][:3]=solve(A,rhs)
    d=[Z]*13;d[2]=x*x/2;d[-1]=-d[2]
    return N,c,X,W,old,sigma,A,d,f

def donor(D,pre):
    N,c,X,W,old,sig,A,d,f=pre
    i,j=3,7
    E=[Z]*13;E[i]=O;E[j]=-O
    V=[Z]*13
    V[:3]=solve(A,[-v for v in sig[i]])
    V[i]=O
    T=[Z]*13
    later=[10,11,12]
    for k in later:T[k]=O/(W[k]*sm_prod(X[k]-X[e]for e in later if e!=k))
    assert nz(d[-1]*T[-1]) and nz(O/W[i]+O/W[j])
    def add(a,b):
        R=[p[:]for p in N]
        for l in (i,j):
            for q in range(i+1):
                R[l][q]+=a*E[l]*V[q]/W[l]
        for l in later:
            R[l][i]+=b*T[l]
            R[l][j]-=b*T[l]
        return R
    def mark(R,q):
        return dot(push(R,push(R,d)),q)
    def weighted_mark(R,q):
        return dot(push(R,[x*h for x,h in zip(X,push(R,d))]),q)
    xx=[2*x-O for x in X]
    f=arb(D[4])
    q0=[Z,Z]+[ev(D[5],u)for u in xx[2:]]
    q1=[Z,Z]+[(u*u-O)*(u-f)for u in xx[2:]]
    assert nz(dot(V,q1))
    rz=dot(N[j],q0)-dot(N[i],q0)
    assert nz(rz) and nz(rz*W[j])
    assert (rz*W[j]-arb(D[-1][0])).contains(0)
    print("A true unary size-eight residual direction separates the repeated proper old-input profiles.",flush=True)
    beta=next(b for b in (0,1)if nz((push(add(0,b),d)[i]/W[i])-(push(add(0,b),d)[j]/W[j])))
    assert beta==0
    R=add(0,beta)
    a,b=add(1,beta),add(0,beta+1)
    d1=[mark(a,q)-mark(R,q)for q in (q0,q1)]
    d2=[mark(b,q)-mark(R,q)for q in (q0,q1)]
    assert nz(d1[0]*d2[1]-d1[1]*d2[0])
    for q in (q0,q1):
        for R1 in (a,b):
            assert (weighted_mark(R1,q)-weighted_mark(R,q)-
                    X[i]*(mark(R1,q)-mark(R,q))).contains(0)
    print("Two independent actual g profile reads, with their padded changes tied by the one repeated scalar label; beta =",beta,flush=True)
    return a

def sm_prod(v):
    a=O
    for z in v:a*=z
    return a

def literal(N,pre):
    _,c,X,w,bold,*_=pre
    o=old()
    xo,_,Ao,D=o.named()
    t=arb(15).sqrt()
    cv=lambda x:sm(arb(fmpq(str(q)))*t**i for i,q in enumerate(x.to_list()[::-1]))
    xp=[cv(z)for z in xo]+c
    b=[bold[0]]+[Z]*5+[bold[1]]+w
    pp=[]
    for j in range(7):
        pol=D([o.O if i==j else o.Z for i in range(7)])
        pp.append([cv(pol.get((k,),o.Z))for k in range(5)])
    ev=lambda pol,x:sm(z*x**i for i,z in enumerate(pol))
    E=[[ev(p,x)for x in c]for p in pp]
    A=[list(map(cv,p))for p in Ao]+[[sm(z*x**(i+1)/(i+1)for i,z in enumerate(p))-dot(n,w)
                                  for p,w in zip(pp,E)]+n for x,n in zip(c,N)]
    assert len(A)==20 and len(xp)==20 and all(len(r)==i+1 for i,r in enumerate(A))
    assert all((sm(r)-x).contains(0)for x,r in zip(xp,A))
    assert all(nz(b[i])for i in [0,6,*range(9,20)])
    assert b[7]==b[8]==Z and b[9]==O and b[-1]==-O and (xp[9]-xp[-1]).contains(0)
    assert all(all(z==Z for z in row)for row in N[:2])
    Xp=[O-a for a in xp]
    for m in range(7):
        Dr=[v-wi*xi**(m+1)/(m+1)for v,wi,xi in
            zip(push(N,[wi*xi**m for wi,xi in zip(w,X)]),w,X)]
        vv=[sm(b[k]*Xp[k]**m*A[k][i]for k in range(i,20))-b[i]*Xp[i]**(m+1)/(m+1)
            for i in range(20)]
        assert all((a+d).contains(0)for a,d in zip(vv[:7],[dot(e,Dr)for e in E]))
        assert all((a-d).contains(0)for a,d in zip(vv[7:],Dr))
        if m==0:assert all(z.contains(0)for z in Dr)
        if m==1:assert all((a-d).contains(0)for a,d in zip(Dr,pre[-2]))
    assert nz(push(N,pre[-2])[-2])
    trees,sz=o.trees(11)
    assert sum(map(len,trees[:11]))==1205 and len(trees[11])==1842
    vals={():[O]*20};acts={():xp};num={():Fraction(1)}
    fails={};strict=None
    for i in range(1,12):
        for t in trees[i]:
            if t:
                z=[O]*20;s=Fraction(1)
                for u in t:
                    if u not in acts:acts[u]=[dot(a,vals[u])for a in A]
                    z=[a*b for a,b in zip(z,acts[u])]
                    s*=num[u]/sz[u]
                vals[t],num[t]=z,s
            # Division of exact target enclosed independently, not used as equality evidence.
            q=arb(num[t].numerator)/(i*num[t].denominator)
            err=dot(b,vals[t])-q
            if nz(err):
                fails[i]=fails.get(i,0)+1
                if strict is None:strict=(i,t)
    assert list(fails)==[11] and strict==(11,((),(),tuple([()]*7)))
    assert len(trees[7])==48
    for t in trees[7]:
        for i in range(7):
            tgt=arb(num[t].numerator)/(7*(8+i)*num[t].denominator)
            assert (dot(b,[a*x**i for a,x in zip(acts[t],xp)])-tgt).contains(0)
    print("Literal original tableau: 20 row sums, seven lifted defects, actual local pair, and zero helper rows checked.",flush=True)
    print("Literal original check: 1205 through ten and all retained 336 enclose their exact identities.",flush=True)
    print("Strict size-eleven failure: two leaves and the size-eight bush; separated failures",fails[11],flush=True)
