#!/usr/bin/env python3
"""Actual grade-eight extension of the diffuse old fifth-print tableau."""
from functools import lru_cache
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from math import prod
from pathlib import Path
from sys import argv
from sympy import Rational as Q

path=Path(__file__).resolve().parents[1]/"dirk14-half-trapezoid-diffuse-fifth-print-order10"
assert sha256((path/"SHA256SUMS").read_bytes()).hexdigest()==(
    "9fd5276e2088c4a51e2dcd84be795db8a5b7db63824bb29ed803e70c6e87adc3"
)
spec=spec_from_file_location("diffuse10",path/"replay.py")
prior=module_from_spec(spec)
spec.loader.exec_module(prior)
pw=prior.powers


def literal():
    old=prior.literal()
    K=old["K"]
    cv,O,Z=K.convert,K.one,K.zero
    E,EJ,D,C,X,ph=(old[k] for k in ("E","EJ","D","C","X","ph"))
    A,d,eo,fd,fe=(old[k] for k in ("A","df","eold","fd","fe"))
    w,wo,po,k5,k6=(old[k] for k in ("w","wo","polds","k5","k6"))
    u,v,R5,rr6,rr7=(old[k] for k in ("u","v","R5","rho6","rho7"))
    mul,solve=old["mul"],old["solve"]
    dot=lambda a,b:sum((x*y for x,y in zip(a,b)),Z)
    prodv=lambda a,b:[x*y for x,y in zip(a,b)]
    sub=lambda a,b:[x-y for x,y in zip(a,b)]
    R6=sub(k6,mul(E,mul(D,rr6)))
    pad5=sub(prodv(X,k5),mul(E,mul(D,prodv(po,eo))))
    # Next actual test, outside order eleven: the stage c^5 A(c^2).
    old9=[x**8/cv(3)+y*x*x for x,y in zip(C,d)]
    stage9=sub([x**8/cv(3) for x in ph],mul(E,mul(D,old9)))
    H=[Z,w[1]*X[1]**3/cv(6)]
    fix=cv(Q(1,10**9))
    vbase=[u,v,R5,pad5,R6]
    items=vbase+[stage9]
    rhs=[-(a[1]*H[1]) for a in items]
    rhs[-1]+=fix
    H+=solve([a0[2:] for a0 in items],rhs)
    assert all(dot(H,a0)==Z for a0 in vbase) and dot(H,stage9)==fix
    print("First literal trapezoid and all five static size-eight reads paid on the live H tail pivot.",flush=True)

    raw0=[[Z],[X[1]/cv(2)]*2]
    for i in range(2,8):
        inds=[0,1,i]
        out=solve([[X[j]**k for j in inds] for k in range(3)],
                  [X[i],X[i]**2/cv(2),X[i]**3/cv(3)+H[i]/w[i]])
        row=[Z]*(i+1)
        for j,x in zip(inds,out):
            row[j]=x
        raw0.append(row)
    f2=[[x**j for x in X[:3]] for j in range(3)]
    basis=[]
    for i in range(3,8):
        for j in range(3,i+1):
            p=solve(f2,[-X[j]**k for k in range(3)])+[Z]*(i-2)
            p[j]=O
            assert all(dot(p,pw(X,k))==Z for k in range(3))
            basis.append((i,p))
    assert len(basis)==15
    Dold=mul(A,d)
    Eold=mul(A,eo)
    before_d=[uu+fd[5]*q+fd[6]*s for uu,q,s in zip(mul(EJ,fd),k5,k6)]
    before_e=[uu+fe[5]*q+fe[6]*s for uu,q,s in zip(mul(EJ,fe),k5,k6)]
    post_d=sub(before_d,mul(E,mul(D,Dold)))
    post_e=sub(before_e,mul(E,mul(D,Eold)))
    oldxd=dot(wo,prodv(eo,Dold))
    oldxe=dot(wo,prodv(eo,Eold))
    m5=prodv(w,k5)
    h=[a/b for a,b in zip(H,w)]
    du=[-x for x in u]
    c7mom=[dot(wo,prodv(pw(po,j),rr7)) for j in range(6)]
    def equations(rows,k7):
        mh=[w[i]*dot(row,h) for i,row in enumerate(rows)]
        mk=[w[i]*dot(row,k5) for i,row in enumerate(rows)]
        G=[w[i]*(dot(row,pw(X,3))-X[i]**4/cv(4)) for i,row in enumerate(rows)]
        return [
            dot(G,u),dot(G,R5),
            dot(H,post_d)+dot(mh,du)+fd[7]*dot(H,k7),
            dot(H,post_e)+dot(mh,R5)+fe[7]*dot(H,k7),
            oldxd+dot(m5,before_d)+dot(mk,du)+fd[7]*dot(m5,k7),
            oldxe+dot(m5,before_e)+dot(mk,R5)+fe[7]*dot(m5,k7),
        ]+[z+dot(w,prodv(pw(X,j),k7)) for j,z in enumerate(c7mom)]
    N=len(basis)+8
    def take(vals):
        rows=[r[:] for r in raw0]
        for (i,p),x in zip(basis,vals):
            rows[i]=[v+x*u for v,u in zip(rows[i],p)]
        return rows,vals[-8:]
    c0=equations(*take([Z]*N))
    cs=[]
    for j in range(N):
        y=[Z]*N;y[j]=O
        cs.append(sub(equations(*take(y)),c0))
    F=[list(row)+[-cq] for row,cq in zip(zip(*cs),c0)]
    r=0; piv=[]
    for j in range(N):
        i=next((k for k in range(r,len(F)) if F[k][j]),None)
        if i is None:continue
        F[r],F[i]=F[i],F[r]
        q=F[r][j];F[r]=[v/q for v in F[r]]
        for i in range(len(F)):
            if i!=r and F[i][j]:
                q=F[i][j];F[i]=[a-q*b for a,b in zip(F[i],F[r])]
        piv.append(j); r+=1
    assert all(not any(v) for v in F[r:])
    sol=[Z]*N
    for j,ff in zip(piv,F):
        sol[j]=ff[-1]
    raw,k7=take(sol)
    assert r==12 and equations(raw,k7)==[Z]*12
    print("Exact affine physical system: rank",r,"of 12 true equations on 23 literal null/print controls.",flush=True)

    G=[w[i]*(dot(row,pw(X,3))-X[i]**4/cv(4)) for i,row in enumerate(raw)]
    for i,row in enumerate(raw):
        for j in range(3):
            assert w[i]*(dot(row,pw(X,j))-X[i]**(j+1)/cv(j+1))==(H[i] if j==2 else Z)
    Nmat=[[w[j]*raw[j][i]/w[i] if i<=j else Z for j in range(8)] for i in range(8)]
    NE=[mul(Nmat,[row[j] for row in E]) for j in range(8)]
    new=[]
    for i in range(8):
        p=[EJ[i][j]-NE[j][i]+({5:k5,6:k6,7:k7}[j][i] if j>=5 else Z) for j in range(8)]
        new.append([dot(p,[q[k] for q in D]) for k in range(12)])
    rows=[row+[Z]*(20-len(row)) for row in A]+[new[i]+[Nmat[i][j] for j in reversed(range(8))]
                                              for i in reversed(range(8))]
    b=wo+list(reversed(w))
    c=C+list(reversed(ph))
    xx=[O-x for x in c]
    assert all(sum(row,Z)==x and all(a==Z for a in row[i+1:]) for i,(row,x) in enumerate(zip(rows,c)))
    p=[sub(mul(rows,pw(c,k)),[x**(k+1)/cv(k+1) for x in c]) for k in (5,6,7)]
    for v0,s in zip(p,(k5,k6,k7)):
        assert v0[12:]==list(reversed(s))
    for q,n in zip(p,(8,7,6)):
        assert all(dot(b,prodv(pw(xx,j),q))==Z for j in range(n))
    assert all(dot(b,prodv(pw(xx,j),prodv(p[0],p[0])))==Z for j in (0,1))
    assert dot(b,prodv(p[0],p[1]))==Z
    e=eo+list(reversed(k5))
    dd=d+[Z]*8
    for q in (e,dd,p[0]):
        assert dot(b,prodv(p[0],mul(rows,q)))==Z
    getz=lambda q:sub(list(reversed(q[12:])),mul(E,mul(D,q[:12])))
    Ud,Ue=(getz(mul(rows,q)) for q in (dd,e))
    Z8=vbase+[Ud,Ue]
    assert all(dot(H,a)==Z for a in Z8)
    assert dot(G,u)==dot(G,R5)==Z
    err=dot(b,prodv(pw(c,2),mul(rows,prodv(pw(c,5),mul(rows,pw(c,2))))))-O/cv(324)
    assert err==fix
    print("Literal higher rows and both true unary residuals, all original mixed conditions unchanged.")
    print("Strict order-12 original tree c^2 A(c^5 A(c^2)) has defect +10^-9.")
    return locals()


def all_trees(T):
    b,rows,K=get(T,("b","rows","K"))
    H,G,getz=T["H"],T["G"],T["getz"]
    O,Z=K.one,K.zero
    cv=K.convert
    def dot(a,b):return sum((x*y for x,y in zip(a,b)),Z)
    api=prior.base
    @lru_cache(None)
    def av(t):
        v=phi(t)
        return [dot(row,v) for row in rows]
    @lru_cache(None)
    def phi(t):
        sub=[av(s) for s in t]
        return [prod((u[j] for u in sub),start=O) for j in range(20)]
    n=0
    for q in range(1,12):
        for t in api.trees(q):
            v=phi(t)
            assert dot(b,v)==O/cv(api.den(t)),t
            if q<=8:
                z=getz(v)
                assert dot(H,z)==Z,t
                if q<=7:
                    assert dot(G,z)==Z,t
            n+=1
        print("Original rooted grade",q,"cumulative",n,flush=True)
    assert n==3047
    print("Exact 3047 original weights through eleven, and all original stage residuals through eight rechecked.",flush=True)
    for q,count in ((13,1301),(14,1983)):
        rows=tuple(t for t in api.trees(q) if all(api.size(s)<=6 for s in t))
        assert len(rows)==count
        for t in rows:
            a=[av(s) for s in t]
            vv=[prod((v[i] for v in a),start=O) for i in range(20)]
            assert dot(b,vv)==O/cv(api.den(t)),t
    print("Original small-child families at 13 and 14 remain exactly paid.",flush=True)


def get(x,names):
    return tuple(x[k] for k in names)


if __name__=="__main__":
    T=literal()
    if "--all-trees" in argv:
        all_trees(T)
