"""Independently replay all exact low scalar ranks and a complete distinct-old placement screen."""
from itertools import permutations,combinations
from math import prod
from flint import arb,arb_mat
from geometry import B,one,zero,nz,certify,system,ev,prim,nod,mul,p5

def dot(a,b):return sum(x*y for x,y in zip(a,b,strict=True))
def solve(M,R):
    A=[list(m)+[r] for m,r in zip(M,R,strict=True)]
    for j in range(len(M)):
        s=max(range(j,len(M)),key=lambda i:abs(A[i][j].mid()))
        A[j],A[s]=A[s],A[j]
        v=A[j][j]
        assert nz(v),(j,v)
        A[j]=[x/v for x in A[j]]
        for i in range(len(M)):
            if i!=j:
                k=A[i][j]
                A[i]=[a-k*b for a,b in zip(A[i],A[j],strict=True)]
    return [r[-1] for r in A]
def vals(f,s):return [ev(f,x) for x in s]
def normalize(f,n):return f+[zero]*(n-len(f))
def add(f,g):
    n=max(len(f),len(g))
    return [a+b for a,b in zip(normalize(f,n),normalize(g,n),strict=True)]
def derivative(f):return [j*u for j,u in enumerate(f) if j]
def cardinal(x):
    out=[]
    for i,c in enumerate(x):
        other=x[:i]+x[i+1:]
        den=prod(c-u for u in other)
        assert nz(den)
        out.append(ev(prim(nod(other)),one)/den)
    return out

def inspect_gamma(y):
    x,e,z,nu,k,T=system(y,True)
    h=mul([zero,-one,one],[B("1/5"),-one,one])
    g0=[zero,one,-3*one,2*one]
    g1=[zero,zero,one,-2*one,zero,one]
    f0=[zero,-one,one];f1=[zero,-one,zero,zero,zero,zero,one]
    S=[zero,zero,one,-2*one,one]
    w=add(S,[k*d for d in derivative(S)])
    d=derivative(mul(S,[-y[0],one]))
    assert all(nz(ev(w,v)) or nz(ev(d,v))for v in y)
    ws=add(w,[-ev(w,y[0])/ev(d,y[0])*a for a in d])
    assert nz(ev(d,y[0])) and nz(ev(ws,y[1]))
    assert nz(ev(h,x[-1]))
    # F rank on last three; restrict to earlier columns by the same subminor.
    M=arb_mat([vals(v,x[-3:]) for v in (h,g0,g1)])
    assert nz(M.det())
    assert any(nz(M[i,1]*M[j,2]-M[j,1]*M[i,2])for i,j in combinations(range(3),2))
    assert any(nz(v)for v in T)
    weights=cardinal(x+[zero,one])
    assert all(nz(a) for a in weights)
    assert all(a>0 for a in weights)
    endpoint=[a-B("1/42") for a in weights[-2:]]
    assert all(nz(a) for a in endpoint)
    print("Live Gamma guards: all eight scalar masses positive, both forced square endpoint masses nonzero.")
    xs=[zero,-one,one]
    M=[];rhs=[]
    for u,pp in [(h,[[zero]*i+xs for i in range(5)]),
                 (g0,[[zero]*i+xs for i in range(4)]),
                 (g1,[[zero]*i+xs for i in range(4)]),(f0,[w,d]),(f1,[w,d])]:
        W=[b*ev(u,x0)for b,x0 in zip(weights[:6],x,strict=True)]
        for p in pp:
            M.append([W[i]*ev(p,y[j])for i in range(6)for j in range(i)])
            rhs.append(dot(W,vals(prim(p),y)))
    assert len(M)==17 and all(len(m)==15 for m in M)
    Piv=[];R=[m[:] for m in M];I=list(range(17))
    for j in range(15):
        s=max(range(j,17),key=lambda i:abs(R[i][j].mid()))
        I[j],I[s]=I[s],I[j];R[j],R[s]=R[s],R[j]
        v=R[j][j]
        assert nz(v),(j,v)
        Piv.append(abs(v))
        for i in range(j+1,17):
            f=R[i][j]/v
            R[i]=[a-f*b for a,b in zip(R[i],R[j],strict=True)]
    aa=solve([M[i] for i in I[:15]],[rhs[i] for i in I[:15]])
    # Only a check of binding: exact coverage of omitted rows is by span/chronology.
    assert all((dot(m,aa)-r).contains(0) for m,r in zip(M,rhs,strict=True))
    print("Actual 17 affine scalar equations: explicit rank-15 guarded pivot and all row bindings.",
          "Omitted rows",I[15:])
    return nu

def early(nodes,m):
    D=[m[i]*prod(nodes[i]-nodes[j] for j in range(4) if j!=i) for i in range(4)]
    assert all(nz(u)for u in D)
    mn=None
    for i,j,k,h in permutations(range(4)):
        u,v,w,z=[nodes[a]for a in (i,j,k,h)]
        d0=-u*u/2
        cov=d0*D[i]
        d1=cov/D[j];d2=cov/D[k]
        assert nz(d1) and nz(d2)
        tap=(d1+v*v/2)/u
        evv=(tap*u*u-v**3/3)/d1
        fvv=tap*d0/d1
        Ew=2*u/3+(w-u)*(evv-2*u/3)/(v-u)
        Fw=(w-u)*fvv/(v-u)
        g,h1=solve([[u,v],[u*u,v*v]],[d2+w*w/2,Ew*d2+w**3/3])
        r=g*d0+h1*d1-Fw*d2
        assert nz(r),(i,j,k,r)
        margin=abs(r).lower()
        mn=margin if mn is None else min(mn,margin)
    return mn

def inspect_old(y,nu):
    l=y[0]
    mu=[(l**(j+1)-nu)/(j+1) for j in range(5)]
    ab=solve([[mu[k]-mu[k+1],mu[k+1]-mu[k+2]]for k in (1,2)],
             [B("1/6"),B("1/12")])
    a,b=ab
    assert nz(a+b)
    m1=(a*mu[1]+b*mu[2]-B("1/2"))/(a+b)
    assert all(nz(a+b*u)for u in y+[one])
    print("When the affine old ratio applies, no dirty clock can follow the literal endpoint.")

    q4=0
    for u,v in combinations(y,2):
        f=nod([zero,u,v,one])
        assert abs(dot(f,mu))>B("1e-8")
        q4+=1
    assert q4==15
    print("All fifteen four-clock supports fail a pure degree-four m-moment (absolute defect >1e-8).")

    q5=0;min_q5=None
    for nodes in combinations(y,3):
        c=[zero]+list(nodes)+[one]
        mm=solve([[q**k for q in c]for k in range(5)],mu)
        assert all(nz(u)for u in mm[1:-1])
        assert abs(mm[-1]-m1)>B("1e-7")
        # This already excludes repeat-origin, repeat-interior, and inactive repeat-1.
        dg=mm[-1]-m1
        mn=early(list(nodes)+[one],mm[1:-1]+[dg])
        min_q5=mn if min_q5 is None else min(min_q5,mn)
        q5+=1
    assert q5==20 and min_q5>B("1e-7"),min_q5
    print("All twenty five-clock supports: wrong aggregate m_1 for repeat-0, repeat-interior, or inactive repeat-1.")
    print("All 480 active repeat-1 chronologies fail the actual early Ld residual (absolute defect >1e-7).")

    blocks=0;least=None
    for ids in combinations(range(6),4):
        c=[zero]+[y[i]for i in ids]
        mm=solve([[q**k for q in c]for k in range(5)],[u-m1 for u in mu])
        assert all(nz(u)for u in mm[1:])
        mn=early(c[1:],mm[1:])
        least=mn if least is None else min(least,mn)
        blocks+=1
    assert blocks==15 and least>B("1e-7"),least
    print("All 15 four-interior subsets and 360 six-distinct old chronologies fail true early Ld (absolute defect >1e-7).")

def main():
    y=certify()
    nu=inspect_gamma(y)
    inspect_old(y,nu)
if __name__=="__main__":
    main()
