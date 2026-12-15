#!/usr/bin/env python3
"""Exact fixed-root tests for saturated DIRK14 fifth-space charts."""
from itertools import combinations, permutations
from math import comb, isqrt, prod
from sys import argv

D = [1,-27,225,-825,1485,-1287,429]
def leg(n,j):
    return (-1)**(n+j)*comb(n,j)*comb(n+j,j) if j<=n else 0
assert [56*d for d in D] == [(j+1)*leg(7,j+1) for j in range(7)]
H8 = [leg(6,j)+leg(7,j) for j in range(8)]

def run(p, expected, *, invariant_fourth=False, zero_pool=None):
    assert p>8 and 429 % p and all(p % i for i in range(2,isqrt(p)+1))
    inv = lambda x: pow(x,-1,p)
    def ev(f,x):
        return sum(v*pow(x,i,p) for i,v in enumerate(f)) % p
    def J(f,x,s=0):
        return sum(v*pow(x,i+s+1,p)*inv(i+s+1) for i,v in enumerate(f)) % p
    def hull(xs):
        f=[1]
        for x in xs:
            f=[(u-x*v)%p for u,v in zip([0]+f,f+[0])]
        return f
    def fit(xs,vs):
        out=[0]*len(xs)
        for x,v in zip(xs,vs):
            b=hull(y for y in xs if y!=x)
            z=v*inv(ev(b,x))
            out=[(u+z*t)%p for u,t in zip(out,b)]
        assert all(ev(out,x)==v%p for x,v in zip(xs,vs))
        return out
    def det(M):
        n=len(M)
        if n >= 8:
            # The larger fixed-root rank tests use modular elimination.
            A=[row[:] for row in M]
            ans=1
            for j in range(n):
                k=next((k for k in range(j,n) if A[k][j]),None)
                if k is None:
                    return 0
                if k!=j:
                    ans=-ans
                    A[k],A[j]=A[j],A[k]
                x=A[j][j]
                ans=ans*x%p
                v=inv(x)
                for k in range(j+1,n):
                    z=A[k][j]*v%p
                    A[k]=[(u-z*w)%p for u,w in zip(A[k],A[j])]
            return ans%p
        return sum((-1)**sum(a>b for i,a in enumerate(sig) for b in sig[i+1:])
                   *prod(row[j] for row,j in zip(M,sig))
                   for sig in permutations(range(n)))%p
    def comp(f):
        return [[(int(i==j+1) if j<3 else -f[i]*inv(f[4]))%p
                 for j in range(4)] for i in range(4)]
    def df(f,x):
        return ev([(i+1)*v for i,v in enumerate(f[1:])],x)
    def line_norm(M,a,b):
        return det([[int(i==j)*a + b*M[i][j] for j in range(4)] for i in range(4)])
    def quad_norm(M,a,b,c):
        pairs=list(combinations(range(4),2))
        data=[]
        for i,j in pairs:
            row=[]
            for k,l in pairs:
                u=int(i==k and j==l)
                deriv=M[i][k]*int(j==l)-M[j][k]*int(i==l) + int(i==k)*M[j][l]-int(j==k)*M[i][l]
                square=M[i][k]*M[j][l]-M[j][k]*M[i][l]
                row.append(a*u+b*deriv+c*square)
            data.append(row)
        return det(data)
    roots=[x for x in range(2,p) if ev(D,x)==0]
    assert len(roots)==6 and all(v*429%p==d%p for v,d in zip(hull(roots),D))
    grid=[0,1]+roots
    beta={x:J(hull(y for y in grid if y!=x),1)*inv(ev(hull(y for y in grid if y!=x),x))%p for x in grid}
    assert all(beta.values()) and all(ev(H8,x) for x in roots)
    if zero_pool=="clean":
        # Uniformly omit 429 in G=xD; that only scales the contact rows.
        I={(a,r): J(hull((0,*(s for s in roots if s!=r))),a)
           for a,r in permutations(roots,2)}
        assert all(I.values())
        nu={a:beta[a]*(1-a)*prod(a-r for r in roots if r!=a)%p for a in roots}
        assert all(nu.values())
        d2,d3=[],[]
        for a,b in permutations(roots,2):
            d2.append(det([[I[a,r],r*I[a,r]%p,I[b,r],r*I[b,r]%p]
                           for r in roots if r not in (a,b)]))
        def block(u,v,w,x):
            return [z*xk%p for z in (u,v,w) for xk in (1,x,x*x)]
        for a,b,c in permutations(roots,3):
            rows=[block(-I[b,r],I[a,r],0,r) for r in roots if r not in (a,b)]
            rows += [block(-I[c,r],0,I[a,r],r) for r in roots if r not in (a,b,c)]
            rows += [[0,0,nu[a],0,0,-nu[b]%p,0,0,0],
                     [0,0,nu[a],0,0,0,0,0,-nu[c]%p]]
            d3.append(det(rows))
        result=(prod(d2)%p,prod(d3)%p)
        assert len(d2)==30 and len(d3)==120 and all(result) and result==expected
        print(f"{p}: 30 two-clean and 120 three-clean orders; products {result}")
        return
    if zero_pool=="four":
        assert sorted((1-r)%p for r in roots)==roots
        def mul(f,g):
            out=[0]*(len(f)+len(g)-1)
            for i,x in enumerate(f):
                for j,y in enumerate(g):
                    out[i+j]=(out[i+j]+x*y)%p
            return out
        rec=[]
        for xs in permutations(roots,4):
            p3,p4=hull((0,*xs[:3])),hull((0,*xs))
            A=[J(p3,x)*inv(ev(hull(y for y in xs[:3] if y!=x),x))%p
               for x in xs[:3]]+[0]
            H=[hull(y for y in xs if y!=x) for x in xs]
            Id=[inv(ev(f,x)) for f,x in zip(H,xs)]
            B=[J(p4,x)*v%p for x,v in zip(xs,Id)]
            assert A[2] and B[3]
            # Each [v,u] means u X+v Y.
            L=[[0,1],[1,0],[-A[1]*inv(A[2])%p,-A[0]*inv(A[2])%p]]
            L.append([-sum(B[j]*L[j][k] for j in range(3))*inv(B[3])%p for k in range(2)])
            C=[[J([0]+H[j],x)*Id[i]*Id[j]*inv(xs[j])%p
                for j in range(4)] for i,x in enumerate(xs)]
            F,G=[0]*5,[0]*5
            for j in range(4):
                f=[1]
                for k in range(4):
                    if k!=j:
                        f=mul(f,L[k])
                for i in range(4):
                    v=C[i][j]
                    for k,u in enumerate(mul(f,L[i])):
                        F[k]=(F[k]+v*u)%p
                        G[k]=(G[k]+v*xs[j]*u)%p
            value=det([[0]*k+f+[0]*(3-k) for f in (F,G) for k in range(4)])
            assert value, (p,xs)
            rec.append(value)
        assert len(rec)==360 and prod(rec)%p==expected
        print(f"{p}: 360 ordered four-read quartic resultants; product {expected}")
        return
    if invariant_fourth:
        assert sorted((1-r)%p for r in roots)==roots
        ratios={}
        for a,b in permutations(roots,2):
            # Five forward contacts on (R_0,...,R_4,gamma).
            reads=[([0,1],a,0),([0,0,1],a,0),([0,0,0,1],a,ev(H8,a)),
                   ([0,-a,1],b,0),([0,0,-a,1],b,ev(H8,b))]
            rows=[[J(f,x,k) for k in range(5)]+[h] for f,x,h in reads]
            cof=[(-1)**j*det([row[:j]+row[j+1:] for row in rows])%p
                 for j in range(6)]
            assert cof[4] and all(sum(u*v for u,v in zip(row,cof))%p==0 for row in rows)
            ratios[a,b]={(1-x)%p: ev(cof[:5],x)*df([0]+D,x)*beta[x]%p for x in roots}
            assert all(ratios[a,b].values())
        rprod=mprod=1
        for ys in permutations(roots):
            V=ratios[(1-ys[5])%p,(1-ys[4])%p]
            xs=ys[:3]
            u=hull((0,*xs))
            f,g=[fit(xs,[V[x]*J(u,x,k) for x in xs]) for k in (0,1)]
            rprod=rprod*det([f+[0],[0]+f,g+[0],[0]+g])%p
            xs=ys[:4]
            h=[0]+fit(xs,[inv(x*V[x]) for x in xs])
            mprod=mprod*sum(V[x]*J(h,x)*inv(prod(x-y for y in xs if y!=x)) for x in xs)%p
        assert (rprod,mprod)==expected and rprod*mprod
        print(f"{p}: 30 forward pairs, 720 orders, resultant={rprod} mixed={mprod}")
        return
    rec=[1]*5
    for a in roots:
        f_roots=[x for x in roots if x!=a]
        F=hull(f_roots)
        assert ev(F,0) and ev(F,a)
        T={x:J(F,x,1) for x in roots}
        S={x:(J(F,1)-J(F,1,1)-J(F,x)+J(F,x,1))%p for x in f_roots}
        assert all(T.values()) and all(S.values())
        f=fit(f_roots,[-beta[x]*df(F,x)*T[x]*S[x] for x in f_roots])
        assert f[-1] and all(ev(f,x) for x in f_roots)
        M=comp(f)
        # j=4,5,6: R(a) divided by the common nonzero a F(a).
        u,v,w=[sum(T[x]*pow(x,i,p)*inv(x*df(F,x)*(a-x)*ev(f,x)) for x in f_roots)%p
               for i in range(3)]
        vals=[u,line_norm(M,v,-u),quad_norm(M,w,-v,u)]
        assert all(vals), (p,a,vals)
        for i,val in enumerate(vals):
            rec[i]=rec[i]*val%p
        for rho in f_roots:
            q_roots=[x for x in f_roots if x!=rho]
            Q=hull(q_roots)
            u,v=[sum(pow(x,i,p)*ev(H8,x)*inv(T[x]*df(Q,x)) for x in q_roots)%p for i in range(2)]
            vals=[line_norm(M,v,-u),u]
            assert all(vals), (p,a,rho,vals)
            for i,val in enumerate(vals,3):
                rec[i]=rec[i]*val%p
    assert rec == list(expected) and all(rec)
    print(f"{p}: 6 fixed quintics, 30 ordered placements; products {rec}")

if argv[1:]==["--invariant-fourth"]:
    for prime, expected in [(1361,(1276,85)),(202751,(166098,54511)),(202987,(168046,154115))]:
        run(prime,expected,invariant_fourth=True)
elif argv[1:]==["--zero-pool"]:
    for prime, expected in [(1361,(848,1360)),(202751,(168513,78975)),(202987,(133943,191273))]:
        run(prime,expected,zero_pool="clean")
    for prime, expected in [(1237,533),(202751,45589),(202987,104137)]:
        run(prime,expected,zero_pool="four")
else:
    assert not argv[1:], "expected no argument, --invariant-fourth or --zero-pool"
    for prime, expected in [
        (1237,[274,288,751,461,540]),
        (1361,[372,1258,155,1178,1334]),
        (202751,[1692,181623,13663,125532,59420]),
        (202987,[193449,58757,32264,56253,169646]),
    ]:
        run(prime,expected)
