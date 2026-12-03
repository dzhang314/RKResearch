"""Reconstruct actual old and raw rows, then check the original uneliminated marks."""
from quad import tableau,read,arb,ar,Z,O,I,mul,val,card,graft,multi,phi_stage,phi_vec,density
from math import comb
from itertools import combinations

def sum_size(t):return 1+sum(map(sum_size,t))

def build():
    tableau.read=read
    A,D,q,old,mu,U,LP=tableau.front()
    raw=U["raw"];lam=U["lam"]
    rr=[card(raw,i)for i in range(4)]
    vv=[[I(mul(p,C),O,O)/v for C,v in zip(rr,lam,strict=True)]for p in LP]
    uu=[[v-val(p,c)for c,v in zip(raw,V,strict=True)]for p,V in zip(LP,vv,strict=True)]
    T=[O-x for x in raw]
    M=[[Z]*4 for j in range(4)]
    M[2][0],M[2][1],M[1][0]=U["m"]
    for i in range(3):M[3][i]=T[i]-sum(m[i]for m in M[:3])
    N=[[v*lam[i]/l for i,v in enumerate(row)]for row,l in zip(M,lam,strict=True)]
    for i in range(4):
        c=raw[i]
        row=[v-sum(N[i][j]*val(p,raw[j])for j in range(i))+
             sum(UU[i]*Q[k]for UU,Q in zip(uu,q,strict=True))
             for k,(p,v) in enumerate(zip(zip(*D,strict=True),tableau.integ(D,c),strict=True))]
        A.append(row+N[i][:i])
        tableau.zr(sum(A[-1])-c)
    nodes=old+raw[:2]+[O]
    b=[Z]*15
    for j,i in enumerate(tableau.OLDIDX):
        b[i]=I(card(nodes,j),O,O)-(lam[2]if j==8 else Z)
    b+=lam
    assert all(len(row)==i for i,row in enumerate(A))
    print("old and raw nineteen literal strict rows, original high tap guards retained")
    return A,b,D,q,N,U,vv

def replay(name,make,calc,A,b,D,Q,N,U,V):
    T=make(8);phi=calc(A);dot=tableau.dot;zr=tableau.zr
    w=U["raw"][2]
    nz=0;safe=[];lo=[]
    for n in range(1,9):
        for t in T[n]:
            p=phi(t);q=[dot(Q0,p[:15])for Q0 in Q]
            z=[dot(r,p[:15])for r in D]
            # Original physical w profile, not an eliminated quadratic read.
            zr(p[17]-p[14])
            f=[p[15+i]-val(z,c)for i,c in enumerate(U["raw"])]
            v_w=dot([v0[2]for v0 in V],q)
            if n<=6:
                zr(v_w)
                if n==6:lo.append(q[:2])
            elif n==7:
                zr(v_w-U["wamp"]*z[8])
                zr(v_w+dot(N[2][:2],f[:2]))
                if 0 not in v_w:nz+=1
                if all(sum_size(v)<=5 for v in t):safe.append(q[2:4])
            else:
                if t==((),)*7:
                    zr(v_w);zr(phi((t,))[17]-phi((t,))[14])
    assert nz==20
    for A0 in (safe,lo):
        assert any(0 not in a*d-b*c for (a,b),(c,d) in combinations(A0,2))
    # Next order-eleven gate not paid: original observable d2-f at size eight.
    u=()
    for _ in range(7):u=(u,)
    p=phi(u);pol=[dot(r,p[:15])for r in D]
    f=[p[15+i]-val(pol,c)for i,c in enumerate(U["raw"])]
    rr=dot(U["d2"],f[:2])
    assert 0 not in rr
    def e(t):return dot(b,phi(t))-O/density(t)
    q1=sum((-1)**i*comb(2,i)*e(tuple(sorted((u,)+((),)*i)))for i in range(3))
    q2=sum((-1)**i*comb(3,i)*e(tuple(sorted(u+((),)*i)))for i in range(4))/3
    zr(q1-q2-rr)
    print(name,"200 original old/raw w matches, safe bush8 unary still matches; safe/lower rank 2/2 and live mixed w actions",nz)
    print(name,"original chain8 d2 marked size11 error",rr.str(20))

if __name__=="__main__":
    A,b,D,Q,N,U,V=build()
    replay("graft + scalar",graft,phi_stage,A,b,D,Q,N,U,V)
    replay("multisets + vectors",multi,phi_vec,A,b,D,Q,N,U,V)
