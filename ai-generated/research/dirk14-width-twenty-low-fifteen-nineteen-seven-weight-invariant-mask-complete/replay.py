from functools import reduce
from itertools import combinations
from math import comb, isqrt
from sys import argv

mode=argv[1] if len(argv)>1 else 'standard'
assert mode in ('standard','direct')
legendre=[(-1)**(7+j)*comb(7,j)*comb(7+j,j) for j in range(8)]
assert legendre==[-1,56,-756,4200,-11550,16632,-12012,3432]

for mod, expected_nodes in (
    (3877,(55,530,989,1939,2889,3348,3823)),
    (6709,(444,1398,2053,3355,4657,5312,6266)),
):
    assert all(mod%d for d in range(2,isqrt(mod)+1))
    def trim(a):
        a=[x%mod for x in a]
        while a and not a[-1]:
            a.pop()
        return a

    def val(a,x):
        return reduce(lambda h,b:(h*x+b)%mod,a[::-1],0)

    def inv(a):
        return pow(a%mod,-1,mod)

    def add(a,b):
        c=[0]*max(len(a),len(b))
        for i,x in enumerate(a): c[i]+=x
        for i,x in enumerate(b): c[i]+=x
        return trim(c)

    def sc(a,s):
        return trim([x*s for x in a])

    def sub(a,b):
        return add(a,sc(b,-1))

    def mul(a,b):
        if not a or not b:
            return []
        c=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b): c[i+j]+=x*y
        return trim(c)

    def rem(a,b):
        assert b
        a=a[:]
        ib=inv(b[-1])
        while len(a)>=len(b):
            d=len(a)-len(b); u=a[-1]*ib%mod
            for i,t in enumerate(b): a[d+i]=(a[d+i]-u*t)%mod
            a=trim(a)
        return a

    def scalar_det(A):
        n=len(A)
        A=[[x%mod for x in r] for r in A]
        ans=1
        for j in range(n):
            k=next((i for i in range(j,n) if A[i][j]),None)
            if k is None:
                return 0
            if k!=j:
                A[k],A[j]=A[j],A[k]
                ans=-ans
            p=A[j][j]
            ans=ans*p%mod
            for i in range(j+1,n):
                u=A[i][j]*inv(p)%mod
                A[i]=[(x-u*y)%mod for x,y in zip(A[i],A[j])]
        return ans%mod

    def coprime(a,b):
        assert len(a)>1 and b
        if mode=='standard':
            while b: a,b=b,rem(a,b)
            return len(a)==1
        n=len(a)-1
        cols=[rem(([0]*j)+b,a) for j in range(n)]
        mat=[[z[i] if i<len(z) else 0 for z in cols] for i in range(n)]
        return scalar_det(mat)!=0

    def prod(a):
        return reduce(mul,a,[1])

    def sumP(a):
        return reduce(add,a,[])

    def det_coeff(A):
        n=len(A)
        if n==1:
            return A[0][0]
        return sumP(sc(mul(A[0][j],det_coeff([r[:j]+r[j+1:] for r in A[1:]])),(-1)**j)
                    for j in range(n) if A[0][j])

    def det_poly(A,bound):
        if mode=='standard':
            result=det_coeff(A)
            assert len(result)-1<=bound
            return result
        xs=list(range(bound+1))
        vals=[scalar_det([[val(p,x) for p in r] for r in A]) for x in xs]
        cards=[prod([[-y*inv(x-y),inv(x-y)] for y in xs if x!=y]) for x in xs]
        out=sumP(sc(a,b) for a,b in zip(cards,vals))
        assert val(out,bound+1)==scalar_det([[val(p,bound+1) for p in r] for r in A])
        return out

    # Outer variable x, with polynomial coefficients in sigma.
    def xmul(a,b):
        A=[[] for _ in range(len(a)+len(b)-1)]
        for i,u in enumerate(a):
            for j,v in enumerate(b): A[i+j]=add(A[i+j],mul(u,v))
        return A

    def xval(a,x):
        return reduce(lambda h,b:add(sc(h,x),b),a[::-1],[])

    def xvalpoly(a,s):
        return reduce(lambda h,b:add(mul(h,s),b),a[::-1],[])

    def J(a):
        return [[]]+[sc(u,inv(i+1)) for i,u in enumerate(a)]

    def xdiff(a):
        return [sc(u,i) for i,u in enumerate(a) if i]

    def xsub(a,b):
        return [sub(a[i] if i<len(a) else [],b[i] if i<len(b) else [])
                for i in range(max(len(a),len(b)))]

    nodes=tuple(r for r in range(mod) if val(legendre,r)==0)
    assert nodes==expected_nodes and legendre[-1]%mod
    assert all(val([j*legendre[j] for j in range(1,8)],x) for x in nodes)
    gauss,weights={},{}
    for a in nodes:
        card=prod([[-b,1] for b in nodes if b!=a])
        mu=inv(val(card,a))
        weight=sum(x*inv(i+1) for i,x in enumerate(card))*mu%mod
        gauss[a]=mu*inv(weight)%mod
        weights[a]=weight
    assert all(sum(weights[a]*pow(a,r,mod) for a in nodes)%mod==inv(r+1) for r in range(14))

    fourth,completions,fifth=0,0,0
    for Q in combinations(nodes,3):
        nodals=[prod([[-x,1] for x in Q if x!=v]) for v in Q]
        cst=[val(r,v) for r,v in zip(nodals,Q)]
        lags=[sc(r,inv(a)) for r,a in zip(nodals,cst)]
        G=[[]]+[[x] for x in mul(nodals[0],[-Q[0],1])]
        phi=xmul(G,[[0,-1],[1]])
        A=J(phi); B=J([[]]+phi)
        AA=[xval(A,z) for z in Q]; BB=[xval(B,z) for z in Q]
        ell=[sub(mul(AA[(i+1)%3],BB[(i+2)%3]),mul(AA[(i+2)%3],BB[(i+1)%3])) for i in range(3)]
        K=prod(ell)
        coeff=[sumP(sc(prod([ell[l] for l in range(3) if l!=j]),
                        -r[k]*inv((Q[j]*cst[j])**2)) for j,r in enumerate(lags)) for k in range(3)]
        H0=xmul([[]]+G,coeff)
        p0=xdiff(H0)
        U=[sumP(sc(mul(a,l),c*r[k]) for a,l,c,r in zip(AA,ell,cst,lags)) for k in range(3)]
        V=[sumP(sc(mul(a,l),c*r[k]) for a,l,c,r in zip(BB,ell,cst,lags)) for k in range(3)]
        assert not U[2] and not V[2]
        for d in nodes:
            if d in Q:
                continue
            D=sub(sc(xval(U,d),d),xval(V,d))
            N=sub(sc(xval(A,d),d),xval(B,d))
            Pd=xval(phi,d)
            R1=sub(mul(xval(A,d),D),mul(N,xval(U,d)))
            R2=add(mul(xval(p0,d),D),mul(K,N))
            R4=sub(mul(R1,R2),prod([xval(H0,d),Pd,D,D]))
            assert len(D)==4 and len(N)==2 and val(R1,d) and coprime(D,N)
            assert len(R4)==12
            fourth+=1
            Phi=xmul(phi,[[-d],[1]])
            W=xsub(V,[sc(u,d) for u in U])
            for z in (0,*Q,None):
                test=xvalpoly(W,[0,1]) if z is None else xval(W,z)
                assert len(test)==(5 if z is None else 4)
                assert coprime(R4,test)
                completions+=1
            num=xsub([prod([Pd,D,a]) for a in p0],[mul(R2,a) for a in phi])
            Jnum=J(num); Jphi=J(Phi)
            for e in nodes:
                if e in Q or e==d:
                    continue
                P5=xmul(Phi,[[-e],[1]])
                integrate=J(P5)
                Vphi=xval(Phi,e); Jphi_e=xval(Jphi,e)
                Zden=prod([Pd,D,K]); pnum_e=xval(num,e); Jnum_e=xval(Jnum,e)
                W_e=xval(W,e)
                C0=sub(mul(Jphi_e,pnum_e),mul(Vphi,Jnum_e))
                C1=sub(sub(mul(Jphi_e,Zden),mul(W_e,pnum_e)),prod([Vphi,R2,xval(U,e)]))
                C2=sc(mul(W_e,Zden),-1)
                rows=[[[1],[a],[a*a%mod],sc(l,c*gauss[a]),mul(xval(integrate,a),sc(l,c))]
                      for a,l,c in zip(Q,ell,cst)]
                rows.append([N,sc(N,d),sc(N,d*d),sc(D,gauss[d]),mul(D,xval(integrate,d))])
                B5=det_poly(rows+[[[],[],[],[gauss[e]],xval(integrate,e)]],4)
                A5=det_poly(rows+[[[1],[e],[e*e%mod],[],[]]],6)
                R6=add(sub(prod([C2,B5,B5]),prod([C1,A5,B5])),prod([C0,A5,A5]))
                assert len(R6)==22 and coprime(R4,R6)
                fifth+=1
    assert (fourth,completions,fifth)==(140,700,420)
    print(f'{mod}: 140 full-degree fourth roles, 700 completion guards, 420 full-degree fifth exclusions.')
