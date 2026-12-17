"""Six proper reflected active seeds, nonzero actual sixth diagonal.

Reuse the §18.59 first-four lift, dense fifth, and monomial deflation.
The only new finite computation is one degree-six determinant in that
same algebra. Pass the pinned tracked current-repeat source as argv[1].
"""
from hashlib import sha256
from pathlib import Path
from sys import argv

path = Path(argv[1]).resolve()
source = path.read_bytes()
assert sha256(source).hexdigest() == (
    "10efb6b95b9af45c7a08ac6b620189f644edcb0e98e729c1c1336b2a106ee567"
)
source = source.decode()

start = """        def reverse_five(X,a,P,h,ih,times,evalq,JL):
            nonlocal five_twelve_lead,no_late_count
"""
prior = """            if run_late_one_active:
                for omit in X:"""
finish = """        if run_twelve_five:
            print("physical twelve reverse-five inherited:"""
assert all(source.count(x) == 1 for x in (start, prior, finish))
setup = """        diag_count=0
        diag_products=[1]*5
        G=hull([0,*fwd])
        Gt={t:J(G,t) for t in fwd}
        M={(t,l):J(card([0,*fwd],l),t) for t in fwd for l in fwd}
        assert prod(Gt.values())%p==1301
        assert all(BW[t]*PW[t]%p for t in fwd)
        diag_coeff={}
        for T in combinations(fwd,3):
            rw=prod(T[j]-T[i] for j in range(3) for i in range(j))*prod(BW[t] for t in T)
            for i,j in combinations(fwd,2):
                value=rw*(j-i)*det([[M[t,i],M[t,j],Gt[t]] for t in T])
                value=value*inv(BW[i]*BW[j]*PW[i]*PW[j])%p
                indices=tuple(int(t in T)-int(t in (i,j)) for t in fwd)
                diag_coeff[indices]=(diag_coeff.get(indices,0)+value)%p

"""
probe = """            P6,_,_=remove_monomial_profiles(P,X,h)
            r0=1-a
            C5={i:card([0,*X],i) for i in X}
            def fit(f):
                return [sumq(sc(f(i),h[i]) for i in X[:-1]), [f(y)%p]]
            top=fit(lambda i:C5[i][5])
            nxt=fit(lambda i:C5[i][4]+sum(X)*C5[i][5])
            den=bsub([sc(r0,z) for z in top],nxt)
            num=bsub(bprod(den,fit(lambda i:ev(C5[i],r0))),
                      [sc(ev(hull([0,*X]),r0),z) for z in bprod(top,top)])
            assert len(den)==2 and len(num)==3
            groups={}
            for powers,k in diag_coeff.items():
                if not k: continue
                ey,ea=powers[fwd.index(1-y)],powers[fwd.index(a)]
                q=[k]
                for t,e in zip(fwd,powers):
                    if e and t not in (1-y,a):
                        q=times(q,(h if e==1 else ih)[1-t])
                groups[ey,ea]=add(groups.get((ey,ea),[]),q)

            dp=([[1]],den,bprod(den,den))
            np=([[1]],num,bprod(num,num))
            target=[]
            for (ey,ea),q in groups.items():
                prodq=bprod(np[1+ea],dp[1-ea])
                target=bsub(target,[[]]*(1+ey)+[neg(times(q,z)) for z in prodq])
            assert len(target)<=7

            red6=lambda f:qr(f,P6)[1]
            mul6=lambda f,g:red6(times(f,g))
            lead=norm(P6,red6(sy[2]))
            assert lead,(X,"dense fifth leader")
            il=mi(red6(sy[2]),P6)
            c0,c1=[mul6(g,il) for g in sy[:2]]
            def two_norm(G):
                G=[red6(g) for g in G]+[[]]*max(0,2-len(G))
                while len(G)>2:
                    z=G.pop()
                    G[-2]=red6(add(G[-2],neg(mul6(z,c0))))
                    G[-1]=red6(add(G[-1],neg(mul6(z,c1))))
                q,r=G
                return norm(P6,red6(add(mul6(q,q),
                              add(neg(mul6(c1,mul6(q,r))),mul6(c0,mul6(r,r))))))
            values=[lead]+[two_norm(g) for g in (den,num,[[],[1]],target)]
            assert all(values),(X,a,values)
            diag_products[:]=record(diag_products,values)
            diag_count+=1
"""
report = """        assert diag_count==720 and diag_products==[95113,66115,81964,97244,41319]
        print("no-late active weighted sixth, nonzero diagonal:",p,diag_count,diag_products)
"""
source = source.replace(start, setup + start.replace("no_late_count", "no_late_count,diag_count"))
source = source.replace(prior, probe + prior)
source = source.replace(finish, report + finish)
argv[:] = [str(path), "--physical-thirteen-fourteen-one-active"]
exec(compile(source, str(path), "exec"), {"__name__": "__main__", "__file__": str(path)})
