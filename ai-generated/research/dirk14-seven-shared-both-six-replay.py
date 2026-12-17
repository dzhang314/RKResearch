"""Early numerical-zero raw, using the shared forward cyclic fifth."""
from hashlib import sha256
from pathlib import Path
from sys import argv

path=Path(argv[1]).resolve()
source=path.read_bytes()
assert sha256(source).hexdigest()==(
    "10efb6b95b9af45c7a08ac6b620189f644edcb0e98e729c1c1336b2a106ee567"
)
source=source.decode()
start="        def reverse_five(X,a,P,h,ih,times,evalq,JL):\n"
hook="                uniform_count[0]+=1\n"
finish="            print(\"uniform cyclic fifth, monomial deflation:\",p,uniform_count[0],uniform_units)\n"
assert all(source.count(k)==1 for k in (start,hook,finish))
setup="""        zero_triples,zero_quads=set(),set()
        zero_two=[1]*5
        zero_three=[1]*4
        zero_four=1
"""
probe="""                nonlocal zero_four
                if X[:3] not in zero_triples:
                    zero_triples.add(X[:3])
                    K2=hull([0,r,s])
                    Kr,Ks=J(K2,r),J(K2,s)
                    K3=J(hull([0,r,s,w]),w)
                    assert Kr*Ks*K3*(2*s-r)%p
                    U0=r*Ks*inv(s*Kr)%p
                    LS={i:card([0,r,s],i) for i in (r,s)}
                    Ms={i:(J(LS[i],s)+c*U0*LS[i][2])%p for i in (r,s)}
                    v0={r:1,s:U0}
                    Es=(3*r*inv(2)%p,r+s)
                    Ew=(Es[1]+w*(Es[0]-Es[1])*inv(r))%p
                    D={0:(r*r+r*s+s*s)%p,r:9*r*r*inv(5)%p,
                       s:(sum(i**4*Ms[i] for i in (r,s))-s**5*inv(5))*inv(c*U0)%p}
                    T={0:c*sum(i*v0[i]*LS[i][2] for i in (r,s))%p,r:r*r*inv(2)%p,
                       s:sum(i*v0[i]*Ms[i] for i in (r,s))*inv(U0)%p}
                    atw=lambda m:sum(ev(card([0,r,s],i),w)*m[i] for i in (0,r,s))%p
                    D0,T0=atw(D),atw(T)
                    WW0={i:card([0,r,s,w],i) for i in (r,s,w)}
                    a0={i:J(WW0[i],w) for i in WW0}
                    a1={i:c*(WW0[i][2]+Ew*WW0[i][3])%p for i in WW0}
                    z0=[(sum(i**4*a0[i] for i in WW0)-w**5*inv(5))%p,
                        (sum(i**4*a1[i] for i in WW0)-c*D0)%p]
                    z1=[sum(i*v0[i]*a0[i] for i in (r,s))%p,
                        (sum(i*v0[i]*a1[i] for i in (r,s))+w*a0[w]-T0)%p,
                        w*a1[w]%p]
                    vv0=(z1[0]*z0[1]**2-z1[1]*z0[0]*z0[1]+z1[2]*z0[0]**2)%p
                    assert vv0,X
                    zero_two[:]=record(zero_two,[Kr,Ks,K3,2*s-r,vv0])
                    A0=X[:3]
                    K0=hull([0,*A0])
                    LL0={i:card(A0,i) for i in A0}
                    co={i:ev(LL0[i],0)*J(K0,i)%p for i in A0}
                    assert co[w]
                    den=[co[s],co[r]]
                    num=[0,(-co[w])%p]
                    U0={r:1,s:U,w:V}
                    CG=sum(ev(LL0[i],0)*J([0]+LL0[j],i)*U0[j]*prod([U0[k] for k in A0 if k!=i])
                           for i in A0 for j in A0)
                    start0,_=actual_four(r,s,w,(x,))
                    F0=start0(U0)[-1]
                    def pp(g,k):
                        a0=[1]
                        for i in range(k):a0=mul(a0,g)
                        return a0
                    def subU(g):
                        assert all(j<=2 and not k for i,j,k in g.f)
                        out=[]
                        for (i,j,_),b0 in g.f.items():
                            coefficient=mul(pp(num,j),pp(den,2-j))
                            out=add(out,[0]*i+sc(b0,coefficient))
                        return out
                    f0,g0=subU(F0),subU(CG)
                    assert len(f0)==len(g0)==5 and f0[0]==g0[0]==0
                    ns=res(f0[1:],g0[1:],det)
                    assert ns,X
                    zero_three[:]=record(zero_three,[co[w],f0[-1],g0[-1],ns])
                if X[:4] not in zero_quads:
                    zero_quads.add(X[:4])
                    C5={i:card(X[:4],i) for i in X[:4]}
                    target=sumq(times(ih[t],sumq(sc(ev(card(X[:3],t),0)*J([0]+C5[i],t),h[i])
                                    for i in X[:4])) for t in X[:3])
                    unit=norm(Q,qr(target,Q)[1])
                    assert unit,X
                    zero_four=zero_four*unit%p
"""
report="""            assert len(zero_triples)==120 and len(zero_quads)==360
            assert zero_two==[12509,12509,65988,40904,41254]
            assert zero_three==[6309,82097,51850,78567] and zero_four==79170
            print("numerical-zero after two:",p,120,zero_two)
            print("numerical-zero after three:",p,120,zero_three)
            print("numerical-zero after four:",p,360,zero_four)
"""
source=source.replace(start,setup+start)
source=source.replace(hook,hook+probe)
source=source.replace(finish,finish+report)
argv[:]=[str(path),"--physical-eleven-four-varied-uniform"]
exec(compile(source,str(path),"exec"),{"__name__":"__main__","__file__":str(path)})
