"""Reconstruct the fixed transfers, then test every distinct residual clean clock and pole."""
from itertools import permutations, combinations
from flint import nmod_poly,nmod_mat
p=10000019;rr=[6975565,5512784,5000010,4487236,3024455];L=[0,*rr,1]
inv=lambda a:pow(int(a)%p,-1,p)
x=nmod_poly([0,1],p);Lpoly=nmod_poly([1],p)
for z in L:Lpoly*=x-z
M={z:int((Lpoly//(x-z)).integral()(1))*inv(Lpoly.derivative()(z))%p for z in L}
assert all(M.values())
assert len(set(L))==7 and all((132*y**5-330*y**4+300*y**3-120*y*y+20*y-1)%p==0 for y in rr)
assert all(p%i for i in range(2,3163))
def I(t,j):return t**(j+1)*inv(j+1)%p
def go(u,v,w):
    H=u*inv(2)%p;Z=lambda z:z*inv(H)%p;a=Z(v);P=x*x*(x-2)*inv(4)+x*(x-1)*(x-a)*inv(2*(2-a))
    U=x*x*(x-2)**2*inv(4);F=(x-a)*U;k=(x-1)*(x-2)*(x-a)
    keys=[0,u,v,w]
    # For each of the first three receiving labels solve the triangular pooled incoming system.
    cuts={r:{} for r in [0,u,v]}
    for i,rec in enumerate(keys[1:],1):
        z=Z(rec);src=keys[:i];fs=[P,F.derivative(),k];jfs=[P.integral(),F,k.integral()]
        B=nmod_mat([[int(f(Z(s))) for s in src] for f in fs],p)
        d=nmod_mat([[int(jf(z))] for jf in jfs],p)
        found=False
        for ids in combinations(range(3),i):
            A=nmod_mat([[int(B[j,s]) for s in range(i)] for j in ids],p)
            if not A.det(): continue
            lam=A.inv()*nmod_mat([[int(d[j,0])] for j in ids],p)
            assert B*lam==d
            for j,s in enumerate(src):
                c=(H*M[rec]*int(lam[j,0])*inv(M[s]))%p
                cuts[s][(1-rec)%p]=c
            found=True;break
        assert found
    return cuts
def mom(t, known, m=6):
    return [(I(t,j)-sum(a*pow(z,j,p) for z,a in known.items()))%p for j in range(m)]
def det3(ms):return int(nmod_mat([ms[j:j+3] for j in range(3)],p).det())
from flint import fq_default_ctx,fq_default_poly_ctx
K=fq_default_ctx(p,6,'z'); Pol=fq_default_poly_ctx(K);X=Pol.gen()
D=132*X**5-330*X**4+300*X**3-120*X**2+20*X-1
def determinant(rows):
    A=[list(a) for a in rows];n=len(A);res=K.one()
    for i in range(n):
        j=next((j for j in range(i,n) if A[j][i]),None)
        if j is None:return K.zero()
        if i!=j:A[i],A[j]=A[j],A[i];res=-res
        u=A[i][i];res*=u;iu=u.inverse()
        for j in range(i+1,n):
            v=A[j][i]*iu
            if v:
                for k in range(i+1,n):A[j][k]-=v*A[i][k]
    return res
def W(z,j):return [z**(j+i+1)*inv(i+j+1) for i in range(3)]
def lin(*pairs):
    return [sum((s*l[i] for s,l in pairs),K.zero()) for i in range(3)]
def roots_g(P):
    r=P.roots();assert len(r)==P.degree() and all(n==1 for _,n in r);return [a for a,n in r]
def go3(u,v,w):
    cuts=go(u,v,w);t=(1-v)%p
    ms=mom(t,cuts[v]); H=nmod_mat([ms[j:j+3] for j in range(3)],p)
    assert H.det()
    Q=H.inv()*nmod_mat([[(-ms[j+3])%p] for j in range(3)],p)
    G=Pol([*[int(Q[j,0]) for j in range(3)],1]);gs=roots_g(G)
    assert all(G(K(y)) for y in L)
    weights=[];ep=Pol.zero()
    for z in gs:
        c=(ms[2]+(G[2]+z)*ms[1]+(G[1]+z*G[2]+z*z)*ms[0])/G.derivative()(z)
        assert c;weights.append(c);ep+=c*z*D(z)*(G//(X-z))
    assert all(sum((a*z**j for a,z in zip(weights,gs)),K.zero())==K(ms[j]) for j in range(6))
    assert ep.degree()==2
    assert all(ep(z) for z in gs)
    rs=roots_g(ep)
    count2=count3=0
    for r in rs:
        hs=[z*D(z)/(z-r) for z in gs]
        for i,j,k in permutations(range(3)):
            a,b,c=gs[i],gs[j],gs[k];ha,hb,hc=hs[i],hs[j],hs[k]
            mid=lin((ha,W(b,2)),(-a*ha,W(b,1)),(-hb,W(a,2)))
            for Y in L[1:]:
                y=K(Y)
                rows=[W(a,1),mid,lin((1,W(y,3)),(-a-b,W(y,2)),(a*b,W(y,1)))]
                assert determinant(rows)
                count2+=1
            Z=K.zero()
            mat=[W(a,1)+[Z,Z,Z],W(a,2)+[ha,Z,Z],W(a,3)+[Z,ha,a*ha],lin((1,W(b,2)),(-a,W(b,1)))+[hb,Z,Z],lin((1,W(b,3)),(-a*a,W(b,1)))+[Z,hb,b*hb],lin((1,W(c,3)),(-a-b,W(c,2)),(a*b,W(c,1)))+[-(a+b)*hc,hc,c*hc]]
            assert determinant(mat)
            count3+=1
    return count2,count3
if __name__=='__main__':
    cnt2=cnt3=known=zeros=other=0
    for u,v,w in permutations(rr,3):
        taps=go(u,v,w)
        for s,required in [(0,3),(u,2),(v,1)]:
            K0=taps[s]
            assert len(K0)==required and all(K0.values())
            known+=len(K0)
            ms=mom((1-s)%p,K0)
            assert det3(ms);zeros+=1
            if s==v:
                for f in L:
                    if f in K0:continue
                    assert det3([(ms[j+1]-f*ms[j])%p for j in range(5)]);other+=1
        n,m=go3(u,v,w);cnt2+=n;cnt3+=m
    assert (known,zeros,other,cnt2,cnt3)==(360,180,360,4320,720)
    print('All 360 causally identifiable fixed transfers nonzero; 180 residual Hankel determinants nonzero.')
    print('All 360 additional-fixed-node obstructions for the second interior donor are nonzero.')
    print('All 60 monic cubics and 60 pole quadratics retain degree, separate from guard roots, and split simply in F_p^6.')
    print('Original clean-prefix determinants nonzero: 4320 two-early and 720 three-early, including every conjugate.')
