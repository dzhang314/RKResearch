"""All conjugates of the two dirty-free donors hypothetical clean triple."""
from itertools import permutations, combinations
from flint import nmod_poly,nmod_mat
p=10000019;rr=[6975565,5512784,5000010,4487236,3024455];L=[0,*rr,1]
inv=lambda a:pow(int(a)%p,-1,p)
x=nmod_poly([0,1],p);Lpoly=nmod_poly([1],p)
for z in L:Lpoly*=x-z
assert len(set(L))==7 and all((132*y**5-330*y**4+300*y**3-120*y*y+20*y-1)%p==0 for y in rr)
assert all(p%i for i in range(2,3163))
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
def test(h,t):
    # h=first and t=second forward, distinct positive interior roots.
    polys=[x,x*x,x*(x-h)];ends=[h,h,t]
    coeff=[[int((x**j*poly).integral()(v))for j in range(4)]for v,poly in zip(ends,polys)]
    A=nmod_mat([ls[:3] for ls in coeff],p);assert A.det()
    b=A.inv()*nmod_mat([[(-ls[3])%p]for ls in coeff],p)
    G=Pol([*[int(b[j,0])for j in range(3)],1]);ga=roots_g(G)
    assert all(G(K(y)) for y in L)
    # actual residual weights of first (four-point) rule from cardinal polynomial of xG at the three G roots.
    weights=[]; ep=Pol.zero();H=K(h)
    for z in ga:
        N=X*(G//(X-z))
        val= sum((N[j]*H**(j+1)*inv(j+1) for j in range(4)),K.zero())
        a=val/(z*G.derivative()(z)); assert a;weights.append(a)
        ep+=a*z*D(z)*(G//(X-z))
    assert ep.degree()==2 and all(ep(z) for z in ga)
    rs=roots_g(ep)
    count=0
    for r in rs:
        hs=[z*D(z)/(z-r)for z in ga];Z=K.zero()
        for i,j,k in permutations(range(3)):
            a,b,c=ga[i],ga[j],ga[k];ha,hb,hc=hs[i],hs[j],hs[k]
            mat=[W(a,1)+[Z,Z,Z],W(a,2)+[ha,Z,Z],W(a,3)+[Z,ha,a*ha],lin((1,W(b,2)),(-a,W(b,1)))+[hb,Z,Z],lin((1,W(b,3)),(-a*a,W(b,1)))+[Z,hb,b*hb],lin((1,W(c,3)),(-a-b,W(c,2)),(a*b,W(c,1)))+[-(a+b)*hc,hc,c*hc]]
            assert determinant(mat)
            count+=1
    return count
if __name__=='__main__':
    assert sum(test(h,t) for h,t in permutations(rr,2))==240
    print('All 20 three-by-three cubic reconstructions invertible; each cubic and pole quadratic retains its full degree and has simple roots.')
    print('All 240 true six-by-six clean-stage determinants are nonzero, including all orders of roots and both poles.')
