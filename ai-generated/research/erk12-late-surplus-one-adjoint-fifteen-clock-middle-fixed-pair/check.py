"""Middle-donor cubics with characteristic-zero collision deflation and exact inverse product checks."""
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
def invertible(rows):
    """Return True only if an explicitly constructed inverse satisfies M X = I."""
    n=len(rows);Z=K.zero();O=K.one()
    identity=[[O if i==j else Z for j in range(n)] for i in range(n)]
    A=[[K(v) if isinstance(v,int) else v for v in row]+I for row,I in zip(rows,identity)]
    for i in range(n):
        j=next((j for j in range(i,n) if A[j][i]!=0),None)
        if j is None:return False
        A[i],A[j]=A[j],A[i];inv_pivot=A[i][i].inverse()
        A[i]=[x*inv_pivot for x in A[i]]
        for j in range(n):
            if j==i:continue
            coeff=A[j][i]
            if coeff!=0:A[j]=[x-coeff*y for x,y in zip(A[j],A[i])]
    X=[row[n:] for row in A]
    return all(sum((rows[i][k]*X[k][j] for k in range(n)),Z)==identity[i][j] for i in range(n) for j in range(n))
def W(z,j):return [z**(j+i+1)*inv(i+j+1) for i in range(3)]
def lin(*pairs):
    return [sum((s*l[i] for s,l in pairs),K.zero()) for i in range(3)]
def roots_g(P):
    r=P.roots();assert len(r)==P.degree() and all(n==1 for _,n in r);return [a for a,n in r]
def integ0(q,t):return sum((y*t**(j+1)*inv(j+1)for j,y in enumerate(q)),K.zero())
def getQ(t,f,g):
    P=(X-f)*(X-g);ms=[integ0(P*X**j,t) for j in range(4)]
    h=ms[0]*ms[2]-ms[1]**2
    return X*X+(ms[1]*ms[2]-ms[0]*ms[3])/h*X+(ms[1]*ms[3]-ms[2]**2)/h
def minor(rows):
    a,b,c=rows
    return sum((a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3]) for i in range(3)),Pol.zero())
def global3(T,A,B,F,G):
    t,a,b,f,g=map(K,(T,A,B,F,G));Q=getQ(t,f,g)
    zs=roots_g(Q);x1,x2=zs;assert all(Q(K(y))!=0 for y in L)
    z=X
    h=[]
    for u in zs:
        H=(X-f)*(X-g)*Q//(X-u)
        om=integ0(H,t)/H(u);assert om!=0;h.append(om*u*D(u))
    S0=sum(h,K.zero());S1=h[0]*x2+h[1]*x1
    Lz=S0*X-S1
    # simplest numerator F=root*D, h'_a=F/L.
    d1,d2=D(x1)/Lz(x1),D(x2)/Lz(x2)
    vx=(d1-d2)/(x1-x2);ux=d1-vx*x1
    H0=X*(ux+vx*X)
    assert (D-Lz*(ux+vx*X))%Q==0
    kz=(D-Lz*(ux+vx*X))//Q
    # Evaluate the rows [integral_0^a, evaluation_a, integral_0^b] for three features.
    def obs(phi):
        f=[integ0(phi,a),phi(a),integ0(phi,b)];return f
    XQ=X*Q
    V=obs(XQ);W0=obs(X*XQ);Y=obs(X**2*XQ);hh=obs(H0)
    rows=[[b1-z*a1 for a1,b1 in zip(V,W0)],[c1-z*b1 for b1,c1 in zip(W0,Y)],[Lz*c+kz*v for c,v in zip(hh,V)]]
    pol=minor(rows)
    return pol,Lz,x1,x2
def clean3(zs,hs):
    for i,j,k in permutations(range(3)):
        a,b,c=zs[i],zs[j],zs[k];ha,hb,hc=hs[i],hs[j],hs[k];Z=K.zero()
        mat=[W(a,1)+[Z,Z,Z],W(a,2)+[ha,Z,Z],W(a,3)+[Z,ha,a*ha],lin((1,W(b,2)),(-a,W(b,1)))+[hb,Z,Z],lin((1,W(b,3)),(-a*a,W(b,1)))+[Z,hb,b*hb],lin((1,W(c,3)),(-a-b,W(c,2)),(a*b,W(c,1)))+[-(a+b)*hc,hc,c*hc]]
        yield invertible(mat)
def run():
    c={k:0 for k in ("candidate","two","three")}
    for T,A,B in permutations(rr,3):
        for F,G in combinations([0,A,B],2):
            H,Lz,x1,x2=global3(T,A,B,F,G)
            assert H.degree()==3
            assert H(K(A))==0
            H=H//(X-A)
            r=roots_g(H)
            for z in r:
                assert all(z!=K(y) for y in L) and z not in (x1,x2) and Lz(z)!=0
                c['candidate']+=1
                zs=[x1,x2,z];hs=[y*D(y)/Lz(y) for y in zs]
                for i,j,k in permutations(range(3)):
                    a,b,c1=zs[i],zs[j],zs[k];ha,hb,hc=hs[i],hs[j],hs[k]
                    mid=lin((ha,W(b,2)),(-a*ha,W(b,1)),(-hb,W(a,2)))
                    y=K(A)
                    mat=[W(a,1),mid,lin((1,W(y,3)),(-a-b,W(y,2)),(a*b,W(y,1)))]
                    assert invertible(mat)
                    c['two']+=1
                for val in clean3(zs,hs):
                    c['three']+=1
                    assert val
    assert c=={'candidate':360,'two':2160,'three':2160}
    print('All 180 temporal determinants have exact residue degree 3; after exact fixed-root deflation every quadratic is separable and avoids all collision/pole guards.')
    print('Every one of 360 remaining conjugate external abscissae fails all true chronological tests: 2160 two-before plus 2160 three-before determinants.')
if __name__=='__main__':run()
