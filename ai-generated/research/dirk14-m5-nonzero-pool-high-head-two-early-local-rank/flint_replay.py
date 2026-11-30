"""Independent FLINT check of the two-fit determinant and all cubic divisions."""
from flint import nmod_poly as P,nmod_mat as M
from itertools import permutations
D=[1,-27,225,-825,1485,-1287,429]
EXPECT={1237:1216,1361:472,202751:64150,202987:38764}
for p,target in EXPECT.items():
    Dp=P(D,p);x=P([0,1],p);G=x*Dp
    roots=sorted(int(-q[0]/q[1]) for q,m in Dp.factor()[1] if q.degree()==1 and m==1)
    assert len(roots)==6 and Dp.gcd(Dp.derivative()).degree()==0
    product=1
    def div(a,b):
        q,r=divmod(a,b);assert r.is_zero()
        return q
    for theta,A in permutations(roots,2):
        P0=div(Dp,(x-theta)*(x-A));pb=P0*pow(429,-1,p)
        ds=[w for w in roots if w not in (theta,A)]
        U=P([],p)
        for w in ds:
            a=div(G,x-w); b=div(pb,x-w)
            ell=a.integral()(A)/a(w)
            U+=b/(ell*b(w)**2)
        K4=pb-U*(pb(theta)/U(theta))
        R3=div(K4,x-theta)
        assert R3(0)!=0 and R3(A)!=0 and R3.degree()==3
        a,u,_=x.xgcd(R3);assert a==P([1],p)
        b,v,_=P0.xgcd(R3);assert b==P([1],p)
        mat=[]
        for q in (R3,P0*u%R3):
            J=(x*(x-theta)*q).integral()
            mat.append([int(J(theta)),int((J*v%R3)(theta))])
        dt=int(M(mat,p).det());assert dt!=0,(p,theta,A)
        product=dt*product%p
    assert product==target
    print(f"FLINT {p}: fixed two-fit determinant product {product}.")
