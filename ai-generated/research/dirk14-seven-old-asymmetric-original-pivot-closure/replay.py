"""Undivided scalar/causal rank conditions without the selected monic-Q5 coordinate."""
from scalar_universal import calc
import sympy as S
from sympy.polys.rings import ring
from itertools import permutations
from functools import reduce
from operator import mul


def run():
    calc(second=True)
    D,P,th,num,den,H=calc()
    print("Both complementary scalar parametrizations: universal mixed identities and true A02 liveness.")
    x=S.symbols("a")
    pol=429*x**3-441*x**2+155*x-15
    p0=S.Poly(pol,x,domain=S.QQ)
    assert p0.is_irreducible and 882**2-4*1287*155<0
    assert p0.eval(S.Rational(15,100))<0<p0.eval(S.Rational(16,100))
    K=S.QQ.algebraic_field(S.CRootOf(pol,0))
    a=K.unit;Z,O=K.zero,K.one
    def project(f):
        out={}
        for (i,j,k,l),v in f.terms():
            key=(int(j),int(k),int(l))
            out[key]=out.get(key,Z)+a**int(i)*K.from_sympy(S.Rational(str(v)))
        assert all(sum(key)<=1 or not t for key,t in out.items())
        return [out.get(key,Z)for key in [(0,0,0),(1,0,0),(0,1,0),(0,0,1)]]
    h=project(H)
    assert h[2] and not h[3]
    v0,v1=-h[0]/h[2],-h[1]/h[2]
    C,r=ring("r",K)
    pp=[[],[],[]]
    for sz in P:
        f,g,v,d=project(sz)
        for ls,c in zip(pp,[f+v*v0,g+v*v1,d]):
            ls.append(c)
    d,ds,dv,dt=project(D)
    assert d and not (ds or dv or dt)
    def ground(k):
        return C.ground_new(k)
    Q=S.QQ
    q=lambda n,d=1:K.from_sympy(S.Rational(n,d))
    L=K.poly_ring("r")
    R,U=ring("U",L)
    I=lambda f:sum((w/(j+1)for (j,),w in f.items()if not j%2),L.zero)
    a1=L.convert(a,K)
    phi0=-(U**2-1)**2*(2*U**2+1-3*a1)/12
    phi1=-U**7/7+(1+a1)*U**5/5-a1*U**3/3
    phi=U*(phi1(1)-phi1+r*phi0)
    coord=[]
    for f in pp:
        h1=sum((ground(c)*r**k for k,c in enumerate(f)),C.zero)
        qx=sum((ground(c)*sum((r**j*U**(k-1-j)for j in range(k)),R.zero)
                for k,c in enumerate(f)if k),R.zero)
        coord.append([h1,I(phi*qx)])
    F=coord[1][0]*coord[2][1]-coord[2][0]*coord[1][1]
    print("Original signed-fourth root/contact system after linear unpadded compatibility: coefficient determinant zero.")
    assert not F
    B=coord[0][0]*coord[1][1]-coord[1][0]*coord[0][1]
    C0=coord[0][0]*coord[2][1]-coord[2][0]*coord[0][1]
    gcd=B.gcd(C0)
    assert gcd.degree()==5
    assert [(g.degree(),mult)for g,mult in gcd.factor_list()[1]]==[(5,1)]
    print("Both undivided augmented minors leave the same irreducible degree-five signed-fourth polynomial.")
    W=U*(U**2-1)*(U**2-a1)
    forms=[W*(U-r)*U**k for k in range(3)]+[phi]
    mat=[[I(form*U**j)for j in range(4)]for form in forms]
    orig=sum(((-1)**sum(pp[i]>pp[j]for i in range(4)for j in range(i+1,4))*
              reduce(mul,[row[i]for i,row in zip(pp,mat)],C.one) for pp in permutations(range(4))),C.zero)
    assert orig and gcd.gcd(orig)==C.one
    print("The actual monic-Q5 coefficient pivot is coprime to that polynomial.")
    print("No order-twelve scalar-coordinate pole is lost in the subsequent regular census.")

if __name__=="__main__":run()
