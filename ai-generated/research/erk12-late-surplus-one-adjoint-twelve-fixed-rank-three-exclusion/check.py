"""Fixed third label: exact scalar checks and all original five-row eliminations."""
from itertools import permutations,combinations
from flint import nmod_poly
from sympy import symbols,integrate,expand,Rational as Q,isprime
p=10000019
roots=[6975565,5512784,5000010,4487236,3024455];root15=4417259
iv=lambda x:pow(int(x)%p,-1,p);q=lambda x,y:int(x)*iv(y)%p
z=nmod_poly([0,1],p);one=z**0
F=lambda x:x*(132*x**5-330*x**4+300*x**3-120*x**2+20*x-1)%p
def require_gcd(s,h,a,b,omega):
    pts=[1,2,h,a,b];assert len(set([0,*pts]))==6
    B=z*z*(z-2)**2*iv(4);J=B.integral()*q(5,4)
    G=(z-h)*B;S=J-q(5,4)*G;N=z*(z-1)*(z-2)*(z-h)*(z-a)
    vs=lambda f:[int(f(x)) for x in pts]
    g1=int(G(1));w1,wa,wb=omega
    us=[one*g1,0*one,0*one,z,-(w1*g1+wa*z)*iv(wb)]
    L=[]
    for x in pts:
        f=z
        for y in pts:
            if y!=x:f*=z-y
        L.append((f*iv(f(x))).integral())
    ints=[sum((v*int(f(x)) for f,v in zip(L,us)),0*one) for x in pts]
    cols=[[one*F(s*x) for x in pts],*[list(map(lambda a:a*one,vs(f))) for f in (N.integral(),S.integral())],ints]
    sc=vs(S);cofs=[];mult=[]
    for M in cols:
        d2=3*M[1];dh=M[2]*iv(J(h));ds=[d2+(x-2)*(dh-d2)*iv(h-2) for x in pts]
        cofs.append((a-1)*g1*us[3]*M[4]+(1-b)*g1*us[4]*(M[3]-ds[3]*sc[3])+(b-a)*us[3]*us[4]*(M[0]-ds[0]*sc[0]))
        mult.append(ds[4])
    fs=[];caps=[]
    for i,j in combinations(range(4),2):
        g=mult[i]*cofs[j]-mult[j]*cofs[i];cap=2+int(j==3)
        if not w1:
            assert g%z==0
            g//=z;cap-=1
        assert g.degree()<=cap;fs.append(g);caps.append(cap)
    G=fs[0]
    for g in fs[1:]:G=G.gcd(g)
    assert G.degree()==0 and any(g.degree()==cap for g,cap in zip(fs,caps))
    return tuple(g.degree() for g in fs)
def main():
    x,h,y=symbols('x h y')
    B=x*x*(x-2)**2/4;J=5*integrate(B,x)/4;S=J-Q(5,4)*(x-h)*B
    I=integrate(S,(x,0,y))
    assert expand(I-y**3*(h*(3*y*y-15*y+20)-y*(y-2)*(2*y-5))/48)==0
    assert expand(I.subs(y,h)-2*integrate(J,(x,0,h)))==0
    assert isprime(p) and root15**2%p==15 and len(set([0,*roots,1]))==7
    assert all(F(t)==0 for t in roots) and F(1)==1
    first=stop=tests=0;degrees=set()
    for t in roots:
        G=[q(t*(1+j*root15*iv(5)),2) for j in (-1,0,1)]
        for s,e in [(q(g,2),g) for g in G]+[(g,2*g%p) for g in (G[0],G[2])]:
            N=[*G,(s if e in G else e)];om=dict(zip(N,(5,8,5,0)))
            assert len(set([0,*N,*roots,1]))==11
            for H in [0,*roots,1]:
                assert sum(om[g]*(g-H)*g*g*(g-e)**2 for g in G)%p
                first+=1
                if H==0:continue
                h=q(H,s)
                for Y in [*roots,1]:
                    if Y==H:continue
                    y=q(Y,s)
                    assert (h*(3*y*y-15*y+20)-y*(y-2)*(2*y-5))%p
                    stop+=1
                for A,B in permutations([x for x in N if x not in (s,e)]):
                    assert om[A] and om[B]
                    degrees.add(require_gcd(s,h,q(A,s),q(B,s),(om[s],om[A],om[B])))
                    tests+=1
    assert (first,stop,tests)==(175,750,300)
    print('All 175 fully aligned donor means and all 750 early fixed stopping identities are nonzero.')
    print('All 300 fixed-third/remaining-Gaussian systems have unit joint gcd and a degree-preserving anchor.')
    print('Reduced pair-degree patterns:',sorted(degrees))
if __name__=='__main__':main()
