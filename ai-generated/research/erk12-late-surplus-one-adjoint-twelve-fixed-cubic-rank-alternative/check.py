"""First-mismatch identities and the finite terminal-marker / primitive compatibility."""
from math import prod
from sympy import symbols,expand,integrate,isprime,Rational as Q
p=10000019
fixed=[6975565,5512784,5000010,4487236,3024455,1];root15=4417259
iv=lambda x:pow(int(x)%p,-1,p)
q=lambda x,y:x*iv(y)%p
F=lambda x:x*(132*x**5-330*x**4+300*x**3-120*x**2+20*x-1)%p
K=lambda x:q(-x*x*(6*x*x-23*x+21),12)
B=lambda x:q(x*x*(x-2)**2,4)
IJ=lambda x:q(x**4*((x-3)**2+1),96)
def ev(xs,vs,r):
    return sum(w*prod((r-y)*iv(x-y)%p for y in xs if y!=x) for x,w in zip(xs,vs))%p
def main():
    z,w,ell,x=symbols('z w ell x')
    b=z*z*(z-2)**2/4;k=-z*z*(6*z*z-23*z+21)/12
    j=5*integrate(b,z)/4
    assert expand(2*integrate(k,z)+3*integrate(z*b,z)-(2*z-Q(14,5))*j)==0
    assert expand(integrate(j,z)-z**4*((z-3)**2+1)/96)==0
    assert expand(2*(-(w+7)/4)*(4*x/5)+3*w*(4*x/5)-(2*ell-Q(14,5))*x-2*(w-ell)*x)==0
    print('Both scalar primitive identities and the clean/dirty difference 2(w-l) times the discrepancy hold.')
    assert isprime(p) and root15**2%p==15 and len(set([0,*fixed]))==7
    assert all(F(a)==0 for a in fixed[:-1]) and F(1)==1
    total=scales=0
    for t in fixed[:-1]:
        G=[t*(1+j*root15*iv(5))*iv(2)%p for j in (-1,0,1)]
        pairs=[(q(g,2),g) for g in G]+[(s,2*s%p) for s in sorted(set(G+fixed)-{G[1],iv(2)})]
        assert len(pairs)==10
        for s,e in pairs:
            N=[*G,(s if e in G else e)]
            assert len(set([0,*N,*fixed]))==11 and all(F(x) for x in N)
            scales+=1
            for h in fixed:
                if s in fixed and s!=h:continue
                for R in N:
                    if R in (s,e):continue
                    r=q(R,s)
                    xs=[q(a,s) for a in [*N,h] if a not in (e,R)]
                    assert len(set(xs))==3 and 2 not in xs
                    D=lambda a:q(a-r,2-r)
                    qm=ev(xs,[q(F(s*a)-K(a)*3*F(e)*D(a),B(a)) for a in xs],r)
                    qt=ev(xs,[q(IJ(a)-K(a)*D(a),B(a)) for a in xs],r)
                    assert (F(R)*qt-IJ(r)*qm)%p
                    total+=1
    assert (scales,total)==(50,375)
    print('All 375 fixed-partner/nonfixed-fifth-only placements have nonzero terminal-marker/primitive determinant.')
if __name__=='__main__':main()
