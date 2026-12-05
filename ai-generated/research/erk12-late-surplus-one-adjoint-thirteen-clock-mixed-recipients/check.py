from itertools import combinations,permutations
from math import isqrt
import sympy as S
q=S.symbols('q')
def exact(k,y):
    return S.Matrix([[y**(k+j+1)/S.Integer(k+j+1) for j in range(3)]])
T=S.Matrix.vstack(exact(1,q),exact(2,1)-q*exact(1,1),exact(3,1)-q*exact(2,1))
Q=150*q**4-420*q**3+435*q**2-200*q+36
assert S.factor(T.det()-q*q*Q/43200)==0
assert S.Poly(Q,q).count_roots(-S.oo,S.oo)==0
print("One-clean scale-free quartic: exact determinant and zero real roots.")
p=10000019;root=[3024455,4487236,5000010,5512784,6975565];fixed=[0,1,*root]
rad=1116552; half=pow(2,-1,p);third=pow(3,-1,p)
D=lambda z:((((132*z-330)*z+300)*z-120)*z+20)*z-1
assert all(p%d for d in range(2,isqrt(p)+1))
assert len(set(root))==5 and all(D(z)%p==0 for z in root) and (5*rad**2-3)%p==0
def I(k,z):return [pow(z,k+j+1,p)*pow(k+j+1,-1,p)%p for j in range(3)]
def add(*rows):return [sum(a*b[i] for a,b in rows)%p for i in range(3)]
def cross(a,b):return [(a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3])%p for i in range(3)]
def dot(a,b):return sum(i*j for i,j in zip(a,b))%p
count=[0,0,0,0]
for t in root:
    gs=[t*(1+j*rad)*half%p for j in (-1,0,1)]
    for a,b in combinations(fixed,2):
        A=add((1,I(2,t)),(-(a+b),I(1,t)),(a*b,I(0,t)))
        B=add((1,I(3,t)),(-(a+b),I(2,t)),(a*b,I(1,t)))
        v=cross(A,B);assert v[2];count[0]+=1
        k0,k1,k2=[v[i]*pow(i+2,-1,p)%p for i in range(3)]
        for u in root:
            z0=(1-u*half)%p;dirty=[*gs,a,b,z0]
            assert len(set(gs+fixed+[z0]))==11 and len(set(dirty))==6
            assert (k0+k1*z0+k2*z0*z0)%p;count[1]+=1
            for w in root:
                j1,j2,j3=[dot(v,I(i,w)) for i in (1,2,3)]
                L=(z0*j1-j2)%p;N=(j3-z0*j2)%p
                assert (k2*N*N-k1*N*L+k0*L*L)%p;count[2]+=1
            uv={z:dot(v,(1,z,z*z)) for z in dirty}
            assert all(uv.values())
            for th,sg,y in permutations(dirty,3):
                if not th:continue
                scale=-th*th*half*pow(uv[th],-1,p)%p
                d0,d1,d2=[scale*uv[z]%p for z in (th,sg,y)]
                U=(d1+sg*sg*half)%p;den=pow((sg-th)*d1%p,-1,p)
                h=d0*U*pow(th,-1,p)*den%p;k=2*th*third%p
                l=(th*U-sg**3*third-d1*k)*den%p
                vals=((d2+y*y*half)%p,h*(y-th)*d2%p,(y**3*third+(k+l*(y-th))*d2)%p)
                assert dot(cross((th,d0,th*th),(sg,d1,sg*sg)),vals)
                count[3]+=1
assert count==[105,525,2625,60000]
print("105 fixed mixed/donor cases: projective quadratic leading coefficients nonzero.")
print("525 first-clean half checks and 2,625 second-clean resultants nonzero.")
print("60,000 original three-dirty-row determinants: all nonzero with each denominator checked.")
