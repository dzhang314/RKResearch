from itertools import permutations
from math import isqrt
import sympy as S
p=10000019
roots=[3024455,4487236,5000010,5512784,6975565]
r,t,x=S.symbols('r t x')
D=132*x**5-330*x**4+300*x**3-120*x**2+20*x-1
assert all(p%d for d in range(2,isqrt(p)+1))
assert len(set(roots))==5 and all(int(D.subs(x,a))%p==0 for a in roots)
G=x**3-3*t*x*x/2+3*t*t*x/5-t**3/20
F=x*D
q,rem=S.div(G-G.subs(x,r),x-r,x)
assert rem==0
H=S.rem(-F*q,G,x)
def red(a):
    n,d=S.fraction(a)
    return (int(n)*pow(int(d)%p,-1,p))%p
def at(poly,z):
    return sum(red(c)*pow(z,i[0],p) for i,c in S.Poly(poly,x).terms())%p
def det(a,b,c):
    return sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3])
               for i in range(3))%p
def interpolate(V):
    a,b,c=V
    q=(c-2*b+a)*pow(2,-1,p)%p
    return S.Poly(a+(b-a-q)*r+q*r*r,r,modulus=p)
assert S.Poly(H,r).degree()<=2  # only the third row of the determinant depends on r
count=0
for tv in roots:
    if 2*tv%p==1:continue
    gt=G.subs(t,tv)
    assert at(gt,0)
    records=[];e=[]
    for rv in (0,1,2):
        ht=H.subs({t:tv,r:rv})
        f=[x*gt,x*x*gt,S.expand(ht-ht.subs(x,0)*gt/gt.subs(x,0))]
        ff=[S.integrate(b,x) for b in f]
        records.append((f,ff))
        e.append(at(S.integrate(ht,x),tv))
    pole=interpolate(e)
    assert pole.degree()==2
    for v,w in permutations([a for a in roots if a!=tv],2):
        M=[]
        for f,j in records:
            M.append(det([at(b,v) for b in j],[at(b,w) for b in f],[at(b,w) for b in j]))
        assert S.gcd(pole,interpolate(M)).degree()==0
        count+=1
assert count==48
print("4 distinct nonmidpoint minimal-donor residues; all 4 pole equations retain degree 2.")
print("48 ordered choices of the last two nonminimal donors: all independent determinant/pole gcds equal 1.")
print("Interpolation uses the proved maximum degree two in the pole, including determinant degree drops.")
