from itertools import permutations
from math import isqrt
import sympy as S

p=10000019; roots=[3024455,4487236,5000010,5512784,6975565];rad=1116552
r,t,x=S.symbols('r t x')
D=132*x**5-330*x**4+300*x**3-120*x**2+20*x-1
assert all(p%d for d in range(2,isqrt(p)+1))
assert len(set(roots))==5 and all(int(D.subs(x,a))%p==0 for a in roots)
assert (5*rad*rad-3)%p==0
G=x**3-3*t*x*x/2+3*t*t*x/5-t**3/20
q,rem=S.div(G-G.subs(x,r),x-r,x)
assert rem==0
H=S.rem(-x*D*q,G,x)
assert S.Poly(H,r).degree()<=2
def red(a):
    n,d=S.fraction(a)
    return int(n)*pow(int(d)%p,-1,p)%p
def at(f,z):
    return sum(red(c)*pow(z,i[0],p) for i,c in S.Poly(f,x).terms())%p
def I(k,z):
    return [pow(z,k+j+1,p)*pow(k+j+1,-1,p)%p for j in range(3)]
def add(*rows):
    return [sum(c*L[i] for c,L in rows)%p for i in range(3)]
def det(rows):
    M=[v[:] for v in rows]; n=len(M);ans=1
    for i in range(n):
        j=next((j for j in range(i,n) if M[j][i]%p),None)
        if j is None:return 0
        if j!=i:M[i],M[j]=M[j],M[i];ans=-ans
        pv=M[i][i]%p;ans=ans*pv%p;iv=pow(pv,-1,p)
        for j in range(i+1,n):
            c=M[j][i]*iv%p
            for k in range(i+1,n):M[j][k]=(M[j][k]-c*M[i][k])%p
    return ans
def interpolate(values):
    poly=S.Poly(S.interpolate(list(enumerate(values)),r),r)
    return S.Poly.from_list([red(c) for c in poly.all_coeffs()],r,modulus=p)
cnt=[0,0,0]
for tv in roots:
    if 2*tv%p==1:continue
    gs=[tv*(1+sgn*rad)*pow(2,-1,p)%p for sgn in (-1,0,1)]
    assert len(set(gs+roots+[0,1]))==10
    ht=H.subs(t,tv)
    hv=[{z:at(ht.subs(r,rv),z) for z in gs} for rv in range(7)]
    e=interpolate([at(S.integrate(ht.subs(r,rv),x),tv) for rv in range(3)])
    assert e.degree()==2
    for w in (z for z in roots if z!=tv):
        for a in gs:
            d=det([I(1,a),add((1,I(2,w)),(-a,I(1,w))),
                           add((1,I(3,w)),(-a,I(2,w)))])
            assert d;cnt[0]+=1
            for b in (z for z in gs if z!=a):
                last=add((1,I(3,w)),(-(a+b),I(2,w)),(a*b,I(1,w)))
                middle=add((1,I(2,b)),(-a,I(1,b)))
                runs=[det([I(1,a),add((v[a],middle),(-v[b],I(2,a))),last])
                      for v in hv[:3]]
                assert S.gcd(e,interpolate(runs)).degree()==0;cnt[1]+=1
    for a,b,c in permutations(gs):
        runs=[]
        for v in hv:
            A,B,C=v[a],v[b],v[c]
            M=[I(1,a)+[0,0,0],I(2,a)+[A,0,0],I(3,a)+[0,A,a*A],
               add((1,I(2,b)),(-a,I(1,b)))+[B,0,0],
               add((1,I(3,b)),(-a*a,I(1,b)))+[0,B,b*B],
               add((1,I(3,c)),(-(a+b),I(2,c)),(a*b,I(1,c)))+[-(a+b)*C,C,c*C]]
            runs.append(det(M))
        assert S.gcd(e,interpolate(runs)).degree()==0;cnt[2]+=1
assert cnt==[48,96,24]
print("One early Gauss: all 48 fixed-stage determinants nonzero.")
print("Two early Gauss: all 96 fixed-stage determinant/pole gcds equal one.")
print("All three Gauss first: all 24 six-by-six determinant/pole gcds equal one.")
