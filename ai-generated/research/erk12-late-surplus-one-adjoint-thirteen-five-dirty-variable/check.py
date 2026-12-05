"""Exact number-field deflation and good-place chronology tests; reusable by the six-dirty case."""
import itertools
from math import isqrt,prod
from collections import Counter
import sympy as S
from flint import nmod_poly
from sympy.polys.rings import ring
p=10000019;Y=S.Symbol('Y')
g=131769*Y**8-1197900*Y**6+3314190*Y**4-2689500*Y**2+30625
assert S.Poly(g,Y).is_irreducible and all(p%d for d in range(2,isqrt(p)+1))
K=S.QQ.alg_field_from_poly(S.Poly(g,Y),alias='z')
R,X=ring('X',K);z=R(K.unit)
rat=lambda a,b:R(K(S.QQ(a,b)))
rt15=-(11*z*z-25)*(363*z**4-1650*z*z+455)*rat(1,2800)
up=11*z*(1089*z**6-10725*z**4+33015*z*z-29875)*rat(1,42000)
um=-z*(11979*z**6-117975*z**4+363165*z*z-370625)*rat(1,84000)
assert not (rt15*rt15-15) and not (33*up*up-15-2*rt15) and not (33*um*um-15+2*rt15)
half=rat(1,2)
roots=[(1+up)*half,(1-up)*half,(1+um)*half,(1-um)*half,half]
fixed=[R(0),R(1),*roots]
yp=min(int(v)%p for v in S.Poly(g,Y,modulus=p).ground_roots())
def red(f):
    a=[0]*(int(f.degree())+1 if f else 0)
    for (i,),c in f.items():
        v=0
        for n in c.to_list():v=(v*yp+int(n.numerator)*pow(int(n.denominator)%p,-1,p))%p
        a[i]=v
    return nmod_poly(a,p)
assert len({int(red(v)[0]) for v in roots})==5
def gauss(t):return [t*(1+j*rt15*rat(1,5))*half for j in (-1,0,1)]
def cross(a,b):return [a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3] for i in range(3)]
def mom(k,x):return [x**(k+j+1)*rat(1,k+j+1) for j in range(3)]
def fit(t,a,b):
    rows=[]
    for k in (0,1):
        u,v,w=[mom(k+j,t) for j in range(3)]
        rows.append([z-(a+b)*y+a*b*x for x,y,z in zip(u,v,w)])
    return cross(*rows)
def vdm(xs):return prod(b-a for i,a in enumerate(xs) for b in xs[i+1:])
def inlet(a,b,c,A,B,C):
    return (A*B*(a-b)*c**2*(A*b*(2*c-3*b)+B*a*(3*a-2*c))
            +C*(A*A*b**4*(a-c)+B*B*a**4*(b-c)
              -A*B*(a*a*b*b*(a+b)+2*a*b*c*(a*a-3*a*b+b*b))))
def audit_inlet_identity():
    a,b,c,A,B,C=S.symbols('a b c A B C')
    scale=-a*a/(2*A);da,db,dc=[scale*e for e in (A,B,C)]
    u=db+b*b/2;h=da*u/(a*(b-a)*db)
    l=(a*u-b**3/3-2*a*db/3)/((b-a)*db)
    m=S.Matrix([[a,da,a*a],[b,db,b*b],
       [dc+c*c/2,h*(c-a)*dc,c**3/3+(2*a/3+l*(c-a))*dc]])
    assert S.factor(m.det()-a*a*inlet(a,b,c,A,B,C)/(12*A*A*B*(a-b)))==0
def deflate(q,guards):
    # A modular gcd is only a shortcut to try a division; ONLY an exact K[X] gcd is removed.
    assert q
    v=red(q);assert v.degree()==q.degree()
    for H,mH in guards:
        if H.degree()<=0:continue
        while v.gcd(mH).degree()>0:
            d=q.gcd(H)
            if d.degree()<=0:break
            q=q.exquo(d);v=red(q);assert v.degree()==q.degree()
    return v
def test_parameter(coeff,L,forbidden):
    y=[coeff[0]+coeff[1]*z+coeff[2]*z*z for z in L]
    # Every dirty amplitude must be nonzero; skip only a genuine characteristic-zero identity.
    if not all(y):return Counter({'exceptional_impossible':1})
    guards=[(f,red(f)) for f in [*[X-v for v in forbidden],*y]]
    assert all(f and m for f,m in guards)
    m=list(map(red,L));d=list(map(red,y));co=list(map(red,coeff))
    I1=[z*z*(co[0]*pow(2,-1,p)+co[1]*z*pow(3,-1,p)+co[2]*z*z*pow(4,-1,p)) for z in m]
    count=Counter()
    for i,j,k in itertools.permutations(range(len(L)),3):
        if not L[i]:continue
        a,b,c=[L[n] for n in (i,j,k)];A,B,C=[y[n] for n in (i,j,k)]
        v=deflate(inlet(a,b,c,A,B,C),guards)
        clocks=[m[n] for n in (i,j,k)];amp=[d[n] for n in (i,j,k)]
        U,V,W=[sum(clocks[l]**e*amp[(l+1)%3]*amp[(l+2)%3]*
                    (clocks[(l+2)%3]-clocks[(l+1)%3]) for l in range(3)) for e in (1,2,3)]
        assert v.gcd(9*V*V-8*U*W).gcd(8*co[0]*U*U+8*co[1]*U*V+9*co[2]*V*V).degree()==0
        count['first_clean']+=1
        for n in set(range(len(L)))-{i,j,k}:
            ids=[i,j,k,n]
            f=sum((-1)**l*I1[ii]*prod(d[jj] for jj in ids if jj!=ii)*
                  vdm([m[jj] for jj in ids if jj!=ii]) for l,ii in enumerate(ids))
            assert v.gcd(f).degree()==0
            count['fourth_dirty']+=1
    return count
def main():
    audit_inlet_identity();cnt=Counter()
    for t,a in itertools.product(roots,fixed):
        gg=gauss(t)
        cnt.update(test_parameter(fit(t,a,X),[*gg,a,X],fixed+gg))
    assert cnt=={'first_clean':2040,'fourth_dirty':4080},cnt
    print("Degree-eight fixed splitting field, exact first-three determinant, and admissible denominators checked.")
    print("2,040 characteristic-zero deflated first-three inlets preserve their degree at the good place.")
    print("2,040 first-clean and 4,080 fourth-dirty univariate gcds rule out every chronology.")
if __name__=='__main__':main()
