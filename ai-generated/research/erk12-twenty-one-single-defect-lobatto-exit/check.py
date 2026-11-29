"""Exact arithmetic gates for the causal seven-node Lobatto single-defect exclusion."""
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent.parent/'erk12-twenty-two-real-lobatto'))
from build22 import (K,H,J,Z,O,dt,ev,intp,integral,mul,nodal,pad,minus,scale,
                     span,in_span,trees,fac,fchart,phi,reverse)
xs=[Z,(O-J/33)/2,(O-H/33)/2,K(1,2),(O+H/33)/2,(O+J/33)/2,O]
ys=[O-x for x in xs]
ss=range(7); interior=range(1,6); nm=(1,2,4,5); mid=3
assert len(set(xs))==7
weights=[]
for i,x in enumerate(xs):
    cardinal=nodal([xs[j] for j in ss if i!=j])
    weights.append(integral(scale(cardinal,1/ev(cardinal,x))))
assert all(weights)
assert all(sum((w*x**j for w,x in zip(weights,xs)),Z)==K(1,j+1) for j in range(12))
cut=nodal([Z,O]); three=nodal([Z,O,K(1,2)])
V1=nodal([Z,Z,O,O])
V2=lambda r:nodal([Z,O,K(1,2),r])
spoly=lambda g,d=7:pad(g,d)
F,D,_=fchart()
FF=phi(F)
def rho(t,n):return minus([Z]*(n-1)+[K(n,fac(t))],[dt(c,FF(t)) for c in D])
low=[list(FF(t)) for n in range(1,6) for t in trees(n)]
assert len(span(low))==9
assert all(not any(rho(t,n)) for n in range(1,6) for t in trees(n))
e6=[spoly(rho(t,6)) for t in trees(6)]
six_basis=[spoly(three),spoly(mul(three,nodal([K(1,2),K(1,2)])))]
assert len(span(e6))==2 and all(in_span(t,six_basis) for t in e6)
e7=[spoly(rho(t,7)) for t in trees(7) if len(t)!=1]
U0=span(e6+e7)
assert len(U0)==4 and all(not any(ev(f,xs[i]) for i in (0,mid,6)) for f in U0)
assert all(not ev(rho(t,n),x) for n in (6,7) for t in trees(n) for x in (Z,O))
print('forward: true rank 9 through 5, full two-dimensional odd grade 6, and full four-dimensional nonunary union')
B=[pad(mul(cut,[Z]*i+[O]),6) for i in range(4)]
def integ(v,y):return ev(intp(v),y)
def rv_states(R,D):
    c=[sum(row,Z) for row in R]
    st=[([O]*6,[O])]; physical=[]
    def dec(v):return [dt(row,v) for row in D]
    for i in range(4):
        assert all(not any(minus(p,dec(d))) for d,p in st)
        physical.extend(d for d,_ in st)
        st=[e for d,p in st for e in [([dt(row,d) for row in R],intp(p)),
                                  ([t*u for t,u in zip(c,d)],[Z]+p)]]
    assert len(span(physical))==6
    v=[minus(p,dec(d)) for d,p in st]
    w=[minus(mul([O,-O],p),dec([(O-t)*u for t,u in zip(c,d)])) for d,p in st]
    u=[minus(intp(p),dec([dt(row,d) for row in R])) for d,p in st]
    return v,w,u
for ar,r in product(range(6),nm):
    R,DR=reverse(ys[ar],ys[r]); V,W,U=rv_states(R,DR)
    assert len(span(V))==2 and in_span(V1,V) and in_span(V2(ys[r]),V)
    joint=span([pad(q,6) for q in V+W])
    assert len(joint)==4 and all(not ev(v,Z) and not ev(v,O) for v in joint)
    assert all(not ev(e,Z) and ev(e,O)==integral(v) for e,v in zip(U,V))
print('reverse: 24 real choices, true rank 6 through 3, the two-dimensional V, full joint degree-5 space, and endpoint defect identity')
count=0
for a,r in product(nm,nm):
    f=V2(ys[r])
    for before in (mid,a):
        for site in set(interior)-{a,mid}:
            z,y=ys[before],ys[site]
            assert ev(V1,z)*integ(f,y)!=ev(f,z)*integ(V1,y)
            count+=1
print('first susceptible primitive: all', count,'one-pilot determinant obstructions')
total=0; zero_entries=[]
for a in nm:
    h=nodal([Z,O,K(1,2),xs[a],O-xs[a]])
    ends=[i for i in interior if ev(h,xs[i])]
    assert len(ends)==2 and not integral(h)
    Q=lambda f:sum((weights[i]*ev(h,xs[i])*integ(f,ys[i]) for i in ends),Z)
    for last in ends:
        sensors=[i for i in interior if i!=last]
        coeff={}
        for i in sensors:
            v=mul(cut,nodal([ys[j] for j in sensors if i!=j]))
            coeff[i]=Q(v)/ev(v,ys[i])
        zero_entries.append((a,last,[j for j in sensors if not coeff[j]]))
        E=lambda f:sum((z*ev(f,ys[j]) for j,z in coeff.items()),Z)-Q(f)
        assert all(not E(f) for f in B)
        d=E([Z,O])
        for first,second in ((mid,a),(a,mid)):
            for ri in nm:
                V=[V1,V2(ys[ri])]
                P=[ev(f,ys[first]) for f in V]
                T=[d*integral(f)-coeff[first]*integ(f,ys[first])-coeff[second]*integ(f,ys[second]) for f in V]
                assert T[0]*P[1]!=T[1]*P[0], (a,last,first,second,ri)
                total+=1
print('final necessary unary constraints: all',total,'augmented determinants nonzero')
print('effective-row zero locations (forward pilot, latest support, zeros):',zero_entries)
