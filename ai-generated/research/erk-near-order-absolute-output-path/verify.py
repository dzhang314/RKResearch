from fractions import Fraction as Q
from math import factorial as fact, comb
import sympy as s

# Exact tree factorials and endpoint moment targets.
def density(word):
    n,f=1,1
    for op in word:  # construction order, right-to-left vector action
        if op=="A": f=n*f
        n+=1
    return n*f

for p in range(5,31):
    for r in range(p):
        for j in range(p-r):
            for k in range(p-r-j):
                n=r+j+k+1
                assert density("A"*k+"C"*j+"A"*r)==fact(n)*fact(k)//fact(j+k)
                assert density("C"*j+"A"*k+"C"*r)==n*fact(j+k)//fact(j)
    for L in range(1,4):
        for u in range(p-L):
            v=p-1-L-u
            val=sum(((-1)**(v-a)*comb(v,a)*Q(fact(u),fact(u+L)*(u+L+a+1)) for a in range(v+1)),Q(0))
            assert val==(-1)**v*Q(fact(u)*fact(v),fact(p))
print("Spine tree factorials and all top-grade endpoint beta targets verified, p=5..30")

def ix(a,b): return set(range(a,b+1))
def pairs(p,V,U,L):
    return {(j,i) for j in ix(1,p)-V for i in ix(1,p)-U if i-j>=L}
def check(p,V,U,L,expected):
    assert len(V)+len(U)+L==p-1,(p,V,U,L)
    assert pairs(p,V,U,L)==expected,(p,V,U,L,pairs(p,V,U,L),expected)
def isolate(p,j,i):
    check(p,ix(1,j-1),ix(i+1,p),i-j,{(j,i)})

for p in range(5,31):
    # All-zero.
    isolate(p,p-2,p)
    assert p-3>=p-4
    # Every two-special geometry.
    for h in range(1,p-1):
        N=p-2-h
        i=h+3 if N else p
        isolate(p,h,i)
        assert h-1+max(N-1,0)>=p-4
    # One middle, zero and one clusters.
    for h in range(1,p):
        N=p-1-h
        if h==1:
            isolate(p,1,4); assert p-4>=0
        elif N<=1:
            isolate(p,h-1,p); assert h-2>=p-4
        else:
            j,i,a=h-1,h+3,h+1
            V=ix(1,h)-{j}; U=ix(h+2,p)-{i}
            check(p,V,U,2,{(j,a),(j,i),(a,i)})
            check(p,ix(1,j-1),ix(h+2,p),2,{(j,a)})
            check(p,ix(1,h),ix(i+1,p),2,{(a,i)})
            assert j-1+p-i+1==p-4 and h+2-h==2
    # Endpoint-only monotone.
    for h in range(1,p):
        N=p-h
        j=h-min(2,h-1)
        i=h+3 if N>=3 else p
        l0,l1=h-j,i-h-1
        V=ix(1,h)-{j}; U=ix(h+1,p)-{i}
        expected={(j,i)}|{(j,o) for o in ix(j+1,h)}|{(z,i) for z in ix(h+1,i-1)}
        check(p,V,U,1,expected)
        F,D=ix(1,j-1),ix(h+1,p)
        H,L=ix(1,h),ix(i+1,p)
        if l0==1:
            check(p,F,D,1,{(j,j+1)})
        elif l0==2:
            check(p,F|{j+1},D,1,{(j,j+1),(j,j+2)})
            check(p,F,D|{j+2},1,{(j,j+1)})
        if l1==1:
            check(p,H,L,1,{(i-1,i)})
        elif l1==2:
            check(p,H,L|{i-1},1,{(i-2,i),(i-1,i)})
            check(p,H|{i-2},L,1,{(i-1,i)})
        base=j-1+p-i
        if N>=3:
            assert base+l0==p-4
            if l0==2: assert i-2-(j+1)==2 and i-1-(j+2)==2
            if l0==1: assert i-1-(j+1)==2
        elif N==2:
            assert l0==2 and base+1==p-4
            assert i-1-(j+1)==2 and i-(j+2)==2
        else:
            assert base==p-4
print("All contiguous geometry indices, exact support pairs and slow-pair exponent budgets verified, p=5..30")

# Rational difference identity: no same-cluster divisor.
X,Y,x,y,z=s.symbols("X Y x y z")
assert s.cancel(X/(x-z)+Y/(y-z)-(X+Y)/(y-z)+X*(x-y)/((x-z)*(y-z)))==0
print("Head and reversed tail two-term rational correction identity verified")

# Homogeneous normalized chronology product targets.
p,i,ga,sa,gb,sb,gd,sd=s.symbols("p i ga sa gb sb gd sd")
J2=i*sa-p*ga; L2=(i+1)*sd-p*gd
Q2=i*(i+1)*sa*sd-p*i*(ga*sd+sa*gd)+p*(p-1)*ga*gd
assert s.expand(J2*L2-Q2-p*ga*(gd-sd))==0
J3=i*(i+1)*sa*sb-p*i*(ga*sb+sa*gb)+p*(p-1)*ga*gb
L3=(i+2)*sd-p*gd
Q3=i*(i+1)*(i+2)*sa*sb*sd-p*i*(i+1)*(ga*sb*sd+sa*gb*sd+sa*sb*gd)+p*(p-1)*i*(ga*gb*sd+ga*sb*gd+sa*gb*gd)-p*(p-1)*(p-2)*ga*gb*gd
assert s.expand(J3*L3-Q3+p*(gd-sd)*(2*(p-1)*ga*gb-i*(ga*sb+gb*sa)))==0
print("Normalized degree-two/three chronology identities verified")

# Integer pole budgets along physical paths of the Hermite families.
for r in range(2,31):
    p=2*r+2; d=r-1
    assert 2*d==p-4
    p=2*r+1; d=2*r-3
    assert 2*d==2*(p-4)
    assert min(u-2*v for u in range(1,r) for v in range(u))==3-r
    assert (r-3)+(r-1)<=d
    tail_exponents=[0]+[2*j-1 for j in range(1,r)]
    assert tail_exponents[-1]==d
    assert all(tail_exponents[a]-tail_exponents[b]>0 for a in range(r) for b in range(a))
print("Even/odd Newton-block absolute path pole budgets verified, block lengths 2..30")

# Explicit rational margins in the finite ordered-field proof.
for p in range(5,31):
    D=6*fact(p)**2
    C=2**(p+1)*(3*p+4)*D
    gap={2:D,3:(3*p+2)*D}
    for k in range(4,p): gap[k]=2*(D+gap[k-2])
    assert max(gap.values())<=C
    B=2*3**p
    eta=Q(1,1024*(p+1)*fact(p)*3**p); rho=eta
    etastar=eta*rho**(p+1)
    d0=min(eta,etastar**2/(12*C))
    R=6*C/etastar; S=3*C+2*R+R**2; T=1+R
    G=4*(2*R+1)**p*(S+1)**2*(T+1)**2
    assert eta< Q(1,4) and rho< Q(1,2)
    assert C*d0<=etastar**2/12
    assert 3**p*(d0+p*eta)<=Q(1,1024*fact(p))
    assert 8*B*rho<=Q(1,8*fact(p)) and 16*B*eta<=Q(1,8*fact(p))
    assert G>=(2*R)**p*S**2*T**2 and G>=(2*R)**p*2*S*T
    K=min(d0**(p-4),1/(2*fact(p)*G))
    assert K>0
print("Quantitative rational constants/margins verified, p=5..30")
