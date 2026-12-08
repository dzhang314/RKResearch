"""Original clean-first zero marker: exact finite fixed-clock gates."""
if not __debug__:
    raise RuntimeError("Run without Python optimization.")
from itertools import permutations
from functools import reduce
from math import isqrt
P=653
def inv(x):
    assert x%P
    return pow(x,-1,P)
def sc(a,s):return [x*s%P for x in a]
def add(a,b):
    return [((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0))%P for i in range(max(len(a),len(b)))]
def mul(a,b):
    z=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):z[i+j]=(z[i+j]+x*y)%P
    return z
def ev(a,x):return reduce(lambda v,c:(v*x+c)%P,a[::-1],0)
def J(a):return [0]+[x*inv(i+1)%P for i,x in enumerate(a)]
D5=[-1,20,-120,300,-330,132]
def run(pp):
    global P
    P=pp
    assert all(P%d for d in range(2,isqrt(P)+1))
    assert 132%P and 12%P and 42%P
    roots=[x for x in range(P) if ev(D5,x)==0]
    assert len(roots)==5 and 0 not in roots and 1 not in roots
    der=[i*D5[i] for i in range(1,6)]
    assert all(ev(der,x) for x in roots)
    products={}; counts={}
    def rec(k,v):
        assert v%P,(P,k)
        products[k]=products.get(k,1)*v%P
        counts[k]=counts.get(k,0)+1
    for pa,qa,aa in permutations(roots,3):
        z=2*qa*inv(pa)%P; a=2*aa*inv(pa)%P
        rec('initial_guard',pa*qa*aa*z*(z-1)*(z-2)*(a-1))
        rec('zero8',-2*(3*z*z-9*z+4)*a*a+(9*z**3-21*z*z-8*z+20)*a-18*z**3+66*z*z-60*z)
        r=a; Z=3*z*z-15*z+20
        rec('fixed_scale',Z*r*(r-1)*(r-2)*(r-z))
        S=[-(z*z-7*z+12)*inv(Z)%P,-(z-2)**2*inv(Z)%P]
        D=add(S,[(3+z+r)*inv(5)%P])
        rec('D_r',ev(D,r))
        K=mul(mul([0,1],[-2,1]),[-z,1]); Er=mul([-1,1],K)
        Br=J(Er)
        Bstar=add(J(mul([0,1],Er)),mul(add(sc(S,5),[3+z]),Br))
        Mr=-ev(Bstar,r)*inv(ev(D,r))%P
        rec('M_r',Mr)
        C0=pow(ev(K,r),2,P)*inv(2*Mr)%P
        rec('C_star',C0)
        V=(r+r*(r-1)*(2*z+1-3*r-5*C0))%P
        tau=V*(r-2)*(r-z)*inv(Mr)%P
        rec('V',V)
        # D(e)=0, k V(r-2)(r-z)=C_star, k M_r=e-r.
        # Eliminate actual contrast tap and any real e (even the d-clock).
        rec('matched10',ev(D,r)*V*(r-2)*(r-z)+D[1]*C0*Mr)
        for xa in roots:
            if xa in (pa,qa,aa):continue
            x=2*xa*inv(pa)%P
            rec('x_guard',x*(x-1)*(x-2)*(x-z)*(x-r))
            # [C_star-(x-r)tau] M_x=K(x)^2/2, D(x) M_x=-B_star(x)
            # No division by D(x).
            rec('new10',2*(C0-(x-r)*tau)*ev(Bstar,x)+ev(D,x)*ev(K,x)**2)
    assert counts=={'initial_guard':60,'zero8':60,'fixed_scale':60,
                    'D_r':60,'M_r':60,'C_star':60,'V':60,
                    'matched10':60,'x_guard':120,'new10':120}
    print(P,'roots',roots,'counts',counts,'products',products)
for p in (653,1013):run(p)
