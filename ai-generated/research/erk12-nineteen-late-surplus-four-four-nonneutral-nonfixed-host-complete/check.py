"""Exact determinant for the L3 / two P-pool functionals.
Uses the entire stationary-cubic quotient over F_283, not selected roots.
Run with python3 -B check.py.
"""
if not __debug__:
    raise RuntimeError("Run without Python optimization.")
from functools import reduce
from itertools import combinations

q = 283

def trim(a):
    a = [x % q for x in a]
    while len(a) > 1 and not a[-1]:
        a.pop()
    return a

def add(a,b):
    return trim([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)
                 for i in range(max(len(a),len(b)))])

def scale(a,s):
    return trim([s*x for x in a])

def sub(a,b):
    return add(a,scale(b,-1))

def mul(a,b):
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] = (c[i+j]+x*y) % q
    return trim(c)

def rem(a,b):
    a = trim(a)
    while any(a) and len(a)>=len(b):
        k = a[-1]*pow(b[-1],-1,q)%q
        a = sub(a,[0]*(len(a)-len(b))+scale(b,k))
    return a

def at(a,x):
    return reduce(lambda v,c:(v*x+c)%q,a[::-1],0)

def hull(roots):
    return reduce(lambda f,x:mul(f,[-x,1]),roots,[1])

def prim(a,x):
    return sum(c*pow(i+1,-1,q)*pow(x,i+1,q)
               for i,c in enumerate(a))%q

def det3(A):
    a,b,c=A
    return (a[0]*(b[1]*c[2]-b[2]*c[1])
            -a[1]*(b[0]*c[2]-b[2]*c[0])
            +a[2]*(b[0]*c[1]-b[1]*c[0]))%q

D = [-1,20,-120,300,-330,132]
fixed = tuple(x for x in range(q) if at(D,1-x)==0)
assert fixed==(69,106,142,178,215) and 132%q and 5%q
all_nodes = [0,1]+[(1-x)%q for x in fixed]
assert len(set(all_nodes))==7

def weight(x):
    f = hull(t for t in all_nodes if t!=x)
    v = at(f,x)
    assert v
    return prim(f,1)*pow(v,-1,q)%q

guard_product=det_product=1
cases=0
for rs in combinations(fixed,3):
    xs = [(1-x)%q for x in rs]
    P = hull(xs)
    H = hull(rs)
    E = trim([(i+2)*v for i,v in enumerate(H)])
    assert len(E)==4 and E[-1]==5
    h=[0,1]

    def red(a):
        return rem(a,E)
    def eadd(a,b):
        return red(add(a,b))
    def esub(a,b):
        return red(sub(a,b))
    def emul(a,b):
        return red(mul(a,b))
    def escale(a,s):
        return red(scale(a,s))
    def epow(a,n):
        return reduce(emul,[a]*n,[1])
    def eeval(f,a):
        return reduce(lambda v,c:eadd(emul(v,a),[c]),f[::-1],[0])
    def norm(a):
        cols=[red([0]*j+a) for j in range(3)]
        cols=[c+[0]*(3-len(c)) for c in cols]
        return det3(list(zip(*cols)))

    hp=eeval(H,h)
    Dz=esub(escale(hp,6),epow(h,3))
    Nz=emul(h,esub(escale(hp,3),
                      emul(epow(h,2),esub([sum(rs)%q],escale(h,2)))))
    pd=[i*P[i]%q for i in range(1,4)]
    B=[escale(emul(epow(esub([rho],h),2),esub(Nz,escale(Dz,rho))),
               weight(x)*rho*rho*at(pd,x)%q)
       for rho,x in zip(rs,xs)]
    others=[(1-x)%q for x in fixed if x not in rs]

    for a,b in (others,others[::-1]):
        I=[prim([0]*j+P,a) for j in range(3)]
        J=[prim([0]*j+P,b) for j in range(3)]
        pa,p0,Da=at(P,a),P[0],(I[2]-a*I[1])%q
        for g in (a,pa,p0,I[1],Da):
            assert g
            guard_product=guard_product*g%q
        k=(I[2]*J[1]-I[1]*J[2])*pow(pa*a*Da%q,-1,q)%q
        G=[(v-k*pa*pow(a,j,q))%q for j,v in enumerate(J)]
        r=G[1]*pow(I[1],-1,q)%q
        c0=(G[0]-r*I[0])*pow(p0,-1,q)%q
        assert (G[2]-r*I[2])%q==0

        def L3(n):
            return (pow(b,n+1,q)*pow(n+1,-1,q)
                 -r*pow(a,n+1,q)*pow(n+1,-1,q)
                 -k*pow(a,n,q)-(c0 if n==0 else 0))%q

        def Psi(j,n):
            return esub(escale(B[0],pow(xs[0],n,q)),
                        escale(B[j],pow(xs[j],n,q)))

        # Functional matrix on 1,X,X^2, i.e. a basis of the quotient
        # by the monic cubic P. All true polynomials P*U, deg U<=2,
        # have these three functionals zero.
        M=[[[L3(n)] for n in range(3)],
           [Psi(1,n) for n in range(3)],
           [Psi(2,n) for n in range(3)]]
        a0,a1,a2=M[0]
        b0,b1,b2=M[1]
        c0_,c1,c2=M[2]
        det=eadd(esub(emul(a0,esub(emul(b1,c2),emul(b2,c1))),
                      emul(a1,esub(emul(b0,c2),emul(b2,c0_)))),
                 emul(a2,esub(emul(b0,c1),emul(b1,c0_))))
        n=norm(det)
        assert n, ('singular quotient',rs,a,b)
        det_product=det_product*n%q
        cases+=1

print('mod283 proper reflected roots:',fixed)
print('ordered complementary cases:',cases,
      '; fixed guard product:',guard_product,
      '; quotient determinant norm product:',det_product)
assert (cases,guard_product,det_product)==(20,238,259)
