"""Exact fixed-Q-host L3 / P-pool determinants.
Uses the entire quadratic stage-12 quotient over F_283.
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

def run(origin):
    guard_product=det_product=degree_product=disc_product=1
    cases=0
    for rs in combinations(fixed,3):
        xs = [(1-x)%q for x in rs]
        P = hull(xs)
        H = hull(rs)
        hosts=[1] if origin else [x for x in fixed if x not in rs]
        for host in hosts:
            hp=at(H,host)
            s1=sum(rs)%q
            s2=sum(x*y for x,y in combinations(rs,2))%q
            E=trim([host**3*(host**2-host*s1+s2)-host**2*hp,
                    host**3*(host-s1)+9*host*hp,
                    host**3-6*hp])
            assert len(E)==3
            disc=(E[1]**2-4*E[0]*E[2])%q
            assert disc
            degree_product=degree_product*E[2]%q
            disc_product=disc_product*disc%q
            z=[0,1]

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
            def norm(a):
                cols=[red([0]*j+a) for j in range(2)]
                cols=[c+[0]*(2-len(c)) for c in cols]
                return (cols[0][0]*cols[1][1]-cols[0][1]*cols[1][0])%q

            pd=[i*P[i]%q for i in range(1,4)]
            B=[escale(esub([rho],z),weight(x)*rho*rho*(rho-host)**2*at(pd,x)%q)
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

    return (cases,degree_product,disc_product,guard_product,det_product)

origin=run(True)
positive=run(False)
assert origin==(20,191,133,238,123)
assert positive==(40,239,279,44,249)
print('mod283 proper reflected roots:',fixed)
print('origin host cases, quadratic leader/disc, fixed guards, determinant norm:',origin)
print('positive fixed host cases, quadratic leader/disc, fixed guards, determinant norm:',positive)
