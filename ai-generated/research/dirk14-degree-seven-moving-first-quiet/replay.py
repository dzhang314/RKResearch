"""Two-parameter actual first-quiet repeat of a degree-seven old bank."""
from functools import cache
from itertools import combinations_with_replacement, product
from math import prod

from sympy import Matrix, QQ, Rational
from sympy.polys.fields import field
from sympy.polys.rings import ring

def fixture(F,r,w):
    Z,O=F.zero,F.one
    P,t=ring("t",F)
    def ev(p,x):
        if not p: return Z
        out=Z
        for k in range(p.degree(),-1,-1):
            out=out*x+p.get((k,),Z)
        return out
    def J(p):
        return sum((v*t**(i+1)/(i+1) for (i,),v in p.items()),P.zero)
    def ip(xs,ys):
        return sum((y*prod((t-xj)/(xi-xj) for j,xj in enumerate(xs) if i!=j)
                for i,(xi,y) in enumerate(zip(xs,ys))),P.zero)
    def cdiv(p,q):
        a,b=divmod(p,q)
        assert not b
        return a
    a,b,c=w*w/(w*w-5*w+5),-5*w/(w*w-5*w+5),5/(w*w-5*w+5)
    H=(a*t+b*t**2+c*t**3)/6
    g=(-ev(J(H),r)/ev(H,r)+6*ev(J(H),O))/(r-1)
    f=-6*ev(J(H),O)-g
    F0=f+g*t
    k=c*(O/4+g)/6
    z=-a*f/(6*k*r)
    C=t*(t-1)*(t-r)*(t-z)
    assert J(H)+H*F0==k*C
    fw=ev(F0,w)
    assert fw!=Z and k!=Z
    theta=-k/fw
    L=H+theta*C
    Pi=C*(t-w)
    Pi=cdiv(Pi,t)
    M=L-theta*Pi
    P5=t*Pi
    L1=t*M
    assert L1==t*L-theta*P5
    assert all(ev(q,w)==Z for q in (J(P5),J(J(L)),J(J(L1))))
    X=[Z,O,r,z,w]
    hv=[Z]+[ev(M,x)for x in X[1:]]
    assert len(set(X))==5 and all(s!=Z for s in hv[1:])
    assert w!=Z and theta!=Z
    A=[[Z]]
    T=[P.zero,P.zero,P.one]
    R=[]
    def target(p,x,h,T):
        return ev(J(p),x)+h*ev(sum((p.get((j,),Z)*T[j]for j in range(2,len(T))),P.zero),x)
    for i in range(1,5):
        x,h=X[i],hv[i]
        donors=X[:i+1]
        # Set scalar P_i moments. The first nonzero row is the trapezoid.
        A.append([target(prod((t-y)/(u-y)for m,y in enumerate(donors)if m!=j),x,h,T)
                  for j,u in enumerate(donors)])
        if i>=2 and i<=3:
            k0=i+1
            vals=[(sum(v*y**k0 for v,y in zip(A[k],X))-X[k]**(k0+1)/(k0+1))/hv[k]
                  for k in range(1,i+1)]
            poly=ip(X[1:i+1],vals)
            assert poly.degree()<=k0-2
            T.append(poly)
    def av(i,f):
        return sum(s*ev(f,x) for x,s in zip(X,A[i]))
    T.append(ip(X[1:5],[(av(i,t**5)-X[i]**6/6)/hv[i] for i in range(1,5)]))
    def mark(i,j):
        return sum((ai*(x**j if j else O)*h for ai,x,h in zip(A[i],X,hv)),Z)
    for j in range(3):
        R.append(ip(X[1:j+3],[mark(i,j)/hv[i]for i in range(1,j+3)]))
        assert all(mark(i,j)==hv[i]*ev(R[j],X[i]) for i in range(1,5))
    def K(p,n):
        return sum((p.get((j,),Z)*T[j]for j in range(2,n+1)),P.zero)
    for i in range(1,5):
        assert all(av(i,t**j)==ev(J(t**j),X[i])+hv[i]*ev(T[j],X[i]) for j in range(6))
    Lagrange=[prod((t-y)/(x-y)for k,y in enumerate(X) if k!=i)
              for i,x in enumerate(X)]
    W=[ev(J(f),w)for f in Lagrange]
    q=-sum((v*h for v,h in zip(W[:-1],hv[:-1])),Z)/hv[-1]
    A.append(W[:-1]+[q,W[-1]-q])
    assert A[-1][-1]==Z
    X=X+[w]
    hv=hv+[Z]
    assert all(av(5,t**j)==w**(j+1)/(j+1) for j in range(6))
    assert all(mark(5,j)==Z for j in range(3))
    assert len(A)==6 and all(len(row)==i+1 for i,row in enumerate(A))
    return locals()


def replay_rational(f):
    A,X,h=f["A"],f["X"],f["hv"]
    Z,O=QQ.zero,QQ.one
    assert X[0]==Z and all(X[i]<X[i+1] for i in range(4)) and X[4]==X[5]
    assert X[3]==QQ(13776,4465)
    assert A[5][-2] and not A[5][-1] and h[4] and not h[5]
    c=lambda i,j:X[i]**j if j else O
    rank=lambda rows:Matrix([[Rational(v)for v in u]for u in rows]).rank()
    assert rank([[c(i,j)for j in range(8)]+[h[i]*c(i,j)for j in range(3)]
                 for i in range(6)])==6
    def apply(f):
        return [sum((x*y for x,y in zip(u,f)),Z) for u in A]
    assert apply([O]*6)==X
    assert apply(X)==[x*x/2 for x in X]
    assert [v-x**3/3 for x,v in zip(X,apply([x*x for x in X]))]==h
    assert all(any(a for a in row) for row in A[1:])
    @cache
    def parts(n,k=1):
        return [()] if not n else [(j,*p) for j in range(k,n+1)for p in parts(n-j,j)]
    levels=[[]]
    reads,fs,F6,F7=[],[],[],[]
    for n in range(1,8):
        levels.append([])
        for p in parts(n-1):
            for q in product(*[combinations_with_replacement(levels[k],p.count(k)) for k in sorted(set(p))]):
                children=[i for u in q for i in u]
                fac=n*prod(fs[i]for i in children)
                values=[prod((reads[i][j]for i in children),start=O)for j in range(6)]
                errors=[v-QQ(n,fac)*c(j,n-1)for j,v in enumerate(values)]
                assert not errors[0] and not errors[5]
                if n<=6: F6.append(errors)
                F7.append(errors)
                levels[n].append(len(fs))
                fs.append(fac)
                reads.append(apply(values))
    assert len(fs)==85 and rank(F6)==3 and rank(F7)==4
    assert rank(F6+[[h[i]*c(i,j)for i in range(6)]for j in range(3)])==3
    assert rank(F7+[[h[i]*c(i,j)for i in range(6)]for j in range(4)])==4

if __name__=="__main__":
    F,r,w=field("r w",QQ)
    chart=fixture(F,r,w)
    print("Exact two-parameter marked first-four rows and three first-quiet primitives; full true P5+hP2 sixth-row reads.")
    f=fixture(QQ,QQ(2),QQ(41,10))
    replay_rational(f)
    print("A changed literal six-row rational witness: strict four proper clocks, dirty-copy tap live and quiet diagonal zero, and true C(2).")
    print("All 85 original rooted profiles verified through seven: exact F6=hP2 and F7=hP3 of ranks 3 and 4; decoder feature row rank six.")
