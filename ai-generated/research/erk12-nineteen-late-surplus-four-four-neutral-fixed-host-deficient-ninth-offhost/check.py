"""Exact complete deficient-ninth offhost gate, polynomial arithmetic mod113."""
from itertools import combinations
from functools import reduce
p=113
def tr(a):
    a=[v%p for v in a]
    while len(a)>1 and not a[-1]: a.pop()
    return a
def add(a,b):
    return tr([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)
               for i in range(max(len(a),len(b)))])
def sc(a,c): return tr([v*c for v in a])
def sub(a,b): return add(a,sc(b,-1))
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]=(c[i+j]+x*y)%p
    return tr(c)
def pp(a,n): return reduce(mul,[a]*n,[1])
def ev(a,x): return reduce(lambda v,y:(v*x+y)%p,a[::-1],0)
def hull(xs): return reduce(lambda f,x:mul(f,[-x,1]),xs,[1])
def div(a,b):
    a=tr(a)
    while any(a) and len(a)>=len(b):
        d=len(a)-len(b)
        k=a[-1]*pow(b[-1],-1,p)%p
        a=sub(a,[0]*d+sc(b,k))
    return a
def gcd(a,b):
    while any(b): a,b=b,div(a,b)
    return sc(a,pow(a[-1],-1,p))
def det(A):
    a,b,c=A
    return add(sub(mul(a[0],sub(mul(b[1],c[2]),mul(b[2],c[1]))),
                   mul(a[1],sub(mul(b[0],c[2]),mul(b[2],c[0])))),
               mul(a[2],sub(mul(b[0],c[1]),mul(b[1],c[0]))))
def psum(xs): return reduce(add,xs,[0])
R=tuple(x for x in range(p) if ev([-1,20,-120,300,-330,132],x)==0)
assert R==(7,21,57,93,107) and 132%p and 0 not in R and 1 not in R
Gamma=[6,-60,225,-360,200]
q=[3,-20,30]
D=[3,-30,120,-240,200]
t=[0,1]
tq=mul(t,q)
H0=[6,-40,60]
H1=[-20,150,-240]
H2=[15,-120,200]
# S_t=(Y-2t)H_t(Y), coefficients in Y are polynomials in t.
S=[[0],sc(mul(t,H0),-2),sub(H0,sc(mul(t,H1),2)),
   sub(H1,sc(mul(t,H2),2)),tr(H2)]
JS=[[0]]+[sc(f,pow(i+1,-1,p)) for i,f in enumerate(S)]
prod=[1]*6
n=0
for roots in combinations(R,3):
    others=[x for x in R if x not in roots]
    for a,kappa in (others,others[::-1]):
        K=kappa*pow(a,-1,p)%p
        P=hull([x*pow(a,-1,p)%p for x in roots])
        assert P[0] and K
        def remY(f):
            f=[v[:] for v in f]
            while len(f)>3:
                d=len(f)-4
                k=f[-1]
                for j in range(3):
                    f[d+j]=sub(f[d+j],sc(k,P[j]))
                f.pop()
            return f+[[0]]*(3-len(f))
        G=det([remY(S),remY([[0]]+S),remY(JS)])
        E=sub(psum(sc(mul(pp(tq,i),pp(D,3-i)),c)
                   for i,c in enumerate(P)),
              mul(mul(P,mul(q,q)),sub(sc(D,2),q)))
        C=sub(sc(D,K),tq)
        assert [len(G)-1,len(E)-1,len(C)-1]==[9,12,4]
        # Scalar-only moment at x=host.
        gamma_comp=sub([12,-45,40],sc([15,-60,60],K))
        assert gcd(Gamma,gamma_comp)==[1]
        assert gcd(E,G)==[1] and gcd(C,G)==[1]
        vals=[ev(Gamma,K),ev(Gamma,K*pow(2,-1,p)%p),ev(G,K),
              G[-1],E[-1],C[-1]]
        assert all(vals)
        prod=[x*y%p for x,y in zip(prod,vals)]
        n+=1
assert n==20 and prod==[18,59,101,90,4,7],(n,prod)
print('mod113 all20 ordered fixed cases; three evaluation products18,59,101')
print('degrees G,E,C=9,12,4; leading products90,4,7; all three gcds1')
