from itertools import permutations
from math import prod

D=(1,-27,225,-825,1485,-1287,429)
from math import isqrt

PRIMES = {
    202751: ([8122,39185,86172,116580,163567,194630], [103796,5603,120788,66226]),
    202987: ([9318,19286,22445,180543,183702,193670], [94418,133554,14116,193487]),
}
def run(p,roots):
    ns=next(a for a in range(2,p) if pow(a,(p-1)//2,p)==p-1)
    class F:
        __slots__=('a','b')
        def __init__(s,a,b=0):s.a=a%p;s.b=b%p
        def __add__(s,t):
            if isinstance(t,F):return F(s.a+t.a,s.b+t.b)
            if isinstance(t,int):return F(s.a+t,s.b)
            return NotImplemented
        __radd__=__add__
        def __neg__(s):return F(-s.a,-s.b)
        def __sub__(s,t):return s+(-t)
        def __rsub__(s,t):return t+(-s)
        def __mul__(s,t):
            if isinstance(t,F):return F(s.a*t.a+ns*s.b*t.b,s.a*t.b+s.b*t.a)
            if isinstance(t,int):return F(s.a*t,s.b*t)
            return NotImplemented
        __rmul__=__mul__
        def inv(s):
            nn=(s.a*s.a-ns*s.b*s.b)%p
            if not nn:raise ZeroDivisionError("Fp²")
            v=pow(nn,-1,p);return F(s.a*v,-s.b*v)
        def __truediv__(s,t):
            if isinstance(t,int):return s*pow(t,-1,p)
            return s*t.inv()
        def __rtruediv__(s,t):return t*s.inv()
        def __eq__(s,t):return (s.a==t.a and s.b==t.b) if isinstance(t,F) else s.b==0 and s.a==t%p
        def __bool__(s):return bool(s.a or s.b)
        def __pow__(s,n):
            z=F(1)
            while n:
                if n&1:z=z*s
                s=s*s;n//=2
            return z
        def norm(s):return (s.a*s.a-ns*s.b*s.b)%p
        def __repr__(s):return f"({s.a},{s.b})"
    def sqrt_prime(x):
        x%=p
        if x==0:return 0
        assert pow(x,(p-1)//2,p)==1
        q=p-1;s=0
        while q%2==0:q//=2;s+=1
        c=pow(ns,q,p);t=pow(x,q,p);r=pow(x,(q+1)//2,p);m=s
        while t!=1:
            z=t;i=0
            while z!=1:z=z*z%p;i+=1
            b=pow(c,2**(m-i-1),p)
            m=i;c=b*b%p;t=t*c%p;r=r*b%p
        assert r*r%p==x
        return r
    def sqrt_field(x):
        assert x.b==0
        if not x:return F(0)
        if pow(x.a,(p-1)//2,p)==1:return F(sqrt_prime(x.a))
        return F(0,sqrt_prime(x.a*pow(ns,-1,p)%p))
    def rp(xs):
        f=[F(1)]
        for x in xs:f=[(f[j-1] if j else 0)-x*(f[j] if j<len(f) else 0) for j in range(len(f)+1)]
        return f
    def ev(f,x):
        a=F(0)
        for y in reversed(f):a=a*x+y
        return a
    def J(f,x):
        a=F(0)
        for j in range(len(f)-1,-1,-1):a=a*x+f[j]/(j+1)
        return a*x
    def li(x,y,u,v,z):return (u*(z-y)-v*(z-x))/(x-y)
    ar=[F(r) for r in roots]
    assert D[-1]%p and all(not ev(D,x) for x in ar) and len(set(roots))==6
    assert [c*D[-1] for c in rp(ar)]==[F(x) for x in D]
    counts=[0,0,0,0]; receipts=[1]*4; failures=[]
    def record(j,x,label):
        counts[j]+=1
        if not x:failures.append((j,label))
        receipts[j]=receipts[j]*x.norm()%p
    def allthree():
        for ia,ib in permutations(range(6),2):
            a,b=ar[ia],ar[ib]
            c= -a*b*(a+b)/(a*a+b*b-4*a*b)
            yield a,b,c,c,ia,ib,"third"
            # Here the two fixed labels are the first (or second) and third.
            x,z=a,b
            A=x+z;B=x*x-4*x*z;C=z*x*x
            sc=sqrt_field(B*B-4*A*C)
            for xi in ((-B+sc)/(2*A),(-B-sc)/(2*A)):
                yield xi,x,z,xi,ia,ib,"first"
                yield x,xi,z,xi,ia,ib,"second"
    for a,b,c,xi,ia,ib,role in allthree():
        pp,qq=ar[ia],ar[ib]
        assert c*(a*a+b*b-4*a*b)+a*b*(a+b)==0
        if not a*b*c*(a-b)*(a-c)*(b-c) or any(xi==r for r in ar):
            failures.append(('root-guard',ia,ib,role,xi));continue
        p3=rp([0,a,b]);p4=rp([0,a,b,c])
        Ua,Ub,Uc=map(lambda x:J(p3,x),(a,b,c))
        if not Ua*Ub*Uc:
            failures.append(('head-guard',ia,ib,role,xi));continue
        la=-J(p4,a)/Ua;lb=-J(p4,b)/Ub
        assert J(p4,c)+Uc*li(a,b,la,lb,c)==0
        heads={roots[ia]:J(p3,pp),roots[ib]:J(p3,qq)}
        U_pp,U_qq=heads[roots[ia]],heads[roots[ib]]
        for id,d in enumerate(ar):
            if id in (ia,ib):continue
            label=(ia,ib,role,xi,id)
            Ud=J(p3,d);Vd=J(p4,d);P4d=ev(p4,d)
            if not P4d:failures.append(('pivot4',label));continue
            Ld=li(a,b,la,lb,d)
            n0=Vd/P4d;n1=Ld/P4d
            c0=(d-c-n0)*Ud-n0*P4d
            c1= -(d-c-n0)-n1*Ud-n1*P4d
            c2=n1
            record(0,c0*c2,label)
            if not c0*c2:continue
            A=c1/c2;B=c0/c2
            class E:
                __slots__=('x','y')
                def __init__(s,x,y=0):s.x=x if isinstance(x,F) else F(x);s.y=y if isinstance(y,F) else F(y)
                def __add__(s,t):
                    if isinstance(t,E):return E(s.x+t.x,s.y+t.y)
                    return E(s.x+t,s.y)
                __radd__=__add__
                def __neg__(s):return E(-s.x,-s.y)
                def __sub__(s,t):return s+(-t)
                def __rsub__(s,t):return t+(-s)
                def __mul__(s,t):
                    if isinstance(t,E):return E(s.x*t.x-B*s.y*t.y,s.x*t.y+s.y*t.x-A*s.y*t.y)
                    return E(s.x*t,s.y*t)
                __rmul__=__mul__
                def __truediv__(s,t):return E(s.x/t,s.y/t)
                def norm(s):return s.x*s.x-A*s.x*s.y+B*s.y*s.y
            y=E(0,1);yinv=E(-A/B,-1/B)
            alpha=n0+n1*y
            k= -alpha*alpha*P4d*yinv/((d-pp)*(d-qq))
            p5=rp([0,a,b,c,d])
            ell_p=-J(p5,pp)/U_pp;ell_q=-J(p5,qq)/U_qq;ell_d= -J(p5,d)*yinv
            def L5(t):
                return (ell_p*((t-qq)*(t-d)/((pp-qq)*(pp-d)))+
                        ell_q*((t-pp)*(t-d)/((qq-pp)*(qq-d)))+
                        ell_d*((t-pp)*(t-qq)/((d-pp)*(d-qq))))
            record(1,L5(F(0)).norm(),label);record(2,L5(xi).norm(),label)
            for ie,e in enumerate(ar):
                if ie in (ia,ib,id):continue
                P5e=ev(p5,e)
                if not P5e:failures.append(('pivot5',label,ie));continue
                We=J(p5,e);Ve=J(p4,e);Ue=J(p3,e)
                P4e=ev(p4,e);L4e=li(a,b,la,lb,e);L5e=L5(e)
                def eq(z):
                    nu=(We+z*L5e)/P5e
                    n=(Ve+z*L4e-nu*P4e)/P4d
                    v=Ve+z*L4e
                    return ((e-c-nu)*(Ue-z)-v-n*(Ud-y),
                            (e-d-nu)*v-nu*P5e-n*alpha*P4d-z*k*(e-pp)*(e-qq))
                f0,g0=eq(0);fplus,gplus=eq(1);fminus,gminus=eq(-1)
                f1=(fplus-fminus)/2;g1=(gplus-gminus)/2
                f2=(fplus+fminus)/2-f0;g2=(gplus+gminus)/2-g0
                g1p=f2*g0-f0*g2;g2p=f2*g1-f1*g2;g3p=f1*g0-f0*g1
                R=g1p*g1p-g2p*g3p
                record(3,R.norm(),(label,ie))
    return counts,receipts,failures

if __name__=="__main__":
    for p,(roots,expect) in PRIMES.items():
        assert all(p%i for i in range(2,isqrt(p)+1))
        counts,receipts,failures=run(p,roots)
        assert not failures, failures
        assert counts==[600,600,600,1800]
        assert receipts==expect
        print(f"split {p}: counts {counts}; exact norm products {receipts}")
