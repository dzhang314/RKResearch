"""Read-only exact arithmetic for the two exceptional seven-clock paths."""
from fractions import Fraction as F
from itertools import combinations

if not __debug__:
    raise RuntimeError("Assertions are required")


def kappa(x):
    return 1 + 2*x - x*x


def f(u,x):
    return 1+x if u==1 else 1


def k(u,x):
    return (-x*x+4*x-1)/2 if u==1 else kappa(x)


def B(u,x):
    return 4*x**3-27*x*x+48*x-11 if u==1 else 29*x**3-124*x*x+103*x+66


def R(u,x):
    return 2*x**3-18*x*x+26*x+22 if u==1 else x**3-12*x*x+15*x+18


# Identity checks over Q. After clearing v, the identities below have
# degree <= 4 in x, <= 2 in z, and <= 2 in v (substitution z=v*k only
# in the assertions without z). The grids include enough points for
# each individual degree. No modular or numerical identity test.
for u,h in [(1,1),(2,0)]:
    for x in map(F, range(-2,5)):
        for z in map(F, range(-1,3)):
            for v in map(F, [-2,-1,1,2]):
                def defects(z):
                    delta=z-f(u,x)
                    sx=(z-kappa(x))/2
                    sx2=((x-1)*(z-kappa(x))+x*(z/kappa(F(u))-1))/3
                    sd=x*z/kappa(F(u))-(x+sx if u==1 else x)
                    assert sd==(x-h)*delta/kappa(F(u))
                    sxz=sx+(sx2 if u==1 else 0)+h*sd
                    a=(2*x*x-x+1)/4 if u==1 else x*x+F(1,4)
                    b=x*(x+2)/3 if u==1 else x*x/2
                    alpha=-1/v if u==1 else -25/(4*v)
                    beta=2/(3*v) if u==1 else 1/(2*v)
                    l=x*z+sxz-z*(b+beta*delta)
                    m=x**3+3*u*sx2-2*u*u*sx-(x**4-1)/4-z*(a+alpha*delta)
                    return l,m
                assert defects(z)[0]==-(z-f(u,x))*(z-v*k(u,x))/(v*(F(3,2) if u==1 else 2))
                assert defects(f(u,x))[1]==-x*(x-u)*(x-2*u)*(x-3*u)/4
                assert defects(v*k(u,x))[1]==(x-h)*(v*B(u,x)-R(u,x))/(8 if u==1 else 4)


def audit(p):
    assert p>10 and all(p%i for i in range(2,p))

    def pol(q):
        a=[v%p for v in q]
        while len(a)>1 and not a[-1]:
            a.pop()
        return a

    def inv(q):
        return pow(q%p,-1,p)

    def add(a,b):
        n=max(len(a),len(b))
        return pol([(a+[0]*n)[i]+(b+[0]*n)[i] for i in range(n)])

    def sm(c,a):
        return pol([c*x for x in a])

    def mul(a,b):
        r=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                r[i+j]+=x*y
        return pol(r)

    def product(parts):
        a=[1]
        for x in parts:
            a=mul(a,x)
        return a

    def ev(a,x):
        r=0
        for c in reversed(a):
            r=(r*x+c)%p
        return r

    def div(a,b):
        a=pol(a)
        q=[0]*max(1,len(a)-len(b)+1)
        while a!=[0] and len(a)>=len(b):
            n=len(a)-len(b)
            c=a[-1]*inv(b[-1])%p
            q[n]=c
            a=add(a,sm(-c,[0]*n+b))
        return pol(q),a

    def exquo(a,b):
        q,r=div(a,b)
        assert r==[0]
        return q

    def gcd(a,b):
        while b!=[0]:
            a,b=b,div(a,b)[1]
        return sm(inv(a[-1]),a)

    def interp(xs,ys):
        assert len(xs)==len(set(x%p for x in xs))
        q=[0]
        for a,b in zip(xs,ys):
            r=product([[-z,1] for z in xs if z!=a])
            q=add(q,sm(b*inv(ev(r,a)),r))
        return q

    def compose(a,y):
        r=[0]
        for c in reversed(a):
            r=add(mul(r,y),[c])
        return r

    def solve(M,y):
        n=len(y)
        M=[[c%p for c in row]+[t%p] for row,t in zip(M,y)]
        for j in range(n):
            i=next(i for i in range(j,n) if M[i][j])
            M[i],M[j]=M[j],M[i]
            c=inv(M[j][j])
            M[j]=[c*x%p for x in M[j]]
            for i in range(n):
                if i!=j:
                    c=M[i][j]
                    M[i]=[(x-c*t)%p for x,t in zip(M[i],M[j])]
        return [row[-1] for row in M]

    L5=pol([-inv(252),5*inv(42),-5*inv(6),20*inv(9),-5*inv(2),1])
    roots=[a for a in range(p) if not ev(L5,a)]
    assert len(roots)==5
    assert product([[-a,1] for a in roots])==L5
    print("prime",p,"Gauss roots",roots)
    for a in roots:
        r=exquo(L5,[-a,1])
        ga=sum(c*inv(i+1) for i,c in enumerate(r))*inv(2*ev(r,a))%p
        last=(inv(ga)-2)%p
        m=[(inv(i+1)-2*ga*pow(a,i,p))%p for i in range(6)]
        rho=solve([m[i:i+3] for i in range(3)],[-v for v in m[3:6]])+[1]
        r=compose(r,[ga,ga])
        rho=compose(rho,[ga,ga])
        for u,h,ff,kk,bb,rr in [
                (1,1,[1,1],[-inv(2),2,-inv(2)],[-11,48,-27,4],[22,26,-18,2]),
                (2,0,[1],[1,2,-1],[66,103,-124,29],[18,15,-12,1])]:
            ts=[0,u,2*u,last]
            assert len(set(ts))==4
            U=interp(ts[:3],[ev(r,t)*inv(ev(ff,t)) for t in ts[:3]])
            sig=(ev(r,3*u)-ev(ff,3*u)*ev(U,3*u))%p
            assert sig
            S=add(rho,mul(r,interp(ts,[-ev(rho,t)*inv(ev(r,t)) for t in ts])))
            assert len(S)==8
            Ustar=ev(U,h)
            A0=add(r,sm(-Ustar,mul(kk,ff)))
            A1=mul(kk,add(sm(Ustar,kk),sm(-1,U)))
            E=add(mul(bb,A0),mul(rr,A1))
            assert len(E)==8
            assert gcd(exquo(S,product([[-t,1] for t in ts[:3]])),E)==[1]
            guards=[(ev(U,t)-Ustar*ev(kk,t))%p for t in ts[:3] if t!=h]
            assert all(guards)
            print("a,gamma,u:",a,ga,u,"line:",sig,"old-clock:",*guards,"new-clock gcd: 1")


print("Exact normalized polynomial identities passed")
audit(269)
audit(1997)
