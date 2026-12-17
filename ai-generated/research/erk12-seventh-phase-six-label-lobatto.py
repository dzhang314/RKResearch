"""Exact split-place checks for the rank-sixteen six-label Lobatto case."""
from sympy import symbols, Poly
from itertools import permutations
from math import prod

p=181
x=symbols('x')
def D(t): return 132*t**5-330*t**4+300*t**3-120*t*t+20*t-1
rt=[i for i in range(p) if D(i)%p==0]
assert rt==[52,81,91,101,130]
def P(f): return Poly(f,x,modulus=p)
def F(r,t): return -24*t**5+(30*r+45)*t**4-(60*r+20)*t**3+30*r*t*t
def H(r,t): return -4*t**6+(6*r+9)*t**5-(15*r+5)*t**4+10*r*t**3
def derivative(a,b,c,d):
    return 2*(a-b)*(a-c)*(a-d)+2*a*(a-c)*(a-d)+a*(a-b)*(2*a-c-d)
def secant(a,b,c,d):
    return b*(6*b*b-15*a*b+10*a*a)*(c-a)*(d-a)+a**3*(c-b)*(d-b)
def cyc(a,b,c):
    def f(t): return -24*t**3+(30*b+45*a)*t*t-(60*a*b+20*a*a)*t+30*a*a*b
    return f(a)*(b-c)**2+f(b)*(a-c)**2+f(c)*(a-b)**2
assert prod(secant(*v) for v in permutations(rt,4))%p==108
assert prod(cyc(*v) for v in permutations(rt,3))%p==145
assert prod(2*c-a for a,c in permutations(rt,2))%p==10
assert prod(15*b-7*c for b,c in permutations(rt,2))%p==175
for b,c,d in permutations(rt,3):
    f=P(derivative(x,b,c,d))
    assert f.degree()==3 and f.gcd(P(secant(x,b,c,d))).degree()==0
for a,c,d in permutations(rt,3):
    f=P(derivative(x,a,c,d))
    assert f.degree()==3 and f.gcd(P(secant(a,x,c,d))).degree()==0
for v,w in permutations(rt,2):
    q=P(3*x*x-2*(v+w)*x+v*w)
    assert all(q.gcd(P(z)).degree()==0 for z in (cyc(x,v,w),cyc(v,x,w),cyc(v,w,x)))
def det(rows):
    a,b,c=rows
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
for first_unknown,expected in ((True,3),(False,5)):
    vals=[]
    for a,b,d in permutations(rt,3):
        # If first is unknown, a on this line is the proper third clock.
        scale=2*a if first_unknown else a
        inv=pow(scale,-1,p)
        rr=b*inv%p
        ss=pow(2,-1,p)
        dd=d*inv%p
        reads=[rr,ss,dd] if first_unknown else [1,rr,dd]
        vals.append(det([[F(rr,t),t*F(rr,t),H(rr,t)] for t in reads]))
    assert prod(vals)%p==expected
print('PASS: both local-marker statuses and all first-four branches')


def two_escape_numeric_living_host(proper_raw17=False, *, length_two=False):
    """One crossed-selector replay for either actual living late host."""
    from itertools import combinations
    from sympy import cancel

    u,t=symbols('u t')
    R_t=(t-1)/4
    R_u=-(2*t-1)*u*(u-1)/(4*t*(1-2*u))
    unit=t*(1-2*u)/(u*(1-2*t))
    assert cancel(unit*R_u-(u-1)/4)==0
    assert cancel(unit*R_t+(2*u-1)*t*(t-1)/(4*u*(1-2*t)))==0
    d=-1+u*t/((1-u)*(1-t))-20+1/(1-u)
    assert cancel(d*(1-u)*(1-t)-(u-20*(1-u)*(1-t)))==0
    assert D(1)==1 and Poly(D(x),x).diff().eval(1)==20
    assert Poly(D(x)-2*(x-3)**5,x,modulus=5).is_zero

    def roots(p):
        assert 132 % p
        return [x for x in range(p)
                if D(x) % p == 0]

    def q(x):
        return x*(6*x*x-15*x+10)

    def data(t,u):
        bt=t*(1-2*u)*(t-1)
        bu=-(2*t-1)*u*(u-1)
        return lambda x: bt*(x-u)+bu*(t-x)

    def det(rows,p):
        n=len(rows)
        return sum((-1)**sum(s[i]>s[j] for i in range(n) for j in range(i+1,n))
                   * prod(rows[i][s[i]] for i in range(n))
                   for s in permutations(range(n))) % p

    def affine(nodes,u,B,p):
        rows=[]
        for i,x in enumerate(nodes):
            if B is None:  # old raw u; cancel x-u before specializing
                A=30*(x-1)**2
                rows.append([A,x*A,-q(x),(i//2)*q(x)])
            else:
                A=30*(x-1)**2*B(x)
                rows.append([A,x*A,-q(x)*B(x),(i//2)*q(x)*(x-u)])
        return det(rows,p)

    def quadratic(nodes,u,B,p):
        rows=[]
        for i,x in enumerate(nodes):
            A=30*(x-1)**2
            rows.append([A,x*A,x*x*A,-q(x)*B(x),(i//3)*q(x)*(x-u)])
        return det(rows,p)

    def scalar(x,u,B,p):
        return ((x-1)**2*q(u)*B(x)-(u-1)**2*q(x)*B(u)) % p

    def secant(x,u,c,d,B,p):
        k0=(x-u)*(x-1)**2*(u-1)**2
        rows=[]
        for v in (c,d):
            ln=q(x)*(u-1)**2*(v-u)+q(u)*(x-1)**2*(x-v)
            J=B(u)*ln*(v-1)**2
            K=B(v)*q(v)*k0
            rows.append([v*J-u*K,K-J])
        return det(rows,p)

    p=43
    r=roots(p)
    assert r == [2,9,22,35,42]
    mid=pow(2,-1,p)
    out=[[] for _ in range(8)]
    for omitted in r:
        rem=[x for x in r if x != omitted]
        for pair in combinations(rem,2):
            out[0].append(affine(list(pair)+[x for x in rem if x not in pair],None,None,p))
    for t,u in permutations([x for x in r if x != mid],2):
        if (t+u-1) % p == 0:
            continue
        B=data(t,u)
        rem=[x for x in r if x not in (t,u)]
        for v in rem:
            out[1].append(affine([u,v]+[x for x in rem if x != v],u,B,p))

    p=113
    r=roots(p)
    assert r == [7,21,57,93,107]
    mid=pow(2,-1,p)
    for t,u in permutations(r,2):
        if u != mid:
            out[4].append(scalar(t,u,data(t,u),p)*pow((t-u)%p,-1,p) % p)
    for t,u in permutations([x for x in r if x != mid],2):
        B=data(t,u)
        comp=(t+u-1) % p == 0
        rem=[x for x in r if x not in (t,u)]
        if not comp:
            for v,y in permutations(rem,2):
                out[2].append(affine([u,v,t,y],u,B,p))
        for c,d in combinations(rem,2):
            if not comp or mid not in (c,d):
                out[5].append(secant(t,u,c,d,B,p))
        for y in rem:
            if not comp:
                out[6].append(scalar(y,u,B,p))
            if not comp or y == mid:
                c,d=[x for x in rem if x != y]
                out[3].append(quadratic([u,c,d,t,y],u,B,p))
                out[7].append(secant(y,u,c,d,B,p))

    checks=((43,30,3),(43,24,4),(113,48,44),(113,28,41),
            (113,16,74),(113,28,51),(113,24,36),(113,28,77))
    for values,(p,n,receipt) in zip(out,checks):
        assert len(values)==n and prod(values) % p == receipt
        print(f'mod{p}: {n} roles, product {receipt}')



    if proper_raw17:
        # Raw 17 at a proper clock s gives living 18 at r=1/2 and B=X-s.
        # Reuse the p=113 quadratic and secant coefficient checks above.
        r=mid
        pr=[x for x in roots(p) if x != r]
        both, at_host, off_host=[],[],[]
        for s in pr:
            B=lambda x: x-s
            rem=[x for x in pr if x != s]
            for y in rem:
                c,d=[x for x in rem if x != y]
                both.append(quadratic([r,c,d,s,y],r,B,p))
                off_host.append(secant(y,r,c,d,B,p))
            for c,d in combinations(rem,2):
                at_host.append(secant(s,r,c,d,B,p))
        for values,receipt in ((both,23),(at_host,5),(off_host,30)):
            assert len(values)==12 and prod(values)%p==receipt
            print(f'mod{p} proper raw 17: 12 roles, product {receipt}')


    if length_two:
        # A raw midpoint checkpoint is allowed to share an earlier living fibre.
        nonmid=[x for x in roots(p) if x!=mid]
        two_marks,raw_and_live=[],[]
        for s in nonmid:
            u=(1-s)%p
            B=data(s,u)
            assert B(mid)%p==0
            rem=[x for x in nonmid if x not in (s,u)]
            for v,y in (rem,rem[::-1]):
                two_marks.append(affine([u,v,s,y],u,B,p))
            for y in rem:
                raw_and_live.append(scalar(y,u,B,p))
        ans=[(len(v),prod(v)%p) for v in (two_marks,raw_and_live)]
        assert ans==[(8,95),(8,15)]
        print("Living17 late host complementary midpoint p113:",ans)

        p=239
        rr=roots(p)
        assert rr==[61,99,120,141,179]
        mid=pow(2,-1,p)
        nonmid=[x for x in rr if x!=mid]
        both,one=[],[]
        for s,u in permutations(nonmid,2):
            B=data(s,u)
            assert all(z%p for z in (B(1),B(s),B(u),q(s),s*(s-1)))
            root=-B(0)*pow((B(1)-B(0))%p,-1,p)%p
            assert (root in rr)==((s+u)%p==1) and (root not in rr or root==mid)
            rem=[x for x in rr if x not in (s,u)]
            def equal(c,d):
                T=(s-c)*(s-d)
                return (30*T*(s-1)**2*s*(s-1)
                        -(2*s-c-d)*q(s)*s*(s-1)-2*(2*s-1)*T*q(s))%p
            both.extend(equal(c,d) for c,d in combinations(rem,2) if root not in (c,d))
            one.extend(equal(root,v) for v in rem if v!=root)
        ans=[(len(v),prod(v)%p) for v in (both,one)]
        assert ans==[(28,148),(32,195)]
        print("Living17 late host equal raw pair p239:",ans)

_host_args=__import__('sys').argv[1:]
if '--two-escape-numeric-living-host' in _host_args or '--two-escape-numeric-proper-raw17' in _host_args:
    two_escape_numeric_living_host('--two-escape-numeric-proper-raw17' in _host_args)


def two_escape_numeric_nonproper_raw17():
    """Head-hull checks for a nonproper raw second host at physical 17."""
    from itertools import combinations
    from math import prod
    from functools import lru_cache

    def gd(mat,p):
     m=[list(row) for row in mat];d=1;n=len(m)
     for j in range(n):
      i=next((i for i in range(j,n) if m[i][j]%p),None)
      if i is None:return 0
      if i!=j:d=-d;m[i],m[j]=m[j],m[i]
      z=m[j][j]%p;d=d*z%p
      inv=pow(z,-1,p)
      for i in range(j+1,n):
       q=m[i][j]*inv%p
       for k in range(j+1,n):m[i][k]=(m[i][k]-q*m[j][k])%p
     return d%p

    class Alg:
     def __init__(self,base,h):
      self.b=base;self.n=len(h)-1
      inv=base.inv(h[-1]);self.f=[base.mul(x,inv) for x in h[:-1]]
      self.z=(base.z,)*self.n;self.one=(base.one,)+(base.z,)*(self.n-1)
     def fromint(self,i):return (self.b.fromint(i),)+(self.b.z,)*(self.n-1)
     def embed(self,u):return (u,)+(self.b.z,)*(self.n-1)
     def add(self,a,b):return tuple(self.b.add(x,y)for x,y in zip(a,b))
     def neg(self,a):return tuple(self.b.neg(x)for x in a)
     def sub(self,a,b):return self.add(a,self.neg(b))
     def mul(self,a,b):
      n=self.n; k=self.b; w=[k.z]*(2*n-1)
      for i in range(n):
       if a[i]!=k.z:
        for j in range(n):
         if b[j]!=k.z:w[i+j]=k.add(w[i+j],k.mul(a[i],b[j]))
      for i in range(2*n-2,n-1,-1):
       if w[i]!=k.z:
        for j in range(n):w[i-n+j]=k.add(w[i-n+j], k.neg(k.mul(w[i],self.f[j])))
      return tuple(w[:n])
     def power(self,a,n):
      w=self.one
      for j in range(n):w=self.mul(w,a)
      return w
     def gen(self):
      if self.n==1:return (self.b.neg(self.f[0]),)
      return (self.b.z,self.b.one)+(self.b.z,)*(self.n-2)
     def flat(self,a):return [x for y in a for x in self.b.flat(y)]
     def flatbasis(self):
      for i in range(self.n):
       for a in self.b.flatbasis():yield (self.b.z,)*i+(a,)+(self.b.z,)*(self.n-i-1)
     def determinant(self,a,p):
      return gd(list(zip(*(self.flat(self.mul(a,b)) for b in self.flatbasis()))),p)
     def inv(self,a): # applied only in the quadratic coefficient algebra
      assert self.n==2
      b,c=a;k=self.b
      conjugate=(k.add(b,k.neg(k.mul(c,self.f[1]))),k.neg(c))
      norm=self.mul(a,conjugate);assert norm[1]==k.z
      s=k.inv(norm[0])
      return tuple(k.mul(z,s)for z in conjugate)

    class Fp:
     z=0;one=1
     def __init__(self,p):self.p=p
     def fromint(self,i):return i%self.p
     def add(self,a,b):return (a+b)%self.p
     def neg(self,a):return (-a)%self.p
     def mul(self,a,b):return a*b%self.p
     def inv(self,a):return pow(a,-1,self.p)
     def flat(self,a):return [a]
     def flatbasis(self):yield 1

    def htest(f,A,p):
     # f is the reflected foreign-clock polynomial over A. Pass to forward.
     from math import comb
     L=len(f)
     F=[A.z]*L
     for j in range(L):
      for k in range(j+1):
       F[k]=A.add(F[k],A.mul(A.fromint(comb(j,k)*(-1)**k),f[j]))
     U=Alg(A,F); x=U.gen()
     fp=[U.embed(z) for z in U.f]+[U.one]
     xp=[U.power(x,i)for i in range(6)]
     # Forward same-clock pair hull in z: (F(z)-F(x))/(z-x).
     B=[U.z]*5
     for j in range(1,6):
      for k in range(j):
       B[j-1-k]=U.add(B[j-1-k],U.mul(fp[j],xp[k]))
     # First-two actual ratio, divide by the exact nonzero z-x.
     D=(-1,20,-120,300,-330,132)
     G=[U.mul(U.fromint(v),xp[5]) for v in D]
     D_x=U.z
     for v,P in zip(D,xp):D_x=U.add(D_x,U.mul(U.fromint(v),P))
     for i,v in ((3,U.mul(U.fromint(10),xp[2])),(4,U.mul(U.fromint(-15),x)),(5,U.fromint(6))):
      G[i]=U.sub(G[i],U.mul(v,D_x))
     g=[U.z]*5
     g[4]=G[5]
     for j in range(4,0,-1):g[j-1]=U.add(G[j],U.mul(x,g[j]))
     assert U.add(G[0],U.mul(x,g[0]))==U.z
     rows=[[U.z]*i+v[::-1]+[U.z]*(3-i)for v in (B,g)for i in range(4)]
     @lru_cache(None)
     def sdet(mask):
      if not mask:return U.one
      row=8-mask.bit_count();val=U.z;k=0
      for j in range(8):
       if mask>>j&1:
        if rows[row][j]!=U.z:
         w=U.mul(rows[row][j],sdet(mask^(1<<j)))
         val=U.add(val,w if k%2==0 else U.neg(w))
        k+=1
      return val
     return U.determinant(sdet(255),p)

    def main(p):
     D=lambda x:(132*x**5-330*x**4+300*x**3-120*x*x+20*x-1)%p
     L6=lambda x:(924*x**6-2772*x**5+3150*x**4-1680*x**3+420*x*x-42*x+1)%p
     P=lambda x:x*(6*x*x-15*x+10)%p
     inv=lambda a:pow(a%p,-1,p)
     phi=lambda a:P(a)*inv((a-1)**2)%p
     t=inv(2); roots=[a for a in range(p)if D(a)==0];rr=[a for a in roots if a!=t]
     assert 132%p and roots==[7,21,57,93,107]
     A=Fp(p)
     def plus(a,b):return [(x+y)%p for x,y in zip(a+[0]*max(0,len(b)-len(a)),b+[0]*max(0,len(a)-len(b)))]
     def scale(a,b):return [x*b%p for x in a]
     def mul(a,b):
      r=[0]*(len(a)+len(b)-1)
      for i,x in enumerate(a):
       for j,y in enumerate(b):r[i+j]=(r[i+j]+x*y)%p
      return r
     def at(a,x):
      z=0
      for v in reversed(a):z=(z*x+v)%p
      return z
     def poly(t):return prodP([[-x,1]for x in t])
     def prodP(qs):
      r=[1]
      for q in qs:r=mul(r,q)
      return r
     def itp(xs,ys):
      c=[0]*len(xs)
      for i,x in enumerate(xs):
       q=poly(xs[:i]+xs[i+1:])
       c=plus(c,scale(q,ys[i]*inv(at(q,x))))
      return c
     def sol(m,b):
      (a,c),(d,e)=m
      z=inv(a*e-c*d)
      return (e*b[0]-c*b[1])*z%p,(a*b[1]-d*b[0])*z%p
     def base(x):return L6(x)*inv(x*(1-x))%p
     out=[[],[],[],[]]
     def run(which,fn):
      out[which].append(fn())
     for c,d in combinations(rr,2):
      rest=[v for v in rr if v not in (c,d)]
      def both():
       a=itp([t,c,d],[phi(x)for x in (t,c,d)])
       b=itp([t,c,d],[phi(x)*(x-t)%p for x in (t,c,d)])
       k,chi=sol([[at(b,x)-phi(x)*(x-t),phi(x)*(x-t)]for x in rest],
                 [(at(a,x)-phi(x))*inv(8)%p for x in rest])
       u=(t+inv(8*k))%p
       vals=[base(x)*(1-(chi*inv(k)*(x-t)*inv(x-u) if x in rest else 0))%p for x in roots]
       return htest(mul([-u,1],itp(roots,vals)),A,p)
      run(0,both)
      for y in rest:
       def mix():
        L=itp([t,y],[phi(t),phi(y)])
        i,j=sol([[phi(v),-at(L,v)]for v in (c,d)],[(phi(v)-at(L,v))*inv(v-t)%p for v in (c,d)])
        u=(t+inv(i))%p;e=(t+inv(j))%p
        ys=[base(x)for x in (t,c,d)]+[base(y)*(1-(e-u)*(y-t)*inv((e-t)*(y-u)))%p,0]
        return htest(mul([-u,1],itp([t,c,d,y,e],ys)),A,p)
       run(1,mix)
     for g in rr:
      def kz(living):
       es=[q for q in roots if q!=g]
       u=(20-21*g)*inv(21-22*g)%p
       E=poly(es); En=scale(E,inv(at(E,1)))
       if living:
        gs=base(g)*(1-(1-u)*at(En,g)*inv(P(g)*(g-u)))%p
        return htest(mul([-u,1],itp(es+[g],[base(q)for q in es]+[gs])),A,p)
       N=plus(mul([-u,1],[0,10,-15,6]),scale(En,-(1-u)))
       # divide twice by X-1, exact at every regular literal placement
       for j in range(2):
        Q=[0]*(len(N)-1);Q[-1]=N[-1]
        for i in range(len(Q)-1,0,-1):Q[i-1]=(N[i]+Q[i])%p
        assert (N[0]+Q[0])%p==0
        N=Q
       B=Alg(A,N); e=B.gen()
       L3=itp(es,[base(x)for x in es])
       def subst(pp):
        a=B.z
        for q in reversed(pp):a=B.add(B.mul(a,e),B.fromint(q))
        return a
       le,ee=subst(L3),subst(E)
       f=[B.sub(B.mul(ee,B.fromint(a)),B.mul(le,B.fromint(b)))for a,b in zip(L3+[0],E)]
       fs=[B.z]*6
       for j,c in enumerate(f):
        fs[j]=B.sub(fs[j], B.mul(B.fromint(u),c))
        fs[j+1]=B.add(fs[j+1],c)
       return htest(fs,B,p)
      for i in [2,3]:run(i,lambda: kz(i==2))
     receipt=[(len(r),prod(r)%p)for r in out]
     assert receipt==[(6,95),(12,65),(4,72),(4,44)]
     print('mod113 head-quotient unit products, nonproper raw17:',receipt)

    main(113)


if '--two-escape-numeric-nonproper-raw17' in _host_args:
    two_escape_numeric_nonproper_raw17()


def _two_escape_receiver_ops(p):
    """Polynomial and padded Sylvester arithmetic for the crossed-read checks."""
    inv = lambda x: pow(x % p, -1, p)

    def add(*pp):
        return [sum(q[j] for q in pp if j < len(q)) % p
                for j in range(max(map(len,pp)))]

    def scale(q,c):
        return [c*a%p for a in q]

    def mul(q,r):
        w = [0]*(len(q)+len(r)-1)
        for i,a in enumerate(q):
            for j,b in enumerate(r):
                w[i+j] = (w[i+j]+a*b)%p
        return w

    def at(q,x):
        v = 0
        for a in reversed(q):
            v = (v*x+a)%p
        return v

    def interp(xs,ys):
        w = [0]
        for i,x in enumerate(xs):
            q = [1]
            for j,z in enumerate(xs):
                if i != j:
                    q = mul(q,[-z,1])
            w = add(w,scale(q,ys[i]*inv(at(q,x))))
        assert [at(w,x) for x in xs] == [v%p for v in ys]
        return w

    def divide(q,y):
        a = q[1:]
        for i in range(len(a)-1,0,-1):
            a[i-1] = (a[i-1]+y*a[i])%p
        assert (q[0]+y*a[0])%p == 0
        assert mul(a,[-y,1]) == [x%p for x in q]
        return a

    def det(M):
        M = [list(v) for v in M]
        n = len(M)
        d = 1
        for i in range(n):
            j = next((j for j in range(i,n) if M[j][i]%p),None)
            if j is None:
                return 0
            if j != i:
                d = -d
                M[i],M[j] = M[j],M[i]
            c = M[i][i]%p
            d = (d*c)%p
            z = inv(c)
            for k in range(i+1,n):
                b = M[k][i]*z%p
                for j in range(i+1,n):
                    M[k][j] = (M[k][j]-b*M[i][j])%p
        return d%p

    def res(A,B):
        m,n = len(A)-1,len(B)-1
        return det([[0]*i+q[::-1]+[0]*(k-i-1)
                    for q,k in ((A,n),(B,m)) for i in range(k)])

    return add,scale,mul,at,interp,divide,det,res


def two_escape_numeric_two_local_length_two_raw17_host():
    """Actual raw17-host paid cuts (proper or nonproper)."""
    from itertools import combinations

    p=113
    I=lambda x:pow(int(x)%p,-1,p)
    add,scale,mul,at,interp,divide,det,res=_two_escape_receiver_ops(p)
    roots=[x for x in range(p) if D(x)%p==0]
    assert 132%p and roots==[7,21,57,93,107]
    t=I(2)
    R=[x for x in roots if x!=t]
    P=lambda x:x*(6*x*x-15*x+10)
    phi=lambda x:P(x)*I((x-1)**2)%p
    m=lambda h:sum(a*b for a,b in zip(h,(108,214,355)))%p
    equal,mix,zero=[],[],[]
    for u in R:
        for c,d in combinations([z for z in R if z!=u],2):
            B=(u-c)*(u-d)
            equal.append((30*B*(u-1)**2*u*(u-1)
                          -(2*u-c-d)*P(u)*u*(u-1)-4*(u-t)*B*P(u))%p)
    for c,d in combinations(R,2):
        y,z=[x for x in R if x not in (c,d)]
        for y,g in ((y,z),(z,y)):
            L=interp((t,y),(phi(t),phi(y)))
            mix.append(m(mul([-g,1],L)))
    for g in R:
        u=(20-21*g)*I(21-22*g)%p
        E=[1]
        for x in roots:
            if x!=g:E=mul(E,[-x,1])
        E=scale(E,I(at(E,1)))
        H=divide(divide(add(mul([-u,1],[0,10,-15,6]),scale(E,u-1)),1),1)
        A=[-g,1]
        line=[m(mul(A,[H[1],H[2]])),m(scale(A,H[2]))]
        assert len(H)==3 and H[-1] and line[-1]
        zero.append(res(H,line))
    receipt=[(len(v),prod(v)%p) for v in (equal,mix,zero)]
    assert receipt==[(12,30),(12,73),(4,106)]
    print("Raw17 second host, numerical two-local length-two p113:",receipt)


if '--two-escape-numeric-two-local-length-two-raw17-host' in _host_args:
    two_escape_numeric_living_host(proper_raw17=True)
    two_escape_numeric_two_local_length_two_raw17_host()


def two_escape_numeric_two_local_length_two_raw17_living18():
    """Equal-host relay; the distinct two-mark selector is already tracked."""
    from itertools import combinations
    p=43
    t=pow(2,-1,p)
    roots=[x for x in range(p) if D(x)%p==0]
    assert 132%p and roots==[2,9,22,35,42] and t==22
    equal=[(15*(t-c)*(t-d)-4*(1-c-d))%p
           for c,d in combinations([x for x in roots if x!=t],2)]
    assert len(equal)==6 and prod(equal)%p==5
    print("Raw17 living18 host, numerical two-local length-two p43:",len(equal),prod(equal)%p)


if '--two-escape-numeric-two-local-length-two-raw17-living18' in _host_args:
    two_escape_numeric_living_host()
    two_escape_numeric_two_local_length_two_raw17_living18()


def two_escape_numeric_first_backward_new(*, repeated=False, length_two=False):
    """Shared exact selector for the two physical 14/13 receiver orders."""
    p = 181
    inv = lambda x: pow(x % p, -1, p)
    D = lambda x: 132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
    P = lambda x: x*(6*x*x-15*x+10)
    phi = lambda x: P(x)*inv((x-1)**2)%p
    roots = [x for x in range(p) if D(x)%p == 0]
    mid = inv(2)
    assert 132 % p and roots == [52,81,91,101,130] and mid in roots
    assert all(x not in (0,1) and phi(x) for x in roots)
    assert set(roots) == {(1-x)%p for x in roots}

    add,scale,mul,at,interp,divide,det,res = _two_escape_receiver_ops(p)

    if repeated:
        def coeff(xs,ys):
            return sum(y*inv(prod(x-z for z in xs if z!=x)) for x,y in zip(xs,ys))%p

        L = lambda x: x*(x-1)**2*inv(4)%p
        M = lambda x: x*P(x)*inv(120)%p
        M1 = lambda x: x**3*(2*x*x-6*x+5)*inv(240)%p
        J = lambda x,s: ((x-s)*L(x)-M(x))%p
        J2 = lambda x,s: ((x-s)*M(x)-2*M1(x))%p

        out = {}
        def pay(key,v):
            out.setdefault(key,[]).append(v%p)

        nonmid = [x for x in roots if x!=mid]
        # Raw 17, both crossed living. R cancels everywhere, including the pole pool.
        t = mid
        for s,x,y in permutations(nonmid,3):
            T = [t,x,y]
            scale0 = lambda z: (z-t)*(30-phi(z)*inv(z-s))%p
            eta = -coeff(T,[phi(z) for z in T])*inv(coeff(T,[scale0(z) for z in T]))%p
            Ls = at(interp([t,x],[phi(t),phi(x)+eta*scale0(x)]),s)
            val = lambda z: 4*(1-eta*(z-t)*inv(z-s))*J2(z,s)*inv(z*(z-1)**2)%p
            pay('uR2L',coeff([t,x,y,s],[val(t),val(x),val(y),J2(s,s)*Ls*inv(30*M(s))]))
        for s,y in permutations(nonmid,2):
            # Raw 17, 12 living: the distinct raw 11 forces this constant determinant.
            pay('uR-LR',P(y)*(t-1)**2*(t-s)-P(t)*(y-1)**2*(y-s))
            # Raw 17, 12 raw: K/Z affine at t,s,y, without dividing J(z).
            xs = [t,s,y]
            pay('uR-RL',coeff(xs,[J2(x,s)*prod(J(z,s) for z in xs if z!=x) for x in xs]))

        for t,u in permutations(nonmid,2):
            bt,bu = t*(1-2*u)*(t-1),-(2*t-1)*u*(u-1)
            R = [(-bt*u+bu*t)%p,(bt-bu)%p]
            assert at(R,1) and at(R,u) and at(R,t)
            Q = mul([-u,1],[-t,1])
            delta = 2*at(R,1)*inv((1-u)*(1-t))%p
            left = [x for x in roots if x not in (t,u)]
            for s in left:
                pay('uL2R',P(u)*(t-1)**2*(t-s)-P(t)*(u-1)**2*(u-s))
            for s,x,y in permutations(left):
                mode = lambda z: at(Q,z)*(30-phi(z)*inv(z-s))%p
                T = [t,u,x,y]
                c0 = coeff(T,[phi(z)*at(R,z) for z in T])
                c1 = coeff(T,[mode(z) for z in T])
                for branch in ('true','zeroV'):
                    if branch=='true':
                        eta = -c0*inv(c1)%p
                    else:
                        if x==mid:
                            continue
                        eta = delta*(x-s)*inv(4*(x-mid))%p
                    H = interp([t,u,x],[phi(t)*at(R,t),phi(u)*at(R,u),phi(x)*at(R,x)+eta*mode(x)])
                    val = lambda z: 4*(at(R,z)-eta*at(Q,z)*inv(z-s))*J2(z,s)*inv(z*(z-1)**2)%p
                    vy = val(y) if branch=='true' else ((y-s)*at(R,y)-at(H,y)*inv(30))*J2(y,s)*inv(J(y,s))%p
                    pay('uL2L-'+branch,coeff([t,u,x,y,s],[val(t),val(u),val(x),vy,J2(s,s)*at(H,s)*inv(30*M(s))]))

            for s,y in permutations(left,2):
                B = mul([-s,1],R)
                g = lambda z: phi(z)*inv(z-s)%p
                A = (g(t)-g(y))*at(B,t)*(y-u)*inv(t-u)%p
                C = (g(u)-g(y))*at(B,u)*(y-t)*inv(u-t)%p
                e = (A*u+C*t)*inv(A+C)%p
                # The arithmetic unit check for the actual raw clock's reconstructed fibre.
                eta = at(B,e)*inv(at(Q,e))%p
                H = add(interp([t,u,e],[phi(t)*at(R,t),phi(u)*at(R,u),0]),scale(Q,30*eta))
                val = lambda z: 4*(at(R,z)-eta*at(Q,z)*inv(z-s))*J2(z,s)*inv(z*(z-1)**2)%p
                yr = [val(t),val(u),val(y),J2(s,s)*at(H,s)*inv(30*M(s)),0]
                pay('uLM-true',det([[1,z,z*z,z**3,w] for z,w in zip([t,u,y,s,e],yr)]))

            for s,x in permutations(left,2):
                if x==mid:
                    continue
                B = mul([-s,1],R)
                eta = delta*(x-s)*inv(4*(x-mid))%p
                H = interp([t,u,x],[phi(t)*at(R,t),phi(u)*at(R,u),
                                    phi(x)*at(R,x)+eta*at(Q,x)*(30-phi(x)*inv(x-s))])
                val = lambda z: 4*(at(R,z)-eta*at(Q,z)*inv(z-s))*J2(z,s)*inv(z*(z-1)**2)%p
                K = interp([t,u,x,s],[val(t),val(u),val(x),J2(s,s)*at(H,s)*inv(30*M(s))])
                assert len(H)==3 and len(B)==3 and len(K)==4
                pay('uLM-zeroV',res(add(H,scale(B,-30)),K))

        expected = {'uR2L':(24,42),'uR-LR':(12,24),'uR-RL':(12,12),
                    'uL2R':(36,33),'uL2L-true':(72,177),'uL2L-zeroV':(48,147),
                    'uLM-true':(72,14),'uLM-zeroV':(48,60)}
        assert {key:(len(v),prod(v)%p) for key,v in out.items()} == expected
        print('first backward-new: repeated 14/13, mod181',expected)
        if length_two:
            eq=[((x-s)*(6*x*x-15*x+10)-x*(5-6*x+2*x*x))%p
                for s,x in permutations(roots,2)]
            assert len(eq)==20 and prod(eq)%p==168
            print("Living17 backward-new equal offhost p181:",len(eq),prod(eq)%p)
        return

    def mixed(H,B,Q,s,y):
        # Add (y-s)H(e)Q(e), then divide the actual distinct e-y.
        By,Qy,Hy = at(B,y),at(Q,y),at(H,y)
        q = scale(divide(add(scale(Q,By),scale(B,-Qy)),y),phi(y))
        r = scale(mul(Q,divide(add(H,[-Hy]),y)),y-s)
        F = add(q,r)
        assert len(H)==3 and len(F)==4
        rhs = add(scale(Q,phi(y)*By-(y-s)*Hy),
                  scale(B,-phi(y)*Qy),scale(mul(H,Q),y-s))
        assert mul(F,[-y,1]) == rhs
        return det([[0]*i+v[::-1]+[0]*(k-1-i)
                    for v,k in ((H,3),(F,2)) for i in range(k)])

    out = {}
    def emit(key,v):
        out.setdefault(key,[]).append(v%p)

    for t,u in permutations([x for x in roots if x!=mid],2):
        bt,bu = t*(1-2*u)*(t-1),-(2*t-1)*u*(u-1)
        R = [-bt*u+bu*t,bt-bu]
        assert all(v%p for v in (R[1],at(R,t),at(R,u)))
        r0 = -R[0]*inv(R[1])%p
        comp = (u+t)%p==1
        assert (r0==mid if comp else r0 not in roots)
        Q = mul([-u,1],[-t,1])
        unused = [x for x in roots if x not in (t,u)]
        for slot,frames in (
            ('LL',permutations(unused,2)),
            ('RL',((r0,x) for x in unused if not comp or x!=mid)),
            ('LR',(() if comp else ((x,r0) for x in unused)))):
            for s,d in frames:
                if slot=='LL' and comp and mid in (s,d):
                    continue
                assert len({t,u,s,d})==4 and 1 not in (t,u,s,d)
                H = interp([t,u,d],[phi(t)*at(R,t),phi(u)*at(R,u),
                                    0 if slot=='LR' else phi(d)*at(R,d)])
                B = mul([-s,1],R)
                unmarked = [t,u]+([s] if slot!='RL' else [])+([d] if slot!='LR' else [])
                mark = [x for x in roots if x not in unmarked]
                if slot=='LR' or (slot=='RL' and not comp):
                    rows = [[phi(y)*at(Q,y), phi(y)*at(B,y)-(y-s)*at(H,y)] for y in mark]
                    assert len(rows)==2
                    emit(slot+'2L',det(rows))
                if slot!='LR':
                    emit(slot+'2R',phi(u)*(t-s)-phi(t)*(u-s))
                for y in mark:
                    if slot=='RL' and comp and y==mid:
                        continue
                    assert y!=s
                    emit(slot+'M',mixed(H,B,Q,s,y))

    for s,d in permutations([x for x in roots if x!=mid],2):
        t = mid
        L = interp([t,d],[phi(t),phi(d)])
        marks = [x for x in roots if x not in (t,s,d)]
        emit('uR2L',det([[phi(y)*(y-t),(y-s)*(phi(y)-at(L,y))] for y in marks]))
        for y in marks:
            a,b = (y-s)*at(L,y),phi(y)*(s-t)
            emit('uRM',det([L,[-t*a-y*b,a+b]]))

    expected = {'LL2R':(56,121),'LLM':(56,102),
                'RL2L':(24,165),'RL2R':(32,135),'RLM':(56,117),
                'LR2L':(24,13),'LRM':(48,65),'uR2L':(12,95),'uRM':(24,87)}
    assert {key:(len(v),prod(v)%p) for key,v in out.items()} == expected
    print('first backward-new: distinct 14/13, mod181',expected)

    if length_two:
        # The old disjoint clock inventory omitted this mixed raw checkpoint
        # at the midpoint, which may have an earlier living carrier.
        midraw=[]
        for u in [x for x in roots if x!=mid]:
            t=(1-u)%p
            bt,bu=t*(1-2*u)*(t-1),-(2*t-1)*u*(u-1)
            R=[-bt*u+bu*t,bt-bu]
            assert R[1]%p and at(R,mid)==0
            rem=[x for x in roots if x not in (u,t,mid)]
            for s,y in (rem,rem[::-1]):
                H=interp([t,u,mid],[phi(t)*at(R,t),phi(u)*at(R,u),0])
                midraw.append(mixed(H,mul([-s,1],R),mul([-u,1],[-t,1]),s,y))
        assert len(midraw)==8 and prod(midraw)%p==177
        print("Living17 backward-new complementary midpoint p181:",len(midraw),prod(midraw)%p)


if '--two-escape-numeric-first-backward-new-distinct' in _host_args:
    two_escape_numeric_first_backward_new()
if '--two-escape-numeric-first-backward-new-repeat' in _host_args:
    two_escape_numeric_first_backward_new(repeated=True)



if '--two-escape-numeric-two-local-length-two-living17' in _host_args:
    two_escape_numeric_living_host(length_two=True)
    two_escape_numeric_first_backward_new(length_two=True)
    two_escape_numeric_first_backward_new(repeated=True,length_two=True)


def two_escape_numeric_two_local_length_two_raw17_backward_new():
    """Additional actual fifth-/sixth-read guards for raw17 backward hosts."""
    from fractions import Fraction
    p=181
    roots=[x for x in range(p) if D(x)%p==0]
    t=pow(2,-1,p)
    assert 132%p and roots==[52,81,91,101,130] and t==91
    assert D(Fraction(3,16))==Fraction(34475,262144)
    roles=permutations([x for x in roots if x!=t],2)
    vals=[((x-s)*(6*x*x-15*x+10)-x*(5-6*x+2*x*x))%p for s,x in roles]
    assert len(vals)==12 and prod(vals)%p==80
    print("Raw17 backward-new extra guards:",D(Fraction(3,16)),len(vals),prod(vals)%p)


if '--two-escape-numeric-two-local-length-two-raw17-backward-new' in _host_args:
    two_escape_numeric_first_backward_new()
    two_escape_numeric_first_backward_new(repeated=True)
    two_escape_numeric_two_local_length_two_raw17_backward_new()


def two_escape_numeric_sole_local(length_two=False):
    """Numerical-zero sole-local cut, including the two retained complementary roles."""
    from itertools import combinations

    p = 239
    I = lambda x: pow(x % p, -1, p)
    add,scale,mul,at,interp,quo,det,res = _two_escape_receiver_ops(p)
    P = lambda x: x*(6*x*x-15*x+10)
    phi = lambda x: P(x)*I((x-1)**2)%p
    roots = [x for x in range(p) if D(x)%p==0]
    mid = I(2)
    assert 132%p and roots==[61,99,120,141,179]
    assert all(x not in (0,1) and phi(x) for x in roots)
    assert set(roots)=={(1-x)%p for x in roots}
    nonmid = [x for x in roots if x!=mid]

    def pad(a,n):
        assert not any(a[n+1:])
        return (a+[0]*(n+1))[:n+1]

    def lin(a):
        assert len(a)==3
        return (108*a[0]+214*a[1]+355*a[2])%p

    def lift(a):
        # The same linear functional on (H(X)-H(e))/(X-e).
        assert len(a)==4
        return [108*a[1]+214*a[2]+355*a[3],108*a[2]+214*a[3],108*a[3]]

    def known(g):
        return (355-214*g)*I(214-108*g)%p

    def recover_K(xs,root=None):
        A=interp(xs,[x*phi(x) for x in xs])
        C=interp(xs,[phi(x) for x in xs])
        if root is None:
            b=lin(A)*I(lin(C))%p
        else:
            b=at(A,root)*I(at(C,root))%p
        K=add(A,scale(C,-b))
        if root is None:
            return K,b
        k=quo(K,root)
        return K,b,-k[0]*I(k[1])%p

    out={}
    midpoint_roles=[]
    def pay(k,w):
        out.setdefault(k,[]).append(w%p)

    for t,u in permutations(nonmid,2):
        a=t*(1-2*u)*(t-1)
        b0=-(2*t-1)*u*(u-1)
        R=[(-a*u+b0*t)%p,(a-b0)%p]
        assert all(w%p for w in (R[1],at(R,u),at(R,t)))
        q=-R[0]*I(R[1])%p
        comp=(u+t)%p==1
        assert q==mid if comp else q not in roots
        Q=mul([-u,1],[-t,1])
        rem=[v for v in roots if v not in (u,t)]
        L=interp([u,t],[phi(u),phi(t)])
        for c,d in combinations(rem,2):
            y=next(x for x in rem if x not in (c,d))
            X=[u,t,c,d]
            H=interp(X,[phi(x)*at(R,x) for x in X])
            pay('C-LL2R',det([[(phi(v)-at(L,v))*at(R,v),at(L,v)*at(Q,v)] for v in (c,d)]))
            chi=(phi(y)*at(R,y)-at(H,y))*I(phi(y)*at(Q,y))%p
            pay('C-LLM',res(H,add(R,scale(Q,-chi))))

            if comp and y!=mid:
                continue
            pay('R-LL2R',at(L,known(y)))
            A=interp(X,[x*phi(x)*at(R,x) for x in X])
            C=H
            RA=mul(R,[0,1])
            def E(H,B):
                return quo(add(scale(Q,phi(y)*at(B,y)-at(H,y)),
                               scale(B,-phi(y)*at(Q,y)),mul(H,Q)),y)
            M1=pad(add(mul(A,lift(C)),scale(mul(C,lift(A)),-1)),2)
            M2=pad(add(mul(A,E(C,R)),scale(mul(C,E(A,RA)),-1)),4)
            pay('R-LLM',res(M1,M2))

        if comp:
            if length_two:
                # When the shared midpoint q is raw at a checkpoint,
                # its unique living copy is early. Only mixed marked taps
                # survive the five-proper census and the two-early sign.
                for v in (s for s in rem if s!=mid):
                    x=next(s for s in rem if s not in (mid,v))
                    xs=[t,u,v]
                    K=interp(xs,[phi(s) for s in xs])
                    chi=(phi(x)-at(K,x))*at(R,x)*I(phi(x)*at(Q,x))%p
                    C=res(pad(K,2),pad(add(R,scale(Q,-chi)),2))
                    K,b,e=recover_K(xs,known(mid))
                    J=(phi(x)*(x-b)-at(K,x))*at(R,x)*at(Q,e)-phi(x)*at(Q,x)*(e-b)*at(R,e)
                    midpoint_roles.append((C%p,J%p))
            continue
        for v in rem:
            y,z=[w for w in rem if w!=v]
            X=[t,u,v]
            K=interp(X,[phi(x) for x in X])
            pay('C-LR2R',phi(t)*at(R,u)-phi(u)*at(R,t))
            pay('C-LR2L',det([[phi(x)*at(Q,x),(phi(x)-at(K,x))*at(R,x)] for x in (y,z)]))
            for x in (y,z):
                chi=(phi(x)-at(K,x))*at(R,x)*I(phi(x)*at(Q,x))%p
                pay('C-LRM',res(K,add(R,scale(Q,-chi))))
            K,b=recover_K(X)
            pay('R-LR2L',det([[phi(x)*at(Q,x),(phi(x)*(x-b)-at(K,x))*at(R,x)] for x in (y,z)]))
            for x,g in ((y,z),(z,y)):
                K,b,e=recover_K(X,known(g))
                J=(phi(x)*(x-b)-at(K,x))*at(R,x)*at(Q,e)-phi(x)*at(Q,x)*(e-b)*at(R,e)
                pay('R-LRM',J)

    t=mid
    residual=[]
    for c,d in combinations(nonmid,2):
        y,z=[x for x in nonmid if x not in (c,d)]
        X=[t,c,d]
        K=interp(X,[phi(x) for x in X])
        pay('C-uR2L',det([[phi(x)*(x-t),phi(x)-at(K,x)] for x in (y,z)]))
        for x in (y,z):
            r=(phi(x)-at(K,x))*I(phi(x)*(x-t))%p
            pay('C-uRM',res(K,[1+r*t,-r]))
        K,b=recover_K(X)
        if (c+d)%p!=1:
            pay('R-uR2L',det([[phi(x)*(x-t),phi(x)*(x-b)-at(K,x)] for x in (y,z)]))
        else:
            assert (y+z)%p==1
            residual.append((c,d,y,z))
        for x,g in ((y,z),(z,y)):
            K,b,e=recover_K(X,known(g))
            pay('R-uRM',(phi(x)*(x-b)-at(K,x))*(e-t)-phi(x)*(x-t)*(e-b))

    expected = {'C-LL2R':(36,101),'C-LLM':(36,71),'C-LR2R':(24,30),'C-LR2L':(24,147),
                'C-LRM':(48,220),'C-uR2L':(6,87),'C-uRM':(12,126),
                'R-LL2R':(28,81),'R-LLM':(28,72),'R-LR2L':(24,99),'R-LRM':(48,72),
                'R-uR2L':(4,142),'R-uRM':(12,208)}
    assert {k:(len(v),prod(v)%p) for k,v in out.items()}==expected
    assert residual==[(61,179,99,141),(99,141,61,179)]
    print('Numerical-zero sole-local nonzero cross:',expected)
    print('Preserved complementary reciprocal roles:',residual)
    if length_two:
        answer=tuple(prod(v)%p for v in zip(*midpoint_roles))
        assert len(midpoint_roles)==8 and answer==(5,88)
        print('Numerical-zero length-two midpoint:',len(midpoint_roles),answer)
    _two_escape_numeric_complementary_heads(length_two)


def _two_escape_numeric_complementary_heads(length_two=False):
    """Exact anchored pencil and the genuine third read after the first pair."""
    from functools import lru_cache
    import sympy as S

    x,v=S.symbols('x v')
    P=lambda x:x*(6*x*x-15*x+10)
    F=lambda x:1122*x**5-2145*x**4+1370*x**3-330*x*x+23*x
    t=S.Rational(1,2)
    m=528*v*v-120*v+5
    T=(x-t)*((x-t)**2-v)

    def rv(a):
        n,d=S.fraction(S.cancel(a))
        nr,dr=S.rem(n,m,v),S.rem(d,m,v)
        return S.rem(nr*S.invert(dr,m,v),m,v)

    def rpoly(a):
        return S.Add(*[rv(c)*x**j for (j,),c in S.Poly(a,x).terms()])

    U=rpoly(S.rem(S.invert((x-1)**2,T,x)*x*P(x),T,x))
    V=rpoly(S.rem(S.invert((x-1)**2,T,x)*P(x),T,x))
    weight=lambda a:108*a.coeff(x,0)+214*a.coeff(x,1)+355*a.coeff(x,2)
    b=rv(weight(U)/weight(V))
    K=rpoly(U-b*V)
    assert S.expand(b-660*v/1723-S.Rational(3013,3446))==0
    assert S.expand(K-3*(44*v+43)*(280*x*x-466*x+3)/6892)==0
    S0=rpoly(S.rem(K*(1-x)**2*S.diff(D(x),x)*S.invert(P(x),D(x),x),D(x),x))
    S0=rpoly(S0-rv(S0.subs(x,1))*D(x))
    assert S.expand(S0+15*(44*v+43)*F(1-x)/1723)==0
    if length_two:
        from erk12_tail_marker_pencils import numerical_complementary_marker
        numerical_complementary_marker(S.Poly(F(x),x),S.Poly(b,v))
        return

    a,r=S.symbols('a r')
    k=r**3*(6*r*r-15*r+10)
    A=S.cancel((D(r*a)-k*D(a))/(r-1))
    B=S.cancel((F(r*a)-k*F(a))/(a*r*(r-1)))
    ss=S.subresultants(A,B,a)
    assert [S.degree(P0,a) for P0 in ss]==[5,4,3,2,1,0]
    assert S.expand(S.resultant(A,B,a)-ss[-1])==0
    R=S.cancel(ss[-1]/(588060000*r**10*(r-2)))
    assert S.degree(R,r)==20 and S.denom(R)==1
    assert S.gcd(A.subs(r,2),B.subs(r,2))==1
    L,K=S.Poly(ss[-2],a).all_coeffs()

    p=239
    pp=lambda x:S.Poly(x,r,modulus=p)
    Rb=pp(R)
    assert Rb.degree()==20
    Rb=Rb.monic()
    rr,zero,one=pp(r),pp(0),pp(1)
    plus=lambda a,b:(a+b).rem(Rb)
    neg=lambda a:(-a).rem(Rb)
    mul=lambda a,b:(a*b).rem(Rb)

    def at(z,q):
        w=zero
        for c in reversed(z):
            w=plus(mul(w,q),c)
        return w

    l=pp(L).rem(Rb)
    assert l.gcd(Rb).degree()==0
    aa=mul(neg(pp(K).rem(Rb)),l.invert(Rb))
    for eq in (A,B):
        cs=[pp(c).rem(Rb) for c in S.Poly(eq,a).all_coeffs()][::-1]
        assert at(cs,aa)==zero
    powers=[one]
    for j in range(5):
        powers.append(mul(powers[-1],aa))
    G=[zero,zero,pp(30*r),pp(-60*r-20),pp(30*r+45),pp(-24)]

    def red(cc):
        vals=[mul(pp(c),a0) for c,a0 in zip(cc,powers)]
        at_first=sum(vals,zero).rem(Rb)
        v=[plus(x,neg(mul(at_first,g))) for x,g in zip(vals,G)]
        def divide(v,z):
            g=v[1:]
            for i in range(len(g)-1,0,-1):
                g[i-1]=plus(g[i-1],mul(z,g[i]))
            assert plus(v[0],mul(z,g[0]))==zero
            return g
        return divide(divide(v,one),rr)

    C=red([-1,20,-120,300,-330,132])
    E=red([0,23,-330,1370,-2145,1122])
    mat=[[zero]*i+v[::-1]+[zero]*(2-i) for v in (C,E) for i in range(3)]

    @lru_cache(None)
    def dt(mask):
        if not mask:
            return one
        k=0
        v=zero
        i=6-mask.bit_count()
        for col in range(6):
            if mask>>col&1:
                w=mul(mat[i][col],dt(mask^(1<<col)))
                v=plus(v,neg(w) if k%2 else w)
                k+=1
        return v

    U=dt(63)
    result=(Rb.degree(),U.degree(),U.gcd(Rb).degree(),int(S.resultant(U,Rb)))
    assert result==(20,19,0,83)
    print('Complementary numerical-zero heads: exact pencil, pair degree, resultant degree/gcd/norm',result)


if '--two-escape-numeric-sole-local' in _host_args:
    two_escape_numeric_sole_local()

if '--two-escape-numeric-sole-local-length-two' in _host_args:
    two_escape_numeric_sole_local(length_two=True)


def two_escape_proper_sole_local_repeat():
    """True same-clock mixed 11/12 cut in the measured proper sole-local phase."""
    p = 1277
    inv = lambda x: pow(x % p, -1, p)
    roots = [x for x in range(p) if D(x) % p == 0]
    assert 132 % p and roots == [340, 561, 639, 717, 938]
    assert all(x not in (0, 1) for x in roots)
    I, step = {}, {}
    for x in roots:
        Q = [1]
        for d in roots:
            if d != x:
                Q = [u-d*v for u, v in zip([0]+Q, Q+[0])]
        I[x] = sum(Q[j]*pow(x, j+2, p)*inv(j+2) for j in range(5)) % p
        step[x] = I[x]*inv(x*prod(x-d for d in roots if d != x)) % p

    guard, veto = [], []
    for a, u, t, x, v in permutations(roots):
        q = a*inv(1+(1-a*inv(u))*(1-a*inv(t))) % p
        L = x*(x-a)**2*inv(4) % p
        M = x*x*(6*x*x-15*a*x+10*a*a)*inv(120) % p
        R = (t-a)*(x-q)*inv(4*(t-q)) % p
        U = M*inv(step[x]) % p
        H = (U-L)*inv((x-a)*R) % p
        V = (x-a)*(x-a*inv(2)+H*(1-a*inv(2*t))) % p
        guard.append(R*(x-q)*(x-v) % p)
        veto.append((L-(V+(2*x-q-v)*U*inv((x-q)*(x-v)))*step[x]) % p)

    answer = (len(I), prod(I.values()) % p, len(veto), prod(guard) % p, prod(veto) % p)
    assert answer == (5, 722, 120, 566, 255)
    print("Proper sole-local repeated cross:", *answer)


if '--two-escape-proper-sole-local-repeat' in _host_args:
    two_escape_proper_sole_local_repeat()


def _proper_double_anchor_norm(mod,P0):
    """Prime-field interface retained for the earlier consumers."""
    return int(_proper_double_anchor_resultant(mod,P0))%mod.get_modulus()


def _proper_double_anchor_resultant(mod,P0):
    """One padded half-root test over a prime or a finite residue extension."""
    from functools import lru_cache
    from sympy import Poly
    K=mod.get_domain()
    t=mod.gens[0]
    pp=lambda a:Poly(sum(x*t**i for i,x in enumerate(a)),t,domain=K)
    assert mod.degree()==3 and mod.LC()==1 and 2<=len(P0)<=6 and pp(P0[:1]).is_zero
    zero,one,xi=pp([0]),pp([1]),pp([1,-1])

    def M(x,y):
        return (x*y).rem(mod)

    def E(cs):
        ans=zero
        for c in cs[::-1]:
            ans=M(ans,xi)+pp([c])
        return ans

    px=E(P0)
    den=M(xi,px)
    assert den.gcd(mod).degree()==0
    nu=pp([P0[1]]).invert(mod)
    F0=[0,-1,20,-120,300,-330,132]
    mu=M(-E(F0)-M(nu,px),den.invert(mod))
    num=[pp([x])for x in F0]
    for i,z in enumerate(P0):
        num[i]=num[i]+M(pp([z]),nu)
        num[i+1]=num[i+1]+M(pp([z]),mu)
    q=num[1:]
    for i in range(len(q)-1,0,-1):
        q[i-1]=q[i-1]+M(xi,q[i])
    assert num[0]+M(xi,q[0])==zero and q[:2]==[zero,zero]
    f=[M(pp([j]),q[j])for j in range(2,6)]
    g=[M(pp([2**i]),v)for i,v in enumerate(f)]
    mat=[[zero]*i+v[::-1]+[zero]*(2-i) for v in (f,g) for i in range(3)]

    @lru_cache(None)
    def det(mask):
        if not mask:
            return one
        row=6-mask.bit_count()
        kept=[j for j in range(6) if mask>>j&1]
        return sum(((-1)**i*M(mat[row][j],det(mask^(1<<j)))
                    for i,j in enumerate(kept)),zero).rem(mod)

    U=det(63)
    assert U.gcd(mod).degree()==0
    return mod.resultant(U)


def two_escape_proper_sole_local_distinct(length_two=False):
    """Shared genuine tail recovery; choose the calibrated or length-two consumer."""
    from itertools import permutations,combinations
    from math import prod
    p = None
    RR = None
    G2 = None

    def setup(pr, roots):
     nonlocal p,RR,G2
     p=pr
     RR=tuple(x for x in range(p) if (132*x**5-330*x**4+300*x**3-120*x*x+20*x-1)%p==0)
     assert 132%p and RR==roots and all(x not in (0,1) for x in RR)
     G2=add(mul([1,-1],deriv(D)),[-z for z in D])
    iv=lambda x:pow(x%p,-1,p)
    Dp=lambda x:660*x**4-1320*x**3+900*x*x-240*x+20
    Bdens=lambda x,a:x*x*(5*a*a-6*a*x+2*x*x)
    def mul(a,b):
     c=[0]*(len(a)+len(b)-1)
     for i,u in enumerate(a):
      for j,v in enumerate(b):c[i+j]=(c[i+j]+u*v)%p
     return c
    def add(a,b):return [((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0))%p for i in range(max(len(a),len(b)))]
    def deriv(a):return [a[i]*i%p for i in range(1,len(a))]
    def ev(a,x):return sum(v*pow(x,i,p)for i,v in enumerate(a))%p
    def poly(roots):
     c=[1]
     for x in roots:c=mul(c,[-x,1])
     return c
    def interp(xs,f):
     R=[0]*len(xs)
     for z in xs:
      G=poly([x for x in xs if x!=z])
      k=f(z)*iv(ev(G,z))%p
      R=add(R,[k*u for u in G])
     return R
    def div(a,r):
     z=a[1:]
     for i in range(len(z)-1,0,-1):z[i-1]=(z[i-1]+r*z[i])%p
     assert (a[0]+r*z[0])%p==0
     return z
    D=[-1,20,-120,300,-330,132]
    def pol(a,marks,params=False):
     J=poly([x for x in RR if x!=a])
     if len(marks)==1:
      A,B=1,marks[0]-1
     else:
      v,w=marks
      n=(v+w-a)*iv(v*w)%p
      H=132*a*ev(J,a)%p
      t=a*n-1
      A,B=t-H,H-t*(1-a)
     P1=deriv(deriv(mul([1,-3,3,-1],J)))
     P2=add(deriv(deriv(mul([1,-2,1],J))),[2*ev(J,1)*z for z in G2])
     P=add([A*z for z in P1],[B*z for z in P2])
     return (P,J,A,B) if params else P

    def val_at(xs, fun, x):
     return ev(interp(xs,fun),x)

    frames=set()

    def tail_checks():
     setup(1277,(340,561,639,717,938))
     prod_early=prod((g+1-2*a)%p for a,g in permutations(RR,2))%p
     assert prod_early
     out1,out2=[],[]
     for a,u,t,v,y in permutations(RR):
      P=pol(a,(y,))
      m2,m3=[sum(z*iv(i+1+j)for i,z in enumerate(P))%p for j in (2,3)]
      e=(y-a)*m3*iv(3*y*m2-m3)%p
      q=a*iv(1+(1-a*iv(u))*(1-a*iv(t)))%p
      assert e not in (0,1,q,*RR) and q not in (0,1,*RR)
      q0=lambda x:x*(6*x*x-15*a*x+10*a*a)%p
      def eq(L):
       H=val_at([u,t,v],lambda x:L(x)*q0(x)*iv((x-a)*(x-e)),y)
       chi=L(e)*(e-q)*iv((e-u)*(e-t))%p
       return ((y-a)*(y-q)*(y-e)*H-q0(y)*(L(y)*(y-q)-chi*(y-u)*(y-t)))%p
      co,ca=eq(lambda x:1),eq(lambda x:x-a)
      b=eq(lambda x:x)*iv(co)%p
      assert b not in RR
      out1.append((co,ca,*advanced(P,a,b,poly([q,e]),(0,y))))
     for a,u,t,v,w in permutations(RR):
      P,J,A,B=pol(a,(v,w),params=True)
      n=(v+w-a)*iv(v*w)%p
      q=a*iv(1+(1-a*iv(u))*(1-a*iv(t)))%p
      C=add([-a*A,(2-a)*A],[iv(1-a)*B*z for z in [a*a-a,2-3*a,1]])
      cq,c0=ev(C,q),C[0]
      denominator=((1-q*n)*cq-c0*ev(J,q)*iv(J[0]))%p
      r=-q*(q-a)*cq*iv(denominator)%p
      T=[r,-(a+n*r),1]
      Z=add(mul(T,C),[-r*c0*z*iv(J[0])for z in J])
      assert c0*cq%p and ev(Z,0)==ev(Z,q)==ev(Z,a)==0
      b=(-Z[3]*iv(Z[4])-a-q)%p
      za=ev(deriv(Z),a)
      out2.append((Z[4]%p,za,*advanced(P,a,b,T,(1,tuple(sorted((v,w)))))))
     products=lambda rows: tuple(prod(xs)%p for xs in zip(*rows))
     assert len(out1)==len(out2)==120
     a1,a2=products(out1),products(out2)
     assert (prod_early,a1,a2)==(614,(93,281,949,594,640),(594,339,1139,612,1117))
     print("proper distinct tail p1277:",prod_early, len(out1),a1,len(out2),a2)

    def advanced(P,a,b,T,role):
     Y=lambda x:Bdens(x,a)*ev(P,x)*iv((1-x)**2*Dp(x))%p
     C=interp(RR[:4],Y)
     assert ev(C,RR[4])==Y(RR[4])
     if length_two:
      assert b not in (0,1,*RR) and ev(T,b)
      frames.add((role[0],a,role[1],b,tuple(reflected(P)),tuple(C)))
     vals=lambda z:ev(T,z)*ev(C,z)%p
     return vals(b),vals(1),prod(vals(g) for g in RR)%p

    from sympy import Poly, symbols

    def reflected(P):
     out=[0]
     for x in P[::-1]:
      out=add(mul(out,[1,-1]),[x])
     while len(out)>1 and not out[-1]:
      out.pop()
     return out

    def head_checks():
     setup(1277,(340,561,639,717,938))
     t=symbols("t")
     pp=lambda a:Poly(sum(x*t**i for i,x in enumerate(a)),t,modulus=p)
     out=[]
     for k in (1,2):
      vals=[]
      for a in RR:
       for marks in combinations([x for x in RR if x!=a],k):
        P=pol(a,marks)
        P0=reflected(P)
        assert not P0[0] and P0[1]%p
        value=lambda x:Bdens(x,a)*ev(P,x)*iv((1-x)**2*Dp(x))%p
        B3=interp(RR[:4],value)
        assert ev(B3,RR[4])==value(RR[4]) and B3[-1]
        vals.append(_proper_double_anchor_norm(pp(B3).monic(),P0))
      out.extend((len(vals),prod(vals)%p))
     assert out==[20,694,30,525]
     print("proper distinct double-anchor p1277:",*out)


    tail_checks()
    if length_two:
        from erk12_tail_marker_pencils import check_sole_local_marker
        check_sole_local_marker(frames)
    else:
        head_checks()


if '--two-escape-proper-sole-local-distinct' in _host_args:
    two_escape_proper_sole_local_distinct()

if '--two-escape-proper-sole-local-length-two' in _host_args:
    two_escape_proper_sole_local_repeat()
    two_escape_proper_sole_local_distinct(length_two=True)

def two_escape_proper_two_local_early():
    """Five marked critical-onset norms and the shared mod-five occupancy."""
    from math import prod
    from sympy import (
        Matrix, Poly, Rational, cancel, diff, expand, gcd, integrate,
        resultant, symbols,
    )

    x, r = symbols("X r")
    G = -24*x**5+(30*r+45)*x**4-(60*r+20)*x**3+30*r*x**2
    H = integrate(G, x)
    k = r**3*(6*r*r-15*r+10)
    L = 18*r**3-39*r*r+25*r-3
    half = Rational(1, 2)
    alpha = r*(r-1)*(6*r-5)/(6*r*r-15*r+10)
    beta = -r*(4*r-5)/(6*r*r-15*r+10)
    A = -12*r*r+18*r-4
    B = 18*r**3-21*r*r-4*r+5
    C = -18*r**3+33*r*r-15*r
    theta = H-(alpha+beta*x)*G
    assert cancel(theta-10*x*x*(x-1)*(x-r)*(A*x*x+B*x+C)/(6*r*r-15*r+10)) == 0
    assert expand((A*x*x+B*x+C).subs(x, half)+L/2) == 0
    assert diff(G,x).expand() == (-60*x*(2*x-1)*(x-1)*(x-r)).expand()
    det = Matrix([[G.subs(x,t),(x*G).subs(x,t),H.subs(x,t)]
                  for t in (1,r,half)]).det()
    assert expand(det+5*r**3*(r-1)*(2*r-1)*L/16) == 0
    assert gcd(resultant(cancel(G/x**2),cancel(H/x**3),x),L) == 1

    p = 181
    pp = lambda f: Poly(f,r,modulus=p)
    D5 = lambda x: 132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
    D5p = lambda x: 660*x**4-1320*x**3+900*x*x-240*x+20
    proper = [v for v in range(p) if D5(v)%p == 0]
    assert 132%p and proper == [52,81,91,101,130]
    assert all(v not in (0,1) and D5p(v)%p for v in proper)
    D = pp(L)
    assert D.degree() == 3
    D = D.monic()
    assert pp(A).gcd(D).degree() == pp(2*C).gcd(D).degree() == 0
    star = (pp(2*C)*pp(A).invert(D)).rem(D)
    starinv = star.invert(D)

    def F0(t):
        f = pp(0)
        for c in (132,-330,300,-120,20,-1,0):
            f = (f*t+c).rem(D)
        return f

    critical = []
    for d in proper:
        z = (d*starinv).rem(D)
        rz = (pp(r)*z).rem(D)
        Hpair = ((z-d)*F0(rz)-pp(k)*(rz-d)*F0(z)).rem(D)
        critical.append(int(D.resultant(Hpair))%p)
    assert critical == [3,173,114,4,78] and prod(critical)%p == 145
    print("Proper two-local critical onset p181:",len(critical),prod(critical)%p)

    Y = symbols("Y")
    assert Poly(D5(Y)-2*(Y-3)**5,Y,modulus=5).is_zero
    assert [(27-12*(y+z)+6*y*z)%5 for y,z in ((1,1),(1,3),(3,3))] == [4,2,4]



def _proper_lobatto_pool_ops():
    """One split-place interpolation and moment decoder for the proper hosts."""
    from sympy import Poly, symbols

    X=symbols("X")
    p=1277
    poly=lambda f:Poly(f,X,modulus=p)
    inv=lambda x:pow(int(x)%p,-1,p)
    D5=poly(D(X))
    D5p=D5.diff()
    roots=tuple(x for x in range(p) if D5.eval(x)%p==0)
    assert D5.degree()==5 and roots==(340,561,639,717,938)
    assert all(x not in (0,1) and D5p.eval(x)%p for x in roots)

    def interp(ns,fn):
        return sum((poly(prod(X-z for z in ns if z!=y))
                    * (int(fn(y))*inv(prod(y-z for z in ns if z!=y))%p)
                    for y in ns),poly(0))

    L=lambda y,a:y*(y-a)**2*inv(4)%p
    Q0=lambda y,a:y*(6*y*y-15*a*y+10*a*a)*inv(120)%p
    M=lambda y,a:y*Q0(y,a)%p
    M1=lambda y,a:y**3*(2*y*y-6*a*y+5*a*a)*inv(240)%p
    Phi=lambda y,a:4*Q0(y,a)*inv(y-a)%p
    beta=lambda y:inv(42*y*(1-y)**2*D5p.eval(y)**2)

    def q_of(a,u,t):
        q=a*inv(1+(1-a*inv(u))*(1-a*inv(t)))%p
        assert q not in (0,1,*roots)
        return q

    def moment(ys,R,a):
        DQ=poly(prod(X-y for y in ys)).diff()
        return sum(int(R.eval(x))*M1(x,a)*inv(M(x,a)*DQ.eval(x)) for x in ys)%p

    def result(A,B,da,db):
        assert A.degree()==da and B.degree()==db
        return int(A.resultant(B))%p

    return X,p,poly,inv,D5,D5p,roots,interp,L,Q0,M,M1,Phi,beta,q_of,moment,result


def two_escape_proper_two_local_final_host(marker=None):
    """True proper two-local final-host tail and proper mixed anchor checks."""
    (X,p,poly,inv,D,Dp,roots,interp,L,Q0,M,M1,Phi,beta,q_of,moment,result
     )=_proper_lobatto_pool_ops()

    def calibration(a,u,t):
        q=q_of(a,u,t)
        k=(t-a)*inv(4*(t-q))%p
        return q,k,(1-a*inv(2*t))%p

    def unmarked(a,u,t,c,d):
        q,k,W=calibration(a,u,t)
        R1=poly(k*(X-q))
        R3=interp([u,t,c,d],lambda x:4*R1.eval(x)*Q0(x,a)*inv(x-a))
        T=poly((X-c)*(X-d))
        E=(poly(2*X-c-d)*R1+T*W)*R3-T*poly(X-a)*R1**2
        return q,R3,E

    def B_of(R,ys,a):
        return interp(ys,lambda y:R.eval(y)*M1(y,a)*inv(M(y,a)))

    res0,res1,eproper,z0,z1,dir0,dir1,dir2=[],[],[],[],[],[],[],[]
    for a,u,t,c,d in permutations(roots):
        q,R3,E=unmarked(a,u,t,c,d)
        B=B_of(R3,roots,a)
        res0.append(result(E,B,5,4))
        z0.append(int(B.eval(1))%p)
        dir0.append(result(R3,B,3,4))

    for a,u,t,v,g in permutations(roots):
        q,_,_=calibration(a,u,t)
        _,R3,E=unmarked(a,u,t,v,q)
        H2=R3.exquo(poly(X-q))
        B=B_of(H2,[a,u,t,v],a)
        res1.append(result(E,B,5,3))
        eproper.append(int(E.eval(g))%p)
        z1.append(int(B.eval(1))%p)
        dir1.append(result(H2,B,2,3))
        dir2.append(sum(int(H2.eval(y))*M1(y,a)*inv(M(y,a)*Dp.eval(y))
                        for y in roots)%p)

    tail=tuple(prod(z)%p for z in (res0,res1,eproper,z0,z1,dir0,dir1,dir2))
    assert all(len(z)==120 for z in (res0,res1,eproper,z0,z1,dir0,dir1,dir2))
    assert tail==(78,190,952,413,719,4,170,275)
    print("proper final-host tail p1277:",*tail)

    # Proper mixed nonzero cross. Normalize the late h-pool scale to one;
    # reconstruct the P0 anchor and the paid grade-six cubic.
    jp,zero_clock,anchor,halves=[],[],[],[]
    for a,u,t,v,s in permutations(roots):
        q,k,_=calibration(a,u,t)
        H2=interp([u,t,v],lambda y:4*k*Q0(y,a)*inv(y-a))
        others=[a,u,t,v]
        w={y:-int(H2.eval(y))*inv(Dp.eval(y)*M(y,a))%p for y in others}
        w[s]=-sum(M1(y,a)*w[y] for y in others)*inv(M1(s,a))%p
        P=interp([1,*roots],lambda y:0 if y==1 else w[y]*inv(beta(y)))
        jp.append(sum(int(c)*(1-pow(s,j[0]+1,p))*inv(j[0]+1)
                      for j,c in P.terms())%p)
        P0=P.compose(poly(1-X))
        assert P0.eval(0)==0
        ps=int(P0.nth(1))%p
        anchor.append(ps)
        J=lambda y:w[y]*((y-s)*M(y,a)-M1(y,a))*int(Dp.eval(y))%p
        B3=interp(roots[:4],J)
        assert B3.eval(roots[4])%p==J(roots[4]) and B3.degree()==3
        zero_clock.append(int(B3.eval(1))%p)

        if marker is not None:
            marker("final", B3, P0, a, s)

        halves.append(_proper_double_anchor_norm(B3.monic(),[P0.nth(j) for j in range(6)]))

    mixed=tuple(prod(z)%p for z in (jp,zero_clock,anchor,halves))
    assert all(len(z)==120 for z in (jp,zero_clock,anchor,halves))
    assert mixed==(603,591,730,225)
    print("proper final-host mixed p1277:",*mixed)



if '--two-escape-proper-two-local' in _host_args:
    two_escape_proper_two_local_early()
    two_escape_proper_two_local_final_host()


def _proper_late_two_living(ops,a,l,v,y,z,q):
    X,p,poly,inv,D,Dp,roots,interp,L,Q0,M,M1,Phi,beta,q_of,moment,result=ops
    H0=interp([l,v],lambda x:Phi(x,a))
    J=poly((X-l)*(X-v))
    H=H0-J*(moment(roots,H0,a)*inv(moment(roots,J,a))%p)
    A=lambda x:(x-q)*(Phi(x,a)-H.eval(x))%p
    B=lambda x:(x-l)*Phi(x,a)%p
    return (A(y)*B(z)-A(z)*B(y))%p


def _proper_late_mixed(ops,a,l,c,d,y,q):
    X,p,poly,inv,D,Dp,roots,interp,L,Q0,M,M1,Phi,beta,q_of,moment,result=ops
    K=poly((X-l)*(X-c)*(X-d))
    J=interp([l,c,d],lambda x:Phi(x,a)*(x-q))
    ze=lambda x:(K*J.eval(x)-J*K.eval(x)).exquo(poly(X-x))
    L=sum((ze(x)*(M1(x,a)*inv(M(x,a)*Dp.eval(x))%p)
           for x in roots),poly(0))
    C=ze(y)*poly(X-l)-K*(Phi(y,a)*(l-q))
    return result(L,C,2,3)


def two_escape_proper_two_local_late_zero():
    """Physical 17 or 18 is the living numerical zero."""
    ops=_proper_lobatto_pool_ops()
    X,p,poly,inv,D,Dp,roots,interp,L,Q0,M,M1,Phi,beta,q_of,moment,result=ops

    z0,z1,z2=[],[],[]
    for a,l,c,d,w in permutations(roots):
        q=q_of(a,1,l)
        R=poly(X-q)
        F0=interp([l,c,d,w],lambda y:Phi(y,a)*R.eval(y))
        G0=interp(roots,lambda y:F0.eval(y)*M1(y,a)*inv(M(y,a)))
        z0.append(result(F0,G0,3,4))
        H2=interp([l,c,d],lambda y:Phi(y,a))
        G1=interp([a,l,c,d],lambda y:H2.eval(y)*M1(y,a)*inv(M(y,a)))
        z1.append(result(H2,G1,2,3))
        z2.append(moment(roots,H2,a)*inv(132)%p)
    zero=tuple(prod(z)%p for z in (z0,z1,z2))
    assert all(len(z)==120 for z in (z0,z1,z2)) and zero==(854,865,253)
    print("proper late numerical-zero zero cross p1277:",*zero)

    two,one,both=[],[],[]
    for a,l,v,y,z in permutations(roots):
        q=q_of(a,1,l)
        two.append(_proper_late_two_living(ops,a,l,v,y,z,q))

        # Now z is the missing early proper node and the two marks are mixed.
        ys=[a,l,v,y]
        K=poly(moment(ys,poly(1),a)*X-moment(ys,poly(X),a))
        r0=Phi(l,a)*K.eval(v)
        r1=Phi(v,a)*K.eval(l)
        e=(r0*v-r1*l)*inv(r0-r1)%p
        c0=K.eval(l)*(l-e)%p
        one.append(((e-l)*Phi(l,a)*K.eval(y)*(y-e)*(y-q)
            -c0*Phi(y,a)*((e-l)*(y-q)-(e-q)*(y-l)))%p)

    for a,l,c,d,y in permutations(roots):
        q=q_of(a,1,l)
        both.append(_proper_late_mixed(ops,a,l,c,d,y,q))
    nonzero=tuple(prod(z)%p for z in (two,one,both))
    assert all(len(z)==120 for z in (two,one,both)) and nonzero==(484,1242,19)
    print("proper late numerical-zero distinct cross p1277:",*nonzero)


def two_escape_proper_two_local_distinct_zero():
    """Distinct checkpoints with living numerical zero at 13 or 14."""
    (X,p,poly,inv,D,Dp,roots,interp,L,Q0,M,M1,Phi,beta,q_of,moment,result
     )=_proper_lobatto_pool_ops()

    def cardinal_den(xs,x):
        return prod(x-z for z in xs if z!=x)

    def card(xs,x,y):
        return prod(y-z for z in xs if z!=x)*inv(cardinal_den(xs,x))%p

    def hull_away(xs):
        return poly(prod(x-X for x in xs))

    counts = {name:[] for name in ("L/2R","L/LR","R/2L","R/LR","R/2R")}
    for a,u,t in permutations(roots,3):
        y,z = [x for x in roots if x not in (a,u,t)]
        q = q_of(a,u,t)
        R = lambda x:x-q
        Q = poly((X-u)*(X-t))
        B = lambda x:(x-1)*R(x)
        phi = lambda x:Phi(x,a)
        wt = lambda xs,x:M1(x,a)*inv(M(x,a)*cardinal_den(xs,x))%p

        def moment_poly(xs,fun):
            return sum((wt(xs,x)*fun(x) for x in xs),poly(0))

        def interp_mul(xs,fun,yy):
            return sum((fun(x)*card(xs,x,yy)*hull_away([z for z in xs if z!=x])
                        for x in xs),poly(0))

        def marked(poly_at_y,knots,y,factor_y=1):
            return (poly((y-1)*(y-X)*factor_y)*Q*poly_at_y
                    -phi(y)*(poly((y-1)*R(y))*Q
                             -poly((X-1)*R(X)*Q.eval(y)))*hull_away(knots))

        affine=interp([u,t],lambda v:phi(v)*inv(v-1)%p)
        for f,w in ((y,z),(z,y)):
            counts["L/2R"].append(moment([a,u,t,f],affine,a))

            knots=[u,t,f]
            K=lambda x:interp_mul(knots,lambda v:phi(v)*R(v),x)
            num=moment_poly(roots,K)
            mark=marked(K(w),knots,w).exquo(poly(X-w))
            counts["L/LR"].append(result(num,mark,2,4))

        J=interp([u,t],phi)
        rho=-moment(roots,J,a)*inv(moment(roots,Q,a))%p
        K=J+rho*Q
        counts["R/2L"].append(
            (y-1)*R(y)*(phi(y)-K.eval(y))*phi(z)*Q.eval(z)
            -(z-1)*R(z)*(phi(z)-K.eval(z))*phi(y)*Q.eval(y))
        for v in (y,z):
            J_h=lambda x:interp_mul([u,t],phi,x)
            A=moment_poly([a,u,t,v],J_h)
            assert A.degree()==1
            e=-A.nth(0)*inv(A.nth(1))%p
            counts["R/LR"].append(int(marked(J_h(v),[u,t],v,R(v)).eval(e))%p)
        counts["R/2R"].append(phi(u)*B(t)-phi(t)*B(u))

    observed=tuple((len(vals),prod(vals)%p) for vals in counts.values())
    assert observed==((120,809),(120,265),(60,209),(120,814),(60,84))
    print("Proper two-local distinct zero checkpoint p1277:",observed)


def two_escape_proper_two_local_repeated_zero():
    """Living numerical zero 14 and its repeated raw 13."""
    (X,p,poly,inv,D,Dp,roots,interp,L,Q0,M,M1,Phi,beta,q_of,moment,result
     )=_proper_lobatto_pool_ops()

    s = 1
    J = lambda y,a: ((y-s)*L(y,a)-M(y,a)) % p
    J2 = lambda y,a: ((y-s)*M(y,a)-2*M1(y,a)) % p
    F = Phi
    psi = lambda y,a: (F(y,a)*inv((y-s)**2)-(y-a)*inv(y-s)) % p

    out = [[], [], [], [], []]
    for a,u,t,x,y in permutations(roots):
        q = q_of(a,u,t)
        assert (2*t-a) % p and (a-t) % p and (4*x-2*a) % p
        # The actual slopes R1/(Y-q) and D2/Q are units after normalizing.
        assert (t-a)*inv(4*(t-q)) % p
        Q = poly((X-u)*(X-t))
        B = poly((X-s)*(X-q))
        H0 = lambda z: F(z,a)*(z-q)*inv(z-s) % p
        H1 = lambda z: Q.eval(z)*((z-a)-F(z,a)*inv(z-s))*inv(z-s) % p

        z0 = interp([u,t,x], H0)
        z1 = interp([u,t,x], H1)
        Hx = lambda eta: z0+eta*z1
        delta = 2*a*(a-q)*inv(Q.eval(a)) % p
        eta0 = delta*(x-s)*inv(4*x-2*a) % p
        eta = (H0(y)-z0.eval(y))*inv(z1.eval(y)-H1(y)) % p

        def ratio(z, eta, H, y_unmarked=False):
            if z == a:
                return -(a-s)*H.eval(a)*inv(M(a,a)) % p
            if y_unmarked and z == y:
                return (y-s)*(H.eval(y)-(y-a)*(y-q))*inv(J(y,a)) % p
            return 4*(eta*Q.eval(z)*inv(z-s)-(z-q))*inv(z*(z-a)) % p

        # Both living: either both marked, or only x=Y12 is marked.
        for i, ee in enumerate((eta,eta0)):
            H = Hx(ee)
            out[i].append(sum(ratio(z,ee,H,i==1)*J2(z,a)
                              *inv((z-s)*D.diff().eval(z))
                              for z in roots) % p)

        # Both raw, necessarily marked: proportional quadratics at u,t.
        out[2].append((psi(u,a)-psi(t,a)) % p)

        # Both marked and mixed: x is the living mark, in either tap order.
        A = (psi(t,a)-psi(x,a))*B.eval(t)*(x-u)*inv(t-u) % p
        C = (psi(u,a)-psi(x,a))*B.eval(u)*(x-t)*inv(u-t) % p
        e = (A*u+C*t)*inv(A+C) % p
        eta_e = B.eval(e)*inv(Q.eval(e)) % p
        H = Hx(eta_e)
        proper = [a,u,t,x]
        W = poly(prod(X-z for z in proper))
        out[3].append(sum(ratio(z,eta_e,H)*J2(z,a)
                          *inv((z-s)*(z-e)*W.diff().eval(z))
                          for z in proper) % p)

        # Only x is marked and mixed: raw e is a common root of these
        # two polynomials, with no reduction or finiteness assumed on e.
        H = Hx(eta0)
        G = interp(proper, lambda z: ratio(z,eta0,H)*J2(z,a)*inv(z-s))
        E = H-poly((X-a)*(X-q))
        out[4].append(result(E,G,2,3))

    prods = tuple(prod(v) % p for v in out)
    assert all(len(v) == 120 for v in out)
    assert prods == (1062,224,331,995,704)
    print("proper two-local repeated numerical zero 13/14 p1277:", *prods)


if '--two-escape-proper-two-local-raw-zero' in _host_args:
    two_escape_proper_two_local_late_zero()
    two_escape_proper_two_local_distinct_zero()
    two_escape_proper_two_local_repeated_zero()


def two_escape_proper_two_local_living_repeated(ops, marker=None):
    """Genuine repeated checkpoint at a proper second host."""
    from sympy import Poly, symbols
    from sympy.polys.agca.extensions import FiniteExtension

    X,p,poly,inv,D,Dp,roots,interp0,L,Q0,M,M1,F,Beta,q_of,moment,result=ops
    E=symbols("E")
    J2=lambda z,a,s:((z-s)*M(z,a)-2*M1(z,a))%p
    dprod=lambda xs,z:prod(z-y for y in xs if y!=z)
    for i in range(11):
        assert (inv(42)+sum(Beta(z)*pow(z,i,p) for z in roots))%p==inv(i+2)

    class ResidueField(FiniteExtension):
        # Exact divisions in the residue field, not its polynomial ring.
        def exquo(self,a,b):
            return a/b
        quo=exquo

    def interp(domain,knots,values):
        return sum((Poly(prod(X-y for y in knots if y!=z),X,domain=domain)
                    .mul_ground((v*domain.convert(inv(dprod(knots,z)))).as_expr())
                    for z,v in zip(knots,values)),Poly(0,X,domain=domain))

    def half_root(B3,P0):
        assert B3.eval(1)!=0 and P0.degree()<=5
        return _proper_double_anchor_resultant(B3.monic(),[P0.nth(i) for i in range(6)])

    base=ResidueField(Poly(E,E,modulus=p))  # convenient common linear residue field
    tests=[[] for _ in range(8)]
    extension_count={1:0,2:0}
    for a,u,t,s,x in permutations(roots):
        q=q_of(a,u,t)
        assert (2*t-a)%p
        assert (t-a)*inv(4*(t-q))%p and (4*x-2*a)%p
        Q=lambda z:(z-u)*(z-t)%p
        B=lambda z:(z-s)*(z-q)%p
        psi=lambda z:(F(z,a)*inv(z-s)-(z-a))%p
        tests[0].append((-x*x*(6*x*x-15*a*x+10*a*a)*inv(6*a*a)
                         +20*(x-s)*L(x,a)*inv(a*a))%p)
        tests[1].append(J2(x,a,s))
        knots=[u,t,x]

        def atom(domain,ks,gv,z):
            cv=domain.convert
            if z in (a,s):
                fit=sum((v*cv(psi(y)*prod(z-j for j in ks if j!=y)
                              *inv(dprod(ks,y))%p) for y,v in zip(ks,gv)),domain.zero)
                return -fit*cv(inv(M(z,a)))
            return -4*gv[ks.index(z)]*cv(inv(z*(z-a)*(z-s)))

        # Both distinct taps raw: the affine interpolation psi on u,t survives
        # cancellation at every proper probe node.
        raw_proper=[a,u,t,s]
        tests[2].append(int(sum((atom(base,[u,t],[base.one]*2,z)
                                 *base.convert(J2(z,a,s)*inv(dprod(raw_proper,z))%p)
                                 for z in raw_proper),base.zero).as_expr())%p)

        dual=[int(sum((atom(base,knots,[base.convert(int(i==j)) for j in range(3)],z)
                                  *base.convert(J2(z,a,s)*inv(dprod(roots,z))%p)
                                  for z in roots),base.zero).as_expr())%p for i in range(3)]

        def shapes(domain,gv):
            cv=domain.convert
            vz={z:atom(domain,knots,gv,z) for z in roots}
            knots0=[0]+[1-z for z in roots]
            P0=interp(domain,knots0,[domain.zero]+[
                vz[z]*cv(inv(dprod(roots,z)*Beta(z))) for z in roots])
            B3=interp(domain,roots,[-vz[z]*cv(J2(z,a,s)) for z in roots])
            return B3,P0

        # Both marks: the affine line kernel fixes the model up to scale.
        c0=sum(dual)%p
        c1=sum(j*v for j,v in zip(knots,dual))%p
        gv=[base.convert((c0*z-c1)%p) for z in knots]
        assert all(gv)
        B3,P0=shapes(base,gv)
        if marker is not None:
            marker("repeat", B3, P0, a, s)
        tests[3].append(int(B3.eval(1))%p)
        tests[4].append(int(P0.nth(1))%p)
        tests[5].append(int(half_root(B3,P0))%p)

        # Only x is necessarily marked: V12=0 fixes eta; the cleared moment
        # gives a unit-leading quadratic in the unknown raw clock E.
        eta=2*a*(a-q)*(x-s)*inv(Q(a)*(4*x-2*a))%p
        T=lambda z:(B(z)-eta*Q(z))%p
        raw_poly=Poly(sum(c*T(z)*prod(v-E for v in knots if v!=z)
                           for z,c in zip(knots,dual)),E,modulus=p)
        assert raw_poly.degree()==2 and raw_poly.discriminant()%p
        assert raw_poly.gcd(Poly(prod(E-z for z in knots),E,modulus=p)).degree()==0
        tests[6].append(int(raw_poly.LC())%p)
        for factor,multiplicity in raw_poly.factor_list()[1]:
            assert multiplicity==1 and factor.degree() in (1,2)
            extension_count[factor.degree()]+=1
            K=ResidueField(factor.monic())
            e=K.generator
            gv=[K.convert(T(z))*prod((K.convert(v)-e for v in knots if v!=z),
                                      start=K.one) for z in knots]
            B3,P0=shapes(K,gv)
            if marker is not None:
                marker("one-mark", B3, P0, a, s, factor)
            norm=half_root(B3,P0)
            tests[7].append(int(factor.monic().resultant(Poly(norm,E,modulus=p)))%p)

    counts=tuple(len(group) for group in tests)
    outs=tuple(prod(group)%p for group in tests)
    assert counts==(120,120,120,120,120,120,120,162) and extension_count=={1:84,2:78}
    assert outs==(490,999,1048,1193,591,1028,1216,660)
    print("Proper two-local living origin repeated 13/14 p1277:", counts, outs,
          extension_count)


def two_escape_proper_two_local_living_distinct(ops):
    """Distinct checkpoint with proper or nonordinary second host."""
    X,p,P,inv,D,Dp,roots,interp,L,Q0,M,M1,Phi,Beta,q_of,moment,result=ops
    hull=lambda zz:P(prod(X-z for z in zz))
    invprod=lambda zz,v:inv(prod(v-z for z in zz if z!=v))
    O=[[],[],[],[]]
    for a,u,t,l,x in permutations(roots):
        s=l
        O[0].append(((2-a)*s-a+(x-1)*inv(1-a)*(s*s+(2-3*a)*s+a*a-a))%p)
        K=a,u,t,x
        affine=lambda z:(Phi(u,a)*inv(u-s)*(z-t)-Phi(t,a)*inv(t-s)*(z-u))*inv(u-t)%p
        O[1].append(moment(K,interp((u,t),affine),a))
        O[2].append((x+1-2*a)%p)
        # Raw host q, other checkpoint l; one marked living x.
        q=q_of(a,u,t)
        Q=lambda z:(z-u)*(z-t)
        R=lambda z:z-q
        AA=(u,t,l)
        K3=hull(AA)
        # polynomial with variable raw e. Interpolation times C_e=prod(z-e)
        K=lambda y:sum((P(prod(z-X for z in AA if z!=v))*(Phi(v,a)*R(v)
                        *prod(y-z for z in AA if z!=v)*invprod(AA,v)%p) for v in AA),P(0))
        num=sum((K(y)*(M1(y,a)*inv(M(y,a))*invprod(roots,y)%p) for y in roots),P(0))
        E=P((x-q)*Q(X)*(x-X))*K(x)-Phi(x,a)*P((x-q)*Q(X)*R(x)-(X-q)*R(X)*Q(x))*(-K3)
        E=E.exquo(P(X-x))
        O[3].append(result(num,E,2,4))
    out=tuple(prod(v)%p for v in O)
    assert all(len(v)==120 for v in O) and out==(1160,916,166,691)
    print('Proper two-local distinct living-origin checkpoint p1277:', *out)


def two_escape_proper_two_local_living_late(ops):
    """Reuse the two marked-living decoders at a proper tail host."""
    X,p,poly,inv,D,Dp,roots,interp,L,Q0,M,M1,Phi,Beta,q_of,moment,result=ops
    two=[_proper_late_two_living(ops,a,l,v,s,y,q_of(a,l,s))
         for a,l,v,s,y in permutations(roots)]
    both=[_proper_late_mixed(ops,a,l,c,d,s,q_of(a,l,s))
          for a,l,c,d,s in permutations(roots)]
    products=tuple(prod(w)%p for w in (two,both))
    assert len(two)==len(both)==120 and products==(691,712)
    print("Proper two-local living origin late host p1277:", *products)


if '--two-escape-proper-two-local-living-origin' in _host_args:
    _living_ops=_proper_lobatto_pool_ops()
    two_escape_proper_two_local_living_repeated(_living_ops)
    two_escape_proper_two_local_living_distinct(_living_ops)
    two_escape_proper_two_local_living_late(_living_ops)


if '--two-escape-proper-two-head-marker' in _host_args:
    from erk12_two_head_marker import MarkerAudit

    _marker=MarkerAudit()
    two_escape_proper_two_local_final_host(_marker)
    two_escape_proper_two_local_living_repeated(_proper_lobatto_pool_ops(), _marker)
    _marker.finish()


def two_escape_five_critical():
    """Extra first-five checks for the exact-five two-escape proper pole."""
    from sympy import Rational, cancel, expand, factor, rem, resultant

    a,r,u,w=symbols('a r u w')
    L=18*r**3-39*r**2+25*r-3
    assert Poly(L,r,modulus=13).is_irreducible
    assert L.subs(r,Rational(7,30))==Rational(352,375)
    t=(1,r,Rational(1,2))
    assert factor(det([[F(r,y),y*F(r,y),H(r,y)] for y in t])
                  +5*r**3*(r-1)*(2*r-1)*L/16)==0
    R=108*r**4-324*r**3+279*r**2-18*r-5
    assert factor(resultant(F(r,x)/x**2,H(r,x)/x**3,x)+200*r*R)==0
    assert rem(R,L,r)==-66*r**2+125*r-20

    def F0(t): return t*D(t)
    def k(r): return r**3*(6*r*r-15*r+10)
    assert factor(F(Rational(7,30),x)+x*x*(2*x-1)**2*(6*x-7))==0
    r0=7*pow(30,-1,p)%p
    assert prod(3*d-7*c for c,d in permutations(rt,2))%p==38
    assert prod((F0(2*r0*c)*(2*c-d)-k(r0)*F0(2*c)*(2*r0*c-d))%p
                for c,d in permutations(rt,2))%p==97

    def N(t): return t*(24*t*t-45*t*a+20*a*a)
    def den(t): return 30*a*(t-a)**2
    def C(u,w):
        return (20*a**4-45*(u+w)*a**3+(24*u*u+94*u*w+24*w*w)*a*a
                -48*u*w*(u+w)*a+24*u*u*w*w)
    assert expand(N(u)*den(w)-N(w)*den(u)-30*a*(u-w)*C(u,w))==0
    assert C(u,w).subs(a,0)==24*u*u*w*w
    assert factor(C(u,w).subs(a,u)+u**3*(u-w))==0
    gamma=30*r-7
    M=Poly(cancel(((2*r-1)*k(r)*gamma*F0(a)-gamma*F0(r*a)
                    +32*(1-r)*k(r)*F0(a/2))/(a*r*(r-1)*(2*r-1))),r,a,domain='ZZ')
    assert M.degree_list()==(4,5)
    def A(f): return Poly(f,a,modulus=p)
    res=[]
    for i,u in enumerate(rt):
        for w in rt[i+1:]:
            C0=A(C(u,w)); D0=A(den(u))
            assert C0.degree()==4 and C0.gcd(D0).degree()==0
            rr=(A(N(u))*D0.invert(C0)).rem(C0)
            U=A(0)
            for j in range(4,-1,-1):
                col=A(sum(c*a**ell for (i_r,ell),c in M.terms() if i_r==j))
                U=(U*rr+col).rem(C0)
            res.append(int(C0.resultant(U))%p)
    assert res==[5,160,177,3,37,154,116,39,121,57] and prod(res)%p==168
    print('PASS: exact-five proper two-escape critical prefix (38, 97, 168)')


if '--two-escape-five-critical' in __import__('sys').argv[1:]:
    two_escape_five_critical()


def two_escape_five_first_living_zero(living_origin=False,raw_before_zero=False):
    """One actual grade-five probe, with its early guards at the same place."""
    import sympy as S
    from itertools import product

    X,A,r,y,s,v,T,U,Z=S.symbols("X A r y s v T U Z")
    D5=D(X)
    F0=X*D5
    assert S.Poly(D5-2*(X-3)**5,X,modulus=5).is_zero
    assert all((2*w-3)%5 for w in (1,3))
    assert all((3*3**2-4*3*(w+q)+6*w*q)%5 for w,q in [(3,3),(1,3),(3,1)])

    p=1277
    assert S.isprime(p)
    F=S.Poly(F0,X,modulus=p)
    roots=[i for i in range(p) if F.eval(i)==0 and i!=0]
    assert roots==[340,561,639,717,938]
    assert all(F.diff().eval(i) for i in roots)

    # Distinct fourth: g(1)=0 in units of the physical proper nonhead t.
    Bn=20*v*v-45*v+24
    Bd=30*(v-1)**2
    Yn=v*Bn*(150*v**4-530*v**3+705*v*v-420*v+96)
    Yd=2850*v**6-16800*v**5+40775*v**4-52350*v**3+37620*v*v-14400*v+2304
    B=Bn/Bd
    L=B*(6*B**2-15*v*B+10*v**2)/v**3
    Cden=L*(1-v)+(1-B)
    Cnum=v*L*(1-v)+B*(1-B)
    assert S.cancel(Cden+(10*v*v-15*v+6)*Yd/(4500*v**3*(v-1)**5))==0
    assert S.cancel(Cnum*Yd-Cden*Yn)==0
    g=X**2*(-24*X**3*Bd+(30*Bn+45*v*Bd)*X**2
                 -(60*v*Bn+20*v*v*Bd)*X+30*v*v*Bn)
    q=X*(X-v)*(Bd*X-Bn)*(X-1)*(Yd*X-Yn)
    assert S.expand(g.subs(X,1))==0
    JG=lambda P: S.integrate(P,X)
    jg=JG(g); jq=JG(q)
    Probe=S.Poly(2*(jg.subs(X,Z)*q.subs(X,U)-g.subs(X,U)*jq.subs(X,Z)),v,U,Z,domain="ZZ")
    Jq=S.Poly(420*jq,v,X,domain="ZZ")
    assert Probe.degree(v)==14 and Jq.degree(v)==10

    # Actual affine marker, original first-clock normalization.
    G=lambda w:w*w*(-24*w**3+(30*r+45)*w*w-(60*r+20)*w+30*r)
    k=r**3*(6*r*r-15*r+10)
    FF=lambda w:F0.subs(X,w)
    raw=(r-y)*k*G(y)*FF(A)+(y-1)*G(y)*FF(A*r)+(1-r)*k*FF(A*y)
    mark=S.Poly(raw,r,y,A,domain="ZZ").exquo(S.Poly(A*r*(r-1)*y*(y-1)*(y-r),r,y,A,domain="ZZ"))
    assert mark.degree_list()==(4,3,5)
    closed=S.Poly(sum(co*(T*v)**j*Bn**i*(v*Bd)**(4-i)*Yn**h*(v*Yd)**(3-h)
                      for (i,h,j),co in mark.terms()),v,T,domain="ZZ")
    known=180*v**4*(v-1)*(10*v*v-15*v+6)*(15*v*v-30*v+16)*Bn
    closed=closed.exquo(S.Poly(known,v,T,domain="ZZ"))

    def specialize(P,values):
        c={}
        for (i,*powers),q in P.terms():
            n=int(q)%p
            for value,j in zip(values,powers):
                n=n*pow(value,j,p)%p
            c[i]=(c.get(i,0)+n)%p
        return S.Poly.from_dict({(i,):q for i,q in c.items()},[P.gen],modulus=p)

    def P(term,w=A):return S.Poly(term,w,modulus=p)

    E=18*r**3*(s-1)**2+r*r*(-12*s**3-15*s*s+65*s-37) \
      +r*(24*s**3-25*s*s-21*s+20)-12*s**3+23*s*s-10*s
    K=6*r*r-15*r+10
    assert S.cancel((r-s)**2+r*K*(1-s)**2+(G(s)/s**2)*(r-1)**2-2*E)==0
    r_for_zero_G=s*(24*s*s-45*s+20)/(30*(s-1)**2)
    quartic=192*s**4-720*s**3+1015*s*s-635*s+150
    assert S.cancel(((r-s)**2+r*K*(1-s)**2).subs(r,r_for_zero_G)
                    -s*(6*s*s-15*s+10)**2*quartic/(2250*(s-1)**4))==0
    assert S.expand(quartic-(192*(s-S.Rational(15,16))**4
                             +S.Rational(5,2)*(s-S.Rational(7,16))**2
                             +S.Rational(1235,1024)))==0
    ds=6*s*s-15*s+10
    ns=s*(4*s*s-9*s+5)
    assert S.cancel(E.subs(r,ns/ds)*ds**3
                    -s*s*(s-2)*(4*s-5)*(s*s-5*s+5)*(3*s*s-7*s+5))==0
    assert (ns/ds).subs(s,S.Rational(5,4))==0

    def repeated_marker(t,B,N,D0):
        AD=B*D0
        Jt=F.exquo(S.Poly(X-t,X,modulus=p))
        jtN=sum((int(co)*N**(5-i)*D0**i for i,co in enumerate(Jt.all_coeffs())),P(0,B.gen))
        return B**5*jtN-N**3*(6*N**2-15*N*AD+10*AD**2)*P(Jt.as_expr().subs(X,B.as_expr()),B.gen)

    early_n=[]; early_h=[]; early_r=[]
    for t in roots:
        M=specialize(closed,(t,))
        Hguard=P(2*jg.subs(X,1),v)
        assert Hguard.degree()==4 and Hguard.gcd(M).degree()==0
        early_h.append(int(Hguard.resultant(M))%p)
        Rguard=P((2*v-1)*(5*v*v-5*v+1),v)
        Mrep=repeated_marker(t,P(t*v,v),P(t*(4-9*v+5*v*v),v),P(6-15*v+10*v*v,v))
        assert Rguard.degree()==3 and Rguard.gcd(Mrep).degree()==0
        early_r.append(int(Rguard.resultant(Mrep))%p)
        for u in roots:
            if t==u:
                continue
            U0=u*pow(t,-1,p)%p
            C=P(Yn-U0*Yd,v)
            G0=P(g.subs(X,U0),v)
            assert C.degree()==7 and C.gcd(G0).degree()==0
            early_n.append(int(C.resultant(G0))%p)
    assert len(early_n)==20 and len(early_h)==len(early_r)==5
    print("PASS p1277 early gates: 20 two-nonhead, 5 distinct H, 5 repeated H; products",
          prod(early_n)%p,prod(early_h)%p,prod(early_r)%p)

    def repeated(t,u,z):
        i0=15*z*z-20*(t+u)*z+30*t*u
        i1=12*z**3-15*(t+u)*z*z+20*t*u*z
        i2=10*z**4-12*(t+u)*z**3+15*t*u*z*z
        N=P(i2-A*i1); D=P(i1-A*i0); B=P(A); AD=B*D
        c=[P(e) for e in (-12*t**3+23*t*t*A-10*t*A*A,
                           24*t**3-25*t*t*A-21*t*A*A+20*A**3,
                           -12*t**3-15*t*t*A+65*t*A*A-37*A**3,
                           18*A*(t-A)**2)]
        C=sum((c[i]*N**i*AD**(3-i) for i in range(4)),P(0)).exquo(B)
        assert C.degree()==7                    # characteristic-zero upper bound is 7
        marker=repeated_marker(t,B,N,D)
        assert C.gcd(marker).degree()==0
        return int(C.resultant(marker))%p

    rn=[]; dn=[]; dr=0
    for t,u,z in product(roots,repeat=3):
        if t==u:
            continue
        rn.append(repeated(t,u,z))
        tu=pow(t,-1,p)
        U0=u*tu%p; Z0=z*tu%p
        C=specialize(Probe,(U0,Z0))
        M=specialize(closed,(t,))
        assert C.degree()==14 and C.gcd(M).degree()==0
        dn.append(int(C.resultant(M))%p)
        J=specialize(Jq,(Z0,))
        for equation,degree in [(v-U0,1),(Bn-U0*Bd,2),(Yn-U0*Yd,7)]:
            E=P(equation,v)
            assert E.degree()==degree and E.gcd(J).gcd(M).degree()==0
            dr+=1
    assert len(rn)==len(dn)==100 and dr==300
    print("PASS p1277 first living zero: repeated fourth (100), distinct/new fifth (100), distinct/repeated fifth (300); resultant products",prod(rn)%p,prod(dn)%p)

    if not (living_origin or raw_before_zero):
        return

    # Living fifth: the exact H(e) guard in the distinct case, and the
    # homogenized H(e)=(e-s)G(e) guard in the repeated case.
    def repeat_projection(t,N,D0):
        B=P(A); AD=B*D0
        c=[P(e) for e in (-12*t**3+23*t*t*A-10*t*A*A,
                           24*t**3-25*t*t*A-21*t*A*A+20*A**3,
                           -12*t**3-15*t*t*A+65*t*A*A-37*A**3,
                           18*A*(t-A)**2)]
        return sum((c[i]*N**i*AD**(3-i) for i in range(4)),P(0)).exquo(B)


    tt,uu=S.symbols('tt uu')
    num=(20*tt*uu-15*uu**2)*A**2+(-45*tt*uu**2+36*uu**3)*A+24*tt*uu**3-20*uu**4
    den=(30*tt-20*uu)*A**2+(-60*tt*uu+45*uu**2)*A+30*tt*uu**2-24*uu**3
    exact=A**4*(H(r,uu/A)-((uu-tt)/A)*G(uu/A))/(uu/A)**2
    assert S.cancel(exact-r*A*den+num)==0
    quartic=66*X**4-132*X**3+84*X**2-18*X+1
    assert S.expand((2*X-1)*quartic-D5)==0
    assert S.expand(quartic.subs(X,X+3))==66*X**4+660*X**3+2460*X**2+4050*X+2485
    residue=S.Poly(X**4+2,X,modulus=5)
    assert residue.eval(0) and residue.gcd(residue.diff()).degree()==0
    d5=[]; r5=[]
    for t,u in product(roots,repeat=2):
        U0=u*pow(t,-1,p)%p
        C=P(2*jg.subs(X,U0),v)
        M=specialize(closed,(t,))
        assert C.degree()==4 and C.gcd(M).degree()==0
        d5.append(int(C.resultant(M))%p)
        if t!=u:
            N=P((20*t*u-15*u*u)*A*A+(-45*t*u*u+36*u**3)*A+24*t*u**3-20*u**4)
            D0=P((30*t-20*u)*A*A+(-60*t*u+45*u*u)*A+30*t*u*u-24*u**3)
            C=repeat_projection(t,N,D0)
            M=repeated_marker(t,P(A),N,D0)
            assert C.degree()==10 and C.gcd(M).degree()==0
            r5.append(int(C.resultant(M))%p)
    assert len(d5)==25 and len(r5)==20
    print("PASS p1277 proper fifth: 25 distinct, 20 repeated; products",prod(d5)%p,prod(r5)%p)

    # 120 M(y)=y²(6y²−15 p y+10 p²); integrate the actual beta density.
    from math import factorial
    gc=S.Poly(g,X,v); qc=S.Poly(q,X,v)
    def beta(n,k):
        return factorial(n)*factorial(k)*pow(factorial(n+k+1),-1,p)%p
    def weighted(pole,k,mark,scale):
        def moment(j):
            return 6*beta(5+j,k)-15*pole*beta(4+j,k)+10*pole*pole*beta(3+j,k)
        return (moment(0) if mark is None else moment(1)-mark*moment(0))*pow(scale,-k,p)%p
    def integrate_coeffs(R,W):
        c={}
        for (i,j),a in R.terms():
            c[j]=(c.get(j,0)+int(a)*W[i])%p
        return S.Poly.from_dict({(i,):a for i,a in c.items()},[v],modulus=p)

    # In the physical-13 landing use no mark; in the 12 landing mark by
    # the reflected raw physical-11 clock. Both use the same true density.
    for landing in (13,12):
        repeated_res=[]; distinct_res=[]; nr=0
        for t,u,pole in product(roots,repeat=3):
            forbidden={t,u,(1-pole)%p}
            if len(forbidden)!=3:
                continue
            marks=[None] if landing==13 else [e for e in roots if (1-e)%p not in forbidden]
            for mark in marks:
                w=[weighted(pole,i,mark,1) for i in range(6)]
                I=[w[i+3]-(t+u)*w[i+2]+t*u*w[i+1] for i in range(3)]
                N=P(I[2]-A*I[1]); D0=P(I[1]-A*I[0])
                C=repeat_projection(t,N,D0); M=repeated_marker(t,P(A),N,D0)
                assert C.degree()==7 and C.gcd(M).degree()==0
                repeated_res.append(int(C.resultant(M))%p)

                W=[weighted(pole,i,mark,t) for i in range(6)]
                Ig=integrate_coeffs(gc,W); Iq=integrate_coeffs(qc,W)
                U0=u*pow(t,-1,p)%p
                C=Ig*P(q.subs(X,U0),v)-Iq*P(g.subs(X,U0),v)
                M=specialize(closed,(t,))
                assert C.degree()==14 and C.gcd(M).degree()==0
                distinct_res.append(int(C.resultant(M))%p)
                for ep,degree in [(v-U0,1),(Bn-U0*Bd,2),(Yn-U0*Yd,7)]:
                    E0=P(ep,v)
                    assert E0.degree()==degree and E0.gcd(Iq).gcd(M).degree()==0
                    nr+=1
        count=60 if landing==13 else 120
        assert len(repeated_res)==len(distinct_res)==count and nr==3*count
        print(f"PASS p1277 physical-{landing}: {count} repeated fourth, {count} distinct/new fifth, {nr} distinct/repeated fifth; products",
              prod(repeated_res)%p,prod(distinct_res)%p)

    if not raw_before_zero:
        return

    # Same probe, two living sites before the first possible advance.
    L6=S.Poly(924*X**6-2772*X**5+3150*X**4-1680*X**3+420*X**2-42*X+1,X,modulus=p)
    assert L6.eval(0)==1
    for j in range(6):
        L0=924*X**6-2772*X**5+3150*X**4-1680*X**3+420*X**2-42*X+1
        assert S.integrate(X**j*L0,(X,0,1))==0
    from itertools import combinations
    rp=[]; dp=[]; dr=0
    for t,u in product(roots,repeat=2):
        if t==u:
            continue
        inv=pow(t,-1,p); U0=u*inv%p
        B0=P(q.subs(X,U0),v); G0=P(g.subs(X,U0),v)
        marker=specialize(closed,(t,))
        for z,w in combinations(roots,2):
            lz,lw=int(L6.eval(z)),int(L6.eval(w))
            def eval_I(j,x):
                return (x**(j+4)*pow(j+4,-1,p)-(t+u)*x**(j+3)*pow(j+3,-1,p)
                        +t*u*x**(j+2)*pow(j+2,-1,p)) % p
            I=[60*(lw*eval_I(j,z)-lz*eval_I(j,w))%p for j in range(3)]
            N=P(I[2]-A*I[1]); D0=P(I[1]-A*I[0])
            C=repeat_projection(t,N,D0); M=repeated_marker(t,P(A),N,D0)
            assert C.degree()==7 and C.gcd(M).degree()==0
            rp.append(int(C.resultant(M))%p)

            Z0=z*inv%p; W0=w*inv%p
            Ig=P(420*(lw*jg.subs(X,Z0)-lz*jg.subs(X,W0)),v)
            Iq=P(420*(lw*jq.subs(X,Z0)-lz*jq.subs(X,W0)),v)
            C=Ig*B0-Iq*G0
            assert C.degree()==14 and C.gcd(marker).degree()==0
            dp.append(int(C.resultant(marker))%p)
            for equation,degree in [(v-U0,1),(Bn-U0*Bd,2),(Yn-U0*Yd,7)]:
                E0=P(equation,v)
                assert E0.degree()==degree and E0.gcd(Iq).gcd(marker).degree()==0
                dr+=1
    assert len(rp)==len(dp)==200 and dr==600
    print("PASS p1277 two early proper lives: 200 repeated, 200 distinct/new, 600 distinct/repeated; products",
          prod(rp)%p,prod(dp)%p)

    # Exact affine-root guard at the checkpoints; one tail clock can be 1.
    pr=113
    rr=[i for i in range(pr) if D(i)%pr==0]
    assert 132%pr and rr==[7,21,57,93,107]
    proper=[]; end=[]
    for pole in rr:
        for late_u,late_t in permutations([x for x in rr+[1] if x!=pole],2):
            for x in rr:
                if x in (pole,late_u,late_t):
                    continue
                z=((x-pole)*late_u*late_t+x*(late_u-pole)*(late_t-pole))%pr
                (end if 1 in (late_u,late_t) else proper).append(z)
    assert len(proper)==len(end)==120 and prod(proper)%pr==4 and prod(end)%pr==2
    print("PASS p113 affine root cannot be proper: 120/120, products 4/2")


args=__import__('sys').argv[1:]
if any(x in args for x in ('--two-escape-five-first-living-zero',
                          '--two-escape-five-living-origin',
                          '--two-escape-five-raw-before-zero')):
    two_escape_five_first_living_zero('--two-escape-five-living-origin' in args,
                                     '--two-escape-five-raw-before-zero' in args)



def proper_nonlocal_four_early_heads(debut=False):
    """Exact rational primitive fits for the four-head veto."""
    from sympy import Poly, QQ, cancel, symbols

    X, r, s = symbols("X r s")
    field = QQ.frac_field(r, s)
    J = lambda p: Poly(p, X, domain=field).integrate().as_expr()


    def affine(f, pr):
        return f.subs(X, 1) + (X-1)*(f.subs(X, r)/pr-f.subs(X, 1))/(r-1)


    g0, g1 = (J(X**j*(X-1)*(X-r)) for j in (1, 2))
    a, b, c = ([f.subs(X, z) for f in (g0, g1)] for z in (1, r, s))
    H = 2*r*s-3*r-4*s+5
    K = 5*r*r-4*r*s-3*r+2*s
    cross = (-r**3*s**2*(r-s)**2*H, s**2*(s-1)**2*K, -r**3*(r-1)**3)
    assert all(cancel(120*x-y)==0 for x,y in
               zip((b[0]*c[1]-b[1]*c[0], c[0]*a[1]-c[1]*a[0], a[0]*b[1]-a[1]*b[0]), cross))
    pr = -r**3*(r-s)*H/((s-1)*K)
    ps = -s**2*(r-s)*H/(r-1)**2
    phi = (X-1)*(X-r)*(X-s)
    interpolant = ((X-r)*(X-s)/((1-r)*(1-s)) + pr*(X-1)*(X-s)/((r-1)*(r-s))
                   + ps*(X-1)*(X-r)/((s-1)*(s-r)))
    g = J(interpolant.subs(X, 0)*phi+r*s*interpolant)
    Delta = r*r-4*r+1
    gate = 2*r*s**3*(r-s)**2*(s-1)*(s*Delta+r*r+r)/((r-1)**2*K)
    assert cancel(g.subs(X, s)-ps*affine(g, pr).subs(X, s)-gate)==0

    f = J(X*phi)
    t = -r*(r+1)/Delta
    field = QQ.frac_field(r)
    p = lambda f: Poly(f, X, domain=field)
    phi, f, g = (p(z.subs(s, t)).as_expr() for z in (phi, f, g))
    pr = cancel(pr.subs(s, t))
    assert cancel(pr + r**3*(r-2)/(2*r-1))==0
    lf, lg = (p(affine(z, pr)).as_expr() for z in (f, g))
    scale = -r*r*(r+1)/(10*(r-2)*(2*r-1))
    assert p(f*lg-g*lf) == p(scale*X**2*phi*(X-t))
    assert cancel(lg.subs(X, 0)-r**3*(r+1)**2*(r*r-r+1)/(4*(r-2)*(2*r-1)*Delta**2))==0
    if debut:
        from sympy import invert, resultant
        def check_expr(x):
            return cancel(x)==0
        p0=p(interpolant.subs(s,t)).as_expr()
        A=5*r**3-6*r**2+4*r-1
        B=r**3-14*r**2+8*r-1
        U=r**3-4*r*r+6*r-5
        V=r**3-8*r*r+14*r-1
        assert check_expr(20*Delta*f.subs(X,1)-A)
        assert check_expr(4*(2*r-1)*Delta**2*g.subs(X,1)+r*r*(r+1)*B)
        assert check_expr(20*Delta*f.subs(X,r)+r**4*U)
        assert check_expr(4*(2*r-1)*Delta**2*g.subs(X,r)-r**6*(r+1)*V)
        assert (resultant(A,B,r),resultant(U,V,r))==(-128,128)
        q=5*r*r-14*r+5
        C=r*r-3*r+1
        assert check_expr(p0.subs(X,t)-r**3*(r-2)*(r+1)**2*q/Delta**4)
        assert check_expr(f.subs(X,t)-r**4*(r+1)**3*C*q/(20*Delta**5))
        def atC(z):
            a,b=cancel(z).as_numer_denom()
            return Poly(a*invert(b,C,r),r).rem(Poly(C,r)).as_expr()
        assert (atC(t),atC(pr),atC(p0.subs(X,t)))==(1+r,-r,5*r-5)
        assert all(atC(5*(u/t)**2-5*u/t+1)==0 for u in (1,r))
        assert atC(5+5*pr+p0.subs(X,t))==atC(5+5*r*pr+t*p0.subs(X,t))==0
        assert all(atC((5*(1+r**j)+t**j)/(12*t**j)-QQ(1,j+1))==0 for j in range(1,6))
        print("first living8: exact two endpoint vetoes, Lobatto moments and sixth-silent row")
        return
    print("early heads: exact first-three fit, fourth determinant, and nonzero anchor")


if '--proper-nonlocal-four-early-heads' in args:
    proper_nonlocal_four_early_heads()


if '--proper-nonlocal-three-head-debut' in args:
    proper_nonlocal_four_early_heads(debut=True)



def proper_nonlocal_lobatto_both_raw():
    """Exact paired suffix norm in the living-9 both-raw phase."""
    from sympy import QQ,GF,CRootOf,Poly,symbols,prod,symmetrize
    from sympy.polys.rings import ring
    from itertools import combinations,permutations
    from functools import reduce


    def branch(mid):
        zz=symbols('z')
        root=QQ(1,2) if mid else CRootOf(66*zz**4-132*zz**3+84*zz**2-18*zz+1,0)
        K=QQ if mid else QQ.algebraic_field(root)
        z=K.convert(root)
        h=K.convert(QQ(1,2))
        As,a=ring("a",K)
        Xs,X=ring("X",As)
        Rs,r=ring("r",K)
        D=lambda x:132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
        def int0(q):
            return sum((c/(i[0]+1) for i,c in q.items()),As.zero)
        def primitive(q):
            return Rs.from_dict({(i[0]+1,):c/(i[0]+1) for i,c in q.items()})
        def inv(q,m):
            u,v,g=q.gcdex(m)
            assert g==Rs.one
            return u
        F=z*r*D(z*r); JF=primitive(F)
        Fh=F(h)
        B=r**2*(r-1)**2
        Q2=5*r*r-5*r+1
        m=F.rem(Q2); b=m.get((1,),K.zero); Fbar=m(h)
        U=-450*z**4+780*z**3-440*z*z+88*z-5
        assert U and Fh and b
        d=-2*z/U
        assert d not in (K.zero,K.one,h) and Q2(d)
        H6=(r*(1-r))**3-F/(64*Fh)
        Qstar=(500*Fbar-320*Fh)*(r-h)**2+25*b*(r-h)+16*Fh
        Hb=(r-1)*((K.convert(QQ(1,125))-Fbar/(64*Fh))*(r-h)-b/(1280*Fh))
        hull=r*(r-1)*(r-h)*Q2
        cut=B*Qstar-F
        assert cut==hull*(U*r+2*z)
        assert Hb.get((0,),K.zero) and Hb(h)
        assert Hb.gcd(H6.exquo(r*(r-1)*(r-h))).degree()==0
        cut2=H6-500*r**2*(r-1)*(r-h)*Hb
        q6=cut2.exquo(hull*(r-d))
        assert q6 and q6.degree()==0
        p2=r**3*(r-1)**2*(r-h)
        J2=primitive(p2)
        N0=J2-J2(1)/JF(1)*JF
        N=N0-N0(h)/Fh*F
        G=Q2*(r-d)
        L2=(N*inv(B*(r-h),G)).rem(G)
        G0=r*(r-1)**2*(r-h)*G
        den=((r-h)*F*Hb-H6*(r-1)*Qstar/500).exquo(G0)
        cu=den.get((2,),K.zero)
        assert den==cu*r*(r-1)
        n=(N*Hb-H6*(r-1)*L2/500).exquo(G0)/cu
        Lr,Mr=-n(0),n(1)
        if mid: assert (Lr,Mr)==(QQ(32,175),-QQ(4,35))
        # Actual paid orthogonality/cross matrix and its maximal minors.
        s,e=1-z,1-z/2
        weight=X*(1-X)*(X-Xs(As(s)))*(X-Xs(As(e)))
        M=X**2*(6*X**2-15*a*X+10*a*a)/120
        rows=[[int0(weight*X**j*b) for b in (4*X*M,4*M,-X*(X-a)**2,-X**2*(X-a)**2,-X**3*(X-a)**2)] for j in range(3)]
        rows.append([As.zero,As.zero,As(Lr+Mr),As(Lr+Mr-z*Lr),As(Lr+Mr-2*z*Lr+z*z*Lr)])
        perms=[(i,(-1)**sum(i[k]>i[l] for k in range(4) for l in range(k+1,4))) for i in permutations(range(4))]
        vec=[]
        for i in range(5):
            cols=[j for j in range(5) if j!=i]
            vec.append((-1)**i*sum((sg*prod(rows[j][cols[perm[j]]] for j in range(4)) for perm,sg in perms),As.zero))
        g=reduce(lambda x,y:x.gcd(y),vec)
        assert g.degree()==0
        r1,r0,k0,k1,k2=vec
        R1=r1*X+r0
        Raw=k2*X**2+k1*X+k0
        Ds=D(X).exquo(X-Xs(As(s)))
        NH=4*Ds(a)*R1*M-4*R1*M(a)*Ds-Ds(a)*X*(X-a)**2*Raw
        Q=NH.exquo(X-a)
        content=reduce(lambda x,y:x.gcd(y),Q.coeffs())
        Q=Xs.from_dict({i:v.exquo(content) for i,v in Q.items()})
        q4=Q.get((4,),As.zero)
        assert q4
        Q0,Qa=Q.get((0,),As.zero),Q(a)
        assert content.monic()==a*a and Q.degree()==4
        # Universal polynomial six-pair separator without padded companion factors.
        rr=symbols("r0:4"); A,B,C=symbols("A B C")
        pser=prod(A+B*(v+w)+C*v*w for v,w in combinations(rr,2))
        f,g,subs=symmetrize(pser,*rr,formal=True)
        assert g==0
        terms=Poly(f,A,B,C,*[x for x,y in subs]).terms()
        assert len(terms)==71 and max(sum(idx[3:]) for idx,cf in terms)==3
        def pair(g0,g1,g2,Q):
            q0,q1,q2,q3,q4=(Q.get((j,),Q.ring.zero) for j in range(5))
            P0=Q.ring.domain
            def acc(defn,i):
                out=P0.one
                for f,j in zip(defn,i):
                    out*=f**j
                return out
            return sum((int(c)*q4**(3-sum(i[3:]))*acc((g0,g1,g2,-q3,q2,-q1,q0),i) for i,c in terms),P0.zero)
        Ha=pair(r0*a*a,-r0*a,2*r0+r1*a,Q)
        assert Ha.degree()==72
        rem=Ha.exquo(a**6*r0**3*(R1(a))**3)
        assert rem.degree()==27
        def mod_test(p,zp):
            PR,A=ring("u",GF(p))
            def modrat(c):
                return int(c.numerator)*pow(int(c.denominator),-1,p)%p
            def elem(c):
                if mid:return modrat(c)
                v=0
                for a0 in c.to_list():v=(v*zp+modrat(a0))%p
                return v
            def cv(q):return PR.from_dict({i:elem(c) for i,c in q.items()})
            H=cv(rem)
            assert H.degree()==rem.degree()
            H=H.monic()
            def red(q):return q.rem(H)
            def mul(a,b):return red(a*b)
            def xinv(a):
                b,c,g=a.gcdex(H)
                assert g==PR.one
                return b
            for v in (q4,k2,Q0,Qa):
                assert cv(v).gcd(H)==PR.one
            def vec(q,N):
                return [red(cv(q.get((j,),As.zero))) for j in range(N)]
            def vadd(q,r):
                return [u+v for u,v in zip(q+[PR.zero]*len(r),r+[PR.zero]*len(q))][:max(len(q),len(r))]
            def vmul(a,b):
                r=[PR.zero]*(len(a)+len(b)-1)
                for i,x in enumerate(a):
                    for j,y in enumerate(b):r[i+j]+=x*y
                return list(map(red,r))
            def vrem(a,b):
                a=a.copy(); n=len(b)-1; w=xinv(b[-1])
                for j in range(len(a)-1,n-1,-1):
                    t=mul(a[j],w)
                    for i in range(n):
                        a[j-n+i]=red(a[j-n+i]-t*b[i])
                return (a+[PR.zero]*n)[:n]
            q=vec(Q,5)
            L0=q[1:]
            L1=L0.copy()
            for j in range(2,-1,-1):L1[j]=red(L1[j]+A*L1[j+1])
            T0=vrem(vmul(vmul(vec(R1,2),vec(Ds,5)),vmul(L0,L1)),q)
            K0=vec(Raw,3); w=vrem(T0,K0)
            V=[vrem([PR.zero]*j+vec(R1,2),K0) for j in [2,1,0]]
            co=[red(u[0]*w[1]-u[1]*w[0]) for u in V]
            r0,r1,r2=co
            q0,q1,q2,q3,q4a=q
            args=[r0,-r1,r2,-q3,q2,-q1,q0]
            # cache all powers modulo H, with the exact degree range of the universal separator
            powers=[]
            for arg in args+[q4a]:
                po=[PR.one]
                for j in range(1,7):po.append(mul(po[-1],arg))
                powers.append(po)
            J0=PR.zero
            for ex,c in terms:
                v=PR(int(c))
                for i,n in enumerate(ex):
                    v=mul(v,powers[i][n])
                v=mul(v,powers[7][3-sum(ex[3:])])
                J0=red(J0+v)
            return H.degree(),H.gcd(J0).degree()
        p=113
        roots=[i for i in range(p) if (132*i**5-330*i**4+300*i**3-120*i*i+20*i-1)%p==0]
        assert roots==[7,21,57,93,107] and 132%p
        return [(zp,mod_test(p,zp)) for zp in roots if (zp*2%p==1)==mid]

    checks=sorted(branch(True)+branch(False))
    assert checks==[(i,(27,0)) for i in (7,21,57,93,107)]
    print("both raw 11/12: exact degree 27 retained at p113; all five pair-norm gcds are one",checks)


if '--proper-nonlocal-lobatto-both-raw' in args:
    proper_nonlocal_lobatto_both_raw()



def proper_nonlocal_lobatto_mixed(reverse=False, completion=False):
    """Exact localized pole and E8 tests for mixed taps."""
    import sympy as S
    from sympy.polys.agca.extensions import FiniteExtension
    from sympy.polys.rings import ring
    from math import prod
    X=S.symbols('X')
    D=lambda x:132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
    U=lambda z:-450*z**4+780*z**3-440*z*z+88*z-5

    def frame(p,z):
        P=lambda q:S.Poly(q,X,modulus=p)
        inv=lambda a:pow(int(a)%p,-1,p)
        m=lambda a,b=1:int(a)*inv(b)%p
        val=lambda q,a:int(q.eval(a))%p
        J=lambda f:P(sum(int(c)*inv(i[0]+1)*X**(i[0]+1) for i,c in f.terms()))
        h=inv(2)
        d=-2*z*inv(U(z))%p
        F=P(z*X*D(z*X)); jf=J(F); Fh=val(F,h)
        B=P(X*X*(X-1)**2)
        Q2=P(5*X**2-5*X+1)
        M=F.rem(Q2); b=int(M.nth(1)); Fbar=val(M,h)
        H6=P((X*(1-X))**3)-m(1,64*Fh)*F
        Hb=P(X-1)*(P(m(1,125)-m(Fbar,64*Fh))*P(X-h)-m(b,1280*Fh))
        Qstar=(500*Fbar-320*Fh)*P((X-h)**2)+25*b*P(X-h)+16*Fh
        p2=P(X**3*(X-1)**2*(X-h))
        j2=J(p2)
        N=j2-m(val(j2,1),val(jf,1))*jf
        N=N-m(val(N,h),Fh)*F
        G=P(X-d)*Q2
        L2=(N*(B*P(X-h)).invert(G)).rem(G)
        G0=P(X*(X-1)**2*(X-h))*G
        num=(N*Hb-m(1,500)*H6*P(X-1)*L2).exquo(G0)
        den=(P(X-h)*F*Hb-m(1,500)*H6*P(X-1)*Qstar).exquo(G0)
        assert num.degree()<=2 and den.LC() and den==den.LC()*P(X*(X-1))
        A,B0,C= [m(num.nth(j), den.LC()) for j in (2,1,0)]
        cand=H6.exquo(P(X*(X-1)*(X-h)))
        assert cand.degree()==3 and cand.gcd(P(X-h)*F).degree()==0
        V=(N*(P(X-h)*F).invert(cand)).rem(cand)
        return P,F,H6,Hb,A,B0,C,V,cand,N,G0,Qstar,L2,h,d,Q2

    def moments(p,z,K,l):
        A0,a=ring('a',K)
        c=lambda x:K.convert(int(x)%p)
        inv=lambda a:pow(int(a)%p,-1,p)
        h=inv(2)
        s,e,g=(1-z)%p,(1-z*h)%p,c(1)-c(z)*l
        Yw,Y=ring('Y',K)
        wt=Y*(1-Y)*(Y-s)*(Y-e)*(Y-Yw(g))
        I=[sum((v*c(inv(k[0]+j+1)) for k,v in wt.items()),K.zero) for j in range(7)]
        va=[(6*A0(I[j+4])-15*a*A0(I[j+3])+10*a*a*A0(I[j+2]))*inv(30) for j in range(3)]
        vb=[A0(I[j+3])-a*A0(I[j+2]) for j in range(3)]
        vc=[A0(I[j+2])-a*A0(I[j+1]) for j in range(3)]
        H=va[0]*(vb[1]*vc[2]-vb[2]*vc[1])-vb[0]*(va[1]*vc[2]-va[2]*vc[1])+vc[0]*(va[1]*vb[2]-va[2]*vb[1])
        return A0,a,va,vb,vc,H

    def egcd(A,a,f,g):
        while g:
            while f and f.degree()>=g.degree():
                f-=A(f.LC/g.LC)*a**(f.degree()-g.degree())*g
            f,g=g,f
        return f

    def distinct_tests(p,z):
        _,_,_,_,A,B0,C,V,cand,*_=frame(p,z)
        out=[]
        for fac,mult in S.factor_list(cand)[1]:
            assert mult==1 and fac.is_irreducible
            K=FiniteExtension(fac.monic())
            assert K.is_Field
            l=K.generator
            c=lambda x:K.convert(int(x)%p)
            A0,a,va,vb,vc,H=moments(p,z,K,l)
            Lv=K.zero
            for i,k0 in V.terms():
                Lv+=c(k0)*l**i[0]
            A2=A0(c(A)-Lv); B2=A0(c(B0)+Lv); C2=A0(C)
            gs=[]
            for (i,j) in ((0,1),(0,2),(1,2)):
                N0=va[i]*vb[j]-va[j]*vb[i]; D0=va[i]*vc[j]-va[j]*vc[i]
                G=A2*(D0-N0)**2 + B2*z*D0*(D0-N0)+C2*z*z*D0**2
                gs.append(G)
            G0=H
            for w in gs:
                G0=egcd(A0,a,G0,w)
            out.append((fac.degree(),H.degree(),G0.degree()))
        return out

    def reverse_frame(p,z):
        P,F,H6,Hb,A,B0,C,V,cand,N,G0,Qstar,L2,h,d,Q2=frame(p,z)
        m=lambda a,b=1:int(a)*pow(int(b)%p,-1,p)%p
        R3=(P(X-1)*L2)*m(1,500)
        S3=(P(X-1)*Qstar)*m(1,500)
        G0=P(X*(X-1)**2*(X-h)*(X-d))*Q2
        assert Hb.degree()==2 and Hb.exquo(P(X-1)).gcd(G0).degree()==0
        rev=(P(X*(X-1))*(R3+m(1,6)*P(X)*Hb)-(A*P(X**2)+B0*P(X)+C)*S3).exquo(Hb)
        assert rev.degree()==3 and rev.gcd(Hb*P(X*(X-1)*(X-h)*(X-d))*Q2).degree()==0
        return rev,H6,Hb,d


    def det4(cols,A0):
        from itertools import permutations
        ret=A0.zero
        for perm in permutations(range(4)):
            sgn=(-1)**sum(perm[i]>perm[j] for i in range(4) for j in range(i+1,4))
            term=A0(sgn)
            for j,i in enumerate(perm):term*=cols[j][i]
            ret+=term
        return ret

    def check(p,z,delta):
        rev,H6,Hb,d=reverse_frame(p,z)
        iv=lambda u:pow(int(u)%p,-1,p)
        h=iv(2); x,y=(1-delta)*h%p,(1+delta)*h%p
        out=[]
        for fac,mult in S.factor_list(rev)[1]:
            assert mult==1 and fac.is_irreducible
            K=FiniteExtension(fac.monic())
            assert K.is_Field
            l=K.generator
            A,a,Va,Vb,Vc,H=moments(p,z,K,l)
            Yy,Y=ring('Y',A)
            ss=(1-z)%p
            c=lambda x:K.convert(int(x)%p)
            ret=lambda q:sum((c(k0)*l**i[0] for i,k0 in q.terms()),K.zero)
            assert H.degree()==3
            dd=Vb[0]*Vc[1]-Vb[1]*Vc[0]
            bb=Va[0]*Vc[1]-Va[1]*Vc[0]
            cc=Vb[0]*Va[1]-Vb[1]*Va[0]
            # Actual tail polynomial after canceling R1's one raw root.
            Ds=D(Y).exquo(Y-ss)
            # Ma uses exact GF division
            Ma=Y**2*(6*Y**2-15*a*Y+10*a*a)*iv(120)
            B4=4*Yy(dd*Ds(a))*Ma-4*Yy(dd*Ma(a))*Ds-Yy(Ds(a))*Y*(Y-a)*(Yy(bb)*Y+Yy(cc))
            # Build the real normalized early head polynomial from five raw reads.
            wx,wy,w1,wd,wl = c(x),c(-y),c(5*delta),c(10*iv(delta)*d*d*(d-1)*(d-h)),ret(H6)*(c(10)*ret(Hb)/c(delta)).inverse()
            pts=[c(x),c(y),c(1),c(d),l]
            assert len(set(map(str,pts)))==5
            T,u=ring('u',K)
            Pint=T.zero
            for i,t0 in enumerate(pts):
                other=[v for j,v in enumerate(pts) if i!=j]
                w=[wx,wy,w1,wd,wl][i]
                Pint+=T(w/prod(t0-v for v in other))*prod(u-T(t1) for t1 in other)
            assert Pint.degree()==4
            Xs,Xv=ring('Xv',A)
            PV=Xs.from_dict({i:A(c) for i,c in Pint.items()})
            al=(1-a)*iv(z)
            G5=prod(Xv-Xs(A(v)) for v in pts)
            SG=Xv*(Xv-1)*(Xv-h)*(Xv-Xs(A(l)))*sum((Xs(c)*(1-z*Xv)**i[0] for i,c in B4.items()),Xs.zero)
            G6=G5*(Xv-Xs(al))
            def rem(v):
                while v and v.degree()>=4:
                    v-=Xs(v.LC*A(Pint.LC.inverse()))*Xv**(v.degree()-4)*PV
                return [v.get((i,),A.zero) for i in range(4)]
            cols=[rem(v) for v in (SG,G6,Xv*G6,Xv**2*G6)]
            Ndet=det4(cols,A)
            gd=egcd(A,a,H,dd)
            gp=egcd(A,a,H,Ndet)
            out.append((fac.degree(),H.degree(),gd.degree(),gp.degree()))
        return out

    if completion:
        from math import comb
        Z=S.symbols('z')
        I=[sum(S.Rational((-1)**k*comb(3,k),(j+4+k)*(j+5+k))*Z**(3-k)
               for k in range(4)) for j in range(5)]
        H=S.Poly(S.Matrix(3,3,lambda i,j:I[i+j]).det(),Z,domain=S.QQ)
        den=1936363968000
        num=S.Poly(10890*Z**9-58806*Z**8+140184*Z**7-193710*Z**6+171171*Z**5
                   -100485*Z**4+39298*Z**3-9912*Z**2+1470*Z-98,Z,domain=S.QQ)
        assert H*den==num and H.gcd(S.Poly(D(Z),Z,domain=S.QQ)).degree()==0
        p=113
        roots=[z for z in range(p) if D(z)%p==0]
        assert den*132%p and roots==[7,21,57,93,107]
        hvals=[int(num.eval(z))%p for z in roots]
        assert hvals==[78,37,57,95,110]
        inv=lambda a:pow(int(a)%p,-1,p)
        fw=[]
        live_values=[]
        old_normalized=[]
        for z in roots:
            P,F,H6,Hb,_,_,_,V,cand,_,_,Qstar,L2,_,_,_=frame(p,z)
            R=P(X-1)*L2*inv(500)
            S3=P(X-1)*Qstar*inv(500)
            assert Hb.gcd(cand).degree()==0
            gate=(P(X)*Hb*inv(6)+R-V*S3).rem(cand)
            assert cand.gcd(gate).degree()==0
            fw.append(int(cand.resultant(gate))%p)
            A2=int(V.nth(2))%p
            assert A2
            third=(-int(cand.nth(2))*inv(cand.LC())+int(V.nth(1))*inv(A2))%p
            live_values.append((A2,int(cand.eval(third))%p))
            old_normalized.append(int(F.eval(inv(2)))*live_values[-1][1]%p)
        assert fw==[36,2,4,2,90]
        print("equal checkpoints, distinct early clocks: degree-nine Hankel gcd one; p113",hvals)
        print("living11 then equal raw12: p113 common-scale cubic resultants",fw)
        assert live_values==[(11,17),(50,5),(101,103),(50,73),(49,48)]
        print("both early taps living: p113 quadratic leading and third-root veto",live_values)
        assert old_normalized==[104,98,103,8,86]
        return

    if not reverse:
        p=113
        roots=[a for a in range(p) if D(a)%p==0]
        assert roots==[7,21,57,93,107] and 132%p
        checks=[(z,sorted(distinct_tests(p,z))) for z in roots]
        assert checks==[(7,[(3,3,0)]),(21,[(1,3,0),(2,3,0)]),(57,[(1,3,0),(2,3,0)]),
                        (93,[(1,3,0),(2,3,0)]),(107,[(3,3,0)])]
        print("distinct mixed and distinct checkpoints: p113 five poles, eight factor fields, degree-three pole gcds one",checks)
    else:
        p=181
        zs=[u for u in range(p) if D(u)%p==0]
        ds=[u for u in range(p) if 5*u*u%p==1]
        assert zs==[52,81,91,101,130] and len(ds)==2 and 132%p
        patterns=[[1,2],[1,2],[1,1,1],[1,2],[1,2]]
        for z,pattern in zip(zs,patterns):
            for delta in ds:
                assert sorted(check(p,z,delta))==[(d,3,0,0) for d in pattern]
        print("reverse equal and distinct checkpoints: both head orders, all eleven factor fields, E8 determinant gcds one")


if '--proper-nonlocal-lobatto-distinct-mixed' in args:
    proper_nonlocal_lobatto_mixed()

if '--proper-nonlocal-lobatto-reverse-equal' in args:
    proper_nonlocal_lobatto_mixed(True)


if '--proper-nonlocal-lobatto-living9-final' in args:
    proper_nonlocal_lobatto_mixed(completion=True)



def proper_nonlocal_lobatto_equal_live10():
    """All 11/12 tap inventories at the measured same-clock living10."""
    import sympy as S
    from sympy.polys.agca.extensions import FiniteExtension
    from sympy.polys.rings import ring
    X=S.symbols('X')
    D=lambda X:132*X**5-330*X**4+300*X**3-120*X**2+20*X-1
    def db(p,z):
        h=pow(2,-1,p)
        P=lambda f:S.Poly(f,X,modulus=p)
        F=P(z*X*D(z*X)); Q=P(5*X**2-5*X+1)
        b=F.rem(Q).nth(1); avg=F.rem(Q).eval(h)
        G=(P(4*(X-h))*F+P(X**3*(X-1)**3)*(P(25*b)+P(500*avg*(X-h)))).exquo(P(X*(X-1))*Q)
        return P,F,G

    def check(p,z,K,d):
        T,x=ring('u',K)
        inv=lambda t:pow(int(t)%p,-1,p)
        d=T(d)
        F=z*x*D(z*x); qf=x*(x-1)*(x*x-x+inv(5))
        J=lambda f:T.from_dict({(i+1,):v*inv(i+1) for (i,),v in f.items()})
        ev=lambda f,xv:sum((xv**i*T(v) for (i,),v in f.items()),T.zero)
        f_d=ev(F,d); j_f=J(F); jf1=ev(j_f,T.one)
        assert f_d and jf1 and ev(qf,d) and d-T(inv(2))
        p1=(x-d)*qf; g1=J(p1); H6=g1-T(ev(g1,d).LC/f_d.LC)*F
        Q=H6.exquo(x*(x-1)*(x-d))
        assert Q.degree()==3
        def div(f,g):
            r=f; q=T.zero
            while r and r.degree()>=g.degree():
                u=T(r.LC/g.LC)*x**(r.degree()-g.degree())
                q+=u; r-=u*g
            return q,r
        def inv_mod(f,q):
            R0,R1=q,div(f,q)[1]
            U0,U1=T.zero,T.one
            while R1:
                A,R=div(R0,R1)
                R0,R1=R1,R
                U0,U1=U1,U0-A*U1
            return div(U0*T(R0.LC.inverse()),q)[1] if R0.degree()==0 else None
        assert inv_mod(qf,Q) is not None
        iF=inv_mod((x-d)*F,Q)
        assert iF is not None
        j2=J(x*p1); N=j2-T(ev(j2,T.one).LC/jf1.LC)*j_f
        N=N-T(ev(N,d).LC/f_d.LC)*F
        QB=5*x*x-5*x+1
        FF=div(F,QB)[1]
        av=ev(FF,T(inv(2))); b0=T(FF.get((1,),K.zero))
        f_s=T(inv(3))-500*T(ev(g1,d).LC/f_d.LC)*av
        B=x*x*(x-1)**2
        assert f_s
        R1=div(N*inv_mod(B*(x-T(inv(2)))*(x-d),QB),QB)[1]
        S1=25*b0+500*av*(x-T(inv(2)))

        U2=(f_s*N-H6*R1).exquo(x*(x-1)*(x-d)*QB)
        W2=(f_s*(x-d)*F-H6*S1).exquo(x*(x-1)*(x-d)*QB)
        assert U2.degree()<=2 and W2.degree()==2 and inv_mod(U2,W2) is not None

        def norm(q):
            n=q**((p**K.rank-1)//(p-1))
            assert n.rep.degree()==0
            return int(n.rep.LC())%p

        def tail(Q):
            # Polynomials in a are coefficient lists over the l-quotient.
            red=lambda f:div(f,Q)[1]
            def trim(u):
                while u and not u[-1]: u.pop()
                return u
            def add(u,v):
                return trim([red((u[i] if i<len(u) else T.zero)+(v[i] if i<len(v) else T.zero))
                             for i in range(max(len(u),len(v)))])
            def sc(k,u):
                return trim([red(k*w) for w in u])
            def sub(u,v): return add(u,sc(-T.one,v))
            def mul(u,v):
                if not u or not v: return []
                r0=[T.zero]*(len(u)+len(v)-1)
                for i,w in enumerate(u):
                    for j,g in enumerate(v): r0[i+j]+=w*g
                return trim([red(w) for w in r0])
            def power(u,k):
                a0=[T.one]
                for j in range(k): a0=mul(a0,u)
                return a0
            # Y(1-Y)(Y-s)(Y-e)(Y-g), variable Y.
            weights=[T.one]
            s0=T((1-z)%p); e0=T.one-z*d; g0=T.one-z*x
            for q0 in ([T.zero,T.one],[T.one,-T.one],[-s0,T.one],[-e0,T.one],[-g0,T.one]):
                weights=mul(weights,q0)
            M=[sum((u*inv(i+j+1) for i,u in enumerate(weights)),T.zero) for j in range(7)]
            Acols=[trim([M[j+4]*inv(5),-M[j+3]*inv(2),M[j+2]*inv(3)]) for j in range(3)]
            Bcols=[trim([M[j+3],-M[j+2]]) for j in range(3)]
            Ccols=[trim([M[j+2],-M[j+1]]) for j in range(3)]
            det2=lambda x,y,i,j:sub(mul(x[i],y[j]),mul(x[j],y[i]))
            Ha=add(sub(mul(Acols[0],det2(Bcols,Ccols,1,2)),mul(Bcols[0],det2(Acols,Ccols,1,2))),
                   mul(Ccols[0],det2(Acols,Bcols,1,2)))
            assert len(Ha)==4
            Ha_lc=inv_mod(Ha[-1],Q)
            assert Ha_lc is not None
            Ha=sc(Ha_lc,Ha)
            assert Ha[-1]==T.one
            def reduce_a(v):
                v=v[:]
                while len(v)>=4:
                    v=sub(v,mul([T.zero]*(len(v)-4)+[v[-1]],Ha))
                return v
            def ideal_rank(eqs):
                rows={}
                for eq in eqs:
                    for j in range(3):
                        for i in range(3):
                            ar=reduce_a(mul(eq,[T.zero]*j+[x**i]))
                            vec=[ar[a].get((l,),K.zero) if a<len(ar) else K.zero for a in range(3) for l in range(3)]
                            for k,piv in sorted(rows.items()):
                                coeff=vec[k]
                                if coeff:
                                    vec=[x-coeff*y for x,y in zip(vec,piv)]
                            k=next((i for i,a in enumerate(vec) if a),None)
                            if k is not None:
                                rows[k]=[a/vec[k] for a in vec]
                return len(rows)
            return Acols,Bcols,Ccols,det2,red,trim,add,sc,sub,mul,power,reduce_a,ideal_rank

        def reverse():
            # Reverse equal raw 11/living 12: cubic and equal-checkpoint Hankel.
            Un=(f_s*N-H6*R1).exquo(x*(x-1)*(x-d)*QB)
            Wn=(f_s*(x-d)*F-H6*S1).exquo(x*(x-1)*(x-d)*QB)
            Re= Wn*(x*f_s-R1)+Un*S1
            assert Re.degree()==3
            for guard in (Wn,H6,qf,x-d):
                assert inv_mod(guard,Re) is not None
            known=x*(x-1)*(x-d)*QB    # forward normalized 0,z,zd,zx,zy
            # Moment product (1-X) known(X/z) (X/z-l), with unknown l in ring variable x.
            rr=lambda f:div(f,Re)[1]
            m0=[sum((T(a)*inv(z**k*(i+k+1)*(i+k+2)) for (k,),a in known.items()),T.zero) for i in range(6)]
            M0=[m0[i+1]*inv(z)-x*m0[i] for i in range(5)]
            he=rr(M0[0]*(M0[2]*M0[4]-M0[3]**2)-M0[1]*(M0[1]*M0[4]-M0[2]*M0[3])+M0[2]*(M0[1]*M0[3]-M0[2]**2))
            assert inv_mod(he,Re) is not None
            Acols,Bcols,Ccols,det2,red,trim,add,sc,sub,mul,power,reduce_a,ideal_rank=tail(Re)
            Q=Re
            Delta=det2(Bcols,Ccols,0,1)
            bN=det2(Acols,Ccols,0,1)
            cN=det2(Bcols,Acols,0,1)
            adda=add
            mula=lambda u,v:reduce_a(mul(u,v))
            aconst=lambda u:trim([red(u)])
            a_var=[T.zero,T.one]
            zero=[]
            one=[T.one]
            def xpadd(u,v):
                r0=[adda(u[i] if i<len(u) else [],v[i] if i<len(v) else []) for i in range(max(len(u),len(v)))]
                return trim(r0)
            def xpsc(k,u):
                return trim([mula(k,w) for w in u])
            def xpsub(u,v): return xpadd(u,xpsc([-T.one],v))
            def xpmul(u,v):
                if not u or not v: return []
                r0=[[] for i in range(len(u)+len(v)-1)]
                for i,c0 in enumerate(u):
                    for j,e00 in enumerate(v):
                        r0[i+j]=adda(r0[i+j],mula(c0,e00))
                return trim(r0)
            def xpval(u,v):
                r0=[]
                for e00 in u[::-1]:
                    r0=xpadd(xpmul(r0,v),[e00])
                return r0
            def aval(u,v):
                r0=[]
                for e00 in u[::-1]:
                    r0=adda(mula(r0,v),[e00])
                return r0
            xv=[zero,one]; Y=[one,[T(-z)]]; Yv=[zero,one]
            s0=T((1-z)%p)
            ds=[T(132)]
            for coef in (-330,300,-120,20): ds.append(T(coef)+s0*ds[-1])
            ds.reverse()
            assert -1+s0*ds[0]==0
            DStar=[[c] for c in ds]
            Dstar_a=aval(ds,a_var)
            M4=[[],[],sc(T(inv(12)),mula(a_var,a_var)),sc(T(-inv(8)),a_var),[T(inv(20))]]
            M4_a=sc(T(inv(120)),reduce_a(power(a_var,4)))
            hull=xpsub(xpsc(sc(T(4),mula(Delta,Dstar_a)),M4),xpsc(sc(T(4),mula(Delta,M4_a)),DStar))
            hull=xpsub(hull,xpsc(Dstar_a,xpmul(xpmul(Yv,[sc(-T.one,a_var),one]),[cN,bN])))
            early=xpmul(xpmul(xv,[[-T.one],one]),xpmul([[-d],one],[[-x],one]))
            Sfull=xpmul(early,xpval(hull,Y))
            Xpole=[sc(T(-inv(z)),sub(one,a_var)),one]
            G6=xpmul([[T.one],[T(-5)],[T(5)]],xpmul(xpmul([[-T.one],one],[[-d],one]),
                                                           xpmul([[-x],one],Xpole)))
            # Rational normalized head interpolation; all five early carriers.
            wh=x*x*(x-1)*(x-T(inv(2)))
            s_l=inv_mod(f_s*(x-1)*(x-d),Q)
            assert s_l is not None
            w_l=red(H6*s_l)
            sum1=T(T(inv(10)).LC/(T.one-d).LC)
            A1=red((red((w_l-wh)*inv_mod(QB*(x-d),Q))-sum1)*inv_mod(x-1,Q))
            B1=red(sum1-A1)
            wpoly=[[T.zero],[T.zero],[T(inv(2))],[T(-3*inv(2))],[T.one]]
            qbase=[[T.one],[T(-5)],[T(5)]]
            Phead=xpadd(wpoly,xpmul(qbase,xpmul([[-d],one],[[B1],[A1]])))
            assert len(Phead)==5
            invhead=inv_mod(Phead[-1][0],Q)
            assert invhead is not None
            Phead=xpsc([invhead],Phead)
            def rex(v):
                r0=v[:]
                while len(r0)>=5:
                    r0=xpsub(r0,xpmul([[]]*(len(r0)-5)+[r0[-1]],Phead))
                return [r0[i] if i<len(r0) else [] for i in range(4)]
            from itertools import permutations
            C4=[rex(v0) for v0 in (Sfull,G6,xpmul(xv,G6),xpmul(xpmul(xv,xv),G6))]
            det4=[]
            for perm in permutations(range(4)):
                term=[T((-1)**sum(perm[i]>perm[j] for i in range(4) for j in range(i+1,4)))]
                for k,i in enumerate(perm):term=mula(term,C4[k][i])
                det4=adda(det4,term)
            eqs=[mula(Delta,det4)]
            assert ideal_rank(eqs)==9
            return Re.degree()

        def both_raw():
            wa=x*Q*T(f_s.LC.inverse())
            w0=x*x*(x-1)*(x-T(inv(2)))
            Ld=T((ev(w0-wa,d)).LC/ev(QB,d).LC)
            L1=T(inv(10))-ev(wa,T.one)
            L0=L1*d*d-Ld
            Ls=-L1*d+Ld
            Lp=L1-Ld
            u0,u1,u2=[T(U2.get((i,),K.zero)) for i in range(3)]
            w0a,w1a,w2a=[T(W2.get((i,),K.zero)) for i in range(3)]
            R0=u1*w0a-u0*w1a
            Rs=u2*w0a-u0*w2a
            Rp=u2*w1a-u1*w2a
            dd=Ls*Rp-Rs*Lp
            assert dd
            Sraw=T((Lp*R0-Rp*L0).LC/dd.LC); Praw=T((Rs*L0-Ls*R0).LC/dd.LC)
            den1=T.one-Sraw+Praw
            dend=d*d-Sraw*d+Praw
            assert den1 and dend
            lamb=T(L1.LC/den1.LC)
            Qraw=(x*x-Sraw*x+Praw)
            Phead=wa+lamb*QB*Qraw
            assert Phead.degree()==4
            # Both-raw suffix: one ordinary moment determinant and one genuine E8 remainder.
            Yweight=x*(1-x)*(x-(1-z))*(x-(1-z*d))
            II=[sum((T(a)*inv(j+k+1) for (k,),a in Yweight.items()),T.zero) for j in range(8)]
            def ypadd(f,g):
                r0=[(f[i] if i<len(f) else T.zero)+(g[i] if i<len(g) else T.zero) for i in range(max(len(f),len(g)))]
                while r0 and not r0[-1]: r0.pop()
                return r0
            def ypsc(k,p):
                return ypadd([],[k*q for q in p])
            def ypmul(f,g):
                if not f or not g:return []
                r0=[T.zero]*(len(f)+len(g)-1)
                for i,w in enumerate(f):
                    for j,v in enumerate(g):
                        r0[i+j]+=w*v
                return ypadd([],r0)
            def ypval(f,g):
                r0=[]
                for a in f[::-1]:
                    r0=ypadd(ypmul(r0,g),[a])
                return r0
            def coeff(g):
                return [T(g.get((i,),K.zero)) for i in range(g.degree()+1)]
            key_y=[1-z*Sraw+z*z*Praw,-2+z*Sraw,T.one]
            pp_y=ypmul(ypmul([T.zero,T.one],[-x,T.one]),ypmul([-x,T.one],key_y))
            ma=[T.zero,T.zero,x*x*inv(12),-x*inv(8),T(inv(20))]
            moment=lambda f,j:sum((a*II[i+j] for i,a in enumerate(f)),T.zero)
            aa=[4*moment(ma,j) for j in range(3)]
            bb=[4*moment(ma,j+1) for j in range(3)]
            cc=[moment(pp_y,j) for j in range(3)]
            ha=aa[0]*(bb[1]*cc[2]-bb[2]*cc[1])-bb[0]*(aa[1]*cc[2]-aa[2]*cc[1])+cc[0]*(aa[1]*bb[2]-aa[2]*bb[1])
            assert ha.degree()==6
            de=aa[0]*bb[1]-aa[1]*bb[0]
            rr0=cc[0]*bb[1]-bb[0]*cc[1]
            rr1=aa[0]*cc[1]-cc[0]*aa[1]
            Ds=D(x).exquo(x-(1-z))
            b5=ypadd(ypsc(4*Ds,ypmul([rr0,rr1],ma)),
                     ypsc(-4*x**4*inv(120),ypmul([rr0,rr1],coeff(Ds))))
            b5=ypadd(b5,ypsc(-de*Ds,pp_y))
            S8=ypmul(coeff(x*(x-1)*(x-d)),ypval(b5,[T.one,T(-z)]))
            G6=QB*(x-1)*(x-d)*Qraw
            PL=coeff(Phead); pinv=T(Phead.LC.inverse())
            def ry(P):
                r0=P[:]
                while len(r0)>=5:
                    r0=ypadd(r0,ypsc(-r0[-1]*pinv, [T.zero]*(len(r0)-5)+PL))
                return [r0[i] if i<len(r0) else T.zero for i in range(4)]
            from itertools import permutations
            C4=[ry(q) for q in [S8,coeff(G6),coeff(x*G6),coeff(x*x*G6)]]
            D8=T.zero
            for perm in permutations(range(4)):
                term=T((-1)**sum(perm[i]>perm[j] for i in range(4) for j in range(i+1,4)))
                for j,i in enumerate(perm):term*=C4[j][i]
                D8+=term
            def gcd(a,b):
                while b:a,b=b,div(a,b)[1]
                return a*T(a.LC.inverse()) if a else a
            rg=gcd(ha,de*D8)
            assert rg.degree()==0 and D8.degree()==10
            return (norm(dd.LC),norm(Phead.LC),ha.degree(),D8.degree(),rg.degree())

        V=div(N*iF,Q)[1]
        gate=x*f_s-R1+V*S1
        assert inv_mod(gate,Q) is not None
        I=[sum((T(c)*inv(z**i*(j+i+1)*(j+i+2)) for (i,),c in g1.items()),T.zero) for j in range(5)]
        Hdet=I[0]*(I[2]*I[4]-I[3]**2)-I[1]*(I[1]*I[4]-I[2]*I[3])+I[2]*(I[1]*I[3]-I[2]**2)
        assert Hdet
        Acols,Bcols,Ccols,det2,red,trim,add,sc,sub,mul,power,reduce_a,ideal_rank=tail(Q)
        eqs=[]
        for i,j in ((0,1),(0,2),(1,2)):
            D0=det2(Acols,Ccols,i,j); N0=det2(Acols,Bcols,i,j)
            n0=sub(D0,N0); d0=sc(T(z),D0)
            poly_a=[]
            for k in range(3):
                b0=T(U2.get((k,),K.zero))-V*T(W2.get((k,),K.zero))
                poly_a=add(poly_a,sc(b0,mul(power(n0,k),power(d0,2-k))))
            eqs.append(reduce_a(poly_a))
        assert ideal_rank(eqs)==9
        a,b=V.get((2,),K.zero),V.get((1,),K.zero)
        assert a
        third= -Q.get((2,),K.zero)/Q.LC+b/a
        v=ev(Q,T(third))
        assert v
        return norm(a),norm(v.LC),norm(Hdet.LC),reverse(),both_raw()

    p=113
    zs=[z for z in range(p) if D(z)%p==0]
    assert zs==[7,21,57,93,107] and 132%p
    res=[]
    for z in zs:
        _,_,E=db(p,z)
        assert E.degree()==3
        rows=[]
        for fac,m in S.factor_list(E)[1]:
            assert m==1 and fac.is_irreducible
            K=FiniteExtension(fac.monic())
            assert K.is_Field
            rows.append((fac.degree(),)+check(p,z,K,K.generator))
        res.append((z,sorted(rows)))
    assert res==[(7,[(3,44,61,48,3,(74,25,6,10,0))]),(21,[(3,48,40,98,3,(76,27,6,10,0))]),
                 (57,[(3,98,108,101,3,(39,99,6,10,0))]),(93,[(3,92,15,112,3,(2,48,6,10,0))]),
                 (107,[(1,67,69,54,3,(49,57,6,10,0)),(2,43,2,21,3,(56,54,6,10,0))])]
    print("same-clock raw9/living10: both-live and mixed norms; rank-nine mixed quotients; both-raw 6/10 gcds",res)


if '--proper-nonlocal-lobatto-equal-live10' in args:
    proper_nonlocal_lobatto_equal_live10()



def proper_nonlocal_lobatto_both_raw_early():
    """Exact raw-zero guard and both-live read after actual raw9/raw10."""
    from sympy import GF, Poly, symbols
    from sympy.polys.rings import ring
    from itertools import permutations
    X,a=symbols('X a')
    D=lambda z:132*z**5-330*z**4+300*z**3-120*z*z+20*z-1
    p=113; inv=lambda t:pow(int(t)%p,-1,p)
    P=lambda f:Poly(f,X,modulus=p)
    m=lambda a,b:int(a)*inv(b)%p
    h=inv(2)
    Q=P(5*X**2-5*X+1); B=P(X*X*(X-1)**2)
    J=lambda f:P(sum(int(c)*inv(i[0]+1)*X**(i[0]+1) for i,c in f.terms()))
    p1=B*P(X-h); p2=P(X)*p1
    W0=P(X*X*(X-1)*(X-h))
    res=[]
    zs=[u for u in range(p) if D(u)%p==0]
    assert zs==[7,21,57,93,107] and 132%p
    for z in zs:
        F=P(z*X*D(z*X))
        f=F.rem(Q); fb=int(f.eval(h)); b=int(f.nth(1))
        k=m(-1,75*(10*fb-b))
        T=P(X-1)*(P(-25*k*b)+P(m(-2,3)-500*k*fb)*P(X-h))
        assert T.nth(0)==0
        H=J(p1)-k*F
        dd=(H-W0*T).exquo(P(X*(X-1))*Q)
        N=J(p2)-m(J(p2).eval(1),J(F).eval(1))*J(F)
        G=dd*Q
        assert G.degree()==4 and G.gcd(P(X*(X-1)*(X-h))).degree()==0
        R=(N*P(X**3*(X-1)**2).invert(G)).rem(G)
        res.append((z,int(k)%p,dd.degree(),int(R.nth(3))%p))
    assert res==[(7,32,2,103),(21,37,2,4),(57,60,2,77),(93,35,2,38),(107,25,2,64)]
    print("both raw9/10: numerical-zero raw11 is incompatible with the true seventh fit",res)

    T,av=ring('a',GF(p))
    def ypadd(f,g):
        r0=[(f[i] if i<len(f) else T.zero)+(g[i] if i<len(g) else T.zero) for i in range(max(len(f),len(g)))]
        while r0 and not r0[-1]: r0.pop()
        return r0
    def ypsc(k,p):return ypadd([],[k*q for q in p])
    def ypmul(f,g):
        if not f or not g:return []
        r0=[T.zero]*(len(f)+len(g)-1)
        for i,w in enumerate(f):
            for j,v in enumerate(g):r0[i+j]+=w*v
        return ypadd([],r0)
    def ypval(f,g):
        r0=[]
        for a in f[::-1]:r0=ypadd(ypmul(r0,g),[a])
        return r0
    def coeff(g):return [T(int(g.nth(i))) for i in range(g.degree()+1)]
    def gcd(a,b):
        while b:a,b=b,a.rem(b)
        return a.monic() if a else a
    res=[]
    roots=[u for u in range(p) if D(u)%p==0]
    assert roots==[7,21,57,93,107] and 132%p
    for z in roots:
        F=P(z*X*D(z*X)); f=F.rem(Q); fb=int(f.eval(h)); b=int(f.nth(1))
        n=(J(p2)-int(J(p2).eval(1))*inv(J(F).eval(1))*J(F)).exquo(B)
        W=(6*n+24*int(n.eval(h))*P(X*(X-1))).exquo(P(X-h))
        u2,u1,u0=[int(W.nth(i))%p for i in (2,1,0)]
        fr=u0*inv(u2+u1)%p
        F4=F.exquo(P(X*(X-1)))
        eq=Poly(sum(int(F4.nth(i))*x for i,x in enumerate(
                                [a+2*fr,-fr*(a+fr-1),fr**2*(a-2),-fr**2*(a*fr-fr+1),-fr**2*(2*a*fr+a-2*fr)])),a,modulus=p)
        assert eq.degree()==1
        ss= -int(eq.nth(0))*inv(eq.LC())%p
        pp=fr*(1-ss)%p
        assert ss!=1 and pp
        L=P(X*X-ss*X+pp)
        qfr=F4.rem(L)
        kr=(ss-1)**2*(ss+2*fr)*inv(6*int(qfr.nth(1)))%p
        assert kr and (B-6*kr*F4).rem(L).is_zero
        T2=P(X-1)*(P(-25*kr*b)+P(-2*inv(3)-500*kr*fb)*P(X-h))
        K2=(J(p1)-kr*F-W0*T2).exquo(P(X*(X-1))*Q)
        assert K2.degree()==2
        K2=K2.monic()
        Ph=W0+inv(10*int(K2.eval(1)))*Q*K2
        assert Ph.degree()==4
        # Three tail moments and the actual E8 minor; this time both early roots are living.
        Ly=P(X*X+(z*ss-2)*X+(1-z*ss+z*z*pp))
        wt=P(X*(1-X)*(X-1+z))*Ly
        II=[sum((T(int(c))*inv(i+j+1) for (i,),c in wt.terms()),T.zero) for j in range(7)]
        Acols=[II[j+4]*inv(5)-av*II[j+3]*inv(2)+av*av*II[j+2]*inv(3) for j in range(3)]
        Bcols=[II[j+3]-av*II[j+2] for j in range(3)]
        Ccols=[II[j+2]-av*II[j+1] for j in range(3)]
        det2=lambda U,V,i,j:U[i]*V[j]-U[j]*V[i]
        H=Acols[0]*det2(Bcols,Ccols,1,2)-Bcols[0]*det2(Acols,Ccols,1,2)+Ccols[0]*det2(Acols,Bcols,1,2)
        de=det2(Bcols,Ccols,0,1); bb=det2(Acols,Ccols,0,1); cc=det2(Bcols,Acols,0,1)
        assert H.degree()==3
        DStar=P(D(X)).exquo(P(X-1+z))
        Dsa=sum((T(int(c))*av**i for (i,),c in DStar.terms()),T.zero)
        ma=[T.zero,T.zero,av*av*inv(12),-av*inv(8),T(inv(20))]
        late=ypadd(ypsc(4*de*Dsa,ma),ypsc(-4*de*av**4*inv(120),coeff(DStar)))
        late=ypadd(late,ypsc(-Dsa,ypmul(ypmul([T.zero,T.one],[-av,T.one]),[cc,bb])))
        S8=ypmul(coeff(P(X*(X-1))*L),ypval(late,[T.one,T(-z)]))
        G6=ypmul(coeff(Q*P(X-1)*K2),[(av-1)*inv(z),T.one])
        PL=coeff(Ph); ii=inv(Ph.LC())
        def ry(f):
            r0=f[:]
            while len(r0)>=5:r0=ypadd(r0,ypsc(-r0[-1]*ii,[T.zero]*(len(r0)-5)+PL))
            return [r0[i] if i<len(r0) else T.zero for i in range(4)]
        C4=[ry(q) for q in (S8,G6,[T.zero]+G6,[T.zero,T.zero]+G6)]
        D8=T.zero
        for perm in permutations(range(4)):
            term=T((-1)**sum(perm[i]>perm[j] for i in range(4) for j in range(i+1,4)))
            for j,i in enumerate(perm):term*=C4[j][i]
            D8+=term
        gg=gcd(H,de*D8)
        res.append((z,fr,int(eq.LC())%p,ss,pp,kr,Ph.degree(),H.degree(),D8.degree(),gg.degree()))
    assert res==[(7,60,80,79,66,73,4,3,10,0),(21,85,34,21,108,22,4,3,10,0),
                                                        (57,35,77,58,39,54,4,3,10,0),(93,68,105,111,91,76,4,3,10,0),
                                                        (107,84,53,49,36,62,4,3,10,0)]
    print("both raw9/10, both live11/12: exact early pair and degree-three pole gcds",res)


if '--proper-nonlocal-lobatto-both-raw-early' in args:
    proper_nonlocal_lobatto_both_raw_early()


def proper_nonlocal_eight_anchored_eight_heads():
    """Exact finite checks of the eight-anchor, eight-effective-head nonlocal phase."""
    from itertools import permutations
    from math import prod
    import sympy as S

    p=113
    X=S.symbols('X')
    inv=lambda x:pow(int(x)%p,-1,p)
    D=lambda x:132*x**5-330*x**4+300*x**3-120*x**2+20*x-1
    poly=lambda f:S.Poly(f,X,modulus=p)
    J=lambda f:poly(sum(int(c)*inv(i+1)*X**(i+1) for (i,),c in f.terms()))
    h=inv(2)
    B=poly(X**2*(X-1)**2)
    Q=poly(5*X**2-5*X+1)
    p1=B*poly(X-h)
    roots=[z for z in range(p) if D(z)%p==0]
    assert roots==[7,21,57,93,107] and all(poly(D(X)).diff().eval(a) for a in roots)
    early=[]
    proper=[]
    for z in roots:
        F=poly(z*X*D(z*X))
        fr=F.rem(Q)
        fb=int(fr.eval(h)); b=int(fr.nth(1))
        d=inv(z)
        assert F.eval(d)==1 and d not in (0,1,h) and Q.eval(d)
        N=J(poly(X)*p1)
        JF=J(F)
        assert JF.eval(1)
        n=(N-JF.mul_ground(int(N.eval(1))*inv(JF.eval(1)))).exquo(B)
        assert n.degree()==3
        E=4*(d-h)+d**3*(d-1)**3*(25*b+500*fb*(d-h))
        kap=d**3*(d-1)**3*inv(6)
        T=(d-1)*(-25*kap*b+(-2*inv(3)-500*kap*fb)*(d-h))
        cubic=6*n-poly(X**2*(X-1))
        early.append((E%p,T%p,int(cubic.eval(d))%p))
        proper.extend(int(cubic.eval(r*inv(z)%p))%p for r in roots if r!=z)
    assert early==[(46,55,24),(43,14,38),(47,11,81),(31,93,41),(103,42,112)]
    assert len(proper)==20 and all(proper)

    # Hence no residue of a true repeated 11/12 proper or unit clock is missed.
    # Direct ordinary cardinal weights at the effective seven Lobatto sites.
    beta={}
    for r in roots:
        L=poly(S.prod(X-s for s in [0,1]+[q for q in roots if q!=r]))
        assert L.eval(r)
        beta[r]=r*int(J(L).eval(1))*inv(L.eval(r))%p
        assert beta[r]
    assert all((a-2*u)%p and (2*u-a)%p for a in roots for u in roots if a!=u)

    # The fifth label (n/d) is either the unit or the true affine raw VA root.
    bank=[[],[]]
    for a,u,t,q,s in permutations(roots):
        Ju=(1-u)**3*(s-u)**3
        Jt=(1-t)**3*(s-t)**3
        partu=beta[u]*(a-2*u)*Ju*(u-a)*(u-t)*(u-q)
        partt=beta[t]*(2*t-a)*Jt*(t-a)*(t-u)*(t-q)
        for i,(n,d) in enumerate([(0,1),(a*u*t,u*t+(a-u)*(a-t))]):
            bank[i].append((partu*(d*u-n)+partt*(d*t-n))%p)
    out=[(len(b),prod(b)%p) for b in bank]
    assert out==[(120,97),(120,95)]
    print("eight-anchor/eight-head early units",early,"proper pairs",len(proper),"product",prod(proper)%p)
    print("five late h-pools: unit checkpoint, affine raw checkpoint",out)


if '--proper-nonlocal-eight-anchored-eight-heads' in args:
    proper_nonlocal_eight_anchored_eight_heads()
