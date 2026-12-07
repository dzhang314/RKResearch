"""Exact complete (9,11) and (10,11) neutral nonfixed-host exclusions.

All arithmetic uses the full stationary-cubic quotient over F_283;
every evaluated Euclidean coefficient inverse is checked to be a unit.
"""
from itertools import combinations
from functools import reduce

p = 283

def mod(x):
    return x % p

def trim(a):
    a = [x % p for x in a]
    while len(a) > 1 and not a[-1]:
        a.pop()
    return a

def add(a, b):
    return trim([(a[i] if i < len(a) else 0)
                 + (b[i] if i < len(b) else 0)
                 for i in range(max(len(a), len(b)))])

def scale(a, c):
    return trim([x*c for x in a])

def sub(a, b):
    return add(a, scale(b, -1))

def mul(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] = (c[i+j]+x*y) % p
    return trim(c)

def divide(a, b):
    a = trim(a)
    q = [0]*max(1, len(a)-len(b)+1)
    while any(a) and len(a) >= len(b):
        k = (a[-1]*pow(b[-1], -1, p)) % p
        d = len(a)-len(b)
        q[d] = k
        a = sub(a, [0]*d+scale(b, k))
    return trim(q), a

def ev(a, x):
    return reduce(lambda v, y: (v*x+y) % p, a[::-1], 0)

def hull(roots):
    return reduce(lambda f, x: mul(f, [-x, 1]), roots, [1])

def J(a, x):
    return sum(v*pow(i+1, -1, p)*pow(x, i+1, p)
               for i, v in enumerate(a)) % p

def det3(A):
    a, b, c = A
    return (a[0]*(b[1]*c[2]-b[2]*c[1])
            - a[1]*(b[0]*c[2]-b[2]*c[0])
            + a[2]*(b[0]*c[1]-b[1]*c[0])) % p

R = tuple(y for y in range(p)
          if ev([-1, 20, -120, 300, -330, 132], 1-y) == 0)
assert R == (69, 106, 142, 178, 215) and 0 not in R and 1 not in R
assert 132 % p and 5 % p
guard_product = bary_lead_product = ten_lead_product = 1
fixed_guard_product = 1
count = host_guards = bary_leaders = ten_leaders = 0
res_leaders = second_bary = 0
for roots in combinations(R, 3):
    others = [(1-x) % p for x in R if x not in roots]
    P = hull([(1-x) % p for x in roots])
    H = hull(roots)
    G = trim([(i+2)*x for i, x in enumerate(H)])

    def red(a):
        return divide(a, G)[1]

    Z, O = [0], [1]
    host, K = red([0,1]), red([1,-1])

    def ea(a, b):
        return red(add(a,b))

    def es(a, b):
        return red(sub(a,b))

    def ec(a, c):
        return red(scale(a,c))

    def em(a, b):
        return red(mul(a,b))

    def ep(a, n):
        return reduce(em, [a]*n, O)

    def pe(f, a):
        return reduce(lambda v,x: ea(em(v,a),[x]), f[::-1], Z)

    def norm(a):
        cols = [red([0]*j+a) for j in range(3)]
        cols = [c+[0]*(3-len(c)) for c in cols]
        return det3(list(zip(*cols)))

    def ei(a):
        assert norm(a), ('nonunit pivot',roots,a)
        r,s,t,u = G,a,Z,O
        while any(s):
            q,rr = divide(r,s)
            r,s,t,u = s,rr,u,sub(t,mul(q,u))
        assert len(r)==1 and r[0]
        v = red(scale(t,pow(r[0],-1,p)))
        assert em(v,a)==O
        return v

    SZ, SO, S = [Z], [O], [Z,O]

    def st(a):
        while len(a)>1 and not any(a[-1]):
            a.pop()
        return a

    def sal(a):
        return [[x % p] for x in a]

    def sz(a):
        return not any(any(x) for x in a)

    def sa(a,b):
        return st([ea(a[i] if i<len(a) else Z,b[i] if i<len(b) else Z)
                   for i in range(max(len(a),len(b)))])

    def ss(a,c):
        return st([em(x,c) for x in a])

    def sw(a,b):
        return sa(a,ss(b,[-1]))

    def sm(a,b):
        c=[Z]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                if any(x) and any(y):
                    c[i+j]=ea(c[i+j],em(x,y))
        return st(c)

    def sd(a,b):
        a=st(list(a))
        c=ei(b[-1])
        q=[Z]*max(1,len(a)-len(b)+1)
        while not sz(a) and len(a)>=len(b):
            d=len(a)-len(b)
            k=em(a[-1],c)
            q[d]=k
            a=sw(a,[Z]*d+ss(b,k))
        return st(q),a

    def sg(a,b):
        while not sz(b):
            a,b=b,sd(a,b)[1]
        return ss(a,ei(a[-1]))

    def divexact(a,b):
        q,r=sd(a,b)
        assert sz(r),('nonzero remainder',roots,a,b)
        return q

    def ssum(xs):
        return reduce(sa,xs,SZ)

    def sprod(xs):
        return reduce(sm,xs,SO)

    def spow(a,n):
        return sprod([a]*n)

    def sdet(M):
        if not M:
            return SO
        return ssum(ss(sm(v,sdet([row[:j]+row[j+1:] for row in M[1:]])),
                       [(-1)**j]) for j,v in enumerate(M[0]))

    def cof(M):
        return [ss(sdet([row[:j]+row[j+1:] for row in M]),[(-1)**j])
                for j in range(len(M[0]))]

    def dot(a,b):
        return ssum(sm(x,y) for x,y in zip(a,b))

    def Mval(v,x):
        # Value at X=x of (X-s)(X-2s) sum_i v_i(s) X**i.
        return sm(sal([x*x,-3*x,2]),
                  dot(v,[[[pow(x,i,p)]] for i in range(len(v))]))

    # Linear barycentric functionals of the entire early model hull.
    hp=pe(H,host)
    Dz=es(ec(hp,6),ep(host,3))
    Nz=em(host,es(ec(hp,3),
                  em(ep(host,2),es([sum(roots)%p],ec(host,2)))))
    pk=pe(P,K)
    full=[0,1]+[(1-x)%p for x in R]
    assert len(set(full))==7
    fs=[(1-x)%p for x in roots]
    Pder=[(i+1)*P[i+1]%p for i in range(3)]

    def cardinal_weight(x):
        f=hull([r for r in full if r!=x])
        assert ev(f,x)
        return J(f,1)*pow(ev(f,x),-1,p)%p

    br=[ec(em(ep(es([rho],host),2),es(Nz,ec(Dz,rho))),
           cardinal_weight(x)*rho*rho*ev(Pder,x)%p)
        for rho,x in zip(roots,fs)]

    def Psi_eval(values,j):
        return sw(ss(values[0],br[0]),ss(values[j],br[j]))

    def B(i,n):
        return es(ec(br[0],pow(fs[0],n,p)),
                  ec(br[i+1],pow(fs[i+1],n,p)))

    for a,b in (others,others[::-1]):
        ai=[J([0]*j+P,a) for j in range(3)]
        bi=[J([0]*j+P,b) for j in range(3)]
        da=(ai[2]-a*ai[1])%p
        pa=ev(P,a)
        p0=P[0]
        for f in (a,pa,p0,ai[1],da):
            assert f
            fixed_guard_product=fixed_guard_product*f%p
        k=((ai[2]*bi[1]-ai[1]*bi[2])*pow(pa*a*da%p,-1,p))%p
        g=[(v-k*pa*pow(a,j,p))%p for j,v in enumerate(bi)]
        r=g[1]*pow(ai[1],-1,p)%p
        c0=(g[0]-r*ai[0])*pow(p0,-1,p)%p
        assert (g[2]-r*ai[2])%p==0

        def moment(x,n):
            return pow(x,n+1,p)*pow(n+1,-1,p)%p

        # Rows L0..L3, Psi1,Psi2, Lambda (row 6) on X**n.
        def L(i,n):
            ma,ya=moment(a,n),moment(a,n+1)
            mb,yb=moment(b,n),moment(b,n+1)
            if i==0:
                return st([es(ec(em(pk,K),ya),ec(ep(K,n),ai[2])),
                           ea(ec(pk,-2*ya),ec(ep(K,n),2*ai[1]))])
            if i==1:
                return st([es(ec(K,ai[1]),[ai[2]]) if n==0 else Z,
                           es(ec(es(ec(K,ma),[ya]),2*p0),
                              es(ec(K,2*ai[0]),[2*ai[1]])
                              if n==0 else Z)])
            if i==2:
                return [[(yb-r*ya-k*pow(a,n+1,p))%p]]
            if i==3:
                return [[(mb-r*ma-k*pow(a,n,p)-(c0 if n==0 else 0))%p]]
            if i in (4,5):
                return [B(i-4,n)]
            assert i==6
            I=sal([ai[2],-2*ai[1]])
            Kt=[K,[p-2]]
            T=[Z,[2]]
            J0=[ec(em(pk,K),p0*ma%p)]
            V=[es([ai[2]],ec(K,ai[1])),
               es(ec(K,2*ai[0]),[2*ai[1]])]
            # P0*Pk*K*tau*(K-tau)*JM
            # -Pk*(K-tau)*V*M(0)-P0*tau*I*M(K).
            return sw(sw(sprod([J0,T,Kt]),
                         ss(sm(Kt,V),pk) if n==0 else SZ),
                      ss(sm(T,I),ec(ep(K,n),p0)))

        def basis(i,n):
            return [ssum([L(i,j+2),ss(sm(S,L(i,j+1)),[-3]),
                          ss(sm(spow(S,2),L(i,j)),[2])])
                    for j in range(n)]

        for x in fs:
            v=norm(es(K,[2*x]))
            assert v
            guard_product=guard_product*v%p
            host_guards+=1

        # (9,11): two-row cross product and genuine c6 quadratic.
        rootfac=sm(S,[ec(K,-pow(2,-1,p)),O])
        cross=cof([basis(0,3),basis(1,3)])
        v=[divexact(f,rootfac) for f in cross]
        assert all(len(f)<=5 for f in v)
        U=dot(basis(2,3),v)
        W=dot(basis(3,3),v)
        vals=[sm(Mval(v,x),sw(ss(W,[x]),U)) for x in fs]
        v0,v1,v2=v
        g0=sal([0,0,-p0])
        g1=sal([0,-p0,-P[1]])
        g2=sal([p0,P[1],P[2],2])
        res=sw(spow(sw(sm(v2,g0),sm(v0,g2)),2),
               sm(sw(sm(v2,g1),sm(v1,g2)),
                  sw(sm(v1,g0),sm(v0,g1))))
        P2=sm(sal(P),sal(P))
        q9=[divexact(f,P2) for f in (res,Psi_eval(vals,1),
                                     Psi_eval(vals,2))]
        assert [len(f)-1 for f in q9]==[8,6,6]
        res_leaders += int(bool(norm(q9[0][-1])))
        for q in q9[1:]:
            v0=norm(q[-1])
            assert v0
            bary_lead_product=bary_lead_product*v0%p
            bary_leaders+=1
        ix=2 if roots==(69,142,215) and (a,b)==(106,178) else 1
        second_bary += int(ix==2)
        assert sg(q9[0],q9[ix])==SO, ('nine-eleven gcd',roots,a,b)

        # (10,11): four equations on cubic coefficients. The exact
        # kernel P was proved algebraically in the text. We also check
        # it here independently before the saturated rank minors.
        E=[basis(i,4) for i in (6,3,4,5)]
        assert all(sz(dot(row, [[[c]] for c in P])) for row in E)
        raw=[cof([E[i] for i in rows])[3]
             for rows in combinations(range(4),3)]
        q10=[divexact(f,sal(P)) for f in raw]
        assert [len(f)-1 for f in q10]==[5,5,5,3]
        for q in q10:
            v0=norm(q[-1])
            assert v0
            ten_lead_product=ten_lead_product*v0%p
            ten_leaders+=1
        assert sg(q10[0],q10[3])==SO, ('ten-eleven gcd',roots,a,b)
        count+=1

assert (count,fixed_guard_product,host_guards,guard_product)==(20,238,60,6)
assert (bary_leaders,bary_lead_product,res_leaders,second_bary)==(40,12,19,1)
assert (ten_leaders,ten_lead_product)==(80,252)
print('mod283 proper roots:',R)
print('20 cases; 100 fixed guards product238; 60 host guards product6')
print('(9,11): caps8,6,6; 40 barycentric leaders product12; gcd1 all20')
print('(10,11): caps5,5,5,3; 80 leaders product252; gcd1 all20')
