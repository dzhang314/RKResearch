#!/usr/bin/env python3
"""Exact characteristic-zero elimination for one interposed exterior head."""
from itertools import combinations, permutations
from math import prod
from sys import argv

assert argv[1:] in ([], ["direct"])
direct = bool(argv[1:])
if direct:
    from flint import fmpq_mpoly_ctx
    C = fmpq_mpoly_ctx.get(("a", "x", "w"))
    ar, xr, wr = C.gens()
    class Rat:
        def __init__(self, n=0, d=1):
            if isinstance(n, Rat):
                assert d == 1
                self.n, self.d = n.n, n.d
                return
            n, d = C.constant(n) if isinstance(n, int) else n, C.constant(d) if isinstance(d, int) else d
            assert d
            if not n:
                self.n, self.d = C.constant(0), C.constant(1)
            else:
                g = n.gcd(d)
                n, d = n // g, d // g
                c = d.leading_coefficient()
                self.n, self.d = n / c, d / c
        def __neg__(self): return Rat(-self.n, self.d)
        def __add__(self, q): q = Rat(q); return Rat(self.n*q.d+q.n*self.d,self.d*q.d)
        __radd__ = __add__
        def __sub__(self,q): return self+-Rat(q)
        def __rsub__(self,q): return Rat(q)+-self
        def __mul__(self,q): q = Rat(q); return Rat(self.n*q.n,self.d*q.d)
        __rmul__ = __mul__
        def __truediv__(self,q): q = Rat(q); return Rat(self.n*q.d,self.d*q.n)
        def __rtruediv__(self,q): return Rat(q)/self
        def __pow__(self,k): return Rat(self.n**k,self.d**k)
        def __bool__(self): return bool(self.n)
        def __eq__(self,q): q=Rat(q); return self.n*q.d==q.n*self.d
    a, x, w = map(Rat, (ar, xr, wr))
    zero, one = Rat(0), Rat(1)
    def sparse(p): return p.to_dict()
    def num(r): return r.n
    def const(c): return C.constant(c)
    def exact_div(f, g):
        q, r = divmod(f, g)
        assert not r
        return q
else:
    from sympy.polys.fields import field
    from sympy.polys.domains import QQ
    F,a,x,w = field("a,x,w", QQ)
    ar,xr,wr = (t.numer for t in (a,x,w))
    zero,one = F.zero,F.one
    def sparse(p): return p.to_dict()
    def num(r): return r.numer
    def const(c): return F.ring(c)
    def exact_div(f,g): return f.exquo(g)

b=(5*a-3)/(5*(2*a-1))
S=(a,b,one)
s1=sum(S)
s2=sum(v*t for v,t in combinations(S,2))
s3=prod(S)
def integral(t):
    if direct:
        coeff=[zero, one]
        for r in S:
            cc=[zero]*(len(coeff)+1)
            for j,k in enumerate(coeff): cc[j]-=r*k; cc[j+1]+=k
            coeff=cc
        return sum(k*t**(j+1)/(j+1) for j,k in enumerate(coeff))
    return t**5/5-s1*t**4/4+s2*t**3/3-s3*t**2/2

assert integral(one)==zero
assert integral(a)==-a**3*(a-1)**3/(10*(2*a-1))
assert integral(b)==-(5*a-3)**3*(5*a-2)**3/(31250*(2*a-1)**5)

def moments(ts, rhs):
    if direct:
        M=[[t**k for t in ts]+[v] for k,v in enumerate(rhs,1)]
        for i in range(len(M)):
            for j in range(i+1,len(M)):
                u=M[j][i]/M[i][i]
                for k in range(i+1,len(M)+1): M[j][k]-=u*M[i][k]
        out=[zero]*len(M)
        for i in range(len(M)-1,-1,-1):
            out[i]=(M[i][-1]-sum(M[i][k]*out[k] for k in range(i+1,len(M))))/M[i][i]
        return tuple(out)
    values=[]
    for j,t in enumerate(ts):
        others=ts[:j]+ts[j+1:]
        card=[one]
        for r in others:
            co=[zero]*(len(card)+1)
            for k,v in enumerate(card): co[k]-=r*v; co[k+1]+=v
            card=co
        values.append(sum(v*m for v,m in zip(card,rhs))/(t*prod(t-r for r in others)))
    return tuple(values)

def fit(ts,ds,t):
    if direct:
        # Newton divided differences; no Lagrange cardinal in this mode.
        dd=list(ds)
        for i in range(1,len(ts)):
            for j in range(len(ts)-1,i-1,-1): dd[j]=(dd[j]-dd[j-1])/(ts[j]-ts[j-i])
        val=dd[-1]
        for i in range(len(ts)-2,-1,-1): val=dd[i]+(t-ts[i])*val
        return val
    return sum(v*prod((t-u)/(r-u) for u in ts if u!=r) for r,v in zip(ts,ds))

def entries(mode):
    P,Q,R=((one,a,b),(a,one,b),(a,b,one))[mode]
    e=P**3/6
    DA=w if mode==0 else a**3/6
    DB=DA*(integral(b)/integral(a))*((a-1)*(a-x))/((b-1)*(b-x))
    U,V=((DA,DB),(w,DB),(DB,w))[mode]
    ts=(P,Q,R); ds=(e,U,V)
    if direct:
        t,h0=moments((P,Q),(Q**2/2,Q**3/3+U))
    else:
        t=(Q**3/6-U)/(P*(Q-P)); h0=Q/2-P*t/Q
    L=lambda z:fit((P,Q),(3*P/2,P+Q+Q**3*(Q-2*P)/(12*U)),z)
    H=lambda z:fit((P,Q),(P/2,h0+t*e/U),z)
    Y=moments(ts,(R**2/2,R**3/3+V,R**4/4+V*L(R)))
    E=moments(ts,(zero,one,L(x)))
    Kp=P**2/2; Kq=h0*Q+t*e*P/U
    Kx=x*H(x)+sum(v*d*(z-x) for z,d,v in zip(ts,ds,E))
    Kr=fit((P,Q,x),(Kp,Kq,Kx),R)
    f=sum(d*tap for d,tap in zip(ds,Y))-V*H(R)
    g=sum(d*z*tap for d,z,tap in zip(ds,ts,Y))-V*Kr
    return num(f),num(g)

def coefficients(p):
    # Same immutable padded width even if specialization drops degree.
    entries=[{}, {}, {}]
    for (i,j,k),v in sparse(p).items():
        assert 0<=k<=2
        entries[k][i,j,0]=v
    if direct: return tuple(C.from_dict(v) for v in entries)
    return tuple(F.ring.from_dict(v) for v in entries)

def res(f,g):
    c,b,a=coefficients(f); q,e,d=coefficients(g)
    if not direct: return (a*q-c*d)**2-(a*e-b*d)*(b*q-c*e)
    rows=((a,b,c,const(0)),(const(0),a,b,c),(d,e,q,const(0)),(const(0),d,e,q))
    return sum((-1)**sum(s[i]>s[j] for i,j in combinations(range(4),2)) *
               prod(rows[i][s[i]] for i in range(4)) for s in permutations(range(4)))

ll=1250*ar**8-9000*ar**7+26100*ar**6-37600*ar**5+29850*ar**4-13560*ar**3+3464*ar**2-456*ar+24
mm=1250*ar**8-6000*ar**7+6600*ar**6+380*ar**5-4680*ar**4+2976*ar**3-730*ar**2+60*ar
rr=625*ar**8-250*ar**7-1125*ar**6+1055*ar**5-140*ar**4-129*ar**3+36*ar**2
T=ll*xr**2+mm*xr+rr
fac=(125*ar**6-75*ar**5-420*ar**4+605*ar**3-294*ar**2+51*ar-1)
assert mm**2-4*ll*rr==-4*ar**2*(ar-1)**2*(5*ar-3)**2*(5*ar-2)**2*(5*ar**2-5*ar+1)*fac


Z=(10*ar-5)*xr-(5*ar-3)
L=xr-ar
pref=(ar-1)**2*(5*ar-2)**6
extra=(5*ar-3)**12*(10*ar**2-10*ar+3)**4
targets=(ar**12*pref*extra*Z**4*L**2,
         pref*extra*Z**4*L**2,
         pref*Z**2*L**2)
for mode,Q in enumerate(targets):
    f,g=entries(mode)
    R=res(f,g)
    c=exact_div(R,Q*T**2)
    assert set(sparse(c))=={(0,0,0)} and sparse(c)[0,0,0]
    print("Padded (2,2) determinant",mode,"equals a nonzero rational unit times its guarded factors and T^2.")
print("Factored discriminant identity verified over Q[a].")

