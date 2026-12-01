"""Exact last-pair two-quotient norm when r is the third-last receiver."""
from flint import fmpz_mpoly_ctx
from itertools import permutations
from math import prod
import sympy as S

def log(*a):print(*a)
p,s,q,x,X=S.symbols('p s q x X')
Q=S.Rational
G=lambda x:x**5-5*x**4/2+Q(25,11)*x**3-Q(10,11)*x*x+Q(5,33)*x-Q(1,132)
H=lambda x:x**4-2*x**3+Q(4,3)*x*x-x/3+Q(1,42)
I=lambda h:S.Poly(h,X).integrate().as_expr()
d=S.cancel((H(p)*G(s)-H(s)*G(p))/(s-p))
m0=S.expand(d*(X-p)*G(X)+G(s)*(G(p)*H(X)-H(p)*G(X)))
M=S.cancel(m0/((X-p)*(X-s)))
d0=S.Poly(M,X).nth(4)
assert S.cancel(d-d0)==0
r0=1-s; ell=1-x; t=1-q
J=lambda u:u**5/5-r0*u**4/2+r0*r0*u**3/3
R0=S.cancel((G(ell)*(J(t)-t*t*(t-r0)**2*(t-ell))-G(t)*J(ell))/(t-ell))
assert R0.is_polynomial(q,x,p,s)
E=S.Poly(R0,q,x,p,s,domain=S.QQ).clear_denoms()[1].primitive()[1]
M=S.Poly(M,X,p,s,domain=S.QQ).clear_denoms()[1].primitive()[1]
cx=fmpz_mpoly_ctx.get(('p','s'))
pp,ss=cx.gens()
one=cx.constant(1); zero=cx.constant(0)
def fm(a):
    c=S.Poly(a,p,s,domain=S.QQ).clear_denoms()[1].primitive()[1]
    return cx.from_dict({(i,j):int(v)for (i,j),v in c.terms()})
mu=[cx.from_dict({(j,k):int(v)for (i,j,k),v in M.terms() if i==z})for z in range(5)]
d=mu[-1]
assert fm(d0)*d.leading_coefficient()==d*fm(d0).leading_coefficient()
gds=[pp,ss,pp-1,ss-1,pp-ss,fm(G(p)),fm(G(s)),d]
assert E.degree_list()==(4,5,0,2) and len(E.terms())==82
# Replace both unknown roots by d times their true primitive clock, so no
# division occurs in this double finite-free quotient over Z[p,s].
mq=[mu[i]*d**(3-i) for i in range(4)] +[one]
Z4=(zero,)*4;O4=(one,zero,zero,zero)
q4=(zero,one,zero,zero)
def v4(a):return (a,zero,zero,zero)
def a4(a,b):return tuple(x+y for x,y in zip(a,b))
def s4(a,b):return tuple(x-y for x,y in zip(a,b))
def c4(a,k):return tuple(x*k for x in a)
def m4(a,b):
    w=[zero]*7
    for i,u in enumerate(a):
      if u:
        for j,v in enumerate(b):
          if v:w[i+j]+=u*v
    for k in range(6,3,-1):
        if w[k]:
            for i,u in enumerate(mq[:-1]):w[k-4+i]-=w[k]*u
    return tuple(w[:4])
def norm(a,mm,plus,scale,times,z,o,powr):
    # Leibniz determinant of multiplication by a on the actual monic quotient.
    dim=len(a)
    c=[times(a,b)for b in powr[:dim]]
    ret=z
    for p in permutations(range(dim)):
        v=o
        for i,r in enumerate(p):v=mm(v,c[i][r])
        ret=plus(ret,scale(v,(-1)**sum(p[i]>p[j] for i in range(dim)for j in range(i+1,dim))))
    return ret
qpow=[O4]
for i in range(E.degree(q)+1):qpow.append(m4(qpow[-1],q4))
# Monic companion cubic: exact synthetic division of M_scaled(Z) by (Z−Q).
mc=[Z4]*4; w=Z4
for k in range(4,-1,-1):
    if k<4:mc[k]=w
    w=a4(v4(mq[k]),m4(q4,w))
assert w==Z4 and mc[-1]==O4
Z3=(Z4,)*3;O3=(O4,Z4,Z4);X3=(Z4,O4,Z4)
def a3(a,b):return tuple(a4(x,y)for x,y in zip(a,b))
def v3(a):return (a,Z4,Z4)
def c3(a,k):return tuple(c4(x,k)for x in a)
def m3(a,b):
    w=[Z4]*5
    for i,u in enumerate(a):
      if any(u):
        for j,v in enumerate(b):
          if any(v):w[i+j]=a4(w[i+j],m4(u,v))
    for k in range(4,2,-1):
        if any(w[k]):
            for i,u in enumerate(mc[:-1]):w[k-3+i]=s4(w[k-3+i],m4(w[k],u))
    return tuple(w[:3])
xpow=[O3]
for j in range(E.degree(x)+1):xpow.append(m3(xpow[-1],X3))
co={}
for (i,j,k,m),v in E.terms():co.setdefault((i,j),{})[(k,m)]=int(v)
dp=[d**i for i in range(E.degree(q)+E.degree(x)+1)]
target=Z3
for (i,j),v in co.items():
    c=cx.from_dict(v)*dp[E.degree(q)+E.degree(x)-i-j]
    target=a3(target,m3(v3(c4(qpow[i],c)),xpow[j]))
def strip(vals):
    out=list(vals)
    ns=[]
    for a in gds:
        k=0
        while any(out):
            res=[divmod(v,a) for v in out]
            if any(r for q,r in res):break
            out=[q for q,r in res];k+=1
        ns.append(k)
    return out,ns
flat,ads=strip([u for row in target for u in row])
target=tuple(tuple(flat[i:i+4])for i in (0,4,8))
assert ads==[0,0,0,0,0,1,1,2]
nq=norm(target,m4,a4,c4,m3,Z4,O4,xpow)
a,bs=strip(nq)
assert bs==[0,0,0,0,0,0,0,9]
qnorm=norm(tuple(a),lambda x,y:x*y,lambda x,y:x+y,lambda x,k:x*k,m4,zero,one,qpow)
a,cs=strip([qnorm])
qnorm=a[0]
assert cs==[0,0,0,0,0,0,0,21]
assert qnorm.degrees()==(48,72) and len(qnorm.to_dict())==3577
content,fs=qnorm.factor()
assert qnorm==content*prod(f**m for f,m in fs)
F,mu=fs[0]
assert len(fs)==1 and mu==1 and F.degrees()==(48,72)
print('original distinct first-two norm: live bidegree (48,72)')
