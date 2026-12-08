#!/usr/bin/env python3
"""Exact paired fixed-clock gates and uniform cubic sixth-row veto."""
import itertools,math
import sympy as s
from flint import nmod_poly

def need(v,label):
    if not bool(v):raise RuntimeError(label)

# Actual compensated sixth read with the already established first
# five profile, normalized v3=1, v4=-4, v5=0.
X,V,u,D,a4,a5=s.symbols("X V u D a4 a5")
sol=s.solve([u+D-(X**2-V)/2,u+2*D-(X**3-V)/3],[u,D])
need(s.expand(sol[D]-(2*X**3-3*X**2+V)/6)==0,'second moment solution')
third=s.factor(4*(sol[u]+4*sol[D]-(X**4+(X-2)*V)/4))
need(s.expand(third+(X-2)*(V+X**2*(X-2)))==0,'third moment actual factor')
a4f=(sol[u]-(1-X)*V)/4
a5f=sol[D]/2-a4f
need(s.cancel(a5f.subs(X,2))==0,'old pair tap zero')
for val in [-4,0]:
    need(s.simplify(a4f.subs({X:2,V:val})-(4+val)/12)==0,'old pair amplitude tap')
for xx,vv in [(0,0),(1,1)]:
    need(all(s.simplify(f.subs({X:xx,V:vv}))==0 for f in [sol[u],a4f,a5f]),'origin/third duplicate')
print('sixth compensated moments yield (X−2)(V+X²(X−2))=0; old-clock taps certified')

def split(pr):
    q=nmod_poly([-1,20,-120,300,-330,132],pr)
    need(q.degree()==5,'unit fixed leader')
    c,fac=q.factor();prod=nmod_poly([c],pr);roots=[]
    for f,m in fac:
        need(f.degree()==1 and m==1,'entire simple split')
        prod*=f
        roots.append((-int(f[0])*pow(int(f[1]),-1,pr))%pr)
    need(prod==q and len(roots)==5 and len(set(roots))==5,'complete fixed split')
    need(0 not in roots and 1 not in roots,'fixed interior residues')
    return sorted(roots)
def Pval(x,p,q,Z,pr):
    return math.prod((x-z)%pr for z in Z if z not in [p,q])%pr

# All distinct fixed roots are covered; no choice of embeddings tacit.
pr=131; Z=split(pr)
need(Z==[21,41,66,91,111],'fixed split 131')
prod1=prod2=1;count=0
for p,q in itertools.permutations(Z,2):
    t=p*pow(2,-1,pr)%pr
    r=(1+q)*pow(2,-1,pr)%pr
    a=(Pval(p,p,q,Z,pr)+4*Pval(t,p,q,Z,pr))%pr
    b=(Pval(q,p,q,Z,pr)+4*Pval(r,p,q,Z,pr))%pr
    need(a and b,'forward/reverse two-peer host veto')
    prod1=prod1*a%pr;prod2=prod2*b%pr;count+=1
need(count==20 and (prod1,prod2)==(105,105),'complete pair gate')
print('p131 all20 ordered fixed host pairs: forward and reverse gate products 105,105')

# In the uniform-cubic branch R-P=(X-t)(X-r)(aX+b),
# its coefficients are determined by the two actual paired reads.
pr=113;Z=split(pr);need(Z==[7,21,57,93,107],'fixed split 113')
inv=lambda z:pow(z%pr,-1,pr)
prod=guardprod=1;count=0
for p,q in itertools.permutations(Z,2):
    t=p*inv(2)%pr;r=(1+q)*inv(2)%pr
    P=lambda x:Pval(x,p,q,Z,pr)
    guards=[t,p-q,p-t,p-r,q-t,q-r,t-r,P(t),P(r)]
    need(all(v%pr for v in guards),'all actual initial clock denominators')
    Lp=(-4*P(t)-P(p))*inv((p-t)*(p-r))%pr
    Lq=(-4*P(r)-P(q))*inv((q-t)*(q-r))%pr
    a=(Lp-Lq)*inv(p-q)%pr
    b=(Lp-a*p)%pr
    need(a,'unit actual cubic-difference leader')
    x=-b*inv(a)%pr
    R=lambda z:(P(z)+(z-t)*(z-r)*(a*z+b))%pr
    need(R(p)==-4*P(t)%pr and R(q)==-4*P(r)%pr and R(x)==P(x),'actual fit reconstruction')
    guardprod=guardprod*math.prod(guards)*a%pr
    for z in [q,r,x]:
        val=(R(z)-P(t)*(z*inv(t))**2*(2-z*inv(t)))%pr
        need(val,'actual sixth-row uniform fit residual')
        prod=prod*val%pr;count+=1
need(count==60 and prod==40 and guardprod==40,'complete sixty residual certificate')
print('p113 all20 ordered hosts, all60 actual sixth candidates: residual product40, guard product40')
print('uniform cubic square branch with lower endpoint marker impossible')
