"""Exact third-Beta width 14 in a six-dimensional real algebra over the published seed field."""
from moving import *
def scal(v):return trim([v])
def ppow(x,n):
 o=[O]
 for _ in range(n):o=pmul(o,x)
 return o
def below(f,x):return sgn(pval(f,x))
mod=divexact(elim,pgcd(elim,padd(Un,pneg(Ud))));assert len(mod)==7
glob=[(360,363),(364,366),(626,629),(707,710),(853,856),(894,897)]
assert all(below(mod,rat(i,1000))*below(mod,rat(j,1000))==-1 for i,j in glob)
print('remaining degree six exact: all six bracket sign changes',[(below(mod,rat(i,1000)),below(mod,rat(j,1000)))for i,j in glob],flush=True)
def lm(a,b):
 q=pmul(a,b);return pqrem(q,mod)[1]if len(q)>=len(mod)else q
def li(a):
 u,v=mod,a;h,j=[],[O]
 while v:q,r=pqrem(u,v);u,v=v,r;h,j=j,padd(h,pneg(pmul(q,j)))
 assert len(u)==1;return pqrem(pscale(h,inv(u[0])),mod)[1]
def lp(a,n):
 o=[O]
 for _ in range(n):o=lm(o,a)
 return o
def lv(p,x):
 z=[]
 for c in reversed(p):z=padd(lm(z,x),scal(c))
 return z
def ld(a,b):
 x=[]
 for u,v in zip(a,b):x=padd(x,lm(u,v))
 return x
def invsolve(ML,rhs):
 v=solve(ML,[x+[Z]*(6-len(x))for x in rhs]);return [trim(k)for k in zip(*v)]
t=X;u=lm(Un,li(Ud));one=[O];ts=[t,u,one]
h=[lv(H,x)for x in ts];b2=ip(H1,4);A4=pscale(li(padd(t,pneg(u))),b2);Wt=lm(A4,li(h[0]));Wu=pneg(lm(A4,li(h[1])));mu=pscale(li(h[0]),rem[3][-1]);alpha=lm(mu,li(Wu))
Wt3=[]
for i,xi in enumerate(ts):
 den=h[i]
 for j,xj in enumerate(ts):
  if j!=i:den=lm(den,padd(xi,pneg(xj)))
 Wt3.append(pscale(li(den),ip(H2,3)))
assert pscale(lm(Wt3[0],padd(one,pneg(t))),rat(1,4))==Wt and pscale(lm(Wt3[1],padd(one,pneg(u))),rat(1,4))==Wu
for f in V:assert ld(Wt3,[lv(f,x)for x in ts])==scal(ip(f,3))
# Physical rho4 and the first two new stages.
rhs=[]
for v in mat:r=padd(scal(v[-1]),pneg(padd(padd(lm(Wt,lv(v[13:20],t)),lm(Wu,lv(v[13:20],u))),lm(mu,lv(v[20:26],t)))));rhs.append(r)
sol=invsolve([v[:13]for v in mat],rhs);w4=sol[:11]+[Wt,Wu];lam=sol[11:];a12=[];a13=[]
for j in range(11):
 J=[Z]+[mul(rat(1,d+1),p[j])for d,p in enumerate(p5)];ev=[p[j]for p in p5];a12.append(lv(J,t));r=padd(lv(J,u),pneg(lm(alpha,lv(ev,t))))
 for hhj,z in zip(hh,lam):r=padd(r,pscale(lm(z,li(Wu)),hhj[j]))
 a13.append(r)
from exact import A as actualA
A13=[[scal(q)for q in row]for row in actualA[:11]]+[a12,a13+[alpha]]
# The old ranks of flat trees fix all old third-Beta weights.
flats=[i for i,(n,tch)in enumerate(zip(ns,T))if n<=8 and (not tch or ns[tch[-1]]<=5)]
r3rhs=[]
for i in flats:
 n=ns[i];r3rhs.append(padd(scal(rat(factorial(n-1),factorial(n+3))),pneg(ld(Wt3,[lp(x,n-1)for x in ts]))))
w3=invsolve([Fh[i][:11]for i in flats],r3rhs)+Wt3
clks=[scal(sumv)for sumv in [dot(row,[O]*len(row))for row in actualA[:11]]]+ts
assert all(lm(w,padd(one,pneg(c)))==pscale(v,rat(4))for w,c,v in zip(w3,clks,w4+[[]]))
rhs14=[]
for j in range(13):
 acc=[]
 for i in range(j+1,13):acc=padd(acc,lm(w3[i],A13[i][j]))
 rhs14.append(lm(li(w3[-1]),padd(w4[j],pneg(acc))))
A14=A13+[rhs14]
assert all(len(q)==i for i,q in enumerate(A14));print('rho3(1-c)=4rho4 and rho3 A=rho4 by literal reconstruction; start tree replay',flush=True)
from functools import lru_cache
VV=[];EE=[]
for n,ch in zip(ns,T):
 if n>8:break
 # Cache the fixed original eleven independently; compute every new stage directly.
 low=Fh[len(VV)][:11];v=[scal(x)for x in low]+[one]*3
 for c_ in ch:
  for i in (11,12,13):v[i]=lm(v[i],EE[c_][i])
 VV.append(v);EE.append([scal(x)for x in Eh[len(VV)-1][:11]]+[pscale(ld(A14[i],v),rat(n))for i in (11,12,13)])
 assert ld(w3,v)==scal(rat(factorial(n-1),factorial(n+3)))
 if n<=7:assert ld(w4,v[:13])==scal(rat(factorial(n-1),factorial(n+4)))
assert len(VV)==200
print('verified all 200 actual nonlinear third-Beta rooted equations (and all 85 preceding genuine fourth-Beta) in the sextic quotient.',flush=True)
def ke(v):return [*v[0],v[1]]
def le(v):return [ke(x)for x in v]
import json
ap={'format':'K-basis 1,r,s,rs,t,rt,st,rst followed by denominator; residue vectors ascending in abstract variable X','r2':3,'s2':7,'t2':'147+42*s','positive_radicals':True,'modulus_ascending':le(mod),'root_isolators_1000':glob,'A':[[le(x)for x in r]for r in A14],'w':[le(x)for x in w3],'weighted_functional':'integral_0^1 (1-x)^3/3! times integrand','through':8}
f=Path(__file__).with_name('literal.json');s=json.dumps(ap,separators=(',',':'))+'\n'
if '--emit' in sys.argv:f.write_text(s)
else:assert f.read_text()==s
