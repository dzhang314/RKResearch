"""Exact four-dirty dense-five head with a new clean duplicate and true size-six rank three."""
from fractions import Fraction as Fr
from itertools import product
from math import prod
def xy(a,T,guide=None,b_fixed=None,prefix=False):
 O=a/a;Z=a-a
 y=(T**5/5-3*T**4/8+T**3/6)/(T*T*(T-O)**2/4)
 b=y*(2*a-O)/(2*((y+O)*a-y)) if b_fixed is None else b_fixed
 if b_fixed is not None: y=-2*a*b/(2*a*b-2*a-2*b+1)
 def padd(x,n):return list(x)+[Z]*(n-len(x))
 def plus(x,y,fac=O):
  n=max(len(x),len(y));return [a+fac*b for a,b in zip(padd(x,n),padd(y,n))]
 def scale(v,s):return [s*a for a in v]
 def mul(f,g):
  u=[Z]*(len(f)+len(g)-1)
  for i,a in enumerate(f):
   for j,b in enumerate(g):u[i+j]+=a*b
  return u
 def nd(xs):
  r=[O]
  for x in xs:r=plus([Z]+r,scale(r,-x))
  return r
 def dt(ps,qs):return sum((a*b for a,b in zip(ps,qs)),Z)
 def ev(p,x):
  y=Z
  for a in reversed(p):y=y*x+a
  return y
 def I(p,x):return sum((a*x**(k+1)/(k+1) for k,a in enumerate(p)),Z)
 def card(xs,i):
  others=[x for j,x in enumerate(xs)if i!=j];a=xs[i]
  return scale(nd(others),O/prod(a-x for x in others))
 def interp(xs,s):
  p=[Z]*len(xs)
  for k in range(len(xs)):p=plus(p,scale(card(xs,k),s[k]))
  return p
 def weights(xs,mom):return [dt(card(xs,i),mom)for i in range(len(xs))]
 def QW(u,n):return [u**(k+1)/(k+1)for k in range(n)]
 C4=[Z,a,b,O]
 bo=weights(C4,QW(O,4))
 j=b*(b-a)/(2*a*(1-2*a))
 q=O/(24*bo[3]*j*a)
 p=(O/(6*bo[3])-bo[2]*j*a/bo[3]-q*b)/a
 L=[[],[a],[b-j,j],[O-p-q,p,q],bo]
 c=C4+[O];d0=[dt(row,c)-x*x/2 for row,x in zip(L,c)]
 e0=[dt(row,[x*x for x in c])-x**3/3 for row,x in zip(L,c)]
 f0=[dt(row,d0)for row in L]
 G0=[dt(row,[x**3 for x in c])-x**4/4 for row,x in zip(L,c)]
 H0=[dt(row,[x*v for x,v in zip(c,d0)])for row in L]
 Q=interp(c[1:4],d0[1:4])
 E=interp(c[1:3],[e0[i]/d0[i] for i in (1,2)])
 F=interp(c[1:3],[f0[i]/d0[i] for i in (1,2)])
 G=interp(c[1:4],[G0[i]/d0[i] for i in (1,2,3)])
 H=interp(c[1:4],[H0[i]/d0[i] for i in (1,2,3)])
 def m(y):
    h=ev(Q,y)
    return [y,y*y/2+h,y**3/3+ev(E,y)*h,y**4/4+ev(G,y)*h]
 def dirty_weights(xs,mu,CN,WI):
    qq=[x-sum((w*(p**k if k else O) for p,w in zip(CN,WI)),Z)for k,x in enumerate(mu)]
    return weights(xs,qq)
 dy=ev(Q,y)
 full=weights(C4,m(y))
 wy1=(ev(F,y)*dy-dt(full,[Z,d0[1],d0[2],Z]))/d0[3]
 L+=[full[:3]+[wy1,full[3]-wy1]]
 c+=[y];d0+=[dy]
 raw4=[a,b,O,y]
 wr1=I([Z]+Q,y)/ev(Q,O)
 wr0=(I(Q,y)-wr1*ev(Q,O))/Q[0]
 ws=dirty_weights(raw4,QW(y,4),[Z,O],[wr0,wr1])
 L+=[[wr0]+ws[:3]+[wr1,ws[3]]]
 c+=[y];d0+=[Z]
 if prefix:return dict(L=L,c=c,d=d0,y=y,Q=Q,E=E,F=F,G=G,H=H,nd=nd,at=ev,plus=plus,scale=scale,interp=interp,I=I,dt=dt,mul=mul)
 # Actual final literal primitive, including both independent same-clock groups.
 CN=[Z,O,y]
 WI=[m/ev(Q,t) for m,t in zip(weights(CN,[I([Z]*j+Q,T)for j in range(3)]),CN)]
 bs=dirty_weights(raw4,QW(T,4),CN,WI)
 L+=[[WI[0]]+bs[:3]+[WI[1],bs[3],WI[2]]]
 c+=[T];d0+=[Z]
 if len(set(raw4))!=4 or len({Z,O,y,T})!=4 or not all(ev(Q,x) for x in raw4+[Z,T]):raise ValueError("head rank/collision")
 aux=[dt(row,[x*x*d for x,d in zip(c,d0)])for row in L]
 G5=[dt(row,[x**4 for x in c])-C**5/5 for row,C in zip(L,c)]
 mu=G5[4]/aux[4]
 if guide:
  zero=lambda f:guide(f)
  assert all(zero(dt(row,[O]*8)-C)for row,C in zip(L,c))
  assert all(zero(dt(row,c)-C*C/2-D)for row,C,D in zip(L,c,d0))
  assert all(zero(dt(row,[x*x for x in c])-C**3/3-ev(E,C)*D)for row,C,D in zip(L,c,d0))
  assert all(zero(dt(row,[x**3 for x in c])-C**4/4-ev(G,C)*D)for row,C,D in zip(L,c,d0))
  assert all(zero(dt(row,d0)-ev(F,C)*D)for row,C,D in zip(L,c,d0))
  assert all(zero(dt(row,[x*d for x,d in zip(c,d0)])-ev(H,C)*D)for row,C,D in zip(L,c,d0))
  assert zero(dt(L[-1],[x**4 for x in c])-T**5/5) and zero(aux[-1])
  assert all(zero(G5[j]-mu*aux[j])for j in (0,4,6,7))
 # Direct exact decoder from four dirty and four real clean columns.
 clean4=CN+[T]
 n4=nd(raw4)
 bL=interp(clean4,[ev(n4,x)/ev(Q,x)for x in clean4])
 def dec(v):
    r3=interp(raw4,[v[i]for i in (1,2,3,5)])
    q0=interp(clean4,[(ev(r3,x)-v[j])/ev(Q,x)for x,j in zip(clean4,(0,4,6,7))])
    g=-q0[3]/bL[3]
    e=plus(q0,bL,g)
    if guide:assert guide(e[3])
    return plus(plus(r3,scale(n4,g)),mul(Q,e[:3]),-O)
 def normal(v):return [x*T**i for i,x in enumerate(v)]
 Xj=[x**5 for x in c]
 slope=[x**3*d for x,d in zip(c,d0)]
 leak=[normal(scale(dec(Xj),-O))+[T**5],normal(dec(slope))+[Z],normal(dec(aux))+[Z]]
 extra=normal(dec([x*j for x,j in zip(c,aux)]))
 return {'L':[[x/T for x in row]for row in L],
    'D':[[x*T**i for i,x in enumerate(dec([O if j==k else Z for j in range(8)]))]for k in range(8)],
    'c':c,'a':a,'b':b,'y':y,'T':T,'Q':Q,'H':leak,'extra':extra}
