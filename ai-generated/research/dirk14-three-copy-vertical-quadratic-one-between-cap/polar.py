#!/usr/bin/env python3
import sympy as S
R=S.Rational; t,z=S.symbols("r Z")
data=[("u-polar",t*t-3*t+1),("z-polar",7*t*t-22*t+7),("z-polar",t**3-4*t*t+6*t-7),("z-polar",7*t**3-6*t*t+4*t-1)]
for idx,(case,f) in enumerate(data):
 a=S.Poly(f,t).real_roots()[0]
 K=S.QQ.algebraic_field(a)
 A=K.convert;r=A(a);one=K.one;zero=K.zero
 def lit(x):return K.to_sympy(x) if isinstance(x,type(r)) else x
 P=lambda p:S.Poly(lit(p),z,domain=K)
 Z=P(z)
 def add(ps):return sum(ps,P(0))
 def ev(p,y):
   u=zero
   for c in p.rep.to_list():u=u*y+c
   return u
 def coef(p,j):return p.rep.nth(j)
 def fit(ys,vs):
   return add(S.prod(Z-P(y) for j,y in enumerate(ys)if j!=i).mul_ground(v/S.prod(x-y for j,y in enumerate(ys)if j!=i)) for i,(x,v) in enumerate(zip(ys,vs)))
 def dots(v,w):return sum((a*b for a,b in zip(v,w)),zero)
 la=3*(r-1)*(r-2);hr=r**3/(36*(r-1));dt=A(-R(1,3));g1=one/6;g2=-one/6
 hd=dt*(r-one/2)/la;gkap=-hd/dt
 td=one/2-dt/(r-1);tr=dt/(r*(r-1));d2=(g2/2+hd-g1*td)/dt
 ar=[6*hr,r/2-6*hr/r]
 P4=fit([r,one],[(dots(ar,[one,r**4])-r**5/5)/hr,(td+tr*r**4-one/5-A(R(9,5))*g2)/hd])
 Q=fit([r,one],[ar[1],tr*hr/hd+d2])
 if case=="u-polar":
   u=r+1;h=-(65*r-25)/(36*(2*r-1))
 else:
   u=-(r*r+r)/(r*r-4*r+1)
   F0=Z*(Z-1)*(Z-P(r))*(Z-P(u))
   h=-ev(F0.integrate(),u)/(ev(P4,u)-(1+r+u)*la)
 f0=Z*(Z-1)*(Z-P(r))*(Z-P(u))
 nodes=[one,r,u]
 moms=[u*u/2,u**3/3,u**4/4+h*la]
 s0=[dots([coef(fit(nodes,[one if i==j else zero for j in range(3)]),k)for k in range(3)],moms)/x for i,x in enumerate(nodes)]
 b0=(h-g1*s0[0])/dt
 assert dots(s0[1:],[hr,h])+b0*hd==h*ev(Q,u)
 C2=fit([r,one,u],[(dots(ar,[one,r**5])-r**6/6)/hr,(td+tr*r**5-one/6-2*g2)/hd,(dots(s0,[one,r**5,u**5])-u**6/6)/h])
 R2=fit([r,one,u],[ar[1]*r,tr*hr*r/hd+d2,(dots(s0[1:],[hr*r,h*u])+b0*hd)/h])
 p=fit([zero,one,r,u],[zero,gkap*g1,hr,h])
 p1=fit([zero,one,r,u],[zero,gkap*g1,hr*r,h*u])
 def T(f):return P(la*coef(f,3))+P4.mul_ground(coef(f,4))+C2.mul_ground(coef(f,5))
 J0=f0.integrate();T0=T(f0)
 JJ=(Z*f0).integrate()-Z*J0
 FF=T(Z*f0)-Z*T0
 jd=JJ.gcd(FF)
 assert jd==Z-P([u,u,r,one][idx])
 def clear(p,out):
  return f0*(p.integrate()*FF*FF-JJ*FF*(T(p)-out-P(gkap)))+(-JJ-p*FF)*(J0*FF-JJ*T0)
 gg=clear(p,Q).gcd(clear(p1,R2))
 distinct=gg
 while (d:=distinct.gcd(f0)).degree()>0:distinct=distinct.exquo(d)
 while (d:=distinct.gcd(FF)).degree()>0:distinct=distinct.exquo(d)
 assert distinct.degree()==0
 if case=="u-polar":
  assert ev(f0.integrate(),u)==zero and ev(P4,u)-(1+r+u)*la==zero
  ys=[zero,one,r,one,u];gs=[zero,g1,zero,g2,zero];hs=[zero,zero,hr,hd,h]
  rk=[
     [zero],
     [one/2,one/2],
     [r-sum(ar),*ar],
     [one-td-tr,td-d2,tr,d2],
     [u-sum(s0),s0[0]-b0,s0[1],b0,s0[2]]
  ]
  ws=list(map(A,[1,2,-3,2,4]))
  M=[[ws[i]*n/ws[j]for j,n in enumerate(row)]for i,row in enumerate(rk)]
  c=0
  for i,y in enumerate(ys):
   out=[y,y*y/2,y**3/3+gs[i],y**4/4+3*gs[i]/2+la*hs[i],y**5/5+A(R(9,5))*gs[i]+hs[i]*ev(P4,y),
        y**6/6+2*gs[i]+hs[i]*ev(C2,y),gs[i]/2+hs[i],hs[i]*ev(Q,y),hs[i]*ev(R2,y)]
   inp=[[Y**j for Y in ys]for j in range(6)]+[gs,hs,[Y*h for Y,h in zip(ys,hs)]]
   for p,Tj in zip(inp,out):
    assert dots(M[i],[w*f for w,f in zip(ws,p)])==ws[i]*Tj
    c+=1
  assert c==45
  print("Quadratic u-polar field: actual 45-read fifth, but no separated sixth by original gcds.",flush=True)
 else:
  print("Regular-u scalar pole field %d: only the original collision %s."%(idx,["u","u","r","1"][idx]),flush=True)
