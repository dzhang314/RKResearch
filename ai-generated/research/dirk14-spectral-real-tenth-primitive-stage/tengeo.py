from newjet import *
r5=[z.v for z in gg.r];z5=[z.v for z in gg.f];kg=gg.kap.v;SS=P([z.v for z in gg.S]);x10=gg.c10.v;f10=gg.f10.v
a7,a8=gg.ra.v,gg.rb.v;f7,f8=[z/s**4 for z in z5[2:4]]
e=EE(a7,f7);w=WW(a7,f7,B);la=w[0]/nz(e[0]);BB=[p+(la*ue-wd)/nz(f7*K3(a7))*K3 for p,ue,wd in zip(B,e,w)]
mset=[Z,s,rts[0]];uu=rts[1:];K=hull0(uu);F4=fit0(uu,[-O/H_0(t)for t in uu])
ds=SS(O)**2+4*kg*T0(O);assert ds>0
f20=(-SS(O)+ds.sqrt())/2
known=r5[:2]+[s]+r5[2:]+[O,x10];knownz=z5[:2]+[oldmark[4]*s**4]+z5[2:]+[f20,f10]
M8=M([[K(t)*t**j for j in range(3)]+[-zz*t**j for j in range(5)]for t,zz in zip(known,knownz)]);sol=sole(M8,[-F4(t)for t in known]);F=F4+K*P(sol[:3]);L=P(sol[3:]);G=F**2+F*L*SS-kg*T0*L**2;qq,rem=divmod(G,hull0(known))
def ze(v,eps='1e-60'):
 for z in v:assert 0 in z and abs(z)<A(eps),z
ze(rem.coeffs())

def cut(q,x):
 a,b=A(str(x))-A('1e-6'),A(str(x))+A('1e-6');sg=q(a)>0
 assert (sg and q(b)<0)or(q(a)<0 and q(b)>0)
 for _ in range(700):
  t=(a+b)/2;v=q(t)
  if 0 in v:break
  if (v>0)==sg:a=t
  else:b=t
 g=a.union(b);assert g.rad()<A('1e-170');return g
centers=[.04662702,.18119667,.3574671,.45065412,.56241706,.76612047,-.5264582,1.34526904]
fresh8=[cut(qq,t)for t in sorted(centers)];allr=known+fresh8;rr=[x10]+fresh8
def rough(t,z=None):
 z=F(t)/nz(L(t))if z is None else z
 n=[t-x for x in allr if 0 not in t-x];assert len(n)==15
 return t,kg*L(t)/nz(z*G[16]*prod(n,start=O)),z
def meas(t):return t,(H_0(t)+O/nz(F(t)))/nz(T0.derivative()(t)),Z
