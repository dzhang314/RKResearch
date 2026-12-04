from generaljet import *
kn,box,gg,cer=cert(start)
r5=[z.v for z in gg.rs];z5=[z.v for z in gg.zs];kg=gg.kap.v;SS=P([z.v for z in gg.S]);x10=gg.x.v;f10=gg.fx.v;x11=gg.z.v;f11=gg.zf.v
a7,a8=gg.a.v,gg.b.v;f7,f8=[z/s**4 for z in z5[2:4]]
e=EE(a7,f7);w=WW(a7,f7,B);la=w[0]/nz(e[0]);BB=[p+(la*ue-wd)/nz(f7*K3(a7))*K3 for p,ue,wd in zip(B,e,w)]
mset=[Z,s,rts[4]];uu=[v for j,v in enumerate(rts)if j!=4]
F=P([v.v for v in gg.F]);L=P([v.v for v in gg.L]);G=F**2+F*L*SS-kg*T0*L**2
known=[z.v for z in gg.giv]+[x11];knownz=[z.v for z in gg.gmark]+[f11];f20=gg.ft.v
qp,re=divmod(G,hull0(known))
def cut(q,x):
 a,b=A(str(x))-A('1e-6'),A(str(x))+A('1e-6');sg=q(a)>0
 assert (sg and q(b)<0)or(q(a)<0 and q(b)>0)
 for _ in range(700):
  t=(a+b)/2;v=q(t)
  if 0 in v:break
  if (v>0)==sg:a=t
  else:b=t
 g=a.union(b);assert g.rad()<A('1e-170');return g

fresh7=[cut(qp,t)for t in [.05517113,.14953651,.33431559,.52159342,.55721748,.79886372,2.5595219]];allr=known+fresh7;rr=[x10,x11]+fresh7
def rough(t,z=None):
 z=F(t)/nz(L(t))if z is None else z
 n=[t-x for x in allr if 0 not in t-x];assert len(n)==15
 return t,kg*L(t)/nz(z*G[16]*prod(n,start=O)),z
def meas(t):return t,(H_0(t)+O/nz(F(t)))/nz(T0.derivative()(t)),Z
