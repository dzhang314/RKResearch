from ujet import *
box,gg,cer=cert();r5=[z.v for z in gg.rs];z5=[z.v for z in gg.zs];kg=gg.kap.v;SS=P([z.v for z in gg.S]);x10=gg.x.v;f10=gg.fx.v;x11=gg.z.v;f11=gg.zf.v
a7,a8=gg.a.v,gg.b.v;f7,f8=[z/s**4 for z in z5[2:4]]
e=EE(a7,f7);w=WW(a7,f7,B);la=w[0]/nz(e[0]);BB=[p+(la*ue-wd)/nz(f7*K3(a7))*K3 for p,ue,wd in zip(B,e,w)]
mset=[Z,s,O];F=P([v.v for v in gg.F]);L=P([v.v for v in gg.L]);G=F**2+F*L*SS-kg*T0*L**2
known=[z.v for z in gg.giv]+[x11];knownz=[z.v for z in gg.gmark]+[f11];fresh8=[z.v for z in gg.rr];allr=known+fresh8
def rough(t,z=None):
 z=F(t)/nz(L(t))if z is None else z
 n=[t-x for x in allr if 0 not in t-x];assert len(n)==15
 return t,kg*L(t)/nz(z*G[16]*prod(n,start=O)),z
def meas(t):return t,(H_0(t)+O/nz(F(t)))/nz(T0.derivative()(t)),Z
