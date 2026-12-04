from basis import *
import symbolicbranch as sy
from types import SimpleNamespace
D=ad.D;ad.width=3
def jv(a):return [D(z)for z in a]
def rational(r,v):
 return ad.pp([A(z)for z in r.n.coeffs()],v)/ad.pp([A(z)for z in r.d.coeffs()],v)
def sq(z):
 v=nz(z.v.sqrt());return D(v,None if z.d is None else [dz/(2*v)for dz in z.d])
def raw(kn,der=False,extra=False):
 x,a,t=[D(v,[O if i==j else Z for i in range(3)]if der else None)for j,v in enumerate(kn)]
 mm=[rational(v,x)for v in sy.m];ks0,ks1=[rational(z,x)for z in (sy.ar.c0,sy.ar.c1)];v7=(-ks1-sq(ks1*ks1-4*ks0))/2;v8=-ks1-v7;rc=rational(sy.c9,x)
 marks=lambda qq,v:rational(qq.a,x)+v*rational(qq.b,x)
 z7=marks(sy.fa,v7)*s**4;z8=marks(sy.fb,v7)*s**4;zc=rational(sy.fc,x)*s**4
 rs=[D((1-u)*s),D(u*s),v7*s,v8*s,rc];zs=[D(oldmark[j]*s**4)for j in(2,3)]+[z7,z8,zc]
 nv=[t]
 for k in range(5):nv.append(a*nv[-1]+mm[k])
 K=[[A(q[j])for j in range(6)]for q in sy.Kmat];ws=[sum((z*v for z,v in zip(p,nv)),D(Z))for p in K];M0=[[mm[k],mm[k+1]]for k in range(5)]
 rn=[]
 for k in range(2,5):
  l=ad.lin([[M0[j][i]for j in range(2)]for i in range(2)],M0[k])
  rn.append([v[k]-l[0]*v[0]-l[1]*v[1]for v in (nv,ws)])
 eqs=[rn[0][0]*rn[k][1]-rn[0][1]*rn[k][0]for k in (1,2)]
 sig=rational(sy.mj,x)*s**4/1800;pi=ad.hull(rs);fz=sig*a/sum((w*v for w,v in zip(nv,pi)),D(Z))
 s0=rs[:2]+[D(s)]+rs[2:4];fs0=zs[:2]+[D(oldmark[4]*s**4)]+zs[2:4];U=ad.fit(s0,[ad.pp(T0.coeffs(),n)/f for n,f in zip(s0,fs0)]);V=ad.fit(s0,fs0)
 kap=(zc*zc-zc*ad.pp(V,rc))/(ad.pp(T0.coeffs(),rc)-zc*ad.pp(U,rc));S=ad.add(ad.scale(U,kap),V,-1)
 eqs.append(fz*fz+ad.pp(S,a)*fz-kap*ad.pp(T0.coeffs(),a))
 if extra:return SimpleNamespace(c10=a,f10=fz,r=rs,f=zs,kap=kap,S=S,mm=mm,rn=rn,pi=pi,ra=v7,rb=v8)
 return M([[v.v]for v in eqs]),M([ad.dm(v)for v in eqs])if der else None
kn=[A(z)for z in ('-.056941939286145986','.28844236335183604','3.6831696194167307')]
for _ in range(12):
 r,J=raw(kn,True);dx=sole(J,[q[0]for q in r.tolist()]);kn=[(u-v).mid()for u,v in zip(kn,dx)]
 if max(abs(t).upper()for t in dx)<A('1e-280'):break
rad=A('1e-250');box=[z+A(0,rad)for z in kn];r,J=raw(kn,True);_,K0=raw(box,True);red=J.inv()
off=max(abs(v[0]).upper()for v in (red*r).tolist());d=M([[int(i==j)for j in range(3)]for i in range(3)])-red*K0;lip=max(sum((abs(v).upper()for v in row),Z)for row in d.tolist());assert off+lip*rad<rad
gg=raw(box,False,True);nz(gg.rn[0][0].v)
