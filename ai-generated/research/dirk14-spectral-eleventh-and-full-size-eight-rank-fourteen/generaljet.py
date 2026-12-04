from basis import *
from types import SimpleNamespace
D=ad.D
def sq(z):
 v=nz(z.v.sqrt());return D(v,None if z.d is None else [dz/(2*v)for dz in z.d])
def vj(a):return [D(z)for z in a]
chi=(leg[6]+leg[7])*(O/nz((leg[6]+leg[7])(s)))
Kmas=[]
for j in range(5):
 pp=X*(X-s)*X**j;ip=pp.integral();Kmas.append(divmod(ip-ip(s)*chi,X*(X-s))[0])
dhull=[X*X-X*s+s*s/5,2*X-s]
def hdet(e,n,w):return e[0]*(n[1]*w[2]-n[2]*w[1])+e[1]*(n[2]*w[0]-n[0]*w[2])+e[2]*(n[0]*w[1]-n[1]*w[0])
def raw(kn,der=False,extra=False,im=4,sg=1):
 nvar=len(kn);ad.width=nvar
 al,be,x,t,z=[D(v,[O if i==j else Z for i in range(nvar)]if der else None)for j,v in enumerate(kn)]
 qmat=[[D(p[j])-al*int(k==j)-be*int(j==k+1)for j in range(6)]for k,p in enumerate(Kmas)]
 mm=[D(O)]+ad.lin([row[1:]for row in qmat],[-row[0]for row in qmat]);rc=-al/be
 def mu(p):return sum((k*g for k,g in zip(mm,p.coeffs())),D(Z))
 H=[[mu(p*X**j)for j in range(4)]for p in dhull]+[[D(O),rc,rc**2,rc**3]]
 j0,j1,j2=ad.lin([h[:3]for h in H],[-h[3]for h in H])
 mj=sum((kk*vv for kk,vv in zip([j0,j1,j2,D(O)],mm)),D(Z));kq=[mu(dhull[0]*X**k)for k in range(3)]
 p1=(j2+rc)/s;p0=(j1+j2*rc+rc**2)/(s*s);a=(-p1-sq(p1*p1-4*p0))/2;b=-p1-a
 def mark(tt):return s**4*tt*mj/(1800*(kq[2]+(j2+tt)*kq[1]+(j1+j2*tt+tt**2)*kq[0]))
 rs=[D((1-u)*s),D(u*s),a*s,b*s,rc];zs=[D(oldmark[i]*s**4)for i in(2,3)]+[mark(v)for v in rs[2:]]
 ns=[t]
 for k in range(5):ns.append(x*ns[-1]+mm[k])
 ws=[sum((p[j]*ns[j]for j in range(6)),D(Z))for p in Kmas];rm=[]
 for k in range(2,5):
  ll=ad.lin([[mm[0],mm[1]],[mm[1],mm[2]]],[mm[k],mm[k+1]])
  rm.append([vv[k]-ll[0]*vv[0]-ll[1]*vv[1]for vv in(ns,ws)])
 eq=[rm[0][0]*rm[j][1]-rm[0][1]*rm[j][0]for j in(1,2)]
 sig=mj*s**4/1800;px=ad.hull(rs);fx=sig*x/sum((a0*b0 for a0,b0 in zip(ns,px)),D(Z))
 r0=rs[:2]+[D(s)]+rs[2:4];f0=zs[:2]+[D(oldmark[4]*s**4)]+zs[2:4]
 U=ad.fit(r0,[ad.pp(T0.coeffs(),n)/f for n,f in zip(r0,f0)]);V=ad.fit(r0,f0);fz=zs[-1];kap=(fz*fz-fz*ad.pp(V,rc))/(ad.pp(T0.coeffs(),rc)-fz*ad.pp(U,rc));S=ad.add(ad.scale(U,kap),V,-1)
 eq.append(fx*fx+ad.pp(S,x)*fx-kap*ad.pp(T0.coeffs(),x))
 v1=ad.pp(S,D(O));ft=(-v1+sg*sq(v1*v1+4*kap*T0(O)))/2;giv=r0+[rc,D(O),x];gmark=f0+[fz,ft,fx]
 unused=[v for k,v in enumerate(rts)if k!=im];K=hull0(unused);F4=fit0(unused,[-O/H_0(v)for v in unused])
 ml=[[ad.pp(K.coeffs(),y)*y**j for j in range(3)]+[-f*y**j for j in range(5)]for y,f in zip(giv,gmark)];sol=ad.lin(ml,[-ad.pp(F4.coeffs(),y)for y in giv]);F=ad.add(vj(F4.coeffs()),ad.mul(vj(K.coeffs()),sol[:3]));L=sol[3:];zf=ad.pp(F,z)/ad.pp(L,z)
 eq.append(zf*zf+ad.pp(S,z)*zf-kap*ad.pp(T0.coeffs(),z))
 PP=[];QQ=[];IP=[];BBp=[]
 for j in range(3):
  V=ad.fit(rs,[-zz*h**j/h for h,zz in zip(rs,zs)]);p=ad.mul(vj((X*(X-s)).coeffs()),V);q=vj(((X-s)*X**j).coeffs());ip=ad.prim(p);hp=ad.add(ip,ad.scale(vj(chi.coeffs()),-ad.pp(ip,D(s))));bp=ad.fit(rs,[-ad.pp(hp,h)/zz for h,zz in zip(rs,zs)])
  PP.append(p);QQ.append(q);IP.append(hp);BBp.append(bp)
 def ev(t,f,ps,qs):return [ad.pp(p,t)+f*ad.pp(q,t)for p,q in zip(ps,qs)]
 ex=ev(x,fx,PP,QQ);ez=ev(z,zf,PP,QQ);wz=ev(z,zf,IP,BBp);eq.append(hdet(ex,ez,wz))
 if extra:return SimpleNamespace(rs=rs,zs=zs,rm=rm,x=x,fx=fx,z=z,zf=zf,al=al,be=be,a=a,b=b,rc=rc,mj=mj,kap=kap,S=S,F=F,L=L,ft=ft,giv=giv,gmark=gmark,PP=PP,QQ=QQ,IP=IP,BP=BBp,ee=ex,ez=ez,wz=wz)
 return M([[v.v]for v in eq]),M([ad.dm(v)for v in eq])if der else None
start=['-.05136236','-.05519703','.29158373','3.85098715','-.4400']
def cert(xs,im=4,sg=1):
 kn=[A(str(v))for v in xs]
 for _ in range(13):
  r,J=raw(kn,True,im=im,sg=sg);dd=sole(J,[q[0]for q in r.tolist()]);kn=[(u-v).mid()for u,v in zip(kn,dd)]
  if max(abs(t).upper()for t in dd)<A('1e-300'):break
 rad=A('1e-255');box=[v+A(0,rad)for v in kn];R,J=raw(kn,True,im=im,sg=sg);_,ZZ=raw(box,True,im=im,sg=sg);inv=J.inv();mv=max(abs(q[0]).upper()for q in (inv*R).tolist());I=M([[int(i==j)for j in range(5)]for i in range(5)]);lip=max(sum((abs(v).upper()for v in row),Z)for row in (I-inv*ZZ).tolist());assert mv+lip*rad<rad
 ge=raw(box,extra=True,im=im,sg=sg);nz(ge.rm[0][0].v)
 return kn,box,ge,(mv,lip,J.det())
if __name__=='__main__':
 kn,box,g,cer=cert(start);print('variables',*[v.str(17)for v in kn]);print('box',*[v.str(6)for v in cer]);print('marks',g.fx.v.str(12),g.zf.v.str(12),'level',g.L[4].v.str(8))

