from basis import *
from types import SimpleNamespace
D=ad.D
T0=leg[8]-leg[6]
gl=[root(T0,x,'.00005')for x in('.06413','.20415','.39535','.60465','.79585','.93587')];s=gl[-1]
H_0=P([sum((T0[j]/(j-i)for j in range(i+1,len(T0.coeffs()))),Z)for i in range(8)])
def sq(z):
 v=nz(z.v.sqrt());return D(v,None if z.d is None else [dz/(2*v)for dz in z.d])
def vj(a):return [D(z)for z in a]
chi=(leg[6]+leg[7])*(O/nz((leg[6]+leg[7])(s)))
Kmas=[]
for j in range(5):
 pp=X*(X-s)*X**j;ip=pp.integral();Kmas.append(divmod(ip-ip(s)*chi,X*(X-s))[0])
dhull=[X*X-X*s+s*s/5,2*X-s]
def hdet(e,n,w):return e[0]*(n[1]*w[2]-n[2]*w[1])+e[1]*(n[2]*w[0]-n[0]*w[2])+e[2]*(n[0]*w[1]-n[1]*w[0])
def raw(kn,der=False,extra=False):
 nvar=len(kn);ad.width=nvar
 al,be,x,t,z,lev,*rr=[D(v,[O if i==j else Z for i in range(nvar)]if der else None)for j,v in enumerate(kn)]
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
 giv=r0+[rc,x];gmark=f0+[fz,fx];K=hull0(gl[:-1]);F4=fit0(gl[:-1],[-O/H_0(tt)for tt in gl[:-1]]);level=lev*1000000
 ml=[[ad.pp(K.coeffs(),tt)*tt**j for j in range(3)]+[-ff*tt**j for j in range(4)]for tt,ff in zip(giv,gmark)]
 sol=ad.lin(ml,[-ad.pp(F4.coeffs(),tt)+ff*level*tt**4 for tt,ff in zip(giv,gmark)])
 F=ad.add(vj(F4.coeffs()),ad.mul(vj(K.coeffs()),sol[:3]));L=sol[3:]+[level];zf=ad.pp(F,z)/ad.pp(L,z)
 eq.append(zf*zf+ad.pp(S,z)*zf-kap*ad.pp(T0.coeffs(),z))
 PP=[];QQ=[];IP=[];BBp=[]
 for j in range(3):
  V=ad.fit(rs,[-zz*h**j/h for h,zz in zip(rs,zs)]);p=ad.mul(vj((X*(X-s)).coeffs()),V);q=vj(((X-s)*X**j).coeffs());ip=ad.prim(p);hp=ad.add(ip,ad.scale(vj(chi.coeffs()),-ad.pp(ip,D(s))));bp=ad.fit(rs,[-ad.pp(hp,h)/zz for h,zz in zip(rs,zs)])
  PP.append(p);QQ.append(q);IP.append(hp);BBp.append(bp)
 def ev(t,f,ps,qs):return [ad.pp(p,t)+f*ad.pp(q,t)for p,q in zip(ps,qs)]
 ex=ev(x,fx,PP,QQ);ez=ev(z,zf,PP,QQ);wz=ev(z,zf,IP,BBp);eq.append(hdet(ex,ez,wz))
 moref=[ad.pp(F,v)/ad.pp(L,v)for v in rr]
 eq += [ff*ff+ad.pp(S,v)*ff-kap*ad.pp(T0.coeffs(),v)for v,ff in zip(rr,moref)]
 te=[3,6,7];yy=[D(O)-rr[j]for j in te];ff=[moref[j]for j in te]
 co=ad.lin([[u,u**2,u**3]for u in yy],ff);jj=[sum((c*u**(k+2)/(k+2)for k,c in enumerate(co)),D(Z))/zz for u,zz in zip(yy,ff)]
 eq += [(jj[1]-jj[0])*(yy[2]-yy[0])-(jj[2]-jj[0])*(yy[1]-yy[0])]
 if extra:return SimpleNamespace(rs=rs,zs=zs,rm=rm,x=x,fx=fx,z=z,zf=zf,al=al,be=be,a=a,b=b,rc=rc,mj=mj,kap=kap,S=S,F=F,L=L,giv=giv,gmark=gmark,rr=rr,fresh=moref,ee=ex,ez=ez,wz=wz)
 return M([[v.v]for v in eq]),M([ad.dm(v)for v in eq])if der else None
start=[-0.05741700640011477,-0.04830227269860355,0.2901526381120635,3.5025665723348323,-0.42507585965867684,-0.9328732625249614,0.05793484834233099,0.16878370126748068,0.3465703047877375,0.46414237656997764,0.5560967514887825,0.763573743698972,0.9112750044722885,1.5726887834717413]
def cert():
 v=[A(str(t))for t in start]
 for it in range(12):
  r,J=raw(v,True);dx=sole(J,[q[0]for q in r.tolist()]);v=[(z-t).mid()for z,t in zip(v,dx)]
  if max(abs(t).upper()for t in dx)<A('1e-180'):break
 rad=A('1e-185');box=[z+A(0,rad)for z in v];R,J=raw(v,True);_,jb=raw(box,True);iv=J.inv();n=len(v)
 mv=max(abs(row[0]).upper()for row in (iv*R).tolist())
 I=M([[int(i==j)for j in range(n)]for i in range(n)]);lip=max(sum((abs(z).upper()for z in row),Z)for row in (I-iv*jb).tolist());assert mv+rad*lip<rad
 gg=raw(box,extra=True);nz(gg.rm[0][0].v)
 return box,gg,(mv,lip,J.det())
if __name__=='__main__':
 box,gg,cer=cert();print('certificate',*[x.str(8)for x in cer]);print('unknowns',*[x.str(16)for x in box])
