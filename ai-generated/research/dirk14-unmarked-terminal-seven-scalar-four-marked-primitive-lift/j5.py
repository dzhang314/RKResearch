import prereq
from ugeo import s,u,T0,gl,H_0,Z,O,X,P,M,A,nz,sole,hull0,fit0,dot,oldmark,K3,Ps,Qs,B,JP,ad,ctx
from math import prod
D=ad.D
K=hull0(gl[:-1]);F4=fit0(gl[:-1],[-O/H_0(t)for t in gl[:-1]]);ss=(s*.999).mid()
def vc(p):return [D(z)for z in p.coeffs()]
def pp(p,x):return ad.pp(p,x)
def cf(a,b):return [a[(j+1)%3]*b[(j+2)%3]-a[(j+2)%3]*b[(j+1)%3]for j in range(3)]
def dd(a,b):return sum((u*v for u,v in zip(a,b)),D(Z))
def raw(kn,fg,order,pins=(),der=False,extras=False,five=None):
 n=len(kn);ad.width=n
 var=[D(v,[O if i==j else Z for i in range(n)]if der else None)for j,v in enumerate(kn)]
 r7,z7,r8,z8,r9,z9,kp,l3,l4,*rr=var
 z7=z7/100000;z8=z8/10000;z9=z9/100;kp=kp/100000000;l3=l3*1000000;l4=l4*1000000
 xa=r7/s;za=z7/s**4;xb=r8/s;zb=z8/s**4
 ee=[pp(p.coeffs(),xa)+za*pp(q.coeffs(),xa)for p,q in zip(Ps,Qs)]
 we=[pp(p.coeffs(),xa)+za*pp(q.coeffs(),xa)for p,q in zip(JP,B)]
 la=we[0]/ee[0];eta=[(la*e-w)/(za*pp(K3.coeffs(),xa))for e,w in zip(ee,we)]
 e8=[pp(p.coeffs(),xb)+zb*pp(q.coeffs(),xb)for p,q in zip(Ps,Qs)]
 w8=[pp(p.coeffs(),xb)+zb*(pp(q.coeffs(),xb)+v*pp(K3.coeffs(),xb))for p,q,v in zip(JP,B,eta)]
 eq=[dd(cf(ee,e8),w8)]
 og=[D((1-u)*s),D(u*s),D(s),r7,r8,r9];zz=[D(oldmark[j]*s**4)for j in (2,3,4)]+[z7,z8,z9]
 S=ad.fit(og[:5],[kp*pp(T0.coeffs(),t)/f-f for t,f in zip(og[:5],zz[:5])])
 eq.append(z9*z9+pp(S,r9)*z9-kp*pp(T0.coeffs(),r9))
 mat=[[pp(K.coeffs(),t)*t**j for j in range(3)]+[-f*t**j for j in range(3)]for t,f in zip(og,zz)]
 co=ad.lin(mat,[-pp(F4.coeffs(),t)+f*(l3*t**3+l4*t**4)for t,f in zip(og,zz)])
 F=ad.add(vc(F4),ad.mul(vc(K),co[:3]));L=co[3:]+[l3,l4];ff=[pp(F,v)/pp(L,v)for v in rr]
 eq.extend([f*f+pp(S,t)*f-kp*pp(T0.coeffs(),t)for t,f in zip(rr,ff)])
 pos=[0,1,3,4,5];E=[];IP=[];JPs=[]
 for k in range(3):
  q=vc((X-s)*X**k);a=ad.fit([og[j]for j in pos],[-zz[j]*og[j]**k/og[j]for j in pos]);p=ad.mul(vc(X*(X-s)),a);jp=ad.prim(p);JPs.append(p);IP.append(jp)
  E.append([pp(p,t)+f*pp(q,t)for t,f in zip(rr+[D(O)],ff+[D(Z)])])
 rt=rr+[D(O)];ft=ff+[D(Z)]
 mat=[[t**k for t in rt]for k in range(7)]+[[f*t**k for t,f in zip(rt,ft)]for k in range(4)]
 W=[ad.lin(mat,[sum((cc/(n+j+1)for n,cc in enumerate(jp)),D(Z))for j in range(7)]+[D(Z)]*4)for jp in IP];E=list(zip(*E));W=list(zip(*W));u0,u1=fg;ee0=E[u0];ww=W[u0];rawcr=cf(ee0,ww);eq.extend([rawcr[1],rawcr[2],dd(cf(ee0,E[u1]),W[u1])])
 ys=[D(O)-rr[j]for j in order];fs=[ff[j]for j in order];ga=ys[0]**3/(fs[0]*6)
 bmat=[ys,[y**2 for y in ys],[y**3 for y in ys],fs,[y**4 for y in ys],[y*z for y,z in zip(ys,fs)]]
 targets=[[y*y/2 for y in ys],[y**3/3+ga*f for y,f in zip(ys,fs)]]
 def tap(k):return ad.lin([r[:k]for r in bmat[:k]],[q[k-1]for q in targets[:k]])
 def aff(aa):
  pol=ad.fit(ys[:len(aa)],[a/f for a,f in zip(aa,fs)])
  return [f*pp(pol,y)for f,y in zip(fs,ys)]
 ts=[tap(1),tap(2)];a=aff([dd(co,bmat[2][:k])-ys[k-1]**4/4 for k,co in enumerate(ts,1)]);b=aff([dd(co,bmat[3][:k])for k,co in enumerate(ts,1)])
 targets.extend([[y**4/4+t for y,t in zip(ys,a)],b]);ts.append(tap(3));eq.append(dd(ts[2],bmat[3][:3])-targets[3][2])
 if len(order)==5:
  a4=aff([dd(co,bmat[4][:k])-ys[k-1]**5/5 for k,co in enumerate(ts,1)]);af=aff([dd(co,bmat[5][:k])for k,co in enumerate(ts,1)])
  targets.extend([[y**5/5+t for y,t in zip(ys,a4)],af]);u4=tap(4);u5=tap(5);eq.extend([dd(u4,bmat[4][:4])-targets[4][3],dd(u4,bmat[5][:4])-targets[5][3],dd(u5,bmat[5][:5])-targets[5][4]])
 if five is not None:
  k12,k13,k14=five; g16=-kp*T0[8]*l4**2; allc=og+rr;allf=zz+ff
  def wt(ii):
   x=allc[ii];return kp*pp(L,x)/(allf[ii]*g16*prod((x-z for l,z in enumerate(allc)if l!=ii),start=D(O)))
  def um(t):return (pp(H_0.coeffs(),D(t))+D(O)/pp(F,D(t)))/T0.derivative()(t)
  ww=[wt(k)for k in range(16)];cv=[D(Z),D(u*s)]+og[:3]+[D(s)]+og[3:]+rr+[D(O)];fw=[D(Z),D(oldmark[1]*s**4)]+zz[:3]+[D(Z)]+zz[3:]+ff+[D(Z)];bw=[um(Z),D(Z)]+ww[:3]+[um(s)]+ww[3:]+[um(O)]
  ys0=[1-x for x in cv];hs=[D(Z),D(O)]+[D(Z)]*18
  oldbase=[[x**k for x in cv]for k in range(7)]+[hs]+[[f*x**k for x,f in zip(cv,fw)]for k in range(4)]
  high=[[x**7 for x in cv],[f*x**4 for x,f in zip(cv,fw)],[D(Z)]*9+[W[i][0]/bw[9+i]for i in range(11)]]
  idx=list(range(9))+[9+i for i in [*fg,k12]];cm=[[q[i]for q in oldbase]for i in idx];beta=[ad.lin(cm,[q[i]for i in idx])for q in high]
  U=[[q[i]-dd(a,[v[i]for v in oldbase])for i in range(20)]for q,a in zip(high,beta)]
  sites=[i+9 for i in range(11)if i+9 not in idx and i!=k13];sy=[ys0[i]for i in sites];sf=[fw[i]for i in sites]
  cm=[[x**j for x in sy]for j in range(5)]+[sf,[x*f for x,f in zip(sy,sf)]]
  tar=[[sum((b*x**(j+1)*a/(j+1)for b,x,a in zip(bw,ys0,v)),D(Z))for j in range(5)]+[D(Z)]*2 for v in U];Ws=[ad.lin(cm,q)for q in tar]
  e13=[q[9+k13]for q in U];e14=[q[9+k14]for q in U];wf=[q[sites.index(9+k14)]for q in Ws]
  eq.append(dd(cf(e13,e14),wf))
 for ind,z in pins:eq.append(var[ind]-z)
 if extras:return locals()
 return M([[q.v]for q in eq]),M([ad.dm(q)for q in eq])if der else None
def certify(vals,fg,order,pindi=(),five=None):
 kp=[A(str(z))for z in vals];pins=[(i,kp[i])for i in pindi]
 for it in range(12):
  r,J=raw(kp,fg,order,pins,True,five=five);d=sole(J,[q[0]for q in r.tolist()]);kp=[(a-b).mid()for a,b in zip(kp,d)]
  if max(abs(v).upper()for v in d)<A('1e-180'):break
 rad=A('1e-165');box=[a+A(0,rad)for a in kp];R,J=raw(kp,fg,order,pins,True,five=five);iv=J.inv();_,jb=raw(box,fg,order,pins,True,five=five);ld=max(abs(row[0]).upper()for row in(iv*R).tolist());nn=len(kp);I=M([[int(i==j)for j in range(nn)]for i in range(nn)]);lip=max(sum((abs(y).upper()for y in row),Z)for row in (I-iv*jb).tolist());assert ld+rad*lip<rad,(ld.str(8),lip.str(8))
 return box,raw(box,fg,order,pins,extras=True,five=five),(ld,lip,J.det())
