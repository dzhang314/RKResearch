from tiltgeometry import *
def cp(c,j):return [t**j for t in c]
def av(A,v):return [dot(row,v)for row in A]
def lt(q,A):return [sum((q[i]*A[i][j]for i in range(20)),Z)for j in range(20)]
def zero(v,tol='1e-21'):
 for z in v:assert 0 in z and abs(z)<A(tol),z
def mx(v):return max((abs(z).upper()for z in v),default=Z)
def tableau():
 c,w,f,g,h,E7p,W8p=gen();cx=[t/s for t in c];fz=[z/s**4 for z in f];hz=[p/s**3 for p in h]
 l=Z;ref=[[Z],[u/2,u/2],[u/6,(5-7*u)/6,O/6],[(36*l*u+5*u-5)/(6*(12*l-5)),(72*l*u-36*l-15*u+10)/(6*(12*l-5)),-5*(7*u-2)/(6*(12*l-5)),-(u-1)/2],[O/6,-(36*l*u-36*l-20*u+15)/6,-5*(u-1)/6,(12*l-5)*(u-1)/2,Z],[O/12,l,5*O/12,5*O/12-l,O/12,Z]]
 aa=[q+[Z]*(20-len(q))for q in ref];fs=[cp(cx,j)for j in range(4)]+[hz,fz];af=av(aa,fz);fb=fit0([cx[j]for j in(2,4)],[af[j]/fz[j]for j in(2,4)]);hf=(af[1]-fz[1]*fb(cx[1]))/hz[1];c3=av(aa,cp(cx,3));dh=(c3[1]-cx[1]**4/4-3*fz[1])/hz[1]
 tar=[cx,[t*t/2 for t in cx],[t**3/3+h for t,h in zip(cx,hz)],[t**4/4+3*z+dh*h for t,z,h in zip(cx,fz,hz)],fz,[z*fb(t)+hf*h for t,z,h in zip(cx,fz,hz)]]
 for j in range(6):zero([dot(row,fs[j])-tar[j][i]for i,row in enumerate(aa)])
 EQ=[];TW=[]
 ao=a;fa=(s*ao-eta)*fish(s*ao)/s**4;ea=EE(ao,fa);wa=WW(ao,fa,B);la=wa[0]/nz(ea[0]);g7=fish(s*ao)*K3(ao)
 for p,q,bb,jp,e,wr in zip(Ps,Qs,B,JP,ea,wa):
  de=(la*e-wr)/nz(g7);ae=-(p(u)+fz[1]*q(u))/hz[1];at=-(jp(u)+fz[1]*bb(u)+de*g[1]*K3(u))/hz[1]
  E=[p(t)+z*q(t)+ae*hl for t,z,hl in zip(cx,fz,hz)];W=[jp(t)+z*bb(t)+de*gv*K3(t)+at*hl for t,z,gv,hl in zip(cx,fz,g,hz)];zero(E[:6]+W[:6]);EQ.append(E);TW.append(W)
 fs+=EQ;tar+=TW
 for i in range(6,20):
  n=min(i+1,9);sub=M([q[:n]for q in fs[:n]]);row=sole(sub,[q[i]for q in tar[:n]])+[Z]*(20-n);aa.append(row)
 for v,q in zip(fs,tar):zero([a-b for a,b in zip(av(aa,v),q)])
 aa=[[s*z for z in row]for row in aa]

 for i in range(9,20):
  n=min(i+1,12);bs=fs+E7p[:n-9];zs=[[s*t for t in v]for v in tar]+W8p[:n-9]
  aa[i]=sole(M([v[:n]for v in bs]),[v[i]for v in zs])+[Z]*(20-n)
 for ie,wi in zip(E7p,W8p):zero([a-b for a,b in zip(av(aa,ie),wi)],'1e-21')

 y=[1-v for v in c];by=[[b*t**j for b,t in zip(w,y)]for j in range(7)];ell=[[b*f*t**j for b,f,t in zip(w,g,y)]for j in range(4)]
 # Seven complete rows. The additive corrections for the first three terminal rough columns determine every polynomial coefficient.
 ys=[y[j]for j in (18,17,16)];fg=[g[j]for j in (18,17,16)];gamma=ys[0]**3/nz(6*fg[0])
 cols=[ys,[v**2 for v in ys],[v**3 for v in ys],fg,[v**4 for v in ys],[f*v for v,f in zip(ys,fg)]]
 tar0=[[v**2/2 for v in ys],[v**3/3+gamma*f for v,f in zip(ys,fg)]]
 def tap(k):return sole(M([v[:k]for v in cols[:k]]),[z[k-1]for z in tar0[:k]])
 def poly(d):return fit0(ys[:len(d)],[v/nz(z)for v,z in zip(d,fg)])
 re=[tap(1),tap(2)]
 a3=poly([dot(r,cols[2])-ys[i]**4/4 for i,r in enumerate(re)]);b0=poly([dot(r,fg)for r in re])
 tar0.extend([[z**4/4+f*a3(z)for z,f in zip(ys,fg)],[f*b0(z)for z,f in zip(ys,fg)]])
 re.append(tap(3));a4=poly([dot(r,cols[4])-ys[i]**5/5 for i,r in enumerate(re)]);b1=poly([dot(r,cols[5])for r in re])
 lrows=by[:4]+[ell[0],by[4],ell[1]]
 rhs=[[bw*(z**(j+1)/(j+1)+fv*v(z))for bw,fv,z in zip(w,g,y)]for j,v in enumerate([P([]),P([]),P([gamma]),a3])]
 rhs.extend([[bw*fv*b0(z)for bw,fv,z in zip(w,g,y)],[bw*(z**5/5+fv*a4(z))for bw,fv,z in zip(w,g,y)],[bw*fv*b1(z)for bw,fv,z in zip(w,g,y)]])
 diff=lambda p,q:[v-x for v,x in zip(p,q)]
 residual=[diff(v,lt(z,aa))for z,v in zip(lrows,rhs)]
 for r in residual:
  for v in fs+E7p:zero([dot(r,v)],'1e-65')
 hm=M([r[13:]for r in lrows]);sol=hm.solve(M(residual)).tolist();obs=[t for i,row in enumerate(sol,13)for j,t in enumerate(row)if j>i];zero(obs,'1e-72')
 for i,row in enumerate(sol,13):
  for j,t in enumerate(row):
   if j<=i:aa[i][j]+=t
 for l,r in zip(lrows,rhs):zero(diff(lt(l,aa),r),'1e-52')
 for v,tg in zip(fs+E7p,[[s*z for z in v]for v in tar]+W8p):zero(diff(av(aa,v),tg),'1e-51')
 B7=[cp(c,k)for k in range(7)]+[h]+[[q*z**k for q,z in zip(g,c)]for k in range(4)]
 B8=[cp(c,k)for k in range(8)]+[h]+[[q*z**k for q,z in zip(g,c)]for k in range(5)]+W8p
 for j in (0,1,2,3):
  for v in B8:zero([dot(ell[j],v)],'1e-57')
 return c,w,f,g,h,aa,B7,B8,E7p,W8p,(hm.det(),gamma,max(abs(q).upper()for q in obs))
if __name__=='__main__':
 c,b,f,g,h,aa,B7,B8,E,W,rep=tableau();print('seven',*[v.str(9)for v in rep])
