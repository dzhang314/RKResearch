from interreal import *
def cp(c,j):return [t**j for t in c]
def av(A,v):return [dot(row,v)for row in A]
def lt(q,A):return [sum((q[i]*A[i][j]for i in range(20)),Z)for j in range(20)]
def zero(v,tol='1e-82'):
 for z in v:assert 0 in z and abs(z)<A(tol),z
def mx(v):return max((abs(z).upper()for z in v),default=Z)
def tableau(frac=O/2):
 c,w,f,g,h=gen(frac);cx=[t/s for t in c];fz=[z/s**4 for z in f];hz=[p/s**3 for p in h]
 l=Z;ref=[[Z],[u/2,u/2],[u/6,(5-7*u)/6,O/6],[(36*l*u+5*u-5)/(6*(12*l-5)),(72*l*u-36*l-15*u+10)/(6*(12*l-5)),-5*(7*u-2)/(6*(12*l-5)),-(u-1)/2],[O/6,-(36*l*u-36*l-20*u+15)/6,-5*(u-1)/6,(12*l-5)*(u-1)/2,Z],[O/12,l,5*O/12,5*O/12-l,O/12,Z]]
 aa=[q+[Z]*(20-len(q))for q in ref];fs=[cp(cx,j)for j in range(4)]+[hz,fz];af=av(aa,fz);fb=fit0([cx[j]for j in(2,4)],[af[j]/fz[j]for j in(2,4)]);hf=(af[1]-fz[1]*fb(cx[1]))/hz[1];c3=av(aa,cp(cx,3));dh=(c3[1]-cx[1]**4/4-3*fz[1])/hz[1]
 tar=[cx,[t*t/2 for t in cx],[t**3/3+h for t,h in zip(cx,hz)],[t**4/4+3*z+dh*h for t,z,h in zip(cx,fz,hz)],fz,[z*fb(t)+hf*h for t,z,h in zip(cx,fz,hz)]]
 for j in range(6):zero([dot(row,fs[j])-tar[j][i]for i,row in enumerate(aa)])
 EQ=[];TW=[]
 for p,q,bb,jp,e,wr in zip(Ps,Qs,B,JP,ea,wa):
  de=(la*e-wr)/nz(gf);ae=-(p(u)+fz[1]*q(u))/hz[1];at=-(jp(u)+fz[1]*bb(u)+de*g[1]*K3(u))/hz[1]
  E=[p(t)+z*q(t)+ae*hl for t,z,hl in zip(cx,fz,hz)];W=[jp(t)+z*bb(t)+de*gv*K3(t)+at*hl for t,z,gv,hl in zip(cx,fz,g,hz)];zero(E[:6]+W[:6]);EQ.append(E);TW.append(W)
 fs+=EQ;tar+=TW
 for i in range(6,20):
  n=min(i+1,9);sub=M([q[:n]for q in fs[:n]]);row=sole(sub,[q[i]for q in tar[:n]])+[Z]*(20-n);aa.append(row)
 for v,q in zip(fs,tar):zero([a-b for a,b in zip(av(aa,v),q)])
 aa=[[s*z for z in row]for row in aa]
 yy=[(1-t)/scale for t in c]
 lrow=[[B*(p(t)+z*q(t))for B,t,z in zip(w,yy,g)]for p,q in zip(kpoly,lpoly)]
 rhs=[[scale*B*(p.integral()(t)+z*D(t)/nz(qb(t)))for B,t,z in zip(w,yy,g)]for p,D in zip(kpoly,der)]
 for j,beta in ((7,df),(8,dl)):
  rhs[j][14]+=scale*w[14]*beta;rhs[j][0]-=scale*w[14]*beta
 diff=lambda a,b:[x-y for x,y in zip(a,b)];res=[diff(u,lt(l,aa))for l,u in zip(lrow,rhs)]
 for r in res:zero([dot(r,v)for v in fs])
 hm=M([r[11:]for r in lrow]);sol=hm.solve(M(res)).tolist();obs=[z for i,row in enumerate(sol,11)for j,z in enumerate(row)if j>i];zero(obs)
 for i,row in enumerate(sol,11):
  for j,z in enumerate(row):
   if j<=i:aa[i][j]+=z
 for l,r in zip(lrow,rhs):zero(diff(lt(l,aa),r))
 for v,tg in zip(fs,tar):zero(diff(av(aa,v),[s*z for z in tg]))
 B7=[cp(c,k)for k in range(7)]+[h]+[[q*z**k for q,z in zip(g,c)]for k in range(4)]
 ellq=[wt*z/nz(qb(t))for wt,z,t in zip(w,g,yy)]
 for v in B7:zero([dot(ellq,v)])
 for i,row in enumerate(aa):assert all(z.is_zero()for z in row[i+1:])
 return c,w,f,g,h,aa,B7,(hm.det(),mx(obs)),lrow,fs
