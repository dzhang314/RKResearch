from varyw import *
from functools import lru_cache
from trees import trees,fact
from contextlib import redirect_stdout
from io import StringIO
import sys
SEEDS=['.07293568579087707','.05783973500895283']
ROOT_START=[{3:['-.91179146499','.49375172392','.98082927446'],2:['.22213621092','.97344709916']},{3:['-1.18665781963','.56550194582','1.12261948308'],2:['.08651616865','.51225013678']}]
def genuine_roots(case,p,certify=True):
 out=[]
 for z in ROOT_START[case][p.degree()]:
  t=nn(z);d=p.derivative()
  for j in range(8):t=(t-p(t)/nz(d(t))).mid()
  if certify:
   # Sign brackets, not a merely numerical Newton step, prove that each listed real root exists.
   rad=A('1e-170')
   for a in range(110):
    l=t-rad;r=t+rad;fl=p(l);fr=p(r)
    if(fl>0 and fr<0)or(fl<0 and fr>0):break
    rad*=10
   else:assert False,'isolating bracket'
   t=l.union(r)
  out.append(t)
 for i,t in enumerate(out):
  for s in out[:i]:nz(t-s)
 assert len(out)==p.degree();return out
import varyw as wh
def certifyw(case):
 K=chart(case);seed=nn(SEEDS[case]);a=seed-A('1e-10');b=seed+A('1e-10');pick=lambda p,c:genuine_roots(case,p,c);fun=lambda x:wh.varied(K,x,pick)['sq'];fa=fun(a);fb=fun(b);assert (fa>0 and fb<0)or(fa<0 and fb>0);sgb=fa>0
 for j in range(570):
  c=((a+b)/2).mid();fc=fun(c)
  if 0 in fc:break
  if (fc>0)==sgb:a=c
  else:b=c
 box=a.union(b);W=wh.varied(K,box,pick);assert 0 in W['sq'];assert abs(box.rad())<A('1e-117');left,right=fun(a),fun(b);assert (left>0 and right<0)or(left<0 and right>0);print('sign-changing square; normalized fifth rough coordinate',box.str(16),'bracket radius',box.rad().str(5),'separated signs',('+, -'if left>0 else'-, +'));return K,W
def sol(case):
 K,H=certifyw(case);Q=K[4].copy();s=H['ell'];c,bw,f,g,h,delta=map(H.get,('c','bw','f','g','h','delt'));Q.update({k:H[k]for k in('c','bw','f','g','h','eta','hs','Qb','H3','C3','G','fresh','old','kap','tail')});Q['E']=H['E'];Q['s']=s;d=Q['d'];hs=H['hs'];v=Q['v'];PB=Q['pb'];QB=Q['Qb'];RB=Q['RB'];X=Q['X'];cx,hz,fz,gz,fs,a=map(H.get,('cx','hz','fz','gz','fs','init'));B0,L0,U,V,ka,rho=map(H.get,('B','L','U','V','ka','rho'));width=20;tar=[cx,[t*t/2 for t in cx],[t**3/3+y for t,y in zip(cx,hz)],[t**4/4+ka*z for t,z in zip(cx,fz)],[t**5/5+B0(t)*z for t,z in zip(cx,fz)],[t**6/6+U(t)*z+rho*e for t,z,e in zip(cx,gz,delta)],fz,[L0(t)*z for t,z in zip(cx,fz)],[V(t)*z+e for t,z,e in zip(cx,gz,delta)]]
 for j in range(9):
  dh=(dp(a[1],fs[j])-tar[j][1])/nz(hz[1]);tar[j]=[y+dh*z for y,z in zip(tar[j],hz)];zero([dp(ri,fs[j])-zz for ri,zz in zip(a,tar[j])])
 mm=M([k[:9]for k in fs]);nz(mm.det())
 for i in range(8,width):a.append(sole(mm,[rr[i]for rr in tar])+[Z]*(width-9))
 for v0,tg in zip(fs,tar):zero([v-y for v,y in zip(av(a,v0),tg)])
 a=[[s*t for t in row]for row in a];yy=[(1-z)/d for z in c]
 # Construct every physical adjoint row from the nine complete scalar and marked moments.
 xx=[Z]+hs+[v];gg=[Z]+[PB(z)/nz(QB(z))for z in hs]+[Z];kp=[X**j for j in range(4)]+[P([]),X**4,P([]),X**5,P([])];lp=[P([])]*4+[P([O]),P([]),X,P([]),X**2]
 M0=[[p(t)+z*l(t)for t,z in zip(xx,gg)]for p,l in zip(kp,lp)];dr=[P([]),P([]),RB*(hs[0]**3/nz(6*gg[1]))]
 def tt(j,i):return kp[j].integral()(xx[i])+gg[i]*dr[j](xx[i])/nz(RB(xx[i]))
 def tap(i):return sole(M([t[:i]for t in M0[:i]]),[tt(j,i-1)for j in range(i)])
 rr=[tap(i)for i in(1,2,3)]
 def interp(j):
  l=len(rr)-1;return fit(hs[:l],[(dp(r,M0[j])-kp[j].integral()(xx[i]))/nz(gg[i])for i,r in enumerate(rr)if i])
 for j in(3,4):dr.append(interp(j)*RB)
 rr.append(tap(4))
 for j in(5,6):dr.append(interp(j)*RB)
 rr.extend([tap(5),tap(6)])
 for j in(7,8):dr.append(fit(hs[:5],[RB(xx[i])*(dp(r,M0[j])-kp[j].integral()(xx[i]))/nz(gg[i])for i,r in enumerate(rr)if i]))
 rr.extend([tap(7),tap(8)])
 for i,r in enumerate(rr):zero([dp(r,M0[j])-tt(j,i)for j in range(9)])
 lrow=[[b*(p(t)+z*q(t))for b,t,z in zip(bw,yy,g)]for p,q in zip(kp,lp)];rhs=[[d*b*(p.integral()(t)+z*q(t)/nz(RB(t)))for b,t,z in zip(bw,yy,g)]for p,q in zip(kp,dr)]
 def lt(q,a):return [sum((q[i]*a[i][j]for i in range(width)),Z)for j in range(width)]
 res=[[q-u for q,u in zip(y,lt(l,a))]for y,l in zip(rhs,lrow)]
 for rr0 in res:zero([dp(rr0,v0)for v0 in fs])
 HM=M([v0[width-9:]for v0 in lrow]);sol=HM.solve(M(res)).tolist();zero([z for i,row in enumerate(sol,width-9)for j,z in enumerate(row)if j>i])
 for i,r0 in enumerate(sol,width-9):
  for j,z in enumerate(r0):
   if j<=i:a[i][j]+=z
 for v0,tg in zip(fs,tar):zero([z-s*y for z,y in zip(av(a,v0),tg)])
 for r0,dd in zip(lrow,rhs):zero([z-q for z,q in zip(lt(r0,a),dd)])
 # Verify that the genuine tree span contains g and the additional size-seven vector.
 J=U(H['eta']/s)-rho*V(H['eta']/s);nz(J);nz(delta[6]);P0=Q['pm'];zeta=Q['rb'];nz(P0(zeta));nz(P0(H['eta']));nz(H['eta']-zeta)
 ins=[7,10,12,19];cap=list(range(6,20));rough=[i for i in cap if i not in ins]
 for i in ins:nz(P0(c[i]));assert f[i].is_zero()and g[i].is_zero()
 for i in cap:nz(bw[i])
 for i in rough:nz(P0(c[i]));nz(c[i]-zeta);nz(c[i]-H['eta'])
 for i in range(width):
  for j in range(i):nz(c[i]-c[j])
 gram=[cp(c,j)for j in range(8)]+[[y*t**j for y,t in zip(g,c)]for j in range(5)]+[[y/nz(t-zeta)for t,y in zip(c,g)]]
 md=M([[bw[i]*row[i]for i in cap]for row in gram]).det();nz(md)
 print('grade-six span pivot',J.str(12),'fourteen-coordinate determinant',md.str(10),'extra coordinate guards',len(rough),len(ins))
 print('new physical 20-stage tableau; seventh on its paid root',Q['physical'].str(12),'eta',Q['eta'].str(11),'new size-seven defect at two old sites',delta[6].str(10),delta[7].str(10),'rho',rho.str(10));return c,bw,f,g,h,a,Q,delta
