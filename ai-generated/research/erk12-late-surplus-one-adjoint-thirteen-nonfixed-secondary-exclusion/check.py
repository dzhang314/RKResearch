"""Characteristic-zero classification of all nonfixed secondary clocks with exact good-place marker tests."""
from pathlib import Path
from itertools import combinations
from functools import lru_cache
from collections import Counter
import runpy
old=runpy.run_path(str(Path(__file__).resolve().parent.parent/'erk12-late-surplus-one-adjoint-thirteen-secondary-origin-first-exclusion/check.py'))
K0,R,T,one,rate,ww,B,K,J,D,IB,IK,IZB=(old[k]for k in ('K0','R','T','one','rate','ww','B','K','J','D','IB','IK','IZB'))
from itertools import permutations
def families():
 for i,j,l in permutations(range(3)):
  yield ('free',i,j,l),[one,2*one,rate[i]*T,rate[j]*T,rate[l]*T],[0,0,ww[i],ww[j],ww[l]]
  if i==1:continue
  yield ('freeH',i,j,l),[one,2*one,T,rate[j]/rate[i],rate[l]/rate[i]],[ww[i],0,0,ww[j],ww[l]]
  yield ('freeA',i,j,l),[one,2*one,rate[j]/rate[i],T,rate[l]/rate[i]],[ww[i],0,ww[j],0,ww[l]]
def sat(f,gs):
 for g in gs:
  assert g
  while (v:=f.gcd(g)).degree()>0:f=f.exquo(v)
 return f
def det(cols,ids):
 @lru_cache(None)
 def de(i,js):
  if not js:return one
  return sum((-1)**k*cols[j][i]*de(i+1,js[:k]+js[k+1:])for k,j in enumerate(js))
 return de(0,ids)
def integ(z,h,l):
 V=lambda j:z**(j+4)/(j+4)-3*z**(j+3)/(j+3)+2*z**(j+2)/(j+2)
 return V(2)-(h+l)*V(1)+h*l*V(0)
def primitive(xs,V,Is,da,db):
 _,_,h,a,b=xs
 Q=lambda z,l:z*(z-1)*(z-2)*(z-h)*(z-l)
 qa=Q(a,b)if da else one;qb=Q(b,a)if db else one
 return [qa*qb*Is(z)+da*qb*integ(z,h,b)+db*qa*integ(z,h,a)for z in xs]
def calc(xs,ws,kind):
 _,_,h,a,b=xs;A=ws[3];C=ws[4];M=lambda vs:sum(w*v for w,v in zip(ws[:-1],vs[:-1]))
 S=lambda z:(z-h)*B(z)
 gs=[S(z)for z in xs];gs[-1]=-M(gs)/C;gb=gs[-1];fac=(b-h)*(b-2)
 rawd=M([B(z)for z in xs])*fac+C*(b-2)*gb
 rawn=(M([K(z)for z in xs])+C*J(b))*fac+C*D(b)*gb
 guards=[T,T-2,*xs,*[x-y for x,y in combinations(xs,2)]]
 if kind=='late':
  if not rawd:
   return ('no-slope',sat(rawn,guards).degree())
  den,num=rawd,rawn
  sing=sat(den.gcd(num),guards).degree()
 else:den=one;num=-(h+7)/4;sing=0
 V=lambda z:den*K(z)-num*B(z)
 ps=[V(z)for z in xs]
 if kind in ('early','late'):ps[-1]=-M(ps)/C
 else:
  ps[-1]=J(b)+gb-5*(b-h)*B(b)/4
  mis=sum(w*v for w,v in zip(ws,ps))
  if not A:return ('fourth-Gaussian',sat(mis,guards).degree())
  ps[3]-=mis/A
 ig=primitive(xs,S,lambda z:IZB(z)-h*IB(z),0,gb-S(b))
 ip=primitive(xs,V,lambda z:den*IK(z)-num*IB(z),ps[3]-V(a),ps[4]-V(b))
 cols=[gs,[z*g for z,g in zip(xs,gs)],ps,[z*g for z,g in zip(xs,ps)],ig,ip]
 e,f=[det(cols,(0,1,2,3,j))for j in (4,5)]
 gg=e.gcd(f);gg=sat(gg,[*guards,den])
 return ('det',e.degree(),f.degree(),gg.degree(),sing,gg)
from itertools import combinations
def audit(xs,ws,case):
 _,_,h,a,b=xs;sg=lambda z:(z-h)*B(z);ig0=lambda z:IZB(z)-h*IB(z);sk=lambda z:J(z)-5*sg(z)/4
 kk=[sk(z)for z in xs];C=ws[-1];M=lambda ys:sum(w*v for w,v in zip(ws,ys))
 if not C:return 'one',M(kk).degree(),M(kk)
 kk[-1]-=M(kk)/C
 ik=lambda z:5*(z**4/12-z**5/20+z**6/120)/4-5*ig0(z)/4
 # J=5 IB/4 so integral J=5/4*(z^4/12-z^5/20+z^6/120).
 known=[kk,[z*u for z,u in zip(xs,kk)],[integ(z,h,a)for z in xs],[ik(z)for z in xs]]
 def cof(cols):
  return [(-1)**i*det([r[:i]+r[i+1:] for r in cols],tuple(range(4))) for i in range(5)]
 ell=cof(known)
 g0=[sg(one),0*one,0*one,0*one,-ws[0]*sg(one)/C]
 g1=[0*one,0*one,0*one,one,-ws[3]*one/C]
 dot=lambda v:sum(x*y for x,y in zip(ell,v))
 qa=a*(a-1)*(a-2)*(a-h)*(a-b);qb=b*(b-1)*(b-2)*(b-h)*(b-a)
 def rows(g,part):
  difa=g[-2]-(sg(a)if not part else 0);difb=g[-1]-(sg(b)if not part else 0)
  ig=[qa*qb*(ig0(z)if not part else 0)+difa*qb*integ(z,h,b)+difb*qa*integ(z,h,a)for z in xs]
  return [dot(g),dot([z*u for z,u in zip(xs,g)]),dot(ig)]
 A,Bk=rows(g0,False),rows(g1,True)
 v=[A[i]*Bk[j]-Bk[i]*A[j]for i,j in combinations(range(3),2)]
 g=v[0].gcd(v[1]).gcd(v[2]);guards=[T,T-2,*xs,*[u-z for u,z in combinations(xs,2)]]
 g=sat(g,guards)
 return g,known,[g0,[z*t for z,t in zip(xs,g0)]],[g1,[z*t for z,t in zip(xs,g1)]],(qa,qb),[ig0(z)for z in xs],(sg(a),sg(b))
from flint import nmod_poly
shared=runpy.run_path(str(Path(__file__).resolve().parent.parent/'erk12-late-surplus-one-adjoint-solitary-offgauss-outer-prefix/check.py'))
ss,p,q,Z=(shared[k]for k in ('s','p','ratio','T'))
red=lambda v:int(ss['red'](v)[0]);root=ss['roots'][0];sqrt15=(5*(1-2*q(red(ss['gauss'](root)[0]),red(root))))%p
def redQ(c):return q(int(c.numerator),int(c.denominator))
def redp(F):
 d=[]
 for (i,),c in F.items():
  y=0
  for u in c.to_list():y=(y*sqrt15+redQ(u))%p
  while len(d)<=i:d.append(0)
  d[i]=y
 return nmod_poly(d,p)
def test(key,xs,ws):
 H,K,G0,G1,den,ivals,base=audit(xs,ws,key)
 E=redp(H)
 assert H.LC==K0.one and E.degree()==H.degree()
 if E.degree()==0:return H.degree(),[0]*5,[0]*5
 assert E.degree()==H.degree();mz=lambda u:redp(u)%E;one2=Z*0+1
 _,_,h,a,b=xs;qa,qb=den
 for i,G in enumerate((G0,G1)):
  gg=G[0];difa=gg[3]-(base[0] if i==0 else 0);difb=gg[4]-(base[1]if i==0 else 0)
  G.append([qa*qb*(ig if i==0 else 0)+difa*qb*integ(z,h,b)+difb*qa*integ(z,h,a) for z,ig in zip(xs,ivals)])
 K2=[[mz(x)for x in col]for col in K]
 K3=[[[mz(v)for v in col] for col in G] for G in (G0,G1)]
 def detf(cols,ids):
  @lru_cache(None)
  def de(i,js):
   if not js:return one2
   return sum((-1)**k*cols[j][i]*de(i+1,js[:k]+js[k+1:])for k,j in enumerate(js))%E
  return de(0,ids)
 def cof(cols):return [(-1)**i*detf([r[:i]+r[i+1:] for r in cols],tuple(range(4))) for i in range(5)]
 dot=lambda a,b:sum(v*w for v,w in zip(a,b))%E
 end=[];point=[]
 for t0 in ss['roots']:
  t=red(t0)
  assert [q(red(v),t) for v in ss['gauss'](t0)]==[int(redp(v)[0])for v in rate]
  ts=Z if key[0]=='free' else one2;scale=t if key[0]=='free' else t*int(redp(rate[key[1]])[0])%p
  mm=[sum(num*scale**i*mz(y)**i*ts**(6-i) for i,num in enumerate((0,-1,20,-120,300,-330,132)))%E for y in xs]
  cols=K2+[mm];g=E.gcd(detf(cols,tuple(range(5))));point.append(g.degree())
  eqs=[]
  for ids in combinations(range(5),4):
   ell=cof([cols[i]for i in ids])
   rows=[[dot(ell,col)for col in G]for G in K3]
   eqs.extend(zip(*rows))
  for (A,B),(a,b) in combinations(eqs,2):g=g.gcd(A*b-B*a)
  end.append(g.degree())
 return H.degree(),point,end
def main():
 total=Counter();degrees=Counter()
 for key,xs,ws in families():
  for typ in ('early','late','fourth'):
   y=calc(xs,ws,typ)
   if y[0]=='det':assert y[3]==y[4]==0 and y[1]>0 and y[2]>0
   else:assert y==('fourth-Gaussian',0)
   total[y[0]]+=1
  d,m,r=test(key,xs,ws);assert r==[0]*5
  degrees[d]+=1
  if key[0]=='freeA':
   alt=audit([*xs[:3],xs[4],xs[3]],[*ws[:3],ws[4],ws[3]],'lateX')
   assert alt[0]=='one' and alt[1]==0 and alt[2]
   total['outside-last']+=1
 assert total=={'det':38,'fourth-Gaussian':4,'outside-last':4}
 assert degrees=={7:4,5:6,0:4}
 print('One aligned ordinary label: 38 quadratic-field determinant pairs and four nonzero fourth-Gaussian residuals. No allowed root.')
 print('Two ordinary departures: four last-non-Gaussian alternates fail a donor mean. Of 14 other normalized assignments, four close without a marker; six residual eliminants have degree 5 and four degree 7.')
 print('All 50 remaining donor/assignment checks: the original fixed marker with joint affine-amplitude constraints has gcd one with the monic exact eliminant.')
if __name__=='__main__':main()
