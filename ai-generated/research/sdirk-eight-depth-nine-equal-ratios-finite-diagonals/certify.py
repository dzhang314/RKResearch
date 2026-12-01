"""Full original diagonal Segre slice, even/odd rank guard, and the two physical fourths on every residue."""
from pathlib import Path
from flint import nmod_poly as F,fq_default_ctx as FF,fmpz_mod_poly_ctx as PC,fq_default_poly_ctx as FP
import json,sys,os
from flint import fmpz_mpoly_ctx as ZC
from functools import reduce
from itertools import combinations
R=Path(__file__).resolve().parent;sys.path.insert(0,str(R.parent/'sdirk-eight-depth-nine-unequal-ratios-finite-diagonals'));import quartic as q
def original():
 Z=ZC.get(('g','u'));g,u=Z.gens();q0,_=q.m.core(g,u,u);h=g**4*u**6*(u-1)**4*(u-2)**2;co=[y//h for y in q0];assert all(x*h==y for x,y in zip(co,q0))
 S,r=divmod(co[0]*co[3]-co[1]*co[2],h*168955354770571264);assert r.is_zero()and S.degrees()==(42,36)
 fac=S.factor()[1];assert sorted((f.degrees(),e)for f,e in fac)==[((7,6),2),((28,24),1)]
 lost=next(f for f,e in fac if e==2);d=reduce(lambda a,b:a.gcd(b),co);assert d==411041792*lost or d==-411041792*lost
 print('original exact diagonal bidegree (42,36) factors (7,6)^2*(28,24); primitive degree-six repeated factor is the whole common cofactor divisor')
def cond(K,g,u):
 P=FP(K);X=P.gen();pf,df,hf=q.cq(g,u,False);assert not hf.is_zero();pf=[c/hf for c in pf];df=[c/hf for c in df]
 po=pf[1]+pf[2];do=df[1]+df[2];det=(pf[0]+pf[1]/2+pf[2]/4)*df[2]-(df[0]+df[1]/2+df[2]/4)*pf[2];assert not do.is_zero()and not det.is_zero()
 B=po/do;assert not B.is_zero();A=P([c-B*t for c,t in zip(pf,df)]);b=1+2*u-u*u;assert not b.is_zero()
 t0,t1,t2=[x*g**j for j,x in enumerate(df)];x=X/g;T=t0+t1*x+t2*x*x;num=t0*x+t1*x*x/2+t2*x**3/3-T;den=(x-1)/b-t1/2-t2*(1+x+(x-1)/b)/3
 L=70*X**4-140*X**3+90*X**2-20*X+1;four=L*den**2-A*num*den-B*num**2;early=(X-g)*(X-g*(1+u))*(X-g*(1+2*u));Q,r=divmod(four,early);assert r.is_zero()and Q.degree()==3 and early.gcd(den).is_one()and Q.gcd(den).is_one()
 Q=Q.monic();M=q.m.core(g,u,u)[1];p0,pa,pd,pad=M[0];l0=P([p0,pa]);l1=P([pd,pad]);H=sum((j*(-l0)**i*l1**(3-i)for i,j in enumerate(Q)),P.zero())
 one,az,bz=Q.xgcd(H);assert one.is_one()and az*Q+bz*H==one and Q.gcd(l1).is_one()
 en=lambda v:list(map(int,v.to_list()));cc=lambda t:[en(y)for y in t]
 return dict(Q=cc(Q),H=cc(H),az=cc(az),bz=cc(bz),B=en(B),l0=cc(l0),l1=cc(l1))
def site(p,g):
 x=F([0,1],p);co,_=q.m.core(g,x,x);h=g**4*x**6*(x-1)**4*(x-2)**2;raw,rem=divmod(co[0]*co[3]-co[1]*co[2],h**3*168955354770571264)
 assert rem.is_zero() and raw.degree()==36
 out=[]
 for f,e in sorted(raw.factor()[1],key=lambda y:(y[0].degree(),list(map(int,y[0])))):
  if f.degree()==1:k=FF(p,1);u=k(-int(f[0])*pow(int(f[1]),-1,p)%p)
  else:k=FF(modulus=PC(p)(list(map(int,f))),var='u');u=k.gen()
  m=q.m.core(k(g),u,u)[1];assert any(not (m[i][t]*m[j][l]-m[i][l]*m[j][t]).is_zero()for i,j in combinations(range(3),2)for t,l in combinations(range(4),2));w=cond(k,k(g),u);w.update(factor=list(map(int,f)),mult=e,lost=all((t%f).is_zero()for t in co));out.append(w)
 print('complete degree 36 at',p,g,'factor degrees/multiplicities',[(len(w['factor'])-1,w['mult'])for w in out],'; even defect-fit rank 2; odd slope unit, both cubic fourths, raw det(T) excludes all pairs without solving a third-clock cofactor')
 assert sum((len(w['factor'])-1)for w in out if w['lost'])==6 and all(w['lost']==(w['mult']==2)for w in out)
 return dict(p=p,g=g,S=list(map(int,raw)),parts=out)
def main():
 original();d=[site(1009,3),site(1013,4)];text=json.dumps(d,sort_keys=True,separators=(',',':'))+'\n';path=R/'controls.json'
 if os.environ.get('RK8_EMIT')=='1':path.write_text(text)
 else:assert path.read_text()==text
if __name__=='__main__':main()
