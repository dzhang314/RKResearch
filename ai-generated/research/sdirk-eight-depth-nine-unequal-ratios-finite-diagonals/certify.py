"""Exact original CI transfer, two strict-rectangle projective resultants and all physical pair lifts."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from flint import nmod_poly as F, fmpz_mod_mpoly_ctx as MC,fmpz_mod_poly_ctx as PC,fq_default_ctx as FF,fq_default_poly_ctx as FP
import hashlib,json,os
import quartic as q
import physical
R=Path(__file__).resolve().parent;D=R.parent/'sdirk-eight-depth-nine-first-ratios-algebraically-dependent';orig=SourceFileLoader('ratioOriginal',str(D/'certify.py')).load_module()
def red(Q,g,p,Z):
 h={}
 for(i,j,k),a in Q.to_dict().items():h[(j,k)]=(h.get((j,k),0)+int(a)*pow(g,i,p))%p
 return Z.from_dict(h)
def un(f,p,i):
 x=f.to_dict();assert all(t[1-i]==0 for t in x)
 return F([int(x.get((j,0) if i==0 else(0,j),0))for j in range(f.degrees()[i]+1)],p)
def crt(r,D,p):
 out=F([],p)
 for f,s in r:
  q,w=divmod(D,f);assert w.is_zero();one,a,b=q.xgcd(f);assert one.is_one();out+=(q*((a*s)%f))
 return out%D
def enc(f):return list(map(int,f))
def site(p,g,S,G):
 Z=MC.get(('u','v'),p);s=red(S,g,p,Z);c=red(G,g,p,Z)
 assert s.degrees()==(18,18) and c.degrees()==(15,15)
 du=un(s.resultant(c,1),p,0);dv=un(s.resultant(c,0),p,1);assert du.degree()==dv.degree()==540 and du==dv and du.gcd(du.derivative()).is_one();A=[[s.to_dict().get((i,j),0)for i in range(19)]for j in range(19)];C=[[c.to_dict().get((i,j),0)for i in range(16)]for j in range(16)]
 parts=[];rs=[[],[]]
 for f,e in sorted(du.factor()[1],key=lambda t:(t[0].degree(),enc(t[0]))):
  assert e==1
  if f.degree()==1:k=FF(p,1);u=k(-int(f[0])*pow(int(f[1]),-1,p)%p)
  else:k=FF(modulus=PC(p)(enc(f)),var='u');u=k.gen()
  L=FP(k);coef=lambda a:L([sum((int(v)*u**i for i,v in enumerate(r)),k(0))for r in a]);ss,cc=coef(A),coef(C)
  fv=ss.gcd(cc);assert ss.degree()==18 and cc.degree()==15 and fv.degree()==1;v=-fv[0]/fv[1];assert not (u-v).is_zero()
  gs=k(g);co,_=q.m.core(gs,u,v);assert not co[0].is_zero();a=co[1]/co[0];d=co[2]/co[0];assert all(x.is_zero()for x in q.m.raw(gs,u,v,a,d))
  sep=[];en=lambda x:enc(x.to_list())
  for i,(x,y,h,j)in enumerate([(u,v,a,d),(v,u,d,a)]):
   res=physical.c4test(k,gs,x,y,h,j);non=F(res['square'],p);assert not non.is_zero();rs[i].append((f,non));sep.append(enc(non))
  parts.append(dict(f=enc(f),v=en(v),a=en(a),d=en(d),res=sep))
  # The physical test solves two actual prefix systems by units and computes the fifth-row Schur residual.
 rr=[crt(ls,du,p)for ls in rs];assert all(w.gcd(du).is_one()for w in rr)
 print('two original leading degrees 540/540 at',p,g,'complete simple u degrees',[len(x['f'])-1 for x in parts],'; unique v at each, all actual ordinary and mirror fifth-row square separators nonzero')
 return dict(p=p,g=g,D=enc(du),res=list(map(enc,rr)),parts=parts)
def main():
 _,S=orig.original();G=q.original();print('complete original quartic Segre, integer factor 1024*g^6*(u-v), two paid one-variable divisors, primitive exact residual degrees (16,15,15)')
 h=hashlib.sha256(repr(sorted((t,int(a))for t,a in G.to_dict().items())).encode()).hexdigest()
 data=dict(sha=h,data=[site(1009,3,S,G),site(1013,4,S,G)])
 assert [[len(r['f'])-1 for r in d['parts']]for d in data['data']]==[[1,1,1,1,12,12,22,490],[4,4,12,12,14,32,96,366]]
 s=json.dumps(data,sort_keys=True,separators=(',',':'))+'\n';out=R/'controls.json'
 if os.environ.get('RK8_EMIT')=='1':out.write_text(s)
 else:assert out.read_text()==s
if __name__=='__main__':main()
