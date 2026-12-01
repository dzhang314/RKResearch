from functools import reduce
from pathlib import Path
from flint import fmpz_poly as Z,nmod_poly as F
import os,sys,json,hashlib
R=Path(__file__).resolve().parent;D=R.parent/'sdirk-eight-depth-nine-equal-lost-eight-candidates';sys.path.insert(0,str(D));import algebraic as a
def build():
 g,u,lost,Q,M=a.build(0,-1)
 H=M['disc']//(4*g**2*u**6*(u-1)**4*(u-2)**2);E,r=divmod(M['parE'],16*g*u**4);assert r.is_zero() and E.degrees()==(5,8)and E.content()==1
 raw,_=a.m.core(g,u,u);edge=g**4*u**6*(u-1)**4*(u-2)**2;S=(raw[0]*raw[3]-raw[1]*raw[2])//(168955354770571264*edge**3)
 assert H.degrees()==(28,24) and S==H*lost**2*S.content() or H.degrees()==(28,24) and S==-H*lost**2*S.content()
 assert M['disc']==4*g**2*u**6*(u-1)**4*(u-2)**2*H
 jj,ss,tt=M['piv'],M['S'],M['T'];den=jj;num,r=divmod(ss,2);assert r.is_zero()and (2*jj).gcd(ss)==2
 M['q4']=sum(v*num**i*den**(3-i)for i,v in enumerate(Q));assert M['q4'].degrees()==(52,65)
 for i,w in enumerate([1,1+u,1+2*u]):M['at'+str(i)]=num-w*den
 return E,H,M
sets={'other':['cross'],'singular':['piv','S','T'],'nonhit':['q4'],'hit0':['p0','at0'],'hit1':['p1','at1'],'hit2':['p2','at2']}
def un(f):return Z([f.to_dict().get((i,0),0)for i in range(1+f.degrees()[0])])
def pp(q):return q//q.content()if q.leading_coefficient()>0 else -q//q.content()
def enc(q):return list(map(int,q))
def program():
 E,D,M=build();norm=lambda H:un(E.resultant(H,1));N=pp(norm(D));assert N.degree()==308;v=next(i for i,q in enumerate(N)if q);g=Z([0,1]);U=N//g**v
 out={};kv={};src={k:norm(M[k])for k in sorted({k for a in sets.values()for k in a})}
 for n,ids in sets.items():
  gs=pp(reduce(lambda a,b:a.gcd(b),[N]+[src[k]for k in ids]));assert gs==g**gs.degree()
  lam=next(q for q in range(1,100)if U.gcd(sum(q**i*pp(src[k])for i,k in enumerate(ids))).degree()==0)
  out[n]=dict(gPower=gs.degree(),comb=lam,degrees=[src[k].degree()for k in ids],names=ids);kv[n]=sum(lam**i*pp(src[k])for i,k in enumerate(ids))
  print('original',n,'308 plus projection degrees',out[n]['degrees'],'entire primitive gcd g^'+str(gs.degree()))
 assert [out[n]['gPower']for n in sets]==[7,16,24,3,0,0];crt=[]
 for p in [1009,1013]:
  ff=lambda q:F(enc(q),p);mu=ff(U);assert mu.degree()==U.degree();r=F([1],p)
  for n in sets:r=r*(ff(kv[n])%mu)%mu
  one,A,B=mu.xgcd(r);assert one.is_one();crt.append(dict(p=p,unit=enc(r),mu=enc(mu),A=enc(A),B=enc(B),raw={k:enc(ff(z))for k,z in src.items()},base=enc(ff(N))))
 return dict(strictPower=v,degree=U.degree(),x=out,places=crt,sha={k:hashlib.sha256((';'.join(map(str,z))+';').encode()).hexdigest()for k,z in src.items()})
if __name__=='__main__':
 d=program();s=json.dumps(d,sort_keys=True,separators=(',',':'))+'\n';w=R/'controls.json'
 if os.environ.get('RK8_EMIT')=='1':w.write_text(s)
 else:assert w.read_text()==s
