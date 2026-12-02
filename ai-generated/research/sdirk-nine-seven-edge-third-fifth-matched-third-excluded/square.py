from marked import *
from hull import hull
import importlib.util,json
from hashlib import sha256
from flint import nmod_poly as P,fmpz_mod_poly_ctx as PC,fq_default_ctx as FC
sp=importlib.util.spec_from_file_location('quadratic_carrier',prior/'certify.py');ob=importlib.util.module_from_spec(sp);sp.loader.exec_module(ob);Pair,det=ob.Pair,ob.det
def work(p,qv,K,z,w):
 O,one=K(0),K(1);q=K(qv);u=K(min(int(y)for y,e in P([-1,-2,1],p).roots()));_,_,(bc,k0),meta=total(q,u,z,K,lambda k:one/k);g=hull(q,u,z,K,lambda k:one/k)[1];L=g['L'];L3=L(3);m=g['m'];old=g['old'];c=old[-1];D,Y=g['D'],g['Y'];B,S=meta['B'],meta['S'];Fc=g['Fc_num']/g['sc'];I=7*q;e=Y/D-c;J0,j1,b=meta['Ecoeff'];assert b!=0 and w!=0 and e!=c
 j=J0+j1*w;sig,pr=c+j,c*j+b*w;E=[pr,-sig,one];assert sig*sig!=4*pr and all(ev(E,o)!=0 for o in old+[e,4*q]) and e not in old
 f=lambda a:m(2,mul(S,a))-m(3,mul(B,a));dc=f(L3)/Fc;ac=m(3,mul(E,L3))/Fc;d=[];aa=[]
 for i,h in enumerate(old[:4]):
  V=fac(old[:i]+old[i+1:4]);d.append((f(V)-dc*ev(V,c))/ev(V,h));aa.append((m(3,mul(E,V))-ac*ev(V,c))/ev(V,h))
 w3=[a/ev(E,o) for o,a in zip(old,aa+[ac])];assert ev(B,c)*w3[4]+dc==0;s2=[(ev(B,o)*wi+dd)/ev(S,o)for o,wi,dd in zip(old[:4],w3,d)];assert all(ev(S,h)!=0 for h in old[:4])
 m0=m(3,[one])-sum(w3);m1=m(3,[O,one])-sum(o*wi for o,wi in zip(old,w3));n0=m(3,L3)-Fc*w3[4];n1=m(3,[O]+L3)-c*Fc*w3[4]
 Pair.F=K;Pair.s=sig;Pair.v=pr;r=Pair(0,1);s=Pair(sig)-r;co=lambda a:[Pair(k)for k in a];wr=(Pair(m1)-s*m0)/(r-s);fr=(Pair(n1)-s*n0)/(r-s);ws=Pair(m0)-wr;fs=Pair(n0)-fr
 tail=[]
 for o,v,fl in((r,wr,fr),(s,ws,fs)):
  es=ev(co(S),o);assert es.norm()!=0 and v.norm()!=0;tail.append((o,v,ev(co(B),o)*v/es,fl/v))
 healthy=[(Pair(o),Pair(v),Pair(t),Pair(0))for o,v,t in zip(old[:4],w3,s2)]+tail
 def base(v):assert v.b==0;return v.a
 def res(j,pr,fu):return m(2,[O]*j+pr)-base(sum((t*(o**j)*fu(F)for o,ww,t,F in healthy),Pair(0)))
 m0,m1=res(0,[one],lambda f:Pair(1)),res(1,[one],lambda f:Pair(1));n0,n1=res(0,L3,lambda f:f),res(1,L3,lambda f:f);Q=res(0,mul(L3,L3),lambda f:f*f)
 mh=(m1-e*m0)/(c-e);me=m0-mh;nh=(n1-e*n0)/(c-e);ne=n0-nh;kap=nh-mh*Fc;assert me!=0;G0=Q-ne**2/me-2*Fc*nh+Fc**2*mh;G1=-kap**2
 def row(o,w3,t,fi):
  l=Pair(I)-o;lp=ev(co(L(2)),l);G=fi-ev(co(L3),o);a=(2*l-(l-4)*lp)*t+3*lp*w3;return[a,l*a,4*l*t*G,((l-4)*t-3*w3)*G]
 rows=[row(*ctx)for ctx in healthy];l=I-c;lp=ev(L(2),l);y=2*l-(l-4)*lp;g0=Fc-ev(L3,c);a0=co([y,l*y,4*l*g0,(l-4)*g0]);a1=co([O,O,4*l*kap,(l-4)*kap])
 for ix in combinations(range(6),3):
  d0=det([rows[k]for k in ix]+[a0]);d1=det([rows[k]for k in ix]+[a1]);unit=(d1*G0-d0*G1).norm()
  if unit!=0:return dict(s=list(map(int,sig.polynomial())),v=list(map(int,pr.polynomial())),ix=ix,unit=list(map(int,unit.polynomial())))
 raise AssertionError('remaining split mass')
def run(emit=False):
 root=Path(__file__).resolve().parent;pr=json.loads((root/'projection.json').read_text());out={}
 for ps,d in sorted(pr.items(),key=lambda x:int(x[0])):
  p=int(ps);q=d['q'];ls=[]
  for t in d['parts']:
   ff=P(t['f'],p);F=FC(modulus=PC(p)(t['f']),fq_type='FQ_NMOD');z=F(list(map(int,P([0,1],p)%ff)));w=F(t['w']);ls.append(dict(**t,**work(p,q,F,z,w)))
  print('regular D, B(c), marked coordinate, both true fourth R3, nonmatched S and fifth mass units; split/square norm veto in all degrees',p,[len(x['f'])-1 for x in ls]);out[ps]=dict(q=q,parts=ls)
 s=json.dumps(out,sort_keys=True,separators=(',',':'))+'\n';f=root/'square.json';print('full original rank/square after split-free reduction',sha256(s.encode()).hexdigest())
 if emit:f.write_text(s)
 else:assert f.read_text()==s
if __name__=='__main__':run('--emit'in sys.argv)
