"""All gamma factors of the original zero-feed cubic; squared true forward source taps at each complete place."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from flint import nmod_poly as F,fq_default_ctx as FF,fq_default_poly_ctx as FP,fmpz_mod_poly_ctx as MP
from math import prod
import sys,json
R=Path(__file__).resolve().parent;base=SourceFileLoader('cleanKappaHead',str(R.parent/'sdirk-eight-depth-eight-clean-long-donor-collisions/certify.py')).load_module();old=base.old;op=old.op
def hfun(K,g,v):
 P=FP(K);gg=P([g]);vv=P([v]);x=P.gen();I=P.one();O=P.zero();H=op.head(gg,vv);C=[(O,I),(O,I),(2-gg*(2+3*x),2*I),(1-gg*(1+x),I)]
 for i,j in ((0,2),(1,3)):
  cut=old.cuts(gg,H,5,C);l=cut([i],[j]);C[i]=(I,O);C[i]=(-l,cut([i],[j]))
 t=op.spin([I],'NN',gg);u=[a-gg*(1+x)*b for a,b in zip(op.spin(t,'C',gg),t+[O])];t=op.spin(t,'N',gg);L=old.mix(t,'NN',H,gg);S=old.mix(u,'NN',H,gg);W=[L*a-S*b for a,b in zip(u,t)];D=[(C[i][1]-C[i][0],C[i][1])for i in (1,0)]+[(1-gg*(1+2*vv),I),(1-gg*(1+vv),I)];e=[cut([0],[2,3]),cut([0,1],[3]),old.cuts(gg,W,4,D)([0],[2,3])];G=e[0].gcd(e[1]).gcd(e[2]);assert e[0].degree()==3 and G.degree()==1;x=-G[0]/G[1];d=[a(x)/b(x)for a,b in C];return x,d
def field(p,q):
 if q.degree()==1:
  K=FF(p,1);return K,K(-int(q[0])*pow(int(q[1]),-1,p)%p)
 K=FF(modulus=MP(p)(list(map(int,q))),var='g');return K,K.gen()
def site(K,g,v,x,Y,a):
 assert a*a-2*a-1==0;cs=[g*(1+a),g*(3-a),g*(1+x),g*(1+3*x/2),1-Y[1],1-Y[0],1-g*(1+2*v),1-g*(1+v),1-g];assert len(set(map(str,cs+[g])))==10
 return cs[:6]+cs[7:],[a,2-a,x+(1-x/4)*(x*x-2*x-1)]
def check(K,cs,early):
 P=FP(K);X=P.gen();D=prod((X-y for y in cs),start=P.one());A=P([sum((D[i]/(i-j)for i in range(j+1,9)),K(0))for j in range(8)]);R=P.zero()
 for i,y in enumerate(cs[:3]):
  h=prod((X-t for j,t in enumerate(cs[:3])if i!=j),start=P.one());R+=h*A(y)*early[i]/h(y)
 b=[A(y)/D.derivative()(y)for y in cs];n=[R(y)/A(y)for y in cs];assert all(sum((w*z*y**j for w,z,y in zip(b,n,cs)),K(0)).is_zero()for j in range(5));return [sum((w*z*z*y**j for w,z,y in zip(b,n,cs)),K(0))for j in (0,1)]
def run():
 data={};jobs=[]
 for p,v,a in ((1031,316,474),(10009,992,4420)):
  assert (-v**3+4*v*v+v-2)%p==0 and (-3*v*v+8*v+1)%p and (a*a-2*a-1)%p==0 and (2*a-2)%p;D=base.cover(p,v);assert D.degree()==42;records=[]
  for f,e in sorted(D.factor()[1],key=lambda w:(w[0].degree(),tuple(map(int,w[0])))):
   assert e==1;K,g=field(p,f);V=K(v);x,Y=hfun(K,g,V);res=[check(K,*site(K,g,V,x,Y,t))for t in [K(a),K(2-a)]];assert res[0]==res[1]and all(not z.is_zero()for z in res[0]);fp=list(map(int,f));zz=[list(map(int,t.to_list()))for t in res[0]];records.append([fp,zz]);jobs.extend([[p,fp,z]for z in zz])
  print('complete place',p,v,'gamma factors',[len(f)-1 for f,z in records],'full cubic x pivot, ten separate clocks, eight live solved weights and both nonzero individual squares on both donor assignments');data[str(p)]=records
 return {'places':data,'units':jobs}
if __name__=='__main__':
 s=json.dumps(run(),separators=(',',':'))+'\n';f=R/'controls.json'
 if '--emit'in sys.argv:f.write_text(s)
 else:assert f.read_text()==s
