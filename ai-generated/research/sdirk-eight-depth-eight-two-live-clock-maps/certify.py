"""Common original long-clock slope and source-clean single-mass pivot, with all g=3 controls."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from math import factorial,prod
from flint import fmpz_mpoly_ctx as M,nmod_poly as F,fq_default_ctx as FF,fmpz_mod_poly_ctx as MP
import json,sys
R=Path(__file__).resolve().parent;old=SourceFileLoader('twoClockWord',str(R.parent/'sdirk-eight-depth-eight-long-ordinary-finite-diagonals/place.py')).load_module();op=old.op
K=M.get(('g','v','x'));g,v,x=K.gens();I=K.constant(1);O=K.constant(0);raw=json.loads((R.parent/'sdirk-eight-depth-eight-long-ordinary-finite-diagonals/factors.json').read_text())['factors'];original=lambda n:K.from_dict({(i,j,0):int(t)for i,j,t in raw[n]})
def data():
 H=op.head(g,v);C=[(O,I),(O,I),(2-g*(2+3*x),2*I),(1-g*(1+x),I)]
 for i,j in ((0,2),(1,3)):
  cut=old.cuts(g,H,5,C);l=cut([i],[j]);C[i]=(I,O);C[i]=(-l,cut([i],[j]))
 an,ad,bn,bd=[a//g for row in C[:2]for a in row];assert all((a%g).is_zero()for row in C[:2]for a in row)
 n2=op.spin([I],'NN',g);u=[a-g*(1+x)*b for a,b in zip(op.spin(n2,'C',g),n2+[O])];n3=op.spin(n2,'N',g);L=old.mix(n3,'NN',H,g);S=old.mix(u,'NN',H,g);W=[L*a-S*b for a,b in zip(u,n3)];rh=old.mix(W,'N',H,g);y=[g,g*(1+v),g*(1+2*v)];p3=[-prod(y),y[0]*y[1]+y[1]*y[2]+y[2]*y[0],-2*sum(y),6*I];rq=old.mix(W,'N',p3,g)
 assert ad==3*bd and rh==g*bd and (rq%(g*g)).is_zero();res=ad.resultant(an,2);assert res==258048*g**3*v**3*(v-1)**2*(v-2)*original('L')*original('D9')
 assert [t.degrees()for t in (an,ad,bn,bd,rh,rq,res)]==[(11,6,1),(10,6,1),(11,6,1),(10,6,1),(11,6,1),(12,5,1),(19,12,0)]
 return an,ad,bn,bd,rh,rq,res
def ev(z,g,v,x):
 t=g*0
 for ij,b in z.to_dict().items():t+=int(b)*g**int(ij[0])*v**int(ij[1])*x**int(ij[2])
 return t
def run():
 an,ad,bn,bd,rh,rq,res=data();print('whole integer (19,12) resultant, exact factor 258048*g^3*v^3*(v-1)^2*(v-2)*L*D9; A_d=3B_d, rH=gB_d, g^2 divides rP3');jobs=[];p=1009
 for sec in json.loads((R.parent/'sdirk-eight-depth-eight-all-finite-diagonals/control.json').read_text())['D42']:
  f=sec['v'];F0=F(f,p);K0=FF(p,1)if len(f)==2 else FF(modulus=MP(p)(f),var='v');V=K0(-f[0]*pow(f[1],-1,p)%p)if len(f)==2 else K0.gen();G=K0(3);P,C,W,X=old.setup(K0,V,'D42');assert X.degree()==1;xx=-X[0]/X[1];a=ev(ad,G,V,xx);b=ev(bd,G,V,xx);r=ev(rh,G,V,xx);assert not r.is_zero()and a==3*b and r==G*b;z=list(map(int,r.to_list()));jobs.append([p,f,z])
 print('g=3 at 1009, actual cubic and both long-slope units on all six v components:',[len(j[1])-1 for j in jobs]);return jobs
if __name__=='__main__':
 d=json.dumps(run(),separators=(',',':'))+'\n';t=R/'controls.json'
 if '--emit'in sys.argv:t.write_text(d)
 else:assert t.read_text()==d
