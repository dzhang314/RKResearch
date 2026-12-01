"""Independent true prefix-square residual on the six complete controls plus exact collision/zero-mass fixtures."""
from certify import D,rows
C=D.parent
from pathlib import Path
from importlib.machinery import SourceFileLoader
from fractions import Fraction as Q
from math import prod
from flint import fq_default_ctx as FF,fmpz_mod_poly_ctx as MP,fmpq_mat
import json,sys
lit=SourceFileLoader('literalLongFiveSquare',str(C/'sdirk-eight-depth-eight-long-ordinary-finite-diagonals/direct.py')).load_module()
def control():
 F,other,scale=rows();rows0=F.to_dict();p=1009;out=[]
 for sec in json.loads((C/'sdirk-eight-depth-eight-all-finite-diagonals/control.json').read_text())['D42']:
  f=sec['v'];K=FF(p,1)if len(f)==2 else FF(modulus=MP(p)(f),var='v');v=K(-f[0]*pow(f[1],-1,p)%p)if len(f)==2 else K.gen();g=K(3);P,cl,W,X=lit.pegs(K,v,g,False);x=-X[0]/X[1];T=P.gen()
  base=lit.do(K,P,v,X,cl,W,False)[0][0];assert not base.is_zero()
  cut=lit.cuts(g,lit.front(g,v),5);cc=[(K(0),K(1)),(K(0),K(1)),(2-g*(2+3*x),K(2)),(1-g*(1+x),K(1))]
  for i,j in ((0,2),(1,3)):
   z=lit.marked(cut,cc,[i],[j]);cc[i]=(K(1),K(0));cc[i]=(-z,lit.marked(cut,cc,[i],[j]))
  aa,q=(y/g for y in cc[0]);r=aa/q;s=cc[1][0]/cc[1][1];k=prod((T-g*(1+j*v)for j in range(3)),start=P.one());w=[(u,c(x))for u,c in W]
  def mu(poly):return sum((d*c*lit.rd(g,'C'*h+u)for h,d in enumerate(poly)for u,c in w),K(0))
  mr=mu(k*(T-s));ms=mu(k*(T-r));kap=4*v-(1+2*v-v*v)*(2-v);coef=-q**5*mr*ms*(2*kap)**2;ps=[[u**i for i in range(n+1)]for u,n in zip((g,v,x),F.degrees())];a=sum((int(d)*ps[0][i]*ps[1][j]*ps[2][l]for (i,j,l),d in rows0.items()),K(0));z=a*g**6*scale
  assert not coef.is_zero()and not z.is_zero()and coef*base==z;enc=lambda t:list(map(int,t.to_list()));out.append([p,f,enc(coef),enc(base),enc(z)])
 print('all six independently row-reconstructed true square residuals, complete reduced coefficients, and nonzero prefactors agree')
 return out
def fixture(r,s,w3,w4):
 cs=[Q(0),Q(1),Q(2),Q(r),Q(s)];f=lambda t:1+t*t;d0=[f(c)for c in cs[:3]];ds=d0+[Q(8),Q(-2)]
 wt=fmpq_mat([[int(c**j)for c in cs[:3]]for j in range(3)]).solve(fmpq_mat([[-int(w3*ds[3]*cs[3]**j+w4*ds[4]*cs[4]**j)]for j in range(3)]));w=[Q(str(wt[i,0]))/ds[i]for i in range(3)]+[Q(w3),Q(w4)]
 mu=lambda fun:sum(t*fun(z)for z,t in zip(cs,w));k=lambda z:z*(z-1)*(z-2);mr=mu(lambda z:k(z)*(z-s));ms=mu(lambda z:k(z)*(z-r));et=mu(lambda z:f(z)*(z-s));er=mu(lambda z:f(z)*(z-r));dd=r*r+r*s+s*s-3*(r+s)+2
 actual=mu(lambda z:f(z)**2)*mr*ms-dd*ms*et**2+k(s)*mu(k)*et**2-k(s)*mr*mu(f)*(er+et)
 assert all(not sum(t*d*c**j for t,d,c in zip(w,ds,cs))for j in range(3))
 assert actual==-mr*ms*sum(t*d*d for t,d in zip(w,ds));assert r!=s or (mr==ms==et==er==0)
for a in [(3,3,2,3),(3,4,0,2),(3,4,2,0),(3,4,2,3)]:fixture(*a)
print('independent rational controls for a genuine repeated clock, each zero-mass alternative and the ordinary distinct case')
if __name__=='__main__':
 out=control();t=json.dumps(out,separators=(',',':'))+'\n'
 if '--emit'in sys.argv:(D/'controls.json').write_text(t)
 else:assert(D/'controls.json').read_text()==t
