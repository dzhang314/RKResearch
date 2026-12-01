"""Independent literal local taps and direct univariate resultant interpolation at two primes."""
from pathlib import Path
from functools import reduce
from importlib.machinery import SourceFileLoader
from flint import nmod_poly as F
import json
import algebraic as a
R=Path(__file__).resolve().parent;m=SourceFileLoader('litP',str(R.parent/'sdirk-eight-depth-nine-first-ratios-algebraically-dependent/direct.py')).load_module()
def sitepoly(f,p):
 t=f.to_dict();return [F([int(t.get((i,j),0))%p for i in range(f.degrees()[0]+1)],p)for j in range(f.degrees()[1]+1)]
def actual(p,Y,g0,u0,Q,M,phase):
 # The three actual taps, normalized to diagonal 1, are solved projectively at the fourth clock variable.
 # Both interpolation fits are reconstructed by the three cardinal readings.
 gg=F([g0],p);u=F([u0],p);one=F([1],p);X=F([0,1],p);inv=lambda q:F([pow(int(q[0]),-1,p)],p)
 b=1+2*u-u*u;k=4*u-b*(2-u);n21=2*u*(3*u-2)*inv(k);h=[0*one,u,2*u];d=[one,b,1+4*u-4*u*u+2*u*n21];cs=[1+x for x in h]
 def lag(vals):
  f=0*X
  for i in range(3):
   term=vals[i]
   for j in range(3):
    if i!=j:term=term*(X-cs[j])*inv(cs[i]-cs[j])
   f+=term
  return f
 ll=lambda y:70*y**4-140*y**3+90*y*y-20*y+1;DF=lag(d);PF=lag([ll(gg*x)*inv(z)for x,z in zip(cs,d)])
 cm=inv(2*gg);xx=X+cm;df=DF.compose(xx);pf=PF.compose(xx);k0=1 if phase==1 else 2;B=F([int(pf[k0])*pow(int(df[k0]),-1,p)],p);A=PF-B*DF
 v=X-1;hh=[one*0,one*0,u*n21];q=[[one]*3,[2*x*x-z-v*x for x,z in zip(h,hh)],[v*x-b*z*inv(2*one)for x,z in zip(h,d)]]
 rhs=[v,0*X,-v*(inv(2*one)+v-v*v*inv(2*one))];den=m.det(q);num=(1+2*v-v*v)*den
 for j,t in enumerate(h):num+=2*t*m.det([r[:j]+[rhs[i]]+r[j+1:]for i,r in enumerate(q)])
 nod=reduce(lambda x,y:x*y,[X-t for t in cs]);c3,r=divmod(ll(gg*X)*den**2-A*num*den-B*num*num,nod);assert r.is_zero();sm=F([Y(q)for q in Q],p);assert c3*int(sm.leading_coefficient())==sm*int(c3.leading_coefficient()) and c3.degree()==sm.degree()==3
 a0,b0=m.coefficients(g0,u0,u0,0,0)[:2];xa,xb=m.coefficients(g0,u0,u0,g0,0)[:2];ya,yb=m.coefficients(g0,u0,u0,0,g0)[:2];ab,bb=m.coefficients(g0,u0,u0,g0,g0)[:2];assert xa%p==ya%p and xb%p==yb%p
 j,s,t=[Y(M[k])for k in ('piv','S','T')];assert j!=0 and (a0*j+(xa-a0)*s+(ab-xa-ya+a0)*t)%p==0 and (b0*j+(xb-b0)*s+(bb-xb-yb+b0)*t)%p==0
def main():
 d=json.loads((R/'controls.json').read_text())
 for ph in [1,-1]:
  g,u,D,Q,M=a.build(0,ph);st=d['phases'][str(ph)]
  for p in [1009,1013]:
   fU=sitepoly(D,p);data=st['mod'][str(p)];roots={}
   for k,v in data.items():
    fd=sitepoly(M[k],p);tar=F(v,p);assert tar.degree()==len(v)-1;roots[k]=tar;bound=6*int(M[k].degrees()[0])+7*int(M[k].degrees()[1]);assert bound<p
    count=0
    for g0 in range(p):
     A=F([q(g0)for q in fU],p);B=F([q(g0)for q in fd],p)
     if A.degree()!=6 or B.degree()!=len(fd)-1:continue
     assert int(A.resultant(B))==int(tar(g0));count+=1
     if count>bound:break
    assert count>bound
   for key,w in st['masks'].items():
    H=reduce(lambda f,q:f.gcd(q),[roots[k]for k in w['names']]);t=F(w['gcd'],p);assert H*int(t.leading_coefficient())==t
   for g0,u0 in [(3,3),(5,6),(7,8)]:
    Y=lambda f:sum(int(q)*pow(g0,i,p)*pow(u0,j,p)for (i,j),q in f.to_dict().items())%p
    actual(p,Y,g0,u0,Q,M,ph)
   print('independent full degree-bounded interpolation at',p,'phase',ph,'all',len(roots),'projected polynomials; finite masks, literal third/fourth tap pencils and actual trace/sum calibrations verified')
if __name__=='__main__':main()
