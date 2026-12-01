"""Full split-place projection from literal rooted words, and a separate dyadic real-axis count."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from flint import fmpz_poly as Z,nmod_poly as F
import json
R=Path(__file__).resolve().parent;lit=SourceFileLoader('literalD9',str(R.parent/'sdirk-eight-depth-nine-first-ratios-algebraically-dependent/direct.py')).load_module()
def padded(f,h):
 a,b=f.degree(),h.degree()
 if a<0 or b<0 or max(a,b)<12:return 0
 return int(f.resultant(h))*(int(f.leading_coefficient())**(12-b)if a==12 else int(h.leading_coefficient())**(12-a))
def real(f):
 n=f.degree();rev=lambda z:Z(list(reversed(list(z)+[0]*(n+1-len(z)))));xx=Z([0,1]);step=Z([1,2]);rs=[]
 for sign in [1,-1]:
  target=[f(sign*xx)];ct=0
  while target:
   z=target.pop();cs=[a>0 for a in z if a];v=sum(a!=b for a,b in zip(cs,cs[1:]));assert z[0]!=0 and z.degree()==n
   if v==0:continue
   if v==1:assert z[0]*z.leading_coefficient()<0;ct+=1;continue
   assert z(1)!=0
   # Projectively halving t=z/(1+z): lower old z=new z/(2+new z), upper old z=1+2new z.
   target+=[rev(rev(z)(step)),z(step)]
  rs.append(ct)
 return rs
def main():
 D=json.loads((R/'controls.json').read_text())
 for w in D['places']:
  p=w['p'];assert p>1153;us=[int(u)for u,k in F([-1,-2,1],p).roots()if k==1];assert len(us)==2;vv=F([0,1],p);out=[F(z,p)for z in w['norms']];ratio=[None]*3
  for g in range(1,1154):
   Zs=[1,1,1]
   for u in us:
    rr=lit.qco(g,u,vv);h=(g**4*u**3*(u-1)**2*(u-2)%p)*vv**3*(vv-1)**2*(vv-2);c=[]
    for r in rr:
     q,rest=divmod(r,h);assert rest.is_zero();c.append(q)
    for j in range(3):Zs[j]=Zs[j]*padded(c[0],c[j+1])%p
   for j,z in enumerate(Zs):
    a=int(out[j](g))
    if not a:assert z==0;continue
    if ratio[j]is None:ratio[j]=z*pow(a,-1,p)%p
    assert ratio[j]and z==ratio[j]*a%p
  print('rooted physical pencil coefficients at 1153 distinct diagonal sites, both quadratic roots, complete three projected norms up to fixed scalar:',p,ratio)
 for f in D['factors']:
  q=Z(f['f']);assert real(q)==f['count']
  def homog(a,b):return sum(c*a**i*b**(q.degree()-i)for i,c in enumerate(q))
  assert all(s==1 and homog(*a)*homog(*b)<0 for s,a,b in f['intervals'])
  print('independent dyadic projective Descartes count with all original rational endpoint sign changes:',q.degree(),f['count'])
if __name__=='__main__':main()
