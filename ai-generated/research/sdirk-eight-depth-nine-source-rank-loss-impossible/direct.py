from pathlib import Path
from functools import reduce
from flint import nmod_poly as F,fq_default_ctx as Field,fmpz_mod_poly_ctx as PC
import json
from literal_rows import pencil,verify
R=Path(__file__).resolve().parent
def main():
 Data=json.loads((R/'controls.json').read_text());Fcs=json.loads((R.parent/'sdirk-eight-depth-nine-source-rank-loss-candidate-diagonals/controls.json').read_text())['factors']
 for w in Data:
  for place in w['places']:
   p=place['p'];gg=place['g'];f=F(Fcs[w['k']]['f'],p);assert int(f(gg))==0 and int(f.derivative()(gg))!=0;V=F([0,1],p);us=sorted(int(u)for u,e in F([-1,-2,1],p).roots()if e==1);assert us==[s['u']for s in place['parts']]
   for r in place['parts']:
    u=r['u'];h=gg**4*u**3*(u-1)**2*(u-2)*V**3*(V-1)**2*(V-2);q=pencil.qco(gg,u,V);cs=[]
    for z in q:
     c,e=divmod(z,h);assert e.is_zero();cs.append(c)
    assert [c.degree()for c in cs]==r['deg']
    if w['mask']=='W':
     T=pencil.coefficients(gg,u,V,0,0,True)[2];val=T[0][0];cs[0],e=divmod(cs[0],val);assert val.degree()==3 and e.is_zero()
    if w['original']:
     v0=w['original'];dv=int(v0['den']);assert dv%p;uu=int(F(v0['num'],p)(gg))*pow(dv,-1,p)%p
     if u==uu:
      x=u if w['mask']=='u'else w['mask'];cs=[c//(V-x)for c in cs];assert all((c*(V-x)*h==z)for c,z in zip(cs,q))
    G=reduce(lambda a,b:a.gcd(b),cs);assert list(map(int,G))==r['gcd']
    if 'v'not in r:assert G.is_one();continue
    v=r['v'];assert G.degree()==1 and int(G(v))==0
    z0,z1,z2,z3=[pencil.coefficients(gg,u,v,x,y)for x,y in [(0,0),(1,0),(0,1),(1,1)]];rows=[[a,b-a,c-a,d-b-c+a]for a,b,c,d in zip(z0,z1,z2,z3)]
    e=[(F([a,b],p),F([c,d],p))for a,b,c,d in rows];H=reduce(lambda f,g:f.gcd(g),[a*d-b*c for i,(a,b)in enumerate(e)for c,d in e[i+1:]]);assert H.degree()==2
    fs=sorted(H.factor()[1],key=lambda t:tuple(map(int,t[0])));assert [(list(map(int,t)),k)for t,k in fs]==[(k['factor'],1)for k in r['parts']]
    for (t,m),z in zip(fs,r['parts']):
     if t.degree()==1:K=Field(p,1);a=K(-int(t[0])*pow(int(t[1]),-1,p)%p)
     else:K=Field(modulus=PC(p)(list(map(int,t))),var='a');a=K.gen()
     d=K(z['d']);at=lambda l:sum((int(x)*a**i for i,x in enumerate(l)),K(0));assert any(not at(b).is_zero()for _,b in e) and all((at(b)*d+at(c)).is_zero()for c,b in e)
     verify(gg,u,v,K,a,d,z)
   print('literal entire place',w['k']+1,p,gg,'with both base signs, every allowed reverse ratio and every carried fourth root')
if __name__=='__main__':main()
