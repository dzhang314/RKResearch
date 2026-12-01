from pathlib import Path
from functools import reduce
from flint import fmpz_poly as Z
import os,json,hashlib
import algebraic as a
R=Path(__file__).resolve().parent
ls=[[0,1],[-1,4],[-1,6],[-1,12],[-1,0,0,210],[1,-8,8],[1,-12,24]]
masks={'separate':['R0','R1'],'repeated':['disc','trace'],'singular':['piv','S','T'],'hit0':['p0','hit0'],'hit1':['p1','hit1'],'hit2':['p2','hit2'],'odd-lost':['parO','parP'],'other-scale':['parE','cross']}
def un(q):
 d=q.to_dict();assert all(j==0 for i,j in d);return Z([d.get((i,0),0)for i in range(1+q.degrees()[0])])
def pp(q):return q//q.content() if q.leading_coefficient()>0 else (-q)//q.content()
def program():
 sheet={};factors=set()
 for phase in [1,-1]:
  g,u,D,Q,M=a.build(0,phase);assert D.degrees()==(7,6)
  beta=1+2*u-u*u
  eq=lambda p,q:p==q or p==-q
  assert eq(M['Qsrc'],64*u**8*(u-2)*beta*((u-1)**2 if phase==-1 else 1)) and M['Tsrc']==128*g**2 and M['Bsrc']==1792*g**2
  assert eq(M['STsrc'],g*u**3*(u-2)*(u-1)**2) and eq(M['Rsrc'],2*u**3*((u-1)**2 if phase==1 else 1))
  raw={};degrees={};sets=dict(masks)if phase==1 else {n:v+['parE']for n,v in masks.items()if n in ['separate','repeated']}
  for n in sorted({v for i in sets.values()for v in i}):
   raw[n]=un(D.resultant(M[n],1));assert not raw[n].is_zero();degrees[n]=[int(x)for x in M[n].degrees()]
  rec={};fs=[Z(f)for f in ls]
  for n,names in sets.items():
   G=pp(reduce(lambda x,y:x.gcd(y),[raw[k]for k in names]));L=G;expo=[]
   for i,f in enumerate(fs):
    e=0
    while (L%f).is_zero():L=L//f;e+=1
    expo.append(e)
    if e:factors.add(i)
   assert L==1;rec[n]=dict(exponents=expo,gcd=list(map(int,G)),names=names)
   print('scale',phase,'mask',n,'original projection degrees',[raw[k].degree()for k in names],'gcd powers',expo)
  hp=lambda q:hashlib.sha256((';'.join(map(str,q))+';').encode()).hexdigest()
  sheet[str(phase)]=dict(masks=rec,degrees=degrees,hashes={k:hp(w)for k,w in raw.items()},mod={str(p):{k:[int(x)%p for x in w]for k,w in raw.items()}for p in [1009,1013]})
 assert factors==set(range(7));return dict(factors=ls,phases=sheet,real=[[1,249,251],[2,166,167],[3,83,84],[4,168,169],[5,146,147],[5,853,854],[6,105,106],[6,394,395]])
if __name__=='__main__':
 d=program();out=R/'controls.json';s=json.dumps(d,sort_keys=True,separators=(',',':'))+'\n'
 if os.environ.get('RK8_EMIT')=='1':out.write_text(s)
 else:assert s==out.read_text()
 print('six primitive nonzero rational irreducible diagonal factors of degrees 1,1,1,3,2,2; exactly eight distinct possible real roots, no existence claim')
