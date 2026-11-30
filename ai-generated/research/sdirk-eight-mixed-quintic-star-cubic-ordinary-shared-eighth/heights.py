from project import *
from flint import fmpq_poly
from pathlib import Path
import os

def norm(Z):
 h=phi.resultant(Z,0);assert h.degrees()[0]==0;di=h.to_dict();p=fmpq_poly([di.get((0,i,0,0,0),0) for i in range(h.degrees()[1]+1)]).numer();return p//p.content()
def full():
 F,G,Z,H,A,B=exact();hs=[];qs=[]
 for i,v in enumerate((A,B)):
  print('start exact degree-three vs 44 outer',i,flush=True);a=rd(F.resultant(v,2));print('exact true symmetric height',i,a.degrees(),len(a.to_dict()),flush=True);q=norm(a);print('exact norm degree',q.degree(),flush=True);hs.append(a);qs.append(q)
 m=qs[0].gcd(qs[1]);print('rational gcd exact grade',m.degree(),flush=True);d,ff=m.factor();back=fmpq_poly([d]);
 for f,e in ff:back*=f**e
 assert back==m
 ff.sort(key=lambda x:(-x[0].degree(),-int(x[0].leading_coefficient())));print('rational height factors degree/mult',[(f.degree(),e) for f,e in ff],flush=True)
 for f,e in ff:
  print('factor',f.degree(),e, f if f.degree()<7 else 'large',flush=True)
 return hs,qs,ff
if __name__=='__main__':full()
