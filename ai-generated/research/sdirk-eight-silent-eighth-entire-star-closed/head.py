import sys
sys.dont_write_bytecode=True
from field import *
@lru_cache(None)
def sides():
 M,gs,(A,B,H,x,q,c),D,E,P0=cal();a,b=g*A,g*B;y=(3*s-1)/2
 def row(e):return [red(e*ev(L4,e)),-ev(L4,e),ev(L3,e)]
 def head(v,w):
  cc=mat_minor(row(a),row(b),row(g*w));vs=[(g,2,3),(w-A,4,1),(w-B,4,1)]
  for f,i,m in vs:
   for _ in range(m):
    qq=try_divisor(cc,f,i);assert qq is not None and red(f*qq)==cc;cc=qq
  qq,rem=divmod(cc,t);assert not rem and not any(i or j for (i,j,*_) in qq.to_dict());return qq
 Fq=head(q,s);Fy=head(g*y,y);U=pp(Fq.resultant(E,4));V=pp(Fq.resultant(Fy,4))
 print('R39/54',[(f.degree(),[(z.degree(),e) for z,e in f.factor()[1]]) for f in (U,V)],flush=True)
 print('head cubics normalized bidegrees',Fq.degrees()[2:],Fy.degrees()[2:])
 return Fq,Fy,E,U,V
