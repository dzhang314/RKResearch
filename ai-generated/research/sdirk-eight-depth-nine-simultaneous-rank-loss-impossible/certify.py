from rank import *
from faces import boundary
import json,sys
def run():
 E,H=inputs();C,M,W=projected(E,H);print('original quartic-rank projection g^3 (4g-1) C(4,3) M(52,28); four original mixed inner degrees', [w.degrees()for w in W]);A=V.outer(C,W[0]);ord0=next(i for i,v in enumerate(A)if v);assert (A.degree(),ord0)==(662,26);print('small original outer degree and zero order:',A.degree(),ord0)
 for inf,need in [(False,310),(True,-7394)]:
  n,rows=boundary(M,W[0],inf);assert n==need;print('main original','infinity'if inf else'zero','valuation',n)
  for row in rows:print(' ',row)
 data=[]
 for variable,C0,n0,vg in [('small',C,662,26),('main',M,7394,310)]:
  for p in (1009,1013):
   rr=prime(p,C0,W);x=F([0,1],p);sh=F([-1,6],p)if variable=='main'else F([1],p);b,t=divmod(rr[0],x**vg*sh);assert t.is_zero() and rr[0].degree()==n0 and b[0]and b.degree()==n0-vg-sh.degree()
   if variable=='main':assert not(b%sh).is_zero()
   else:assert b*A.leading_coefficient()==F(list(map(int,list(A)[vg:])),p)*b.leading_coefficient()
   for ell in range(1,100):
    v=sum((ell**i*e for i,e in enumerate(rr[1:])),F([],p))%b
    if v.gcd(b).is_one():break
   else:raise AssertionError('no separator')
   print(variable,p,'original strict degree',b.degree(),'lc,constant',int(b.leading_coefficient()),int(b[0]),'all residual degrees',[e.degree()for e in rr],'; complete strict Bezout ell',ell)
   data.append(dict(curve=variable,p=p,ell=ell,rr=[list(map(int,z))for z in rr],strict=list(map(int,b)),sep=list(map(int,v))))
 path=D/'controls.json'
 if '--emit'in sys.argv:path.write_text(json.dumps(data,separators=(',',':'))+'\n')
 else:assert json.loads(path.read_text())==data
if __name__=='__main__':run()
