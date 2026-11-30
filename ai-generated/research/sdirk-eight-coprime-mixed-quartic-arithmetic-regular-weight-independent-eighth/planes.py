"""Original sextic coefficient-field reconstruction of all three genuine open-chart fourth/terminal planes."""
from actual import *
from math import factorial
@lru_cache(None)
def plane_family():
 Q,S,T,W,D,c,g,*_=actual();rows=[];rws=[];phi=X**3-4*X*X-X+2
 for u in range(10):
  w0=sub(W,0,t0-u);h0=red(2*sub(S,0,t0-u)*sub(T,0,t0)-(1+2*u-u*u)*sub(S,0,t0)*sub(T,0,t0-u))
  out=[]
  for q,h3 in [(w0,True),(h0,False)]:
   grade=9 if h3 else 6;assert q.degrees()[1]<=grade and Q.degrees()[1]==2;raw=red(syl(Q,q,red,coef,1)*coef(Q,1,2)**(grade-q.degrees()[1]));q=raw
   for j in range(3 if h3 else 2):q=ex0(q,c)
   for j in range(2 if h3 else 0):q=ex0(q,g)
   assert raw==red(q*(c**(3 if h3 else 2))*(g**(2 if h3 else 0)));out.append(q)
  rows.append(out[0]);rws.append(out[1]);print('original physical gamma-gap sections, both genuine norm factors multiplied back',u,[z.degrees()[2:4] for z in out],flush=True)
 def ip(values):
  d=values[:9];poly=zz;pad=cc.constant(1)
  for j in range(9):
   poly=red(poly+pad*d[0]/factorial(j));pad=red(pad*(X-j));d=[a-b for a,b in zip(d[1:],d)]
  assert sub(poly,0,cc.constant(9))==values[9]
  v=red(poly%phi);assert v.degrees()[0]<=2
  return v
 out=[rows[0],ip(rows),ip(rws)];assert [z.degrees()[2:4] for z in out]==[(29,60),(29,60),(22,54)]
 return out
if __name__=='__main__':print('original cubic-gap section planes in u,s,t field including full square-root signs',[(z.degrees(),len(z.to_dict())) for z in plane_family()],flush=True)
