"""All finite fifths at a double-contact fourth must be checked, not discarded as the formal missing fifth."""
from jets import *
def run():
 k=1;P=go(k,(2,2,2),4);E,s,v=fields()[k];Q,S,T,W,D,c,g,fl,fc,hn,hs,jg,A,B=actual();zero=[];one=[Qq([1])]
 def add(a,b):return E.tr([x+y for x,y in itertools.zip_longest(a,b,fillvalue=Qq([]))])
 def mul(a,b):
  if not a or not b:return []
  z=[Qq([])]*(len(a)+len(b)-1)
  for i,x in enumerate(a):
   for j,y in enumerate(b):z[i+j]+=E.mul(x,y)
  return E.rem(z,P)
 def power(a,n):
  z=one
  for j in range(n):z=mul(z,a)
  return z
 def val(z):
  a=frompoly(k,z,0,0)[0];return E.rem(a,P)
 q0,q1,q2=[val(coef(Q,1,j)) for j in range(3)];print('true quadratic at fixed finite double-contact heights, degrees and monic gcds',len(q2)-1,len(E.gcd(P,q1))-1,len(E.gcd(P,q0))-1,flush=True);assert not q2 and len(E.gcd(P,q1))==1
 def finite(z):
  m=z.degrees()[1];ss=[]
  for j in range(m+1):
   z0=val(coef(z,1,j));ss=add(ss,mul(z0,mul(power([-q for q in q0],j),power(q1,m-j))))
  return ss
 for tag,z in [('W(t)',D),('fC',fc),('fL',fl),('hN',hn)]:
  w=finite(z);a=E.gcd(P,w);print('actual remaining affine fifth on every fourth/height, fixed-class gcd',tag,len(a)-1,flush=True)
  if tag=='W(t)':assert len(a)==1
if __name__=='__main__':run()
