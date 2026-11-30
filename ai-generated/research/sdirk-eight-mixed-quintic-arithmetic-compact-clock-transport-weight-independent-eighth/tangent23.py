"""Characteristic-zero fourth tangent multiplicities at the degree-54 diagonal."""
from boundary67 import fourth
from fourthbound import Number,Q,QP,f,sources
from math import comb
def tangent(P):
 N=Number();d=sources()[5];dx=N.map(d);zero=[QP([]),QP([])];one=[QP([1]),QP([])];mul=lambda a,b:N.div(N.pmul(a,b),dx)[1] if a and b else zero
 # Be explicit about two fixed remainder slots when polynomial product has smaller degree.
 def m(a,b):
  ab=N.pmul(a,b);return (N.div(ab,dx)[1]+zero)[:2] if len(ab)>=3 else (ab+zero)[:2]
 add=lambda a,b:[x+y for x,y in zip(a,b)];sub=lambda a,b:[x-y for x,y in zip(a,b)];isd=lambda a:all(x.is_zero() for x in a);T=[]
 for i,(C,ord) in enumerate(zip(P,(4,2))):
  D={};terms=C.to_dict()
  for h in range(ord+1):
   dz=f.C.from_dict({(i,j,k-h,r,s):comb(k,h)*v for (i,j,k,r,s),v in terms.items() if k>=h});co=N.map(dz)
   for j in range(ord-h+1):
    vs=[comb(i,j)*a for i,a in enumerate(co) if i>=j];D[h,j]=(N.div(vs,dx)[1]+zero)[:2]
    if j+h<ord:assert isd(D[h,j]),(i,h,j)
  T.append([D[ord-j,j] for j in range(ord+1)]);print('source jet vanishes to order',ord,'over both conjugate fourths',i,flush=True)
 # Monic is unnecessary: pseudo-divide the two binary tangent forms in the slope variable.
 a=T[0];b=T[1];c1,c2=a[-1],a[-2];pw=one
 for z in a[-3::-1]:
  pw=m(pw,b[2]);c1,c2=sub(m(b[2],c2),m(b[1],c1)),sub(m(pw,z),m(b[0],c1))
 assert isd(c1) and isd(c2);print('quadratic tangent divides quartic tangent exactly in Etale[D54;s]/d: both directed residuals vanish',flush=True)
