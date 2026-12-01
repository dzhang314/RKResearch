"""Exhaust the rational ordered tableaux at any supplied fixed rational diagonal."""
from enumerator import *
from flint import fmpq,fmpz_poly as Z,fmpz_mpoly_ctx as MP
def axes(g):
 T=MP.get(('g','u','v'));gg,u,v=T.gens();co,_=q.m.core(gg,u,v);one=gg**4*u**3*(u-1)**2*(u-2)*v**3*(v-1)**2*(v-2)
 S,rem=divmod(co[0]*co[3]-co[1]*co[2],168955354770571264*one**3);assert rem.is_zero()and S.degrees()==(42,18,18);G=q.original();C=MP.get(('u','v'));m,n=map(int,(g.numerator,g.denominator))
 def at(z):
  M=z.degrees()[0];d={}
  for(i,j,k),v in z.to_dict().items():d[j,k]=d.get((j,k),0)+int(v)*m**i*n**(M-i)
  f=C.from_dict(d);return f//f.content()
 f,h=map(at,(S,G));v=f.resultant(h,1);need(not v.is_zero(),'nonzero fixed-diagonal eliminant');z=v.to_dict();t=Z([z.get((i,0),0)for i in range(v.degrees()[0]+1)]);return f,h,t
def candidates(g):
 if not g:return dict(gamma='0',status='empty',reason='strict diagonal')
 f,h,t=axes(g);roots=[-fmpq(p[0],p[1])for p,e in t.factor()[1]if p.degree()==1];K=Field([0,1]);out=[];joint=0
 def val(a,x,y):return sum((v*x**i*y**j for(i,j),v in a.to_dict().items()),fmpq(0))
 for u in roots:
  for v in roots:
   if val(f,u,v)or val(h,u,v):continue
   joint+=1
   try:A,b,c,z=recover(K,K(str(g)),K(str(u)),K(str(v)))
   except Reject:continue
   out.append(dict(u=str(u),v=str(v),A=[[str(t)for t in r]for r in A],b=list(map(str,b))))
 return dict(gamma=str(g),status='complete over Q',axis_degree=t.degree(),rational_axis=list(map(str,sorted(roots))),rational_joint=joint,verified=out)
if __name__=='__main__':print(json.dumps(candidates(fmpq(sys.argv[1])),separators=(',',':')))
