"""Evaluate full ordinary reflected-independent arithmetic rear polynomials in the actual finite tower."""
from arithmetic import *
from collections import Counter
class Tower:
 def __init__(self,m):self.n=m;self.P=m.context()
 def tr(self,v):
  while v and v[-1].is_zero():v.pop()
  return v
 def rem(self,a,b):
  a=list(a);l=b[-1].inverse_mod(self.n);b=[(z*l)%self.n for z in b]
  while len(a)>=len(b):
   k=len(a)-len(b);v=a.pop()
   for i,z in enumerate(b[:-1]):a[k+i]=(a[k+i]-v*z)%self.n
   self.tr(a)
  return a
 def res(self,a,b):
  a,b=self.tr(list(a)),self.tr(list(b));h=self.P.one()
  if not a or not b:return self.P.zero()
  while len(b)>1:
   m,n=len(a)-1,len(b)-1
   if m<n:
    if m*n%2:h=-h
    a,b=b,a;continue
   r=self.rem(a,b)
   if not r:return self.P.zero()
   if m*n%2:h=-h
   h=(h*b[-1].pow_mod(m+1-len(r),self.n))%self.n;a,b=b,r
  return (h*b[0].pow_mod(len(a)-1,self.n))%self.n
 def joint(self,rows,nom):
  idx=next((j for j,q in enumerate(rows) if len(q)==nom[j]+1),None)
  if idx is None:return None
  f=rows[idx];d=max(map(len,rows))
  for l in range(1,37):
   b=[self.P.zero() for _ in range(d)]
   for j,q in enumerate(rows):
    for i,z in enumerate(q):b[i]+=(l**j)*z
   z=self.res(f,b)
   if not z.is_zero():return z
  return None
def main(p):
 F,I0,J,J2,B2=geom();ns=orig();mid=origmid();refs={1:'B0',2:'B0',3:'z',5:'B1',8:'B1',9:'B1'};coll={6:'sY',7:'YAB',10:'H'};raw=[modp(x,p,0) for x in (F,I0,J,J2,B2)];mm=lambda x:M([int(a) for a in x.coeffs()],p);pc=fmpz_mod_poly_ctx(p);out=[]
 for j,(n,ex0) in enumerate(ns):
  nr=mm(n);assert nr.degree()==n.degree();old=next((i for i,(v,_) in enumerate(mid) if n==v),-1);tags=Counter();sfactors=nr.factor()[1];print('original fourth and complete prime factors',j,n.degree(),ex0,old,[(v.degree(),e) for v,e in sfactors],flush=True)
  if old in coll:
   assert not oldg(prim_guard(None,coll[old]),n)[0];continue
  grades=[ogdeg(q,n) for q in (F,I0)];g0=None
  if old in refs:
   lab=refs[old];G,cs=charpol(prim_guard(None,lab),F,'Middle'+lab);k=next((k for k,z in enumerate(cs) if U(z)%U(n)),None);assert k and k>0;g0=(modp(G,p,0)[0],[mm(z) for z in cs[k:]],k)
  vals=[]
  for sf,e in sfactors:
   K=fq_default_ctx(modulus=pc([int(z) for z in sf.coeffs()]));P=fq_default_poly_ctx(K);er=lambda z:K([int(a) for a in (z%sf).coeffs()]);by=lambda co:P([er(z) for z in co]);ff,ii=[by(q[0]) for q in raw[:2]];assert any(q.degree()==h for q,h in zip((ff,ii),grades))
   h=ff.gcd(ii);co=K.one()
   if not h.degree():co=K(unit(K,ff,ii,p));tags['unit t']+=1
   else:
    if g0:
     coG,cs,k=g0;gg=by(coG);E=P.zero()
     for z in reversed(cs):E=(E*gg+er(z))%h
     un=h.gcd(E);drop=h//un
     # Discard only roots excluded by the actual polynomial consequence D_G(G)=0.
     if un.degree()==0:co*=K(unit(K,h,E,p));tags[refs[old]+str(k)]+=1
     h=un
    if h.degree():
     init=[{i:by(co) for i,co in q.items()} for q in raw[2:]]
     for v0,mul in h.factor()[1]:
      T=Tower(v0);rr=[T.tr([co.get(i,P.zero())%v0 for i in range(max(co)+1)]) for co in init];z=T.joint(rr,[3,2,7])
      assert z is not None,(p,j,n.degree(),sf.degree(),v0.degree(),[len(z)-1 for z in rr],('guard',g0[2] if g0 else None))
      hnorm=fqres(K,v0,z);assert hnorm!=K.zero();co*=hnorm;tags['actual ratio tower']+=1
   val=int(co.norm())%p;assert val;vals.append((sf,val))
  out.append(('ArithMiddleN'+str(j)+'W'+str(n.degree()),*crt(n,vals,p)));print('complete arithmetic middle ordinary tower/saturated original factor',p,j,n.degree(),grades,dict(tags),flush=True)
 return out
if __name__=='__main__':
 for p in (65537,65521):print('complete arithmetic ordinary middle regular units',p,len(main(p)),flush=True)
